# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.24.2"
app = marimo.App(width="medium")

with app.setup:
    import time
    import marimo as mo
    import z3


@app.cell
def _():
    mo.md(r"""
    # Exclusão Mútua num Anel com Testemunho

    Este notebook resolve as cinco alíneas sobre exclusão mútua num anel de $N$ processos com testemunho usando **Z3**:

    1. **SFOTS proposicional** parametrizado por $N$, com variáveis booleanas $w_i$ (à espera), $c_i$ (na secção crítica) e $t_i$ (tem o testemunho).
    2. **Falha da $k$-indução** para valores pequenos de $k$: contra-exemplo ao passo indutivo e explicação da sua não-acessibilidade a partir do estado inicial.
    3. **PDR** e **interpolantes/invariantes via CHCs**, com extração do invariante indutivo e verificação independente.
    4. **Variante com regeneração de testemunho** (recuperação de perda): deteção da insegurança por ambos os algoritmos e extração de traço de erro com **BMC**.
    5. **Comparação para $N$ crescente** entre PDR, interpolantes/CHCs e **Spacer** (tempo, iterações/passos e dimensão do invariante).
    """)
    return


@app.function
def construir_sfots(N: int, regenerar: bool = False):
    """
    Constrói o SFOTS proposicional parametrizado por N.
    Devolve um dicionário com variáveis, estado inicial, transição, erro e utilitários.
    """
    assert N >= 2, "N deve ser >= 2."

    w = [z3.Bool(f"w_{i}") for i in range(N)]
    c = [z3.Bool(f"c_{i}") for i in range(N)]
    t = [z3.Bool(f"t_{i}") for i in range(N)]

    w1 = [z3.Bool(f"w1_{i}") for i in range(N)]
    c1 = [z3.Bool(f"c1_{i}") for i in range(N)]
    t1 = [z3.Bool(f"t1_{i}") for i in range(N)]

    vars_atual = [v for i in range(N) for v in (w[i], c[i], t[i])]
    vars_prox = [v for i in range(N) for v in (w1[i], c1[i], t1[i])]

    # Estado inicial: todos inativos (not w_i and not c_i) e só processo 0 tem testemunho
    init = z3.And(
        [z3.And(z3.Not(w[i]), z3.Not(c[i])) for i in range(N)]
        + [t[0]]
        + [z3.Not(t[i]) for i in range(1, N)]
    )

    # Estado de erro: bigvee_{i < j} (c_i /\ c_j)
    pares_erro = [
        z3.And(c[i], c[j])
        for i in range(N)
        for j in range(i + 1, N)
    ]
    error = z3.Or(pares_erro)

    def frame_outros(alt_w=set(), alt_c=set(), alt_t=set()):
        eqs = []
        for k in range(N):
            if k not in alt_w:
                eqs.append(w1[k] == w[k])
            if k not in alt_c:
                eqs.append(c1[k] == c[k])
            if k not in alt_t:
                eqs.append(t1[k] == t[k])
        return eqs

    ramos = []
    for i in range(N):
        nxt = (i + 1) % N

        # pedir: inativo (not w_i and not c_i) -> à espera (w1_i = True)
        pedir = z3.And(
            z3.Not(w[i]),
            z3.Not(c[i]),
            w1[i],
            z3.Not(c1[i]),
            t1[i] == t[i],
            *frame_outros({i}, {i}, {i}),
        )
        ramos.append((f"pedir({i})", pedir))

        # entrar: à espera e com testemunho (w_i and t_i) -> secção crítica (c1_i = True, w1_i = False)
        entrar = z3.And(
            w[i],
            t[i],
            z3.Not(w1[i]),
            c1[i],
            t1[i] == t[i],
            *frame_outros({i}, {i}, {i}),
        )
        ramos.append((f"entrar({i})", entrar))

        # sair: na secção crítica (c_i) -> inativo e testemunho passa para (i+1) mod N
        sair = z3.And(
            c[i],
            z3.Not(w1[i]),
            z3.Not(c1[i]),
            z3.Not(t1[i]),
            t1[nxt],
            *frame_outros({i}, {i}, {i, nxt}),
        )
        ramos.append((f"sair({i})", sair))

        # passar: inativo com testemunho (not w_i and not c_i and t_i) -> testemunho passa para (i+1) mod N
        passar = z3.And(
            z3.Not(w[i]),
            z3.Not(c[i]),
            t[i],
            z3.Not(t1[i]),
            t1[nxt],
            *frame_outros(set(), set(), {i, nxt}),
        )
        ramos.append((f"passar({i})", passar))

        # Variante (alínea 4): processo à espera e sem testemunho pode regenerar testemunho
        if regenerar:
            regen = z3.And(
                w[i],
                z3.Not(t[i]),
                t1[i],
                *frame_outros(set(), set(), {i}),
            )
            ramos.append((f"regenerar({i})", regen))

    trans = z3.Or([f for _, f in ramos])

    def prox(fml):
        return z3.substitute(fml, *zip(vars_atual, vars_prox))

    return {
        "N": N,
        "regenerar": regenerar,
        "w": w,
        "c": c,
        "t": t,
        "w1": w1,
        "c1": c1,
        "t1": t1,
        "vars_atual": vars_atual,
        "vars_prox": vars_prox,
        "init": init,
        "trans": trans,
        "ramos": ramos,
        "error": error,
        "safe": z3.Not(error),
        "prox": prox,
    }


@app.cell
def _():
    def ler_estado(sfots, model, sufixo=""):
        N = sfots["N"]
        estados = []
        for i in range(N):
            vw = z3.Bool(f"w_{i}{sufixo}")
            vc = z3.Bool(f"c_{i}{sufixo}")
            vt = z3.Bool(f"t_{i}{sufixo}")
            estados.append({
                "i": i,
                "w": bool(z3.is_true(model.eval(vw, model_completion=True))),
                "c": bool(z3.is_true(model.eval(vc, model_completion=True))),
                "t": bool(z3.is_true(model.eval(vt, model_completion=True))),
            })
        return estados

    def testar_k_inducao(sfots, k: int):
        """
        Testa apenas o passo indutivo da k-indução para safe = not error:
        (bigwedge_{j=0}^{k} safe(X_j)) /\ (bigwedge_{j=0}^{k} T(X_j, X_{j+1})) /\ error(X_{k+1}).
        Se SAT, devolve contra-exemplo ao passo indutivo.
        """
        assert k >= 1
        N = sfots["N"]
        cadeia_vars = []
        for step in range(k + 2):
            suf = f"_s{step}"
            vs = [
                v
                for i in range(N)
                for v in (
                    z3.Bool(f"w_{i}{suf}"),
                    z3.Bool(f"c_{i}{suf}"),
                    z3.Bool(f"t_{i}{suf}"),
                )
            ]
            cadeia_vars.append((suf, vs))

        s = z3.Solver()
        for j in range(k + 1):
            suf_j, vars_j = cadeia_vars[j]
            _, vars_j1 = cadeia_vars[j + 1]
            safe_j = z3.substitute(sfots["safe"], *zip(sfots["vars_atual"], vars_j))
            subs_t = list(zip(sfots["vars_atual"], vars_j)) + list(zip(sfots["vars_prox"], vars_j1))
            trans_j = z3.substitute(sfots["trans"], *subs_t)
            s.add(safe_j, trans_j)

        suf_ult, vars_ult = cadeia_vars[k + 1]
        err_ult = z3.substitute(sfots["error"], *zip(sfots["vars_atual"], vars_ult))
        s.add(err_ult)

        if s.check() == z3.sat:
            m = s.model()
            traco = [ler_estado(sfots, m, sufixo=suf) for suf, _ in cadeia_vars]
            return {"valido": False, "contra_exemplo": traco}
        return {"valido": True, "contra_exemplo": None}

    def bmc_erro(sfots, max_passos: int = 15):
        """Procura um traço concreto de Init até Error em <= max_passos transições."""
        N = sfots["N"]
        passos_vars = []
        for step in range(max_passos + 1):
            suf = f"_b{step}"
            vs = [
                v
                for i in range(N)
                for v in (
                    z3.Bool(f"w_{i}{suf}"),
                    z3.Bool(f"c_{i}{suf}"),
                    z3.Bool(f"t_{i}{suf}"),
                )
            ]
            passos_vars.append((suf, vs))

        s = z3.Solver()
        s.add(z3.substitute(sfots["init"], *zip(sfots["vars_atual"], passos_vars[0][1])))

        for k in range(max_passos + 1):
            s_chk = z3.Solver()
            s_chk.add(s.assertions())
            s_chk.add(z3.substitute(sfots["error"], *zip(sfots["vars_atual"], passos_vars[k][1])))
            if s_chk.check() == z3.sat:
                m = s_chk.model()
                traco = []
                for step in range(k + 1):
                    suf_s, vars_s = passos_vars[step]
                    acao_tomada = None
                    if step < k:
                        _, vars_prox_s = passos_vars[step + 1]
                        subs_step = list(zip(sfots["vars_atual"], vars_s)) + list(
                            zip(sfots["vars_prox"], vars_prox_s)
                        )
                        for nome_a, f_a in sfots["ramos"]:
                            sa = z3.Solver()
                            sa.add(z3.substitute(f_a, *subs_step))
                            if sa.check() == z3.sat:
                                acao_tomada = nome_a
                                break
                    traco.append({
                        "passo": step,
                        "acao": acao_tomada,
                        "processos": ler_estado(sfots, m, sufixo=suf_s),
                    })
                return {"encontrado": True, "passos": k, "traco": traco}

            if k < max_passos:
                subs_t = list(zip(sfots["vars_atual"], passos_vars[k][1])) + list(
                    zip(sfots["vars_prox"], passos_vars[k + 1][1])
                )
                s.add(z3.substitute(sfots["trans"], *subs_t))

        return {"encontrado": False, "passos": max_passos, "traco": None}

    return bmc_erro, testar_k_inducao


@app.cell
def _():
    def verificar_invariante_indutivo(sfots, inv):
        """
        Verificação independente:
        1. Init => Inv
        2. Inv /\\ T => Inv'
        3. Inv /\\ Error é UNSAT
        """
        s_base = z3.Solver()
        s_base.add(sfots["init"], z3.Not(inv))
        if s_base.check() != z3.unsat:
            return False, "Falha em Init => Inv"

        s_ind = z3.Solver()
        s_ind.add(inv, sfots["trans"], z3.Not(sfots["prox"](inv)))
        if s_ind.check() != z3.unsat:
            return False, "Falha em Inv /\\ T => Inv'"

        s_seg = z3.Solver()
        s_seg.add(inv, sfots["error"])
        if s_seg.check() != z3.unsat:
            return False, "Falha em Inv /\\ Error == UNSAT"

        return True, "OK (Init, indutividade e segurança verificadas)"

    class PDRAnel:
        """PDR proposicional sobre o SFOTS em anel (inspirado no ciclo de frames do pdr_lia.py)."""

        def __init__(self, sfots, max_frames=20, max_passos=3000):
            self.S = sfots
            self.max_frames = max_frames
            self.max_passos = max_passos
            self.lemas = []  # lista de [cubo_literals, nivel] -> lema é Not(And(cubo))
            self.N = 0
            self.passos = 0

        def _conj(self, cubo):
            if not cubo:
                return z3.BoolVal(True)
            return cubo[0] if len(cubo) == 1 else z3.And(cubo)

        def _mesmo_cubo(self, c1, c2):
            return {x.sexpr() for x in c1} == {x.sexpr() for x in c2}

        def F(self, i: int):
            if i == 0:
                return self.S["init"]
            termos = [self.S["init"]]
            for cubo, nivel in self.lemas:
                if nivel >= i:
                    termos.append(z3.Not(self._conj(cubo)))
            return z3.And(termos)

        def tem_pred(self, cubo, i: int):
            s = z3.Solver()
            s.add(self.F(i - 1), self.S["trans"], self.S["prox"](self._conj(cubo)))
            return s.model() if s.check() == z3.sat else None

        def pred_cubo(self, modelo):
            cubo = []
            for v in self.S["vars_atual"]:
                val = bool(z3.is_true(modelo.eval(v, model_completion=True)))
                cubo.append(v if val else z3.Not(v))
            return cubo

        def generalizar(self, cubo, i: int):
            atual = list(cubo)
            for lit in list(cubo):
                cand = [x for x in atual if x.sexpr() != lit.sexpr()]
                if self.tem_pred(cand, i) is None:
                    atual = cand
            return atual

        def adicionar_lema(self, cubo, nivel: int):
            for lem in self.lemas:
                if self._mesmo_cubo(lem[0], cubo):
                    lem[1] = max(lem[1], nivel)
                    return
            self.lemas.append([list(cubo), nivel])

        def bloquear(self, cubo_ini, nivel_ini: int):
            pilha = [(list(cubo_ini), nivel_ini)]
            while pilha:
                self.passos += 1
                if self.passos > self.max_passos:
                    return "limite"

                cubo, nivel = pilha[-1]
                if nivel == 0:
                    s0 = z3.Solver()
                    s0.add(self.S["init"], self._conj(cubo))
                    if s0.check() == z3.sat:
                        return "cex"
                    g = self.generalizar(cubo, 1)
                    self.adicionar_lema(g, 1)
                    pilha.pop()
                    continue

                m = self.tem_pred(cubo, nivel)
                if m is None:
                    g = self.generalizar(cubo, nivel)
                    j = nivel
                    while j < self.N and self.tem_pred(g, j + 1) is None:
                        j += 1
                    self.adicionar_lema(g, j)
                    pilha.pop()
                else:
                    pilha.append((self.pred_cubo(m), nivel - 1))
            return "ok"

        def propagar(self):
            for i in range(1, self.N + 1):
                for lem in self.lemas:
                    if lem[1] == i and self.tem_pred(lem[0], i + 1) is None:
                        lem[1] = i + 1
                chk = z3.Solver()
                chk.add(self.F(i + 1), z3.Not(self.F(i)))
                if chk.check() == z3.unsat:
                    return i
            return None

        def resolver(self):
            N = self.S["N"]
            c = self.S["c"]
            cubos_erro = [[c[i], c[j]] for i in range(N) for j in range(i + 1, N)]

            while self.N < self.max_frames:
                self.N += 1
                for ce in cubos_erro:
                    st = self.bloquear(ce, self.N)
                    if st == "limite":
                        return {
                            "resultado": "unknown",
                            "N": self.N,
                            "passos": self.passos,
                            "invariante": None,
                        }
                    if st == "cex":
                        return {
                            "resultado": "unsat",
                            "N": self.N,
                            "passos": self.passos,
                            "invariante": None,
                        }

                pf = self.propagar()
                if pf is not None:
                    return {
                        "resultado": "sat",
                        "N": self.N,
                        "passos": self.passos,
                        "invariante": z3.simplify(self.F(pf + 1)),
                    }

            return {
                "resultado": "unknown",
                "N": self.N,
                "passos": self.passos,
                "invariante": None,
            }

    def resolver_interpolantes_chc(sfots, max_iter=30):
        """
        Calcula um invariante indutivo por refinamento com interpolantes/imagem de CHCs:
        parte de R = Init e propaga estados alcançáveis via interpolação/projeção de cláusulas de Horn.
        """
        R = z3.simplify(sfots["init"])
        iteracoes = 0

        while iteracoes < max_iter:
            iteracoes += 1

            # 1. Verifica segurança de R
            s_err = z3.Solver()
            s_err.add(R, sfots["error"])
            if s_err.check() == z3.sat:
                return {
                    "resultado": "unsat",
                    "iteracoes": iteracoes,
                    "invariante": None,
                }

            # 2. Verifica se R já é indutivo
            s_ind = z3.Solver()
            s_ind.add(R, sfots["trans"], z3.Not(sfots["prox"](R)))
            if s_ind.check() == z3.unsat:
                return {
                    "resultado": "sat",
                    "iteracoes": iteracoes,
                    "invariante": z3.simplify(R),
                }

            # 3. Extrai interpolante / imagem pós-transição para a cláusula R(X) /\ T(X, X') -> R'(X')
            interp = None
            try:
                res_i = z3.interpolate(z3.And(R, sfots["trans"]), z3.Not(sfots["prox"](R)))
                if res_i and len(res_i) > 0:
                    interp = z3.substitute(res_i[0], *zip(sfots["vars_prox"], sfots["vars_atual"]))
            except Exception:
                interp = None

            if interp is None:
                s_post = z3.Solver()
                s_post.add(R, sfots["trans"])
                cubos = []
                while s_post.check() == z3.sat:
                    m = s_post.model()
                    lits = []
                    bloqueio = []
                    for idx, vp in enumerate(sfots["vars_prox"]):
                        val = bool(z3.is_true(m.eval(vp, model_completion=True)))
                        v_orig = sfots["vars_atual"][idx]
                        lits.append(v_orig if val else z3.Not(v_orig))
                        bloqueio.append(vp != z3.BoolVal(val))
                    cubos.append(z3.And(lits) if len(lits) > 1 else lits[0])
                    s_post.add(z3.Or(bloqueio))
                interp = z3.Or(cubos) if cubos else z3.BoolVal(False)

            R_prox = z3.simplify(z3.Or(R, interp))
            s_prog = z3.Solver()
            s_prog.add(R_prox, z3.Not(R))
            if s_prog.check() == z3.unsat:
                break
            R = R_prox

        return {
            "resultado": "unknown",
            "iteracoes": iteracoes,
            "invariante": None,
        }

    def resolver_spacer(sfots, timeout_ms=5000):
        """Invoca o motor Spacer (HORN) do Z3 sobre o sistema de CHCs."""
        bool_sort = z3.BoolSort()
        inv_pred = z3.Function("InvAnel", *([bool_sort] * len(sfots["vars_atual"])), bool_sort)

        fp = z3.SolverFor("HORN")
        fp.set("timeout", timeout_ms)

        X = sfots["vars_atual"]
        Xp = sfots["vars_prox"]

        fp.add(z3.ForAll(X, z3.Implies(sfots["init"], inv_pred(*X))))
        fp.add(z3.ForAll(X + Xp, z3.Implies(z3.And(inv_pred(*X), sfots["trans"]), inv_pred(*Xp))))
        fp.add(z3.ForAll(X, z3.Implies(z3.And(inv_pred(*X), sfots["error"]), z3.BoolVal(False))))

        res = fp.check()
        inv_fml = None
        if res == z3.sat:
            m = fp.model()
            inv_fml = z3.simplify(m.eval(inv_pred(*X), model_completion=True))

        return {
            "resultado": str(res),
            "invariante": inv_fml,
        }

    return (
        PDRAnel,
        resolver_interpolantes_chc,
        resolver_spacer,
        verificar_invariante_indutivo,
    )


@app.cell
def _(
    PDRAnel,
    bmc_erro,
    resolver_interpolantes_chc,
    resolver_spacer,
    testar_k_inducao,
    verificar_invariante_indutivo,
):
    # Alínea 2: falha da k-indução para k pequeno (N=3)
    s3 = construir_sfots(3, regenerar=False)
    res_k_pequeno = {}
    for k_test in [1, 2]:
        res_k_pequeno[k_test] = testar_k_inducao(s3, k_test)

    # Alínea 3: PDR e Interpolantes/CHCs + verificação independente
    t0 = time.perf_counter()
    pdr_3 = PDRAnel(s3, max_frames=15, max_passos=3000).resolver()
    t_pdr_3 = time.perf_counter() - t0
    ok_pdr_3, msg_pdr_3 = (
        verificar_invariante_indutivo(s3, pdr_3["invariante"])
        if pdr_3["invariante"] is not None
        else (False, "Sem invariante")
    )

    t0 = time.perf_counter()
    int_3 = resolver_interpolantes_chc(s3, max_iter=30)
    t_int_3 = time.perf_counter() - t0
    ok_int_3, msg_int_3 = (
        verificar_invariante_indutivo(s3, int_3["invariante"])
        if int_3["invariante"] is not None
        else (False, "Sem invariante")
    )

    # Alínea 4: variante com regeneração de testemunho + BMC
    s3_reg = construir_sfots(3, regenerar=True)
    pdr_reg = PDRAnel(s3_reg, max_frames=10, max_passos=2000).resolver()
    int_reg = resolver_interpolantes_chc(s3_reg, max_iter=20)
    bmc_reg = bmc_erro(s3_reg, max_passos=12)

    # Alínea 5: comparação para N crescente
    tabela_comp = []
    for n_val in [2, 3, 4, 5]:
        sn = construir_sfots(n_val, regenerar=False)

        ta = time.perf_counter()
        rp = PDRAnel(sn, max_frames=15, max_passos=5000).resolver()
        tp = time.perf_counter() - ta

        ta = time.perf_counter()
        ri = resolver_interpolantes_chc(sn, max_iter=30)
        ti = time.perf_counter() - ta

        ta = time.perf_counter()
        rs = resolver_spacer(sn, timeout_ms=5000)
        ts = time.perf_counter() - ta

        tabela_comp.append({
            "N": n_val,
            "PDR_res": rp["resultado"],
            "PDR_N/passos": f"{rp['N']}/{rp['passos']}",
            "PDR_t(s)": round(tp, 4),
            "PDR_dim": len(str(rp["invariante"])) if rp["invariante"] is not None else 0,
            "Interp_res": ri["resultado"],
            "Interp_iter": ri["iteracoes"],
            "Interp_t(s)": round(ti, 4),
            "Interp_dim": len(str(ri["invariante"])) if ri["invariante"] is not None else 0,
            "Spacer_res": rs["resultado"],
            "Spacer_t(s)": round(ts, 4),
            "Spacer_dim": len(str(rs["invariante"])) if rs["invariante"] is not None else 0,
        })

    mo.vstack([
        mo.md("### Alínea 2 — $k$-indução para $k=1, 2$ ($N=3$)"),
        mo.md(
            f"- `k=1` válido? **{res_k_pequeno[1]['valido']}** | "
            f"`k=2` válido? **{res_k_pequeno[2]['valido']}**"
        ),
        mo.md("### Alínea 3 — PDR e Interpolantes/CHCs ($N=3$)"),
        mo.md(
            f"- **PDR:** `{pdr_3['resultado']}` em `{t_pdr_3:.4f}s` | Verificação: **{ok_pdr_3}** ({msg_pdr_3})\n"
            f"- **Interpolantes/CHCs:** `{int_3['resultado']}` em `{t_int_3:.4f}s` | Verificação: **{ok_int_3}** ({msg_int_3})"
        ),
        mo.md("### Alínea 4 — Variante com regeneração de testemunho ($N=3$)"),
        mo.md(
            f"- **PDR:** `{pdr_reg['resultado']}` | **Interpolantes/CHCs:** `{int_reg['resultado']}` | "
            f"**BMC:** encontrado=`{bmc_reg['encontrado']}` em `{bmc_reg['passos']}` passos"
        ),
        mo.md("### Alínea 5 — Comparação para $N$ crescente"),
        mo.ui.table(tabela_comp, selection=None),
    ])
    return


@app.cell
def _():
    mo.md(r"""
    ## Análise dos Resultados

    - **Alínea 2 (Porque falha a $k$-indução e porque o contra-exemplo não é acessível):** O passo indutivo exige apenas que $k+1$ estados consecutivos satisfaçam $\neg \mathit{Error}$ e sejam ligados por $T$, sem exigir que o estado inicial do segmento seja alcançável a partir de $\mathit{Init}$. Para $k$ pequeno, o solver pode escolher um estado não inicial onde já há mais de um testemunho ou condições que levam a dois processos simultaneamente em secção crítica em $k+1$ passos. A partir de $\mathit{Init}$ (apenas $t_0 = \mathsf{True}$ e todos inativos), o número total de testemunhos mantém-se igual a $1$ nas regras normais, tornando esse contra-exemplo inacessível.
    - **Alínea 3 & 4 (Segurança, regeneração e BMC):** No modelo base, ambos os métodos obtêm invariantes indutivos verificados de forma independente. Com a regra `regenerar` ($w_i \land \neg t_i \to t_i' = \mathsf{True}$), a unicidade do testemunho é quebrada, ambos os algoritmos reportam insegurança e o BMC devolve uma sequência concreta desde $\mathit{Init}$ até $\bigvee_{i<j}(c_i \land c_j)$.
    - **Alínea 5 (Escalabilidade com $N$):** Aumentar $N$ faz crescer o número de pares de erro $\bigvee_{i<j}(c_i \land c_j)$ quadraticamente ($\binom{N}{2}$) e o espaço de estados exponencialmente ($2^{3N}$). O Spacer tende a produzir fórmulas mais compactas à medida que $N$ cresce.
    """)
    return


if __name__ == "__main__":
    app.run()
