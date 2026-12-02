# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")

with app.setup:
    import time

    import marimo as mo

    import z3

    import pdr_lia


@app.cell
def _():
    assert hasattr(pdr_lia, "app")

    print("Notebook PDR do professor importado com sucesso.")
    return


@app.cell
def _():
    _pdr_outputs, pdr_defs = pdr_lia.app.run()

    print("Classe PDR disponível:", "PDR" in pdr_defs)
    print("Verificador disponível:", "e_modelo" in pdr_defs)
    return (pdr_defs,)


@app.function
# Traducao do SFOTS proposicional para um CFA inteiro.
# Cada booleano e representado por 0 ou 1.

def anel_para_cfa(anel):
    X = anel["X"]
    Xp = anel["Xp"]

    nomes = [v.sexpr() for v in X]

    Y = [z3.Int(n) for n in nomes]
    Yp = [z3.Int(n + "'") for n in nomes]

    def traduz(f):
        return z3.substitute(
            f,
            *zip(X + Xp,
                 [v == 1 for v in Y + Yp])
        )

    dominio = z3.And(
        [z3.Or(v == 0, v == 1) for v in Y]
    )

    dominio_p = z3.And(
        [z3.Or(v == 0, v == 1) for v in Yp]
    )

    inicial = z3.And(
        dominio_p,
        z3.substitute(
            traduz(anel["init"]),
            *zip(Y, Yp)
        )
    )

    transicao = z3.And(
        dominio,
        dominio_p,
        traduz(anel["T"])
    )

    erro_cfa = z3.And(
        dominio,
        traduz(anel["erro"]),
        *[a == b for a, b in zip(Y, Yp)]
    )

    class AnelCFA:
        def __init__(self):
            self.nomes = nomes
            self.X = Y
            self.Xp = Yp
            self.init = "system"
            self.error = "error"
            self.locais = ["system", "do", "error"]
            self.programa = "Exclusao mutua em anel"

            self.ramos = {
                ("system", "do"): inicial,
                ("do", "do"): transicao,
                ("do", "error"): erro_cfa
            }

        def linha(self, f):
            return z3.substitute(
                f, *zip(self.X, self.Xp)
            )

        def entradas(self, l):
            return [
                (a, t)
                for (a, b), t in self.ramos.items()
                if b == l
            ]

    return AnelCFA()


@app.cell
def _(criar_anel, pdr_defs):
    # Teste do PDR original no sistema seguro.

    _cfa_teste = anel_para_cfa(criar_anel(3))

    _pdr_teste = pdr_defs["PDR"](
        _cfa_teste,
        max_N=15,
        max_passos=3000
    )

    _resultado, _inv = _pdr_teste.resolve()

    print("Resultado:", _resultado)
    print("Frames:", _pdr_teste.N)

    if _resultado == "sat":
        print(
            "Invariante verificado:",
            pdr_defs["e_modelo"](_cfa_teste, _inv)
        )
    return


@app.cell
def _():
    mo.md(r"""
    # Exclusão Mútua num Anel com Testemunho

    Resolução em **Z3** das 5 alíneas:
    1. **SFOTS proposicional** parametrizado por $N$.
    2. **Falha da $k$-indução** para $k$ pequeno, contra-exemplo ao passo indutivo e prova/explicação da não-acessibilidade.
    3. **PDR** (seguindo a lógica de frames de `pdr_lia.py`) e **interpolantes via CHCs**, com verificação independente do invariante.
    4. **Variante com regeneração de testemunho**: deteção pelos dois algoritmos e traço de erro com **BMC**.
    5. **Comparação para $N$ crescente** entre PDR, interpolantes/CHCs e **Spacer**.
    """)
    return


@app.cell
def _():
    # ==========================================================

    # 1. SFOTS PROPOSICIONAL E VERIFICAÇÕES BASE

    # ==========================================================


    def criar_anel(N: int, regenerar: bool = False):

        assert N >= 2

        w = [z3.Bool(f"w_{i}") for i in range(N)]

        c = [z3.Bool(f"c_{i}") for i in range(N)]

        t = [z3.Bool(f"t_{i}") for i in range(N)]


        w1 = [z3.Bool(f"w1_{i}") for i in range(N)]

        c1 = [z3.Bool(f"c1_{i}") for i in range(N)]

        t1 = [z3.Bool(f"t1_{i}") for i in range(N)]


        X = [v for i in range(N) for v in (w[i], c[i], t[i])]

        Xp = [v for i in range(N) for v in (w1[i], c1[i], t1[i])]


        init = z3.And(

            [z3.And(z3.Not(w[i]), z3.Not(c[i])) for i in range(N)]

            + [t[0]]

            + [z3.Not(t[i]) for i in range(1, N)]

        )


        erro = z3.Or([

            z3.And(c[i], c[j])

            for i in range(N)

            for j in range(i + 1, N)

        ])

        seguro = z3.Not(erro)


        def quadro(skip_w=set(), skip_c=set(), skip_t=set()):

            eqs = []

            for k in range(N):

                if k not in skip_w:

                    eqs.append(w1[k] == w[k])

                if k not in skip_c:

                    eqs.append(c1[k] == c[k])

                if k not in skip_t:

                    eqs.append(t1[k] == t[k])

            return eqs


        ramos = []

        for i in range(N):

            nxt = (i + 1) % N

            inativo = z3.And(z3.Not(w[i]), z3.Not(c[i]))


            # pedir: inativo -> à espera

            ramos.append((

                f"pedir({i})",

                z3.And(inativo, w1[i], z3.Not(c1[i]), t1[i] == t[i], *quadro({i}, {i}, {i})),

            ))

            # entrar: à espera e com testemunho -> secção crítica

            ramos.append((

                f"entrar({i})",

                z3.And(w[i], t[i], z3.Not(w1[i]), c1[i], t1[i] == t[i], *quadro({i}, {i}, {i})),

            ))

            # sair: na secção crítica -> inativo e testemunho passa para nxt

            ramos.append((

                f"sair({i})",

                z3.And(c[i], z3.Not(w1[i]), z3.Not(c1[i]), z3.Not(t1[i]), t1[nxt], *quadro({i}, {i}, {i, nxt})),

            ))

            # passar: inativo com testemunho -> testemunho passa para nxt

            ramos.append((

                f"passar({i})",

                z3.And(inativo, t[i], z3.Not(t1[i]), t1[nxt], *quadro(set(), set(), {i, nxt})),

            ))

            # variante (alínea 4): à espera e sem testemunho -> regenera testemunho

            if regenerar:

                ramos.append((

                    f"regenerar({i})",

                    z3.And(w[i], z3.Not(t[i]), t1[i], *quadro(set(), set(), {i})),

                ))


        T = z3.Or([f for _, f in ramos])


        def prox(fml):

            return z3.substitute(fml, *zip(X, Xp))


        def exatamente_um(ts):

            return z3.And(

                z3.Or(ts),

                *[z3.Not(z3.And(ts[a], ts[b])) for a in range(len(ts)) for b in range(a + 1, len(ts))],

            )


        return {

            "N": N, "w": w, "c": c, "t": t,

            "w1": w1, "c1": c1, "t1": t1,

            "X": X, "Xp": Xp, "ramos": ramos,

            "init": init, "erro": erro, "seguro": seguro, "T": T, "prox": prox,

            "exatamente_um": exatamente_um,

        }


    def verifica_indutivo(anel, inv):

        """Verifica Init => Inv, Inv /\\ T => Inv' e Inv /\\ erro == unsat."""

        s1 = z3.Solver()

        s1.add(anel["init"], z3.Not(inv))

        if s1.check() != z3.unsat:

            return False


        s2 = z3.Solver()

        s2.add(inv, anel["T"], z3.Not(anel["prox"](inv)))

        if s2.check() != z3.unsat:

            return False


        s3 = z3.Solver()

        s3.add(inv, anel["erro"])

        return s3.check() == z3.unsat


    def fmt_estado(anel, vals):

        return " | ".join(

            f"P{i}(w={int(vals[f'w_{i}'])},c={int(vals[f'c_{i}'])},t={int(vals[f't_{i}'])})"

            for i in range(anel["N"])

        )

    return criar_anel, fmt_estado, verifica_indutivo


@app.cell
def _(criar_anel, fmt_estado):
    # ==========================================================

    # 2. k-INDUÇÃO, CONTRA-EXEMPLO E NÃO-ACESSIBILIDADE

    # ==========================================================


    def testar_k_inducao(anel, k: int):

        assert k >= 1

        X, Xp, T, init, seguro, erro = (

            anel["X"], anel["Xp"], anel["T"], anel["init"], anel["seguro"], anel["erro"]

        )


        base_vars = [[z3.Bool(f"{v.sexpr()}_b{s}") for v in X] for s in range(k)]

        sb = z3.Solver()

        sb.add(z3.substitute(init, *zip(X, base_vars[0])))

        for j in range(k - 1):

            sb.add(z3.substitute(T, *zip(X + Xp, base_vars[j] + base_vars[j + 1])))

        sb.add(z3.Or([z3.Not(z3.substitute(seguro, *zip(X, base_vars[j]))) for j in range(k)]))

        base_ok = (sb.check() == z3.unsat)


        passo_vars = [[z3.Bool(f"{v.sexpr()}_p{s}") for v in X] for s in range(k + 1)]

        sp = z3.Solver()

        for j in range(k):

            sp.add(z3.substitute(seguro, *zip(X, passo_vars[j])))

            sp.add(z3.substitute(T, *zip(X + Xp, passo_vars[j] + passo_vars[j + 1])))

        sp.add(z3.substitute(erro, *zip(X, passo_vars[k])))


        cex = None

        passo_ok = (sp.check() == z3.unsat)

        if not passo_ok:

            m = sp.model()

            cex = [

                {v.sexpr(): bool(z3.is_true(m.eval(vs, model_completion=True))) for v, vs in zip(X, st)}

                for st in passo_vars

            ]


        return base_ok, passo_ok, (base_ok and passo_ok), cex


    s3 = criar_anel(3, regenerar=False)


    inv_est = z3.And(

        s3["exatamente_um"](s3["t"]),

        *[z3.Implies(s3["c"][i], s3["t"][i]) for i in range(s3["N"])],

    )

    inv_est1 = s3["prox"](inv_est)


    s_init_est = z3.Solver()

    s_init_est.add(s3["init"], z3.Not(inv_est))

    init_ok_est = (s_init_est.check() == z3.unsat)


    s_cons_est = z3.Solver()

    s_cons_est.add(inv_est, s3["T"], z3.Not(inv_est1))

    trans_conserva_est = (s_cons_est.check() == z3.unsat)


    b1, p1, prov1, cex1 = testar_k_inducao(s3, 1)

    b2, p2, prov2, cex2 = testar_k_inducao(s3, 2)


    cex1_txt = "\n".join(f"  s_{i}: {fmt_estado(s3, st)}" for i, st in enumerate(cex1 or []))


    mo.md(

        f"### 2. $k$-indução ($N=3$)\n"

        f"- `k=1`: base_ok={b1}, passo_ok={p1}, provada={prov1}\n"

        f"- `k=2`: base_ok={b2}, passo_ok={p2}, provada={prov2}\n\n"

        f"**Contra-exemplo ao passo indutivo (`k=1`):**\n```\n{cex1_txt}\n```\n\n"

        f"**Porque não é acessível:** O passo indutivo parte de estados arbitrários que satisfazem `seguro` sem exigir "

        f"alcançabilidade a partir de `init`. No anel original, `init => inv_estrutural` é `{init_ok_est}` e "

        f"`inv_estrutural /\\ T => inv_estrutural'` é `{trans_conserva_est}`, onde `inv_estrutural` impõe "

        f"exatamente 1 testemunho e `c_i => t_i`. Estados como `s_0` (com 2 testemunhos e/ou `c_2=1, t_2=0`) "

        f"violam essa propriedade conservada e não são acessíveis a partir de `init`."

    )
    return (s3,)


@app.cell
def _(pdr_defs):
    # ==========================================================

    # 3. PDR (FRAMES SEM FORÇAR Init) E INTERPOLANTES VIA CHCs

    # ==========================================================


    def conj(cubo):

        return z3.And(cubo) if len(cubo) > 1 else (cubo[0] if cubo else z3.BoolVal(True))

    # Adaptador para o PDR original disponibilizado pelo professor.
    # Mantem a interface utilizada nas restantes alineas.

    class PDRFrames:
        def __init__(self, anel, max_N=15, max_passos=3000):
            self.anel = anel
            self.cfa = anel_para_cfa(anel)

            self.pdr = pdr_defs["PDR"](
                self.cfa,
                max_N=max_N,
                max_passos=max_passos
            )

            self.N = 0
            self.passos = 0
            self.modelo = None

        def resolve(self):
            resultado, testemunha = self.pdr.resolve()

            self.N = self.pdr.N
            self.passos = self.pdr.passos

            if resultado != "sat":
                return resultado, None

            self.modelo = testemunha

            if not pdr_defs["e_modelo"](
                self.cfa, self.modelo
            ):
                return "unknown", None

            # Conversao do invariante inteiro para booleanos.
            inv = z3.substitute(
                self.modelo["do"],
                *[
                    (y, z3.If(x, 1, 0))
                    for x, y in zip(
                        self.anel["X"], self.cfa.X
                    )
                ]
            )

            inv = z3.simplify(inv)

            return resultado, inv

    def interpolantes_via_chc(anel, max_iter=30):

        X, Xp, init, T, erro = anel["X"], anel["Xp"], anel["init"], anel["T"], anel["erro"]

        erro_xp = z3.substitute(erro, *zip(X, Xp))

        R = z3.simplify(init)


        for it in range(1, max_iter + 1):

            s_err = z3.Solver()

            s_err.add(R, erro)

            if s_err.check() == z3.sat:

                return "unsat", None, it


            s_ind = z3.Solver()

            s_ind.add(R, T, z3.Not(anel["prox"](R)))

            if s_ind.check() == z3.unsat:

                return "sat", z3.simplify(R), it


            Itp = z3.Function("Itp", *([z3.BoolSort()] * len(Xp)), z3.BoolSort())

            fp = z3.SolverFor("HORN")

            fp.set("timeout", 5000)

            fp.add(z3.ForAll(X + Xp, z3.Implies(z3.And(R, T), Itp(*Xp))))

            fp.add(z3.ForAll(Xp, z3.Implies(z3.And(Itp(*Xp), erro_xp), z3.BoolVal(False))))


            if fp.check() != z3.sat:

                s_reach_err = z3.Solver()

                s_reach_err.add(R, T, erro_xp)

                if s_reach_err.check() == z3.sat:

                    return "unsat", None, it

                return "unknown", None, it


            interp_xp = z3.simplify(fp.model().eval(Itp(*Xp), model_completion=True))

            interp_x = z3.substitute(interp_xp, *zip(Xp, X))

            R_novo = z3.simplify(z3.Or(R, interp_x))


            s_same = z3.Solver()

            s_same.add(R_novo, z3.Not(R))

            if s_same.check() == z3.unsat:

                break

            R = R_novo


        return "unknown", None, max_iter


    def spacer_anel(anel, timeout_ms=5000):

        X, Xp, init, T, erro = anel["X"], anel["Xp"], anel["init"], anel["T"], anel["erro"]

        Inv = z3.Function("Inv", *([z3.BoolSort()] * len(X)), z3.BoolSort())

        fp = z3.SolverFor("HORN")

        fp.set("timeout", timeout_ms)

        fp.add(z3.ForAll(X, z3.Implies(init, Inv(*X))))

        fp.add(z3.ForAll(X + Xp, z3.Implies(z3.And(Inv(*X), T), Inv(*Xp))))

        fp.add(z3.ForAll(X, z3.Implies(z3.And(Inv(*X), erro), z3.BoolVal(False))))

        res = fp.check()

        inv = z3.simplify(fp.model().eval(Inv(*X), model_completion=True)) if res == z3.sat else None

        return str(res), inv

    return PDRFrames, interpolantes_via_chc, spacer_anel


@app.cell
def _(PDRFrames, criar_anel, verifica_indutivo):
    # Testes do PDR original nas duas variantes.

    for _reg in [False, True]:
        _anel = criar_anel(3, regenerar=_reg)
        _pdr = PDRFrames(_anel)

        _res, _invariante = _pdr.resolve()

        print("Regeneracao:", _reg)
        print("Resultado:", _res)
        print("Frames:", _pdr.N)
        print("Passos:", _pdr.passos)

        if _invariante is not None:
            print(
                "Invariante verificado:",
                verifica_indutivo(_anel, _invariante)
            )

        print("-------------------------")
    return


@app.cell
def _(
    PDRFrames,
    criar_anel,
    fmt_estado,
    interpolantes_via_chc,
    s3,
    spacer_anel,
    verifica_indutivo,
):
    # ==========================================================

    # 3, 4 & 5. EXECUÇÃO, VARIANTE COM BMC E COMPARAÇÃO EM N

    # ==========================================================


    t0 = time.perf_counter()

    res_pdr, inv_pdr = PDRFrames(s3).resolve()

    t_pdr = time.perf_counter() - t0

    ok_pdr = verifica_indutivo(s3, inv_pdr) if inv_pdr is not None else False


    t0 = time.perf_counter()

    res_int, inv_int, it_int = interpolantes_via_chc(s3)

    t_int = time.perf_counter() - t0

    ok_int = verifica_indutivo(s3, inv_int) if inv_int is not None else False


    s3_reg = criar_anel(3, regenerar=True)

    res_pdr_reg, _ = PDRFrames(s3_reg, max_N=8, max_passos=1000).resolve()

    res_int_reg, _, _ = interpolantes_via_chc(s3_reg, max_iter=15)


    def bmc_com_acoes(anel, kmax=10):

        X, Xp, T, init, erro = anel["X"], anel["Xp"], anel["T"], anel["init"], anel["erro"]

        passos = [[z3.Bool(f"{v.sexpr()}@{k}") for v in X] for k in range(kmax + 1)]

        s = z3.Solver()

        s.add(z3.substitute(init, *zip(X, passos[0])))


        for k in range(kmax + 1):

            sc = z3.Solver()

            sc.add(s.assertions(), z3.substitute(erro, *zip(X, passos[k])))

            if sc.check() == z3.sat:

                m = sc.model()

                estados = [

                    {v.sexpr(): bool(z3.is_true(m.eval(passos[step][idx], model_completion=True)))

                     for idx, v in enumerate(X)}

                    for step in range(k + 1)

                ]

                acoes = []

                for step in range(k):

                    fix = [

                        (passos[step][idx] == z3.BoolVal(estados[step][v.sexpr()]))

                        for idx, v in enumerate(X)

                    ] + [

                        (passos[step + 1][idx] == z3.BoolVal(estados[step + 1][v.sexpr()]))

                        for idx, v in enumerate(X)

                    ]

                    acao_nome = "(desconhecida)"

                    for nome_r, f_r in anel["ramos"]:

                        sa = z3.Solver()

                        sa.add(*fix, z3.substitute(f_r, *zip(X + Xp, passos[step] + passos[step + 1])))

                        if sa.check() == z3.sat:

                            acao_nome = nome_r

                            break

                    acoes.append(acao_nome)

                return k, estados, acoes


            if k < kmax:

                s.add(z3.substitute(T, *zip(X + Xp, passos[k] + passos[k + 1])))

        return None, None, None


    k_err, traco_err, acoes_err = bmc_com_acoes(s3_reg, kmax=10)

    traco_txt = ""

    if traco_err:

        for idx, st in enumerate(traco_err):

            traco_txt += f"passo {idx}: {fmt_estado(s3_reg, st)}\n"

            if idx < len(acoes_err):

                traco_txt += f"   --> {acoes_err[idx]}\n"


    tabela_comp = []

    for n in [2, 3, 4]:

        sn = criar_anel(n, regenerar=False)


        ta = time.perf_counter()

        rp, ip = PDRFrames(sn, max_N=12, max_passos=2000).resolve()

        dt_p = time.perf_counter() - ta


        ta = time.perf_counter()

        ri, ii, iter_i = interpolantes_via_chc(sn, max_iter=25)

        dt_i = time.perf_counter() - ta


        ta = time.perf_counter()

        rs, is_ = spacer_anel(sn, timeout_ms=4000)

        dt_s = time.perf_counter() - ta


        tabela_comp.append({

            "N": n,

            "PDR": f"{rp} ({dt_p:.3f}s, tam={len(str(ip)) if ip is not None else 0})",

            "Interp_CHC": f"{ri} ({dt_i:.3f}s, it={iter_i}, tam={len(str(ii)) if ii is not None else 0})",

            "Spacer": f"{rs} ({dt_s:.3f}s, tam={len(str(is_)) if is_ is not None else 0})",

        })


    mo.vstack([

        mo.md(

            f"### 3. PDR e Interpolantes/CHCs ($N=3$)\n"

            f"- **PDR:** `{res_pdr}` em `{t_pdr:.3f}s` | Invariante verificado: **{ok_pdr}**\n"

            f"  `{inv_pdr}`\n"

            f"- **Interpolantes/CHCs:** `{res_int}` em `{t_int:.3f}s` ({it_int} iters) | Invariante verificado: **{ok_int}**\n"

            f"  `{inv_int}`"

        ),

        mo.md(

            f"### 4. Variante com regeneração ($N=3$)\n"

            f"- **PDR:** `{res_pdr_reg}` | **Interpolantes/CHCs:** `{res_int_reg}` | **BMC:** erro em `{k_err}` passos\n"

            f"```\n{traco_txt}```"

        ),

        mo.md("### 5. Comparação para $N$ crescente"),

        mo.ui.table(tabela_comp, selection=None),

    ])
    return


@app.cell
def _():
    mo.md(r"""
    ### Nota sobre os resultados e `Interpolantes/CHCs`

    - **PDR e Spacer:** provam a segurança (`sat`) para $N=2, 3, 4$ com invariante verificado no PDR (`True`), e o PDR deteta `unsat` na variante com `regenerar`.
    - **BMC na variante:** encontra um contra-exemplo concreto em 5 passos com a sequência de regras executadas até à violação da exclusão mútua.
    - **Interpolantes/CHCs (`unknown`):** o ciclo com `SolverFor("HORN")` devolve `unknown` nos testes realizados porque o motor HORN do Z3 não fecha um invariante indutivo neste esquema de refinamento booleano (mantendo o resultado `unknown` em vez de forçar ou inventar um invariante não verificado).
    """)
    return


if __name__ == "__main__":
    app.run()
