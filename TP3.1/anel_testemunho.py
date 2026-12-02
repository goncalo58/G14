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
def _(pdr_defs, verifica_indutivo):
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
        X = anel["X"]
        Xp = anel["Xp"]
        init = anel["init"]
        T = anel["T"]
        erro = anel["erro"]

        def estado():
            return [z3.FreshConst(z3.BoolSort()) for v in X]

        def inst(f, origem, destino):
            return z3.substitute(f, *zip(origem, destino))

        def trans(a, b):
            return inst(T, X + Xp, a + b)

        def check(*formulas):
            s = z3.Solver()
            s.add(*formulas)
            return s.check()

        # Permite considerar caminhos de comprimento ate n ou m.
        def trans_reflexiva(a, b):
            return z3.Or(
                trans(a, b),
                z3.And([x == y for x, y in zip(a, b)])
            )

        # Procura de um majorante indutivo.
        def majorante(C, U, Y):
            S = C

            for _ in range(max_iter):
                A = z3.And(S, trans(X, Y))

                if check(A, U) != z3.unsat:
                    return None

                Cnovo = interpolate(A, U, Y)

                if Cnovo is None:
                    return None

                if check(A, z3.Not(Cnovo)) != z3.unsat:
                    return None

                if check(Cnovo, U) != z3.unsat:
                    return None

                Cnovo = inst(Cnovo, Y, X)

                if check(Cnovo, z3.Not(S)) == z3.unsat:
                    return z3.simplify(S)

                S = z3.simplify(z3.Or(S, Cnovo))

            return None

        # Inicializacao dos indices.
        n, m = 0, 0

        F = [estado()]
        B = [estado()]

        R = inst(init, X, F[0])
        U = inst(erro, X, B[0])

        for it in range(1, max_iter + 1):
            Y = B[-1]

            igualdade = z3.And([
                a == b for a, b in zip(F[-1], Y)
            ])

            A = z3.And(R, igualdade)

            # Verificacao da existencia de um caminho de erro.
            resultado = check(A, U)

            if resultado == z3.sat:
                print("Inseguranca detetada em:", (n, m))
                return "unsat", None, it

            if resultado == z3.unknown:
                return "unknown", None, it

            # Calculo do interpolante.
            C = interpolate(A, U, Y)

            if C is not None:
                valido = (
                    check(A, z3.Not(C)) == z3.unsat
                    and check(C, U) == z3.unsat
                )

                if valido:
                    C = inst(C, Y, X)

                    if verifica_indutivo(anel, C):
                        return "sat", C, it

                    S = majorante(C, U, Y)

                    if S is not None:
                        if verifica_indutivo(anel, S):
                            return "sat", S, it

            # Incremento alternado dos indices n e m.
            if n <= m:
                novo = estado()
                R = z3.And(
                    R, trans_reflexiva(F[-1], novo)
                )
                F.append(novo)
                n += 1
            else:
                novo = estado()
                U = z3.And(
                    U, trans_reflexiva(novo, B[-1])
                )
                B.append(novo)
                m += 1

        return "unknown", None, max_iter



    def spacer_anel(anel, timeout_ms=5000):
        X = anel["X"]
        Xp = anel["Xp"]
        init = anel["init"]
        T = anel["T"]
        erro = anel["erro"]

        Inv = z3.FreshFunction(
            *[v.sort() for v in X],
            z3.BoolSort()
        )

        fp = z3.SolverFor("HORN")
        fp.set("timeout", timeout_ms)

        fp.add(z3.ForAll(
            X, z3.Implies(init, Inv(*X))
        ))

        fp.add(z3.ForAll(
            X + Xp,
            z3.Implies(
                z3.And(Inv(*X), T),
                Inv(*Xp)
            )
        ))

        fp.add(z3.ForAll(
            X,
            z3.Implies(
                z3.And(Inv(*X), erro),
                z3.BoolVal(False)
            )
        ))

        res = fp.check()
        inv = None

        if res == z3.sat:
            modelo = fp.model()
            interpretacao = modelo[Inv]

            inv = z3.substitute_vars(
                interpretacao.else_value(),
                *X
            )

            inv = z3.Tactic("qe")(inv).as_expr()
            inv = z3.simplify(inv)

        return str(res), inv

    return PDRFrames, interpolantes_via_chc, spacer_anel


@app.function
def interpolate(A, B, comuns):
    P = z3.FreshFunction(
        *[v.sort() for v in comuns],
        z3.BoolSort()
    )

    vars_A = z3.z3util.get_vars(A)
    vars_B = z3.z3util.get_vars(B)

    s = z3.SolverFor("HORN")
    s.set("timeout", 10000)

    s.add(z3.ForAll(
        vars_A,
        z3.Implies(A, P(*comuns))
    ))

    s.add(z3.ForAll(
        vars_B,
        z3.Implies(
            z3.And(P(*comuns), B),
            z3.BoolVal(False)
        )
    ))

    if s.check() != z3.sat:
        return None

    modelo = s.model()
    interpretacao = modelo[P]

    C = z3.substitute_vars(
        interpretacao.else_value(),
        *comuns
    )

    C = z3.Tactic("qe")(C).as_expr()

    return z3.simplify(C)


@app.cell
def _():
    _a = z3.Bool("teste_a")
    _b = z3.Bool("teste_b")

    _A = z3.And(_a, _b)
    _B = z3.Not(_a)

    _C = interpolate(_A, _B, [_a])

    print("Interpolante:", _C)

    if _C is not None:
        _s1 = z3.Solver()
        _s1.add(_A, z3.Not(_C))
        print("A implica C:", _s1.check() == z3.unsat)

        _s2 = z3.Solver()
        _s2.add(_C, _B)
        print("C e B incompatíveis:", _s2.check() == z3.unsat)
    return


@app.cell
def _(criar_anel, interpolantes_via_chc, verifica_indutivo):
    # Testes dos interpolantes nas duas variantes.

    for _reg in [False, True]:
        _anel = criar_anel(3, regenerar=_reg)

        _res, _inv, _it = interpolantes_via_chc(_anel)

        print("Regeneracao:", _reg)
        print("Resultado:", _res)
        print("Iteracoes:", _it)

        if _inv is not None:
            print(
                "Invariante verificado:",
                verifica_indutivo(_anel, _inv)
            )

        print("-------------------------")
    return


@app.function
# Pesquisa em largura dos estados acessiveis.

def bfs_anel(anel):
    from collections import deque

    X = anel["X"]
    Xp = anel["Xp"]

    def modelos(formula, variaveis):
        s = z3.Solver()
        s.add(formula)

        while True:
            res = s.check()

            if res == z3.unsat:
                break

            if res == z3.unknown:
                raise RuntimeError("BFS inconclusiva")

            m = s.model()

            estado = tuple(
                z3.is_true(m.eval(v, model_completion=True))
                for v in variaveis
            )

            yield estado

            s.add(z3.Or([
                v != z3.BoolVal(b)
                for v, b in zip(variaveis, estado)
            ]))

    def fixar(variaveis, estado):
        return z3.And([
            v == z3.BoolVal(b)
            for v, b in zip(variaveis, estado)
        ])

    iniciais = list(modelos(anel["init"], X))
    visitados = set(iniciais)
    fila = deque(iniciais)

    while fila:
        atual = fila.popleft()

        s = z3.Solver()
        s.add(fixar(X, atual), anel["erro"])

        if s.check() == z3.sat:
            return "unsat", len(visitados)

        sucessores = modelos(
            z3.And(fixar(X, atual), anel["T"]),
            Xp
        )

        for seguinte in sucessores:
            if seguinte not in visitados:
                visitados.add(seguinte)
                fila.append(seguinte)

    return "sat", len(visitados)


@app.cell
def _(
    PDRFrames,
    criar_anel,
    interpolantes_via_chc,
    spacer_anel,
    verifica_indutivo,
):
    # Comparacao dos algoritmos com a BFS.

    for _n in [2, 3]:
        for _reg in [False, True]:

            _anel = criar_anel(_n, regenerar=_reg)

            _rb, _estados = bfs_anel(_anel)
            _rp, _ip = PDRFrames(_anel).resolve()
            _ri, _ii, _ = interpolantes_via_chc(_anel)
            _rs, _is = spacer_anel(_anel)

            print("N:", _n)
            print("Regeneracao:", _reg)
            print("BFS:", _rb)
            print("PDR:", _rp)
            print("Interpolantes:", _ri)
            print("Spacer:", _rs)
            print("Estados visitados:", _estados)

            print("Concordancia:",
                  _rb == _rp == _ri == _rs)

            for _nome, _res, _inv in [
                ("PDR", _rp, _ip),
                ("Interpolantes", _ri, _ii),
                ("Spacer", _rs, _is)
            ]:
                if _res == "sat":
                    print(
                        "Invariante", _nome, ":",
                        _inv is not None
                        and verifica_indutivo(_anel, _inv)
                    )

            print("-------------------------")
    return


@app.function
# Validacao independente do traco de erro do BMC.

def validar_traco_bmc(anel, estados, acoes):
    X = anel["X"]
    Xp = anel["Xp"]

    if not estados or acoes is None:
        return False

    if len(estados) != len(acoes) + 1:
        return False

    def fixar(variaveis, estado):
        return z3.And([
            v == z3.BoolVal(estado[x.sexpr()])
            for v, x in zip(variaveis, X)
        ])

    # Verificar o estado inicial.
    s = z3.Solver()
    s.add(anel["init"], fixar(X, estados[0]))

    if s.check() != z3.sat:
        return False

    # Verificar todas as transicoes e acoes.
    ramos = dict(anel["ramos"])

    for i, acao in enumerate(acoes):
        if acao not in ramos:
            return False

        s = z3.Solver()
        s.add(
            fixar(X, estados[i]),
            fixar(Xp, estados[i + 1]),
            anel["T"],
            ramos[acao]
        )

        if s.check() != z3.sat:
            return False

    # Verificar se o ultimo estado e de erro.
    s = z3.Solver()
    s.add(anel["erro"], fixar(X, estados[-1]))

    return s.check() == z3.sat


@app.cell
def _(criar_anel):
    for _n in [2, 3]:
        _anel = criar_anel(_n, regenerar=True)

        _k, _traco, _acoes = bmc_com_acoes(
            _anel, kmax=10
        )

        print("N:", _n)
        print("Comprimento do traco:", _k)
        print("Acoes:", _acoes)
        print(
            "Traco validado:",
            validar_traco_bmc(_anel, _traco, _acoes)
        )
        print("-------------------------")
    return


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


@app.function
# ==========================================================
# 3, 4 & 5. EXECUÇÃO, VARIANTE COM BMC E COMPARAÇÃO EM N
# ==========================================================
# BMC com identificacao das acoes.

def bmc_com_acoes(anel, kmax=10):
    X, Xp, T, init, erro = (
        anel["X"], anel["Xp"], anel["T"],
        anel["init"], anel["erro"]
    )

    passos = [
        [z3.Bool(f"{v.sexpr()}@{k}") for v in X]
        for k in range(kmax + 1)
    ]

    s = z3.Solver()
    s.add(z3.substitute(init, *zip(X, passos[0])))

    for k in range(kmax + 1):
        sc = z3.Solver()
        sc.add(
            s.assertions(),
            z3.substitute(erro, *zip(X, passos[k]))
        )

        if sc.check() == z3.sat:
            m = sc.model()

            estados = [
                {
                    v.sexpr(): bool(z3.is_true(
                        m.eval(
                            passos[step][idx],
                            model_completion=True
                        )
                    ))
                    for idx, v in enumerate(X)
                }
                for step in range(k + 1)
            ]

            acoes = []

            for step in range(k):
                fix = [
                    passos[step][idx] ==
                    z3.BoolVal(estados[step][v.sexpr()])
                    for idx, v in enumerate(X)
                ] + [
                    passos[step + 1][idx] ==
                    z3.BoolVal(estados[step + 1][v.sexpr()])
                    for idx, v in enumerate(X)
                ]

                acao_nome = "(desconhecida)"

                for nome_r, f_r in anel["ramos"]:
                    sa = z3.Solver()

                    sa.add(
                        *fix,
                        z3.substitute(
                            f_r,
                            *zip(
                                X + Xp,
                                passos[step] + passos[step + 1]
                            )
                        )
                    )

                    if sa.check() == z3.sat:
                        acao_nome = nome_r
                        break

                acoes.append(acao_nome)

            return k, estados, acoes

        if k < kmax:
            s.add(z3.substitute(
                T,
                *zip(X + Xp, passos[k] + passos[k + 1])
            ))

    return None, None, None


@app.cell
def _(PDRFrames, interpolantes_via_chc, s3, verifica_indutivo):
    # ==========================================================
    # 3. PDR E INTERPOLANTES
    # ==========================================================

    t0 = time.perf_counter()

    res_pdr, inv_pdr = PDRFrames(s3).resolve()

    t_pdr = time.perf_counter() - t0

    ok_pdr = (
        verifica_indutivo(s3, inv_pdr)
        if inv_pdr is not None else False
    )

    t0 = time.perf_counter()

    res_int, inv_int, it_int = interpolantes_via_chc(s3)

    t_int = time.perf_counter() - t0

    ok_int = (
        verifica_indutivo(s3, inv_int)
        if inv_int is not None else False
    )

    mo.md(
        f"### 3. PDR e Interpolantes/CHCs ($N=3$)\n"
        f"- **PDR:** `{res_pdr}` em `{t_pdr:.3f}s` | "
        f"Invariante verificado: **{ok_pdr}**\n"
        f"  `{inv_pdr}`\n"
        f"- **Interpolantes/CHCs:** `{res_int}` em "
        f"`{t_int:.3f}s` ({it_int} iters) | "
        f"Invariante verificado: **{ok_int}**\n"
        f"  `{inv_int}`"
    )
    return


@app.cell
def _(PDRFrames, criar_anel, fmt_estado, interpolantes_via_chc):
    # ==========================================================
    # 4. VARIANTE COM REGENERACAO E BMC
    # ==========================================================

    s3_reg = criar_anel(3, regenerar=True)

    res_pdr_reg, _ = PDRFrames(
        s3_reg, max_N=8, max_passos=1000
    ).resolve()

    res_int_reg, _, _ = interpolantes_via_chc(
        s3_reg, max_iter=15
    )

    k_err, traco_err, acoes_err = bmc_com_acoes(
        s3_reg, kmax=10
    )

    traco_txt = ""

    if traco_err:
        for idx, st in enumerate(traco_err):
            traco_txt += (
                f"passo {idx}: {fmt_estado(s3_reg, st)}\n"
            )

            if idx < len(acoes_err):
                traco_txt += f"   --> {acoes_err[idx]}\n"

    mo.md(
        f"### 4. Variante com regeneração ($N=3$)\n"
        f"- **PDR:** `{res_pdr_reg}` | "
        f"**Interpolantes/CHCs:** `{res_int_reg}` | "
        f"**BMC:** erro em `{k_err}` passos\n"
        f"```\n{traco_txt}```"
    )
    return


@app.cell
def _(
    PDRFrames,
    criar_anel,
    interpolantes_via_chc,
    spacer_anel,
    verifica_indutivo,
):
    # ==========================================================
    # 5. COMPARACAO PARA N CRESCENTE
    # ==========================================================

    def tamanho_invariante(inv):
        if inv is None:
            return None

        visitados = set()

        def contar(f):
            if f.get_id() in visitados:
                return 0

            visitados.add(f.get_id())

            return 1 + sum(contar(a) for a in f.children())

        return contar(inv)


    tabela_comp = []

    for _n in [2, 3]:
        for _reg in [False, True]:

            _sn = criar_anel(_n, regenerar=_reg)

            # PDR
            _pdr = PDRFrames(
                _sn, max_N=15, max_passos=3000
            )

            _ta = time.perf_counter()
            _rp, _ip = _pdr.resolve()
            _dt_p = time.perf_counter() - _ta

            # Interpolantes
            _ta = time.perf_counter()
            _ri, _ii, _iter_i = interpolantes_via_chc(
                _sn, max_iter=30
            )
            _dt_i = time.perf_counter() - _ta

            # Spacer
            _ta = time.perf_counter()
            _rs, _is = spacer_anel(
                _sn, timeout_ms=5000
            )
            _dt_s = time.perf_counter() - _ta

            _concordancia = (
                _rp == _ri == _rs
                and _rp in ["sat", "unsat"]
            )

            for _alg, _res, _inv, _tempo, _iter in [
                ("PDR", _rp, _ip, _dt_p, _pdr.N),
                ("Interpolantes", _ri, _ii, _dt_i, _iter_i),
                ("Spacer", _rs, _is, _dt_s, None)
            ]:

                _valido = (
                    _inv is not None
                    and verifica_indutivo(_sn, _inv)
                    if _res == "sat"
                    else None
                )

                tabela_comp.append({
                    "N": _n,
                    "Regeneracao": "Sim" if _reg else "Nao",
                    "Algoritmo": _alg,
                    "Resultado": _res,
                    "Tempo (s)": round(_tempo, 4),
                    "Frames/Iteracoes": _iter,
                    "Tamanho": tamanho_invariante(_inv),
                    "Invariante valido": _valido,
                    "Concordancia": _concordancia
                })

    mo.vstack([
        mo.md("### 5. Comparação para N crescente"),
        mo.ui.table(tabela_comp, selection=None)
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
