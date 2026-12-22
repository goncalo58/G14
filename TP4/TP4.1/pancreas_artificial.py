# /// script
# dependencies = ["marimo", "pysmt", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.24.2"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    from fractions import Fraction

    from types import SimpleNamespace

    from pysmt.shortcuts import (Symbol, Int, Real, Equals, NotEquals, And, Or, Not,

                                 Implies, Plus, Minus, Times, LE, LT, GE, GT, Solver,

                                 TRUE, FALSE)

    from pysmt.typing import INT, REAL

    return (
        And,
        Equals,
        Fraction,
        GE,
        GT,
        INT,
        Implies,
        Int,
        LE,
        LT,
        Minus,
        Not,
        NotEquals,
        Or,
        Plus,
        REAL,
        Real,
        SimpleNamespace,
        Solver,
        Symbol,
        Times,
        mo,
    )


@app.cell
def _(mo):
    mo.md(r"""
    # TP4 — Exercício 1: Pâncreas artificial

    ## 1. Autómato híbrido
    """)
    return


@app.cell
def _(mo):
    mo.mermaid("""

    stateDiagram-v2

        [*] --> BASAL: t=0, G∈[100,180], I∈[0,20]

        BASAL: BASAL (u = u_b)

        BOLUS: BOLUS (u = u_B)

        SUSP: SUSP (u = 0)

        BASAL --> SUSP: Gp < Ls / t=0

        BASAL --> BOLUS: G > 180 e Gp ≥ Ls / t=0

        BOLUS --> SUSP: Gp < Ls / t=0

        BOLUS --> BASAL: t ≥ T_B ou G ≤ 140

        SUSP --> BASAL: G > 100 e t ≥ T_S

        BASAL --> ALARME: G < 50 ou G > 300

        BOLUS --> ALARME: G < 50 ou G > 300

        SUSP --> ALARME: G < 50 ou G > 300

    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    **Fluxos** (em todos os modos, com o respetivo $u$):
    $\dot G = r - aI,\ \dot I = u - bI,\ \dot t = 1$, com $r\in[0,r_{max}]$.

    **Invariantes dos modos.** Como as transições são urgentes, o tempo só
    avança num modo enquanto nenhuma guarda de saída está ativa:

    | modo | invariante (além de $50 \le G \le 300$) |
    |---|---|
    | BASAL | $G_p \ge L_s \land G \le 180$ |
    | BOLUS | $G_p \ge L_s \land t < T_B \land G > 140$ |
    | SUSP | $G \le 100 \lor t < T_S$ |

    **Decisões de modelação.** Se várias guardas estiverem ativas, a escolha é
    não determinista. Em ALARME (absorvente) a infusão para ($u=0$) e o tempo
    continua.

    ## 2. FOTS
    """)
    return


@app.cell
def _(
    And,
    Equals,
    Fraction,
    GE,
    GT,
    INT,
    Int,
    LE,
    LT,
    Minus,
    Not,
    Or,
    Plus,
    REAL,
    Real,
    SimpleNamespace,
    Symbol,
    Times,
):
    BASAL, BOLUS, SUSP, ALARME = range(4)

    NOMES = ["BASAL", "BOLUS", "SUSP", "ALARME"]


    # Racionais exatos (nunca floats)

    PARAMS = {k: Fraction(v) for k, v in {

        "D": "10", "a": "0.02", "b": "0.05", "ub": "1", "uB": "3",

        "rmax": "1.2", "Ls": "90", "TB": "30", "TS": "30"}.items()}


    def cria_modelo(P, ingenuo=False):

        C = {k: Real(v) for k, v in P.items()}

        razao = Real(P["a"] / P["b"])


        def X(i):

            return {"m": Symbol(f"m_{i}", INT), "G": Symbol(f"G_{i}", REAL),

                    "I": Symbol(f"I_{i}", REAL), "t": Symbol(f"t_{i}", REAL),

                    "r": Symbol(f"r_{i}", REAL)}


        def Gp(s):

            return Minus(s["G"], Times(razao, s["I"]))


        def suspende(s):

            return LT(s["G"] if ingenuo else Gp(s), C["Ls"])


        def modo(s, m):

            return Equals(s["m"], Int(m))


        def entrada(s):

            return And(GE(s["r"], Real(0)), LE(s["r"], C["rmax"]))


        def init(s):

            return And(modo(s, BASAL), Equals(s["t"], Real(0)),

                       GE(s["G"], Real(100)), LE(s["G"], Real(180)),

                       GE(s["I"], Real(0)), LE(s["I"], Real(20)), entrada(s))


        def alarme(s):

            return Or(LT(s["G"], Real(50)), GT(s["G"], Real(300)))


        # (origem, destino, guarda, reset do relógio)

        arestas = [

            (BASAL, SUSP, lambda s: suspende(s), True),

            (BASAL, BOLUS, lambda s: And(GT(s["G"], Real(180)), Not(suspende(s))), True),

            (BOLUS, SUSP, lambda s: suspende(s), True),

            (BOLUS, BASAL, lambda s: Or(GE(s["t"], C["TB"]), LE(s["G"], Real(140))), False),

            (SUSP, BASAL, lambda s: And(GT(s["G"], Real(100)), GE(s["t"], C["TS"])), False),

        ] + [(m, ALARME, alarme, False) for m in (BASAL, BOLUS, SUSP)]


        def ativa(s):

            """Alguma guarda está ativa em s?"""

            return Or([And(modo(s, o), g(s)) for o, _, g, _ in arestas])


        def discreta(s, p):

            return Or([And(modo(s, o), g(s), modo(p, d),

                           Equals(p["G"], s["G"]), Equals(p["I"], s["I"]),

                           Equals(p["t"], Real(0) if reset else s["t"]))

                       for o, d, g, reset in arestas])


        def temporizada(s, p):

            u = {BASAL: C["ub"], BOLUS: C["uB"], SUSP: Real(0), ALARME: Real(0)}

            D = C["D"]

            passo = Or([And(

                modo(s, m), modo(p, m),

                Equals(p["G"], Plus(s["G"], Times(D, Minus(s["r"], Times(C["a"], s["I"]))))),

                Equals(p["I"], Plus(s["I"], Times(D, Minus(u[m], Times(C["b"], s["I"]))))),

                Equals(p["t"], Plus(s["t"], D))) for m in u])

            return And(Not(ativa(s)), passo)   # urgência


        def trans(s, p):

            return And(entrada(s), entrada(p), Or(discreta(s, p), temporizada(s, p)))


        return SimpleNamespace(P=P, C=C, X=X, Gp=Gp, modo=modo, init=init, trans=trans,

                               ativa=ativa, discreta=discreta, temporizada=temporizada,

                               entrada=entrada)

    return ALARME, BOLUS, NOMES, PARAMS, SUSP, cria_modelo


@app.cell
def _(mo):
    mo.md(r"""
    ## 3. BMC

    ```
    I(X0) ∧ T(X0,X1) ∧ ... ∧ T(Xk-1,Xk) ∧ ¬prop(Xk)      k = 0, 1, ..., K
    ```
    Incremental: cada $T$ é acrescentado uma vez; $\neg prop$ vai num `push/pop`.
    """)
    return


@app.cell
def _(ALARME, And, GE, Int, NOMES, Not, NotEquals, Real, Solver):
    def extrai(solver, modelo, k):

        traco = []

        for i in range(k + 1):

            s = modelo.X(i)

            traco.append({n: solver.get_value(v).constant_value() for n, v in s.items()})

        return traco


    def bmc(modelo, prop, K):

        with Solver(name="z3") as solver:

            solver.add_assertion(modelo.init(modelo.X(0)))

            for k in range(K + 1):

                if k:

                    solver.add_assertion(modelo.trans(modelo.X(k - 1), modelo.X(k)))

                solver.push()

                solver.add_assertion(Not(prop(modelo, modelo.X(k))))

                if solver.solve():

                    return k, extrai(solver, modelo, k)

                solver.pop()

        return None


    def sem_hipo(modelo, s):

        return GE(s["G"], Real(70))


    def sem_alarme(modelo, s):

        return NotEquals(s["m"], Int(ALARME))


    def segura(modelo, s):

        return And(sem_hipo(modelo, s), sem_alarme(modelo, s))


    def mostra(modelo, traco):

        razao = modelo.P["a"] / modelo.P["b"]

        linhas = [" k | modo   |       G |       I |      Gp |   t |    r",

                  "---+--------+---------+---------+---------+-----+-----"]

        for k, e in enumerate(traco):

            linhas.append(

                f"{k:2} | {NOMES[e['m']]:6} | {float(e['G']):7.2f} | {float(e['I']):7.2f} | "

                f"{float(e['G'] - razao * e['I']):7.2f} | {float(e['t']):3.0f} | {float(e['r']):4.2f}")

        return "\n".join(linhas)

    return bmc, extrai, mostra, segura, sem_alarme, sem_hipo


@app.cell
def _(PARAMS, bmc, cria_modelo, mo, segura):
    M90 = cria_modelo(PARAMS)

    res_bmc = bmc(M90, segura, 20)

    assert res_bmc is None

    mo.md("**BMC, K = 20:** nenhum traço viola $G \\ge 70$ nem atinge ALARME.")
    return (M90,)


@app.cell
def _(mo):
    mo.md(r"""
    ## 4. $k$-indução e invariante

    ### Porque falha a $k$-indução de $G \ge 70$

    $G\ge 70$ não diz nada sobre a insulina ativa. O passo indutivo parte de
    estados **arbitrários** (mesmo inalcançáveis). Exemplo com $r=0$, SUSP e
    $G\le100$, onde $G_p$ é constante e $I$ passa a metade em cada passo:

    ```
    G_n = Gp + 0,4 · I0 / 2^n          com Gp = 69

    n:    0      1     ...    k-1          k
    G:  alto → desce → ... →  ≥ 70   →    < 70
    ```
    Basta $2{,}5\cdot 2^{k-1} < I_0 \le 2{,}5\cdot 2^{k}$. Em SUSP isto serve até
    $k=5$ ($G\le100$ obriga a $I_0\le77{,}5$). Em **ALARME** (também $u=0$, sem
    guardas) o mesmo traço serve para **qualquer** $k$.
    """)
    return


@app.cell
def _(And, Not, Solver, extrai):
    def k_inducao(modelo, prop, k):

        """Devolve (caso_base_ok, passo_ok, contraexemplo de indução ou None)."""

        X = [modelo.X(i) for i in range(k + 1)]

        T = [modelo.trans(X[i], X[i + 1]) for i in range(k)]

        with Solver(name="z3") as s:

            s.add_assertion(And([modelo.init(X[0])] + T[:k - 1]))

            s.add_assertion(Not(And([prop(modelo, x) for x in X[:k]])))

            base = not s.solve()

        with Solver(name="z3") as s:

            s.add_assertion(And(T + [prop(modelo, x) for x in X[:k]]))

            s.add_assertion(Not(prop(modelo, X[k])))

            cti = extrai(s, modelo, k) if s.solve() else None

        return base, cti is None, cti

    return (k_inducao,)


@app.cell
def _(M90, k_inducao, mo, mostra, sem_hipo):
    _saida = []

    for _k in (1, 2, 3, 4):

        _base, _passo, _cti = k_inducao(M90, sem_hipo, _k)

        _saida.append(f"k={_k}: base={_base}, passo={_passo}")

        if _cti:

            _saida.append(mostra(M90, _cti))

    mo.md("```\n" + "\n".join(_saida) + "\n```")
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Invariante indutivo

    Com $G_p = G - \frac ab I$ obtém-se, num passo temporizado:

    $$G_p' = G_p + \Delta\left(r - \tfrac ab u\right)$$

    ```
    modo    u    variação de Gp por passo (r ∈ [0; 1,2])
    BASAL   1    [ -4 , +8 ]
    BOLUS   3    [-12 ,  0 ]
    SUSP    0    [  0 , +12]
    ```

    * $I' = 0{,}5I + 10u$, logo $0\le I\le u_B/b = 60$.
    * $G_p$ só desce em BASAL/BOLUS, a partir de $G_p\ge L_s$; logo
      $G_p \ge L_s - \Delta\frac ab u_B = 78$. Como $I\ge0$, $G\ge G_p\ge 70$.
    * Para excluir o alarme por **hiperglicemia** é preciso um limite superior:
      um passo BASAL parte de $G_p\le G\le180$, logo $G_p\le 188$.
    * Em SUSP entra-se com $G_p<L_s$ e sobe-se no máximo 12 por passo até
      $t=T_S$: enquanto $t<T_S$, $G_p \le L_s + 1{,}2\,t$. Depois só há passos com
      $G\le100$. No total, $G_p\le\max(L_s+36,\;112)$.
    * Então $G \le 188 + 0{,}4\times 60 = 212 < 300$.
    """)
    return


@app.cell
def _(
    ALARME,
    And,
    Equals,
    GE,
    Implies,
    Int,
    LE,
    LT,
    Not,
    NotEquals,
    Or,
    Plus,
    Real,
    SUSP,
    Solver,
    Times,
):
    def invariante(modelo, s):

        P, C = modelo.P, modelo.C

        razao, D = P["a"] / P["b"], P["D"]

        g = modelo.Gp(s)

        subida = D * P["rmax"]                      # subida máxima de Gp em SUSP

        passos = int(P["TS"] / D)                   # assume TS múltiplo de D

        relogio = Or([Equals(s["t"], Real(n * D)) for n in range(passos)]

                     + [GE(s["t"], C["TS"])])

        return And(

            NotEquals(s["m"], Int(ALARME)),

            GE(s["m"], Int(0)), LE(s["m"], Int(SUSP)),

            modelo.entrada(s),

            GE(s["I"], Real(0)), LE(s["I"], Real(P["uB"] / P["b"])),

            GE(g, Real(P["Ls"] - D * razao * P["uB"])),

            LE(g, Real(180 + D * (P["rmax"] - razao * P["ub"]))),

            Implies(modelo.modo(s, SUSP), And(

                relogio,

                Implies(LT(s["t"], C["TS"]),

                        LE(g, Plus(C["Ls"], Times(Real(P["rmax"]), s["t"])))),

                LE(g, Real(max(P["Ls"] + passos * subida, 100 + subida))))))


    def e_invariante(modelo, inv, prop=None):

        """Valida I→inv, inv∧T→inv' e inv→prop."""

        s, p = modelo.X(0), modelo.X(1)


        def valida(f):

            with Solver(name="z3") as solver:

                solver.add_assertion(Not(f))

                return not solver.solve()


        res = {"inicial": valida(Implies(modelo.init(s), inv(modelo, s))),

               "indutivo": valida(Implies(And(inv(modelo, s), modelo.trans(s, p)),

                                          inv(modelo, p)))}

        if prop:

            res["implica_prop"] = valida(Implies(inv(modelo, s), prop(modelo, s)))

        return res

    return e_invariante, invariante


@app.cell
def _(M90, e_invariante, invariante, mo, sem_alarme, sem_hipo):
    _r1 = e_invariante(M90, invariante, sem_hipo)

    _r2 = e_invariante(M90, invariante, sem_alarme)

    assert all(_r1.values()) and all(_r2.values())

    mo.md(f"`G ≥ 70`: {_r1}\n\n`sem ALARME`: {_r2}\n\n**Provado para qualquer número de passos.**")
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## 5. Vivacidade limitada (pós-refeição)

    Procura-se o maior $k$ com um traço em que $G>180$ em todos os estados.
    """)
    return


@app.cell
def _(And, BOLUS, Equals, GT, LE, Real, Solver, extrai):
    def vivacidade(modelo, rmax="0.5", limite=100):

        from fractions import Fraction as F

        melhor = None

        with Solver(name="z3") as s:

            for k in range(limite + 1):

                x = modelo.X(k)

                if k == 0:

                    s.add_assertion(And(modelo.modo(x, BOLUS), Equals(x["G"], Real(210)),

                                        Equals(x["I"], Real(0)), Equals(x["t"], Real(0)),

                                        modelo.entrada(x)))

                else:

                    s.add_assertion(modelo.trans(modelo.X(k - 1), x))

                s.add_assertion(And(GT(x["G"], Real(180)), LE(x["r"], Real(F(rmax)))))

                if not s.solve():

                    traco = melhor

                    temp = sum(traco[i + 1]["t"] == traco[i]["t"] + modelo.P["D"]

                               for i in range(len(traco) - 1))

                    return len(traco) - 1, temp, traco

                melhor = extrai(s, modelo, k)

        raise RuntimeError("limite atingido: G>180 pode persistir")

    return (vivacidade,)


@app.cell
def _(M90, mo, mostra, vivacidade):
    n_trans, n_temp, traco_ref = vivacidade(M90)

    mo.md(f"Traço mais longo: **{n_trans} transições**, das quais **{n_temp} temporizadas**: "

          f"$G>180$ durante **{n_temp * 10} minutos** (da primeira à última amostra)."

          "\n\n```\n" + mostra(M90, traco_ref) + "\n```")
    return (traco_ref,)


@app.cell
def _(mo):
    mo.md(r"""
    ## 6. $L_s = 72$

    No contraexemplo, o controlador só suspende quando $G_p<72$. Nesse momento
    a insulina já injetada vai levar a glicose até $G_p$ (se $r=0$), mesmo sem
    mais infusão: a suspensão chega **tarde demais**.

    ### Relação que garante a segurança

    O último passo com infusão parte de $G_p\ge L_s$ e desce no máximo
    $\Delta\frac ab u_B$. Com $b\Delta\le1$ (para $I\ge0$) e sendo $G\ge G_p$:

    $$\boxed{L_s \ge 70 + \Delta\,\frac{a}{b}\,u_B}\qquad (= 82)$$

    **É suficiente, mas não necessária para estes parâmetros.** Um passo em
    BOLUS exige $G>140$, logo $G_p>140-0{,}4\cdot60=116$: o BOLUS nunca leva
    $G_p$ abaixo de 104. A descida crítica é a de BASAL, o que dá
    $L_s\ge 70+\Delta\frac ab u_b = 74$. A fórmula com $u_B$ é a garantia que
    não depende da guarda $G\le140$.
    """)
    return


@app.cell
def _(
    Fraction,
    PARAMS,
    bmc,
    cria_modelo,
    e_invariante,
    invariante,
    mo,
    mostra,
    sem_hipo,
):
    M72 = cria_modelo({**PARAMS, "Ls": Fraction(72)})

    res72 = bmc(M72, sem_hipo, 20)

    inv72 = e_invariante(M72, invariante, sem_hipo)

    assert res72 is not None and not all(inv72.values())

    mo.md(f"Violação com **k = {res72[0]}**. Invariante com $L_s=72$: {inv72}"

          "\n\n```\n" + mostra(M72, res72[1]) + "\n```")
    return M72, res72


@app.cell
def _(
    And,
    Fraction,
    GE,
    PARAMS,
    Real,
    cria_modelo,
    e_invariante,
    invariante,
    mo,
    sem_hipo,
):
    def invariante_fino(modelo, s):

        P = modelo.P

        r = P["a"] / P["b"]

        basal = P["Ls"] - P["D"] * r * P["ub"]

        bolus = max(P["Ls"], 140 - r * P["uB"] / P["b"]) - P["D"] * r * P["uB"]

        return And(invariante(modelo, s), GE(modelo.Gp(s), Real(min(basal, bolus))))


    _r = e_invariante(cria_modelo({**PARAMS, "Ls": Fraction(74)}), invariante_fino, sem_hipo)

    assert all(_r.values())

    mo.md(f"Com $L_s=74$, o invariante refinado prova $G\\ge70$: {_r}")
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Bónus A — Período de amostragem

    O Euler só faz sentido com $b\Delta\le1$, isto é $\Delta\le20$: acima disso,
    $I'=(1-b\Delta)I+\Delta u$ pode ficar **negativa**.

    Para $\Delta\le20$: BASAL dá $G_p\ge 90-0{,}4\Delta\ge82$ e BOLUS dá
    $G_p>116-1{,}2\Delta\ge92$. Logo $G\ge G_p\ge70$ para todo o
    $\Delta\in(0,20]$: **o maior $\Delta$ com sentido físico e seguro (quanto à
    hipoglicemia) é 20 min**. Acima de 20 min o modelo de Euler deixa de ser fiável. O BMC encontra
    violações para alguns valores (p. ex. $\Delta=35$), mas num modelo que
    permite insulina negativa.
    """)
    return


@app.cell
def _(
    And,
    Fraction,
    GE,
    Int,
    LE,
    PARAMS,
    Real,
    bmc,
    cria_modelo,
    e_invariante,
    mo,
    mostra,
    segura,
    sem_hipo,
):
    def inv_hipo(modelo, s):

        P = modelo.P

        r = P["a"] / P["b"]

        imax = P["uB"] / P["b"]

        gmin = min(P["Ls"] - P["D"] * r * P["ub"],

                   max(P["Ls"], 140 - r * imax) - P["D"] * r * P["uB"])

        return And(GE(s["m"], Int(0)), LE(s["m"], Int(3)), GE(s["I"], Real(0)),

                   LE(s["I"], Real(imax)), GE(modelo.Gp(s), Real(gmin)))


    for _d in (5, 10, 15, 20):

        _m = cria_modelo({**PARAMS, "D": Fraction(_d)})

        assert all(e_invariante(_m, inv_hipo, sem_hipo).values()), _d

        assert bmc(_m, segura, 12) is None, _d

    _m35 = cria_modelo({**PARAMS, "D": Fraction(35)})

    _res = bmc(_m35, sem_hipo, 12)

    assert _res is not None

    mo.md("Δ = 5, 10, 15, 20 verificados. Com Δ = 35:\n\n```\n"

          + mostra(_m35, _res[1]) + "\n```")
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Bónus B — Controlador ingénuo

    Guardas de suspensão com $G<L_s$ em vez de $G_p<L_s$.

    **Com $L_s=90$ o controlador ingénuo continua seguro**, ao contrário do que
    o enunciado sugere. A razão: a saída do BOLUS em $G\le140$ impede que haja
    muita insulina ativa com $G_p$ baixo. O invariante abaixo prova-o
    ($G_p\ge77$, e quanto mais insulina, maior o $G_p$ garantido).

    A fragilidade aparece com menos margem: com $L_s=80$ o ingénuo entra em
    hipoglicemia, enquanto o controlador com $G_p$ é seguro (limiar 74).
    """)
    return


@app.cell
def _(
    And,
    Fraction,
    GE,
    GT,
    Implies,
    Int,
    LE,
    PARAMS,
    Real,
    bmc,
    cria_modelo,
    e_invariante,
    mo,
    mostra,
    sem_hipo,
):
    def inv_ingenuo(modelo, s):

        g = modelo.Gp(s)

        lemas = [Implies(GT(s["I"], Real(Fraction(c))), GE(g, Real(d))) for c, d in

                 (("40", 104), ("30", 100), ("25", 96), ("22.5", 92), ("21.25", 88))]

        return And([GE(s["m"], Int(0)), GE(s["I"], Real(0)), LE(s["I"], Real(60)),

                    GE(g, Real(77))] + lemas)


    _r = e_invariante(cria_modelo(PARAMS, ingenuo=True), inv_ingenuo, sem_hipo)

    assert all(_r.values())

    M80 = cria_modelo({**PARAMS, "Ls": Fraction(80)}, ingenuo=True)

    res_ing = bmc(M80, sem_hipo, 16)

    assert res_ing is not None

    mo.md(f"$L_s=90$, ingénuo: {_r}\n\n$L_s=80$, ingénuo: violação com "

          f"**k = {res_ing[0]}**\n\n```\n" + mostra(M80, res_ing[1]) + "\n```")
    return (res_ing,)


@app.cell
def _(mo):
    mo.md(r"""
    ## Bónus C — Hiperglicemia persistente

    Com $r>\frac ab u_B=1{,}2$, mesmo em BOLUS tem-se $G_p'>G_p$: a glicose entra
    mais depressa do que a bomba a consegue compensar, e o ALARME ($G>300$) é
    alcançável. Clinicamente, a dose máxima não chega (refeição muito grande,
    doença, stress): é preciso intervenção humana e o alarme serve para isso.

    Para a procura ser rápida fixa-se $r=r_{max}=2$ (um subconjunto dos traços,
    logo o traço encontrado é um traço válido do FOTS).
    """)
    return


@app.cell
def _(
    ALARME,
    Equals,
    Fraction,
    PARAMS,
    Solver,
    cria_modelo,
    extrai,
    mo,
    mostra,
):
    def procura_alarme(modelo, K=40):

        with Solver(name="z3") as solver:

            solver.add_assertion(modelo.init(modelo.X(0)))

            for k in range(K + 1):

                x = modelo.X(k)

                if k:

                    solver.add_assertion(modelo.trans(modelo.X(k - 1), x))

                solver.add_assertion(Equals(x["r"], modelo.C["rmax"]))

                solver.push()

                solver.add_assertion(modelo.modo(x, ALARME))

                if solver.solve():

                    return k, extrai(solver, modelo, k)

                solver.pop()

        return None


    _m = cria_modelo({**PARAMS, "rmax": Fraction(2)})

    res_hiper = procura_alarme(_m)

    assert res_hiper is not None and res_hiper[1][-1]["G"] > 300

    mo.md(f"ALARME atingido com **k = {res_hiper[0]}**:\n\n```\n"

          + mostra(_m, res_hiper[1]) + "\n```")
    return (res_hiper,)


@app.cell
def _(mo):
    mo.md(r"""
    ## Validação automática
    """)
    return


@app.cell
def _(
    Fraction,
    Int,
    M72,
    M90,
    PARAMS,
    Real,
    bmc,
    cria_modelo,
    mo,
    res72,
    res_hiper,
    res_ing,
    segura,
    traco_ref,
):
    def valida_traco(modelo, traco, com_init=True):

        def concreto(e):

            return {n: (Int(v) if n == "m" else Real(v)) for n, v in e.items()}


        S = [concreto(e) for e in traco]

        if com_init:

            assert modelo.init(S[0]).simplify().is_true(), "estado inicial"

        for i in range(len(S) - 1):

            assert modelo.trans(S[i], S[i + 1]).simplify().is_true(), f"passo {i}"

            if traco[i + 1]["t"] == traco[i]["t"] + modelo.P["D"]:

                assert modelo.ativa(S[i]).simplify().is_false(), f"urgência {i}"

        return True


    valida_traco(M72, res72[1])

    valida_traco(cria_modelo({**PARAMS, "Ls": Fraction(80)}, ingenuo=True), res_ing[1])

    valida_traco(cria_modelo({**PARAMS, "rmax": Fraction(2)}), res_hiper[1])

    valida_traco(M90, traco_ref, com_init=False)   # parte do estado pós-refeição

    assert traco_ref[0]["G"] == 210 and traco_ref[0]["I"] == 0


    # Limiares da alínea 6

    for _ls, _seguro in ((73, False), (74, True), (82, True)):

        _m = cria_modelo({**PARAMS, "Ls": Fraction(_ls)})

        assert (bmc(_m, segura, 20) is None) == _seguro, _ls


    mo.md("✅ Traços válidos, urgência respeitada, limiares 73/74/82 confirmados (BMC, K=20).")
    return


if __name__ == "__main__":
    app.run()
