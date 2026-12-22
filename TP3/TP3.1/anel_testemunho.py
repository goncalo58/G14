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


    import pdr_lia


@app.cell
def _():
    mo.md(r"""
    # Exclusão mútua num anel com testemunho

    | secção | conteúdo |
    |---|---|
    | 1 | SFOTS proposicional parametrizado por $N$ (e verificação das suas propriedades estruturais) |
    | 2 | $k$-indução: falha para $k$ pequeno, contraexemplo do passo e porque não é acessível |
    | 3 | PDR do professor (`pdr_lia.py`, sem alterações), interpolantes via CHC's e Spacer |
    | 4 | Variante com regeneração do testemunho: BMC e os dois algoritmos |
    | 5 | Comparação para $N$ crescente: PDR, interpolantes e Spacer |
    | 6 | Decisões e limitações |

    Execução: `marimo edit --sandbox anel_com_testemunho_final.py`, com o `pdr_lia.py` na mesma pasta
    (Python $\ge$ 3.14, Marimo 0.25.2). Todos os resultados são calculados pelo código; nenhum número do texto
    foi escrito à mão.
    """)
    return


@app.cell
def _():
    n_demo_ui = mo.ui.slider(2, 5, value=3, label="N nos exemplos detalhados", show_value=True)

    k_max_ui = mo.ui.slider(1, 10, value=6, label="k máximo na k-indução", show_value=True)

    n_max_ui = mo.ui.slider(2, 8, value=5, label="N máximo na comparação (secção 5)", show_value=True)

    prazo_ui = mo.ui.slider(5, 120, value=20, step=5, label="tempo limite por execução (s)", show_value=True)

    mo.vstack([mo.md("### Parâmetros"), n_demo_ui, k_max_ui, n_max_ui, prazo_ui])
    return k_max_ui, n_demo_ui, n_max_ui, prazo_ui


@app.cell
def _():
    mo.md(r"""
    ## 1. O SFOTS do anel

    Cada processo $i$ tem $w_i$ (à espera), $c_i$ (na secção crítica) e $t_i$ (tem o testemunho);
    *inativo* $= \neg w_i \wedge \neg c_i$. Inicialmente todos estão inativos e só $t_0$ é verdadeiro.
    Em cada transição move-se um único processo $i$ (com $j = (i+1) \bmod N$); o que não é mencionado fica igual:

    | regra | guarda | efeito |
    |---|---|---|
    | `pedir(i)` | $\neg w_i \wedge \neg c_i$ | $w_i'$ |
    | `entrar(i)` | $w_i \wedge t_i$ | $\neg w_i' \wedge c_i'$ |
    | `sair(i)` | $c_i$ | $\neg c_i' \wedge \neg t_i' \wedge t_j'$ |
    | `passar(i)` | $\neg w_i \wedge \neg c_i \wedge t_i$ | $\neg t_i' \wedge t_j'$ |
    | `regenerar(i)` (só na variante) | $w_i \wedge \neg t_i$ | $t_i'$ |

    **Erro:** $\bigvee_{i<j} c_i \wedge c_j$. A segurança é a sua negação.
    Interpretações do enunciado: `entrar` faz $w_i$ passar a falso; a guarda de `sair` é só $c_i$; $N \ge 2$.
    """)
    return


@app.class_definition
class SFOTS:

    """Anel de N processos; `variante=True` acrescenta a regra `regenerar`."""


    def __init__(self, N, variante=False):

        if N < 2:

            raise ValueError("N >= 2")

        self.N, self.variante = N, variante

        self.nomes = [f"{v}{i}" for v in "wct" for i in range(N)]

        self.X = [z3.Bool(n) for n in self.nomes]

        self.Xp = [z3.Bool(n + "'") for n in self.nomes]

        w, c, t = (self.X[k * N:(k + 1) * N] for k in range(3))

        self.w, self.c, self.t = w, c, t

        self.init = z3.And([z3.Not(v) for v in w + c] + [t[0]] + [z3.Not(v) for v in t[1:]])

        self.erro = z3.Or([z3.And(c[i], c[j]) for i in range(N) for j in range(i + 1, N)])

        self.seguro = z3.Not(self.erro)

        self.regras = []                       # (etiqueta, fórmula da regra, processo)

        for i in range(N):

            j = (i + 1) % N

            inativo = z3.And(z3.Not(w[i]), z3.Not(c[i]))

            self._regra("pedir", i, inativo, {w[i]: True})

            self._regra("entrar", i, z3.And(w[i], t[i]), {w[i]: False, c[i]: True})

            self._regra("sair", i, c[i], {c[i]: False, t[i]: False, t[j]: True})

            self._regra("passar", i, z3.And(inativo, t[i]), {t[i]: False, t[j]: True})

            if variante:

                self._regra("regenerar", i, z3.And(w[i], z3.Not(t[i])), {t[i]: True})

        self.T = z3.Or([f for _, f, _ in self.regras])


    def _regra(self, nome, i, guarda, efeitos):

        """guarda ∧ efeitos ∧ (todas as outras variáveis ficam iguais)"""

        novos = {str(v): b for v, b in efeitos.items()}

        quadro = [xp == (z3.BoolVal(novos[n]) if n in novos else x)

                  for n, x, xp in zip(self.nomes, self.X, self.Xp)]

        self.regras.append((f"{nome}({i})", z3.And(guarda, *quadro), i))


    def linha(self, f):                          # f(X) -> f(X')

        return z3.substitute(f, *zip(self.X, self.Xp))


    def em(self, f, S, S1=None):                 # instancia f(X[, X']) em S[, S1]

        pares = list(zip(self.X, S)) + (list(zip(self.Xp, S1)) if S1 is not None else [])

        return z3.substitute(f, *pares)


    def estado_novo(self, rotulo):               # cópia fresca das variáveis (traços desdobrados)

        return [z3.Bool(f"{n}@{rotulo}") for n in self.nomes]


    def valores(self, modelo, S=None):           # estado do modelo como dict nome -> bool

        S = self.X if S is None else S

        return {n: z3.is_true(modelo.eval(v, model_completion=True)) for n, v in zip(self.nomes, S)}


    def avaliar(self, f, val, val1=None):        # f num estado concreto (e seguinte concreto)

        pares = [(x, z3.BoolVal(val[n])) for n, x in zip(self.nomes, self.X)]

        if val1 is not None:

            pares += [(x, z3.BoolVal(val1[n])) for n, x in zip(self.nomes, self.Xp)]

        return z3.is_true(z3.simplify(z3.substitute(f, *pares)))


    def regras_entre(self, v0, v1):              # regras que explicam a transição v0 -> v1

        return [e for e, f, _ in self.regras if self.avaliar(f, v0, v1)]


    def mostrar(self, val):                      # P0[wct] → P1[wct] → ... ↺

        ps = ["P%d[%s]" % (i, "".join(ch if val[f"{ch}{i}"] else "-" for ch in "wct"))

              for i in range(self.N)]

        return " → ".join(ps) + " ↺"


@app.cell
def _():
    TIMEOUT_MS = 60_000


    def resolver_m(*condicoes, timeout_ms=TIMEOUT_MS):

        s = z3.Solver()

        s.set(timeout=timeout_ms)

        s.add(*condicoes)

        r = s.check()

        return r, (s.model() if r == z3.sat else None)


    def resolver(*condicoes, timeout_ms=TIMEOUT_MS):

        return resolver_m(*condicoes, timeout_ms=timeout_ms)[0]


    def verificar_invariante(sis, inv, timeout_ms=TIMEOUT_MS):

        """Verificação independente (consultas UNSAT): Init ⇒ Inv ; Inv ∧ T ⇒ Inv' ; Inv ⇒ ¬Erro."""

        r1 = resolver(sis.init, z3.Not(inv), timeout_ms=timeout_ms)

        r2 = resolver(inv, sis.T, z3.Not(sis.linha(inv)), timeout_ms=timeout_ms)

        r3 = resolver(inv, sis.erro, timeout_ms=timeout_ms)

        return {"inicial": r1, "preservado": r2, "seguro": r3,

                "ok": all(r == z3.unsat for r in (r1, r2, r3))}


    def inv_estrutural(sis):

        """Candidato escrito à mão: exatamente um testemunho, c_i → t_i, w_i/c_i exclusivos.

        Só é usado depois de verificado com `verificar_invariante`."""

        N, w, c, t = sis.N, sis.w, sis.c, sis.t

        return z3.And(z3.Or(t),

                      *[z3.Not(z3.And(t[i], t[j])) for i in range(N) for j in range(i + 1, N)],

                      *[z3.Implies(c[i], t[i]) for i in range(N)],

                      *[z3.Not(z3.And(w[i], c[i])) for i in range(N)])


    def validar_traco(sis, traco):

        """Começa em Init, cada passo é uma transição, termina em erro."""

        if not traco or not sis.avaliar(sis.init, traco[0]) or not sis.avaliar(sis.erro, traco[-1]):

            return False

        return all(sis.regras_entre(a, b) for a, b in zip(traco, traco[1:]))


    def descrever_traco(sis, traco):

        linhas = []

        for i, v in enumerate(traco):

            linhas.append(f"estado {i}: {sis.mostrar(v)}")

            if i + 1 < len(traco):

                linhas.append("   └─ " + (" / ".join(sis.regras_entre(v, traco[i + 1])) or "(sem regra!)"))

        return "\n".join(linhas)


    def tamanho(f):

        """Dimensão do invariante (critério único): após `simplify`, (nós distintos da fórmula como DAG,

        número de conjuntos de topo)."""

        f = z3.simplify(f)

        vistos = set()


        def visita(e):

            if e.get_id() not in vistos:

                vistos.add(e.get_id())

                for filho in e.children():

                    visita(filho)


        visita(f)

        return len(vistos), (len(f.children()) if z3.is_and(f) else 1)

    return (
        TIMEOUT_MS,
        descrever_traco,
        inv_estrutural,
        resolver,
        resolver_m,
        tamanho,
        validar_traco,
        verificar_invariante,
    )


@app.cell
def _(n_demo_ui):
    sist = SFOTS(n_demo_ui.value)

    sist_var = SFOTS(n_demo_ui.value, variante=True)
    return sist, sist_var


@app.cell
def _(inv_estrutural, resolver, verificar_invariante):
    def verificar_estrutura(sis):

        """Propriedades estruturais, cada uma como consulta(s) UNSAT."""

        N, t = sis.N, sis.t

        t1 = sis.Xp[2 * N:3 * N]

        R = sis.regras

        disjuntas = all(resolver(a[1], b[1]) == z3.unsat for k, a in enumerate(R) for b in R[k + 1:])

        locais = all(

            resolver(f, z3.Or([xp != x for n, x, xp in zip(sis.nomes, sis.X, sis.Xp)

                               if n not in {f"w{i}", f"c{i}", f"t{i}", f"t{(i + 1) % N}"}])) == z3.unsat

            for _, f, i in R)

        so_sair_passar = resolver(

            sis.T, z3.Or([t[k] != t1[k] for k in range(N)]),

            z3.Not(z3.Or([f for e, f, _ in R if e.startswith(("sair", "passar"))]))) == z3.unsat

        inv_ok = verificar_invariante(sis, inv_estrutural(sis))["ok"]

        itens = [

            ("apenas uma regra por passo (regras duas a duas disjuntas)", disjuntas),

            ("cada regra só altera w_i, c_i, t_i e t_(i+1)", locais),

            ("o testemunho só muda por sair/passar", so_sair_passar),

            ("testemunho nem duplicado nem perdido (exatamente um, c_i→t_i, w/c exclusivos: invariante indutivo)",

             inv_ok),

        ]

        return [{"propriedade": p, "resultado": "provada (unsat)" if ok else "NÃO provada"} for p, ok in itens]

    return (verificar_estrutura,)


@app.cell
def _(sist, sist_var, verificar_estrutura):
    mo.vstack([

        mo.md("### 1.1 Propriedades estruturais (verificadas com Z3, N = " + str(sist.N) + ")\n\n"

              "Estado inicial: `" + str(sist.init) + "`  \nErro: `" + str(sist.erro) + "`\n\n"

              "**Sistema original**:"),

        mo.ui.table(verificar_estrutura(sist), selection=None),

        mo.md("**Variante com regeneração** (as duas últimas linhas **devem** falhar: o testemunho deixa de ser "

              "conservado):"),

        mo.ui.table(verificar_estrutura(sist_var), selection=None),

    ])
    return


@app.cell
def _():
    mo.md(r"""
    ## 2. $k$-indução

    * **Caso base:** nenhum traço de $0,\dots,k-1$ passos a partir de $\mathit{Init}$ viola $P$ (BMC incremental).
      Se for `sat`, há um **erro real**.
    * **Passo:** $P(s_0) \wedge T(s_0,s_1) \wedge \dots \wedge P(s_{k-1}) \wedge T(s_{k-1},s_k) \wedge \neg P(s_k)$
      tem de ser `unsat`. Os estados são **arbitrários**: $s_0$ não tem de ser alcançável.

    `P` só fica provada se base **e** passo forem `unsat`. Passo `sat` com base `unsat` é **inconclusivo**.
    """)
    return


@app.cell
def _(TIMEOUT_MS):
    def k_inducao(sis, prop, k, timeout_ms=TIMEOUT_MS):

        # caso base: BMC incremental para j = 0..k-1

        S = [sis.estado_novo(f"kb{i}") for i in range(k)]

        s = z3.Solver()

        s.set(timeout=timeout_ms)

        s.add(sis.em(sis.init, S[0]))

        base = z3.unsat

        for j in range(k):

            if j > 0:

                s.add(sis.em(sis.T, S[j - 1], S[j]))

            s.push()

            s.add(z3.Not(sis.em(prop, S[j])))

            r = s.check()

            s.pop()

            if r != z3.unsat:

                base = r

                break

        # passo indutivo

        S = [sis.estado_novo(f"ks{i}") for i in range(k + 1)]

        s = z3.Solver()

        s.set(timeout=timeout_ms)

        for i in range(k):

            s.add(sis.em(prop, S[i]), sis.em(sis.T, S[i], S[i + 1]))

        s.add(z3.Not(sis.em(prop, S[k])))

        passo = s.check()

        cex = [sis.valores(s.model(), S[i]) for i in range(k + 1)] if passo == z3.sat else None

        return {"k": k, "base": base, "passo": passo, "cex": cex,

                "prova": base == z3.unsat and passo == z3.unsat}

    return (k_inducao,)


@app.cell
def _(k_inducao, k_max_ui, prazo_ui, sist):
    res_k = [k_inducao(sist, sist.seguro, _k, prazo_ui.value * 1000)

             for _k in range(1, k_max_ui.value + 1)]
    return (res_k,)


@app.cell
def _(res_k, sist):
    def _conclusao(r):

        if r["prova"]:

            return "PROVADA"

        if r["base"] == z3.sat:

            return "ERRO REAL (base sat)"

        return "passo falha: inconclusivo" if r["passo"] == z3.sat else "unknown"


    mo.vstack([

        mo.md("### 2.1 Segurança do anel (N = " + str(sist.N) + ") por $k$-indução"),

        mo.ui.table([{"k": r["k"], "caso base": str(r["base"]), "passo indutivo": str(r["passo"]),

                      "conclusão": _conclusao(r)} for r in res_k], selection=None),

    ])
    return


@app.cell
def _(inv_estrutural, res_k, sist, verificar_invariante):
    _falha = next((r for r in res_k if r["passo"] == z3.sat), None)

    _inv = inv_estrutural(sist)

    _v = verificar_invariante(sist, _inv)

    if _falha is None:

        _out = mo.md("O passo indutivo fechou para todos os $k$ testados; reduza `N` ou aumente `k` para ver falhas.")

    else:

        _cex, _linhas = _falha["cex"], []

        for _i, _s in enumerate(_cex):

            _nt = sum(_s[f"t{p}"] for p in range(sist.N))

            _sem = [f"P{p}" for p in range(sist.N) if _s[f"c{p}"] and not _s[f"t{p}"]]

            _linhas.append(f"s{_i}: {sist.mostrar(_s)}")

            _linhas.append(f"    testemunhos: {_nt} | na SC sem testemunho: {_sem or 'nenhum'} "

                           f"| satisfaz Inv: {'sim' if sist.avaliar(_inv, _s) else 'NÃO'}")

            if _i + 1 < len(_cex):

                _linhas.append("    └─ " + (" / ".join(sist.regras_entre(_s, _cex[_i + 1])) or "(nenhuma)"))

        _viola0 = not sist.avaliar(_inv, _cex[0])

        _out = mo.md(

            "### 2.2 Contraexemplo do passo indutivo ($k = " + str(_falha["k"]) + "$)\n\n"

            "`P_i[wct]`: variáveis verdadeiras do processo $i$ (`w` espera, `c` secção crítica, `t` testemunho).\n\n"

            "```\n" + "\n".join(_linhas) + "\n```\n\n"

            "**Porque não é acessível.** O invariante estrutural $\\mathit{Inv}$ (exatamente um testemunho, "

            "$c_i \\to t_i$, $w_i$ e $c_i$ exclusivos) foi verificado à parte: Init ⇒ Inv `" + str(_v["inicial"])

            + "`, Inv ∧ T ⇒ Inv' `" + str(_v["preservado"]) + "` (`unsat` = provado) → "

            + ("**é um invariante indutivo**" if (_v["inicial"] == z3.unsat and _v["preservado"] == z3.unsat)

               else "**não ficou verificado**") + ". "

            + ("Como $s_0$ **viola** $\\mathit{Inv}$, não é alcançável a partir de $\\mathit{Init}$: o "

               "contraexemplo nasce de um estado impossível (por exemplo, dois testemunhos ou alguém na secção "

               "crítica sem testemunho). " if _viola0 else

               "$s_0$ satisfaz $\\mathit{Inv}$; ver o estado acima. ")

            + "Isto é uma **falha do passo indutivo**, não um erro do sistema: um erro real faria a base `sat`.")

    _out
    return


@app.cell
def _(inv_estrutural, k_inducao, prazo_ui, sist):
    _r = k_inducao(sist, z3.And(sist.seguro, inv_estrutural(sist)), 1, prazo_ui.value * 1000)

    mo.md("### 2.3 Propriedade reforçada\n\n"

          "$P \\wedge \\mathit{Inv}$ por $1$-indução: base `" + str(_r["base"]) + "`, passo `" + str(_r["passo"])

          + "` → **" + ("PROVADA" if _r["prova"] else "NÃO PROVADA") + "**.")
    return


@app.cell
def _():
    mo.md(r"""
    ## 3. PDR, interpolantes e Spacer

    ### 3.1 PDR: o `pdr_lia.py` do professor, sem alterações

    O ficheiro do professor é **importado e executado tal como está** (`pdr_lia.app.run()`); `PDR`, `e_modelo` e
    `concretiza` vêm dele. O código só trabalha com CHC's *lineares sobre inteiros* (`CFA` com variáveis `Int`),
    por isso a adaptação está **na entrada**, e não no algoritmo:

    * cada booleano $b$ passa a um inteiro $y \in \{0,1\}$, com $b \leftrightarrow (y = 1)$, e as relações $\tau$
      incluem a restrição de domínio $y, y' \in \{0,1\}$;
    * o anel é um CFA de três locais: `system → anel` ($\mathit{Init}(Y')$), `anel → anel` ($T$) e
      `anel → error` ($\mathit{Erro}(Y) \wedge Y' = Y$);
    * o invariante do local `anel` (inteiros) é traduzido de volta para booleanos, e verificado **de duas formas**:
      com o `e_modelo` do professor (sobre o CFA) e com as três consultas sobre o SFOTS booleano.

    O PDR do professor só limita o número de obrigações (`max_passos`), não o tempo. Para medir *timeouts* usa-se
    uma **subclasse** que só acrescenta uma verificação de prazo antes de cada consulta SMT
    (`tem_predecessor`); tudo o resto é herdado, e o código original não é tocado. Os valores por omissão do
    original (`max_N=10`, `max_passos=300`) são pequenos para o anel e passam a ser argumentos maiores.

    **Limitações.** É um PDR didático: MBP linear sobre inteiros, sem indução relativa nem *lifting*. Pode esgotar
    o tempo para $N$ moderado (`desconhecido`, nunca uma prova).
    """)
    return


@app.cell
def _():
    # Executa o notebook do professor e recolhe as definições (classes e funções) por nome.

    _saidas, pdr_defs = pdr_lia.app.run()

    PDR_prof = pdr_defs["PDR"]

    e_modelo = pdr_defs["e_modelo"]

    concretiza_prof = pdr_defs["concretiza"]
    return PDR_prof, concretiza_prof, e_modelo


@app.cell
def _():
    def anel_para_cfa(sis):

        """SFOTS booleano -> CFA inteiro (0/1) com a interface que o `pdr_lia.py` espera

        (nomes, X, Xp, init, error, locais, ramos, linha, entradas)."""

        Y = [z3.Int(n) for n in sis.nomes]

        Yp = [z3.Int(n + "'") for n in sis.nomes]


        def traduz(f):                          # booleano b -> (y == 1)

            return z3.substitute(f, *zip(sis.X + sis.Xp, [v == 1 for v in Y + Yp]))


        dom = z3.And([z3.Or(v == 0, v == 1) for v in Y])

        dom_p = z3.And([z3.Or(v == 0, v == 1) for v in Yp])

        ramos = {

            ("system", "anel"): z3.And(dom_p, traduz(sis.linha(sis.init))),

            ("anel", "anel"): z3.And(dom, dom_p, traduz(sis.T)),

            ("anel", "error"): z3.And(dom, traduz(sis.erro), *[a == b for a, b in zip(Y, Yp)]),

        }


        class AnelCFA:

            def __init__(self):

                self.nomes, self.X, self.Xp = sis.nomes, Y, Yp

                self.init, self.error = "system", "error"

                self.locais = ["system", "anel", "error"]

                self.programa = f"anel com testemunho, N={sis.N} (booleanos como 0/1)"

                self.ramos = ramos


            def linha(self, f):

                return z3.substitute(f, *zip(self.X, self.Xp))


            def entradas(self, l):

                return [(a, t) for (a, b), t in self.ramos.items() if b == l]


        return AnelCFA()


    def para_bool(f, sis):

        """Fórmula sobre os inteiros 0/1 (y_i) -> fórmula booleana (x_i). Cada átomo `y op c` vira um literal;

        qualquer outro átomo é traduzido por y := If(x, 1, 0), que é sempre semanticamente correto."""

        mapa = {z3.Int(n).get_id(): x for n, x in zip(sis.nomes, sis.X)}

        ops = {z3.Z3_OP_LE: lambda a, b: a <= b, z3.Z3_OP_GE: lambda a, b: a >= b,

               z3.Z3_OP_LT: lambda a, b: a < b, z3.Z3_OP_GT: lambda a, b: a > b,

               z3.Z3_OP_EQ: lambda a, b: a == b, z3.Z3_OP_DISTINCT: lambda a, b: a != b}


        def tr(g):

            if z3.is_true(g) or z3.is_false(g):

                return g

            k = g.decl().kind() if z3.is_app(g) else None

            if k in (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_NOT, z3.Z3_OP_IMPLIES):

                return g.decl()(*[tr(a) for a in g.children()])

            if k in ops and g.num_args() == 2:

                a, b = g.arg(0), g.arg(1)

                permitidos, x = None, None

                if a.get_id() in mapa and z3.is_int_value(b):

                    x, c = mapa[a.get_id()], b.as_long()

                    permitidos = [v for v in (0, 1) if ops[k](v, c)]

                elif b.get_id() in mapa and z3.is_int_value(a):

                    x, c = mapa[b.get_id()], a.as_long()

                    permitidos = [v for v in (0, 1) if ops[k](c, v)]

                if permitidos is not None:

                    if len(permitidos) == 2:

                        return z3.BoolVal(True)

                    if not permitidos:

                        return z3.BoolVal(False)

                    return x if permitidos == [1] else z3.Not(x)

            return z3.substitute(g, *[(z3.Int(n), z3.If(x, 1, 0)) for n, x in zip(sis.nomes, sis.X)])


        return z3.simplify(tr(f))

    return anel_para_cfa, para_bool


@app.cell
def _(PDR_prof):
    class PrazoEsgotado(Exception):

        pass


    class PDRComPrazo(PDR_prof):

        """O PDR do professor, sem nenhuma linha alterada. Só acrescenta uma verificação de prazo antes de cada

        consulta SMT; o resto (frames, bloqueio, MBP, generalização, propagação) é herdado."""


        def __init__(self, S, prazo_s, **opcoes):

            super().__init__(S, **opcoes)

            self.prazo = time.perf_counter() + prazo_s


        def tem_predecessor(self, cubo, l, i):

            if time.perf_counter() > self.prazo:

                raise PrazoEsgotado

            return super().tem_predecessor(cubo, l, i)

    return PDRComPrazo, PrazoEsgotado


@app.function
def spacer_com_estatisticas(S, timeout_ms):

    """As mesmas CHC's que o `spacer` do professor, mas devolvendo também a profundidade do Spacer

    (o do professor não expõe estatísticas). Devolve (resultado como texto, invariantes por local, profundidade)."""

    P = {l: z3.Function("P_" + l, *[z3.IntSort()] * len(S.X), z3.BoolSort()) for l in S.locais}

    s = z3.SolverFor("HORN")

    s.set("timeout", timeout_ms)

    s.add(z3.ForAll(S.X, P[S.init](*S.X)))

    for (a, b), tau in S.ramos.items():

        s.add(z3.ForAll(S.X + S.Xp, z3.Implies(z3.And(P[a](*S.X), tau), P[b](*S.Xp))))

    s.add(z3.ForAll(S.X, z3.Implies(P[S.error](*S.X), False)))

    r = s.check()

    inv = None

    if r == z3.sat:

        m = s.model()

        inv = {l: z3.simplify(m.eval(P[l](*S.X))) for l in S.locais}

    try:

        prof = s.statistics().get_key_value("SPACER max depth")

    except Exception:

        prof = "n/d"

    return str(r), inv, prof


@app.cell
def _():
    mo.md(r"""
    ### 3.2 Interpolantes e invariantes (interpolantes via CHC's)

    > **Limitação.** O código da 1.ª parte do trabalho não foi fornecido. Isto é uma **decisão minha**: o algoritmo
    > de McMillan com cada interpolante calculado como solução de CHC's. Se o da 1.ª parte for diferente, adapte
    > `imc`. **Não é o PDR**: não há frames nem bloqueio de cubos. Trabalha diretamente sobre o SFOTS booleano.

    Para $k = 1, 2, \dots$ e $R = \mathit{Init}$: $A = R(s_0) \wedge T(s_0,s_1)$ e
    $B = \bigwedge_{j=1}^{k-1}(T \vee \mathrm{id})(s_j,s_{j+1}) \wedge \bigvee_{j=1}^{k}\mathit{Erro}(s_j)$.

    * $A \wedge B$ `sat` com $R=\mathit{Init}$: **erro real** (traço validado); com $R \ne \mathit{Init}$: espúrio, $k$+1.
    * `unsat`: o interpolante $I(s_1)$ é a solução das CHC's $A \to \mathit{Itp}(s_1)$ e
      $\mathit{Itp}(s_1) \wedge B \to \mathtt{False}$ (resolvidas pelo Spacer).
    * $I \Rightarrow R$: $R$ é invariante indutivo. Senão $R := R \vee I$.
    """)
    return


@app.cell
def _(resolver, resolver_m):
    def interpolante_chc(A, B, vars_A, vars_B, comuns, timeout_ms):

        """I(comuns) com A → I e I ∧ B → False, como modelo de duas CHC's (Spacer)."""

        I = z3.Function("Itp", *[z3.BoolSort()] * len(comuns), z3.BoolSort())

        s = z3.SolverFor("HORN")

        s.set("timeout", timeout_ms)

        s.add(z3.ForAll(vars_A, z3.Implies(A, I(*comuns))))

        s.add(z3.ForAll(vars_B, z3.Implies(z3.And(I(*comuns), B), False)))

        if s.check() != z3.sat:

            return None

        return z3.simplify(s.model().eval(I(*comuns)))


    def imc(sis, k_max=12, prazo_s=60):

        t0 = time.perf_counter()


        def resto_ms():

            return int(max(1, (prazo_s - (time.perf_counter() - t0)) * 1000))


        def final(resultado, k, it, inv=None, traco=None):

            return {"resultado": resultado, "inv": inv, "iter": it, "k": k, "traco": traco}


        it = 0

        r0, m0 = resolver_m(sis.init, sis.erro, timeout_ms=resto_ms())

        if r0 == z3.sat:

            return final("inseguro", 0, 0, traco=[sis.valores(m0)])

        if r0 != z3.unsat:

            return final("desconhecido", 0, 0)

        for k in range(1, k_max + 1):

            S = [sis.estado_novo(f"i{k}_{j}") for j in range(k + 1)]

            priv_B = [v for est in S[2:] for v in est]

            B = z3.And([z3.Or(sis.em(sis.T, S[j], S[j + 1]), z3.And([x == y for x, y in zip(S[j], S[j + 1])]))

                        for j in range(1, k)]

                       + [z3.Or([sis.em(sis.erro, S[j]) for j in range(1, k + 1)])])

            R, it_k = sis.init, 0

            while True:

                if time.perf_counter() - t0 > prazo_s:

                    return final("desconhecido", k, it)

                A = z3.And(sis.em(R, S[0]), sis.em(sis.T, S[0], S[1]))

                r, m = resolver_m(A, B, timeout_ms=resto_ms())

                if r == z3.unknown:

                    return final("desconhecido", k, it)

                if r == z3.sat:

                    if it_k == 0:                      # R = Init: erro real

                        vs = [sis.valores(m, S[j]) for j in range(k + 1)]

                        fim = next(j for j in range(1, k + 1) if sis.avaliar(sis.erro, vs[j]))

                        traco = [vs[0]]

                        for v in vs[1:fim + 1]:

                            if v != traco[-1]:         # retira passos de identidade

                                traco.append(v)

                        ok = all(sis.regras_entre(a, b) for a, b in zip(traco, traco[1:]))

                        return final("inseguro" if ok else "desconhecido", k, it, traco=traco if ok else None)

                    break                              # espúrio: aumenta k

                I = interpolante_chc(A, B, S[0] + S[1], S[1] + priv_B, S[1], resto_ms())

                it += 1

                it_k += 1

                if I is None:

                    return final("desconhecido", k, it)

                Ix = z3.substitute(I, *zip(S[1], sis.X))

                novo = resolver(Ix, z3.Not(R), timeout_ms=resto_ms())

                if novo == z3.unknown:

                    return final("desconhecido", k, it)

                if novo == z3.unsat:                   # I ⇒ R: ponto fixo

                    return final("seguro", k, it, inv=z3.simplify(R))

                R = z3.Or(R, Ix)

        return final("desconhecido", k_max, it)

    return (imc,)


@app.cell
def _(
    PDRComPrazo,
    PrazoEsgotado,
    anel_para_cfa,
    concretiza_prof,
    e_modelo,
    imc,
    para_bool,
    tamanho,
    validar_traco,
    verificar_invariante,
):
    # Os três algoritmos correm sobre o MESMO SFOTS e devolvem o mesmo formato de resultado.

    # O tempo mede só a procura (a verificação independente e a extração de traços ficam fora).


    def correr_pdr(sis, prazo_s):

        cfa = anel_para_cfa(sis)

        pdr = PDRComPrazo(cfa, prazo_s, max_N=60, max_passos=1_000_000)

        t0 = time.perf_counter()

        try:

            estado, ts = pdr.resolve()

        except PrazoEsgotado:

            estado, ts = "unknown", None

        res = {"algoritmo": "PDR", "tempo": time.perf_counter() - t0, "inv": None, "traco": None,

               "e_modelo": None, "iter": f"{pdr.N} frames / {pdr.passos} obrigações",

               "resultado": {"sat": "seguro", "unsat": "inseguro"}.get(estado, "desconhecido")}

        if estado == "sat":

            res["inv"] = para_bool(ts["anel"], sis)

            res["e_modelo"] = e_modelo(cfa, ts)

        if estado == "unsat":

            conc = concretiza_prof(cfa, ts)

            if conc is not None:

                res["traco"] = [{n: bool(e[n]) for n in sis.nomes} for e in conc if e["local"] == "anel"]

        return res


    def correr_imc(sis, prazo_s):

        t0 = time.perf_counter()

        r = imc(sis, prazo_s=prazo_s)

        return {"algoritmo": "Interpolantes (CHC)", "tempo": time.perf_counter() - t0, "inv": r["inv"],

                "traco": r["traco"], "resultado": r["resultado"], "e_modelo": None,

                "iter": f"{r['iter']} interpolantes (k={r['k']})"}


    def correr_spacer(sis, prazo_s):

        cfa = anel_para_cfa(sis)

        t0 = time.perf_counter()

        r, inv_d, prof = spacer_com_estatisticas(cfa, int(prazo_s * 1000))

        res = {"algoritmo": "Spacer", "tempo": time.perf_counter() - t0, "inv": None, "traco": None,

               "e_modelo": None, "iter": f"profundidade {prof}",

               "resultado": {"sat": "seguro", "unsat": "inseguro"}.get(r, "desconhecido")}

        if r == "sat":

            res["inv"] = para_bool(inv_d["anel"], sis)

            res["e_modelo"] = e_modelo(cfa, inv_d)

        return res


    def avaliar(sis, res, prazo_s):

        """Verificação independente: invariante (3 consultas sobre o SFOTS) ou traço (passo a passo)."""

        v = verificar_invariante(sis, res["inv"], int(prazo_s * 1000)) if res["inv"] is not None else None

        nos, conj = tamanho(res["inv"]) if res["inv"] is not None else (None, None)

        passos = len(res["traco"]) - 1 if res["traco"] else None

        return {"v": v, "nos": nos, "conj": conj, "passos": passos,

                "traco_ok": validar_traco(sis, res["traco"]) if res["traco"] else None}


    def linha(N, res, av):

        v, em = av["v"], res["e_modelo"]

        return {"N": N, "algoritmo": res["algoritmo"], "resultado": res["resultado"],

                "tempo (s)": round(res["tempo"], 3), "iterações": res["iter"],

                "invariante: nós": av["nos"], "invariante: conjuntos": av["conj"],

                "invariante verificado (SFOTS)": "—" if v is None else ("sim" if v["ok"] else "NÃO"),

                "e_modelo (CFA do professor)": "—" if em is None else ("sim" if em else "NÃO"),

                "traço (passos)": "—" if av["passos"] is None else

                f"{av['passos']} ({'válido' if av['traco_ok'] else 'INVÁLIDO'})"}


    ALGORITMOS = (correr_pdr, correr_imc, correr_spacer)
    return ALGORITMOS, avaliar, linha


@app.cell
def _(ALGORITMOS, prazo_ui, sist):
    res_seguro = [f(sist, prazo_ui.value) for f in ALGORITMOS]
    return (res_seguro,)


@app.cell
def _(avaliar, linha, prazo_ui, res_seguro, sist):
    _avs = [avaliar(sist, r, prazo_ui.value) for r in res_seguro]

    _inv = [mo.accordion({

        r["algoritmo"] + " — invariante extraído (verificação no SFOTS: Init⇒Inv `" + str(a["v"]["inicial"])

        + "`, Inv∧T⇒Inv' `" + str(a["v"]["preservado"]) + "`, Inv⇒¬Erro `" + str(a["v"]["seguro"]) + "`)":

        mo.md("```\n" + str(z3.simplify(r["inv"])) + "\n```")})

        for r, a in zip(res_seguro, _avs) if r["inv"] is not None]

    mo.vstack([

        mo.md("### 3.3 Sistema original, N = " + str(sist.N) + " (esperado: `seguro`)\n\n"

              "Cada invariante é verificado **sobre o SFOTS** com três consultas (`unsat` = condição provada); "

              "no PDR e no Spacer verifica-se também com o `e_modelo` do professor sobre o CFA. "

              "`desconhecido` = limite esgotado; nunca é prova."),

        mo.ui.table([linha(sist.N, r, a) for r, a in zip(res_seguro, _avs)], selection=None),

    ] + _inv)
    return


@app.cell
def _():
    mo.md(r"""
    ## 4. Variante com regeneração do testemunho

    `regenerar(i)`: um processo **à espera e sem testemunho** passa a tê-lo ($t_i'$); o resto fica igual.
    O testemunho existente não é retirado a ninguém, por isso pode passar a haver dois.
    """)
    return


@app.cell
def _(TIMEOUT_MS):
    def bmc(sis, kmax, timeout_ms=TIMEOUT_MS):

        """Menor k <= kmax com um traço de k passos até ao erro: (k, estados) ou (None, None)."""

        S = [sis.estado_novo("b0")]

        s = z3.Solver()

        s.set(timeout=timeout_ms)

        s.add(sis.em(sis.init, S[0]))

        for k in range(kmax + 1):

            if k > 0:

                S.append(sis.estado_novo(f"b{k}"))

                s.add(sis.em(sis.T, S[k - 1], S[k]))

            s.push()

            s.add(sis.em(sis.erro, S[k]))

            r = s.check()

            if r == z3.sat:

                m = s.model()

                return k, [sis.valores(m, S[i]) for i in range(k + 1)]

            s.pop()

            if r == z3.unknown:

                break

        return None, None

    return (bmc,)


@app.cell
def _(bmc, descrever_traco, prazo_ui, sist_var, validar_traco):
    _k, _tr = bmc(sist_var, 15, prazo_ui.value * 1000)

    if _tr is None:

        _out = mo.md("### 4.1 BMC\n\nNenhum erro encontrado até ao limite (sem traço a mostrar).")

    else:

        _etiquetas = [sist_var.regras_entre(a, b)[0] for a, b in zip(_tr, _tr[1:])]

        _dois = next((i for i, v in enumerate(_tr) if sum(v[f"t{p}"] for p in range(sist_var.N)) != 1), None)

        _fim = [f"P{p}" for p in range(sist_var.N) if _tr[-1][f"c{p}"]]

        _out = mo.md(

            "### 4.1 BMC sobre a variante (N = " + str(sist_var.N) + ")\n\n"

            "Menor traço até ao erro: **" + str(_k) + " passos**; traço validado passo a passo: **"

            + ("sim" if validar_traco(sist_var, _tr) else "NÃO") + "**.\n\n"

            "```\n" + descrever_traco(sist_var, _tr) + "\n```\n\n"

            "Regras executadas: " + ", ".join(f"`{e}`" for e in _etiquetas) + ". "

            + ("No estado " + str(_dois) + " passa a haver mais de um testemunho (criado por `"

               + _etiquetas[_dois - 1] + "`). " if _dois else "")

            + "No fim estão na secção crítica " + ", ".join(_fim) + ": a exclusão mútua é violada.")

    _out
    return


@app.cell
def _(ALGORITMOS, prazo_ui, sist_var):
    res_var = [f(sist_var, prazo_ui.value) for f in ALGORITMOS]
    return (res_var,)


@app.cell
def _(avaliar, descrever_traco, linha, prazo_ui, res_var, sist_var):
    _avs = [avaliar(sist_var, r, prazo_ui.value) for r in res_var]

    _tracos = [mo.md("**" + r["algoritmo"] + "** — traço de erro:\n\n```\n"

                     + descrever_traco(sist_var, r["traco"]) + "\n```") for r in res_var if r["traco"]]

    mo.vstack([

        mo.md("### 4.2 PDR, interpolantes e Spacer sobre a variante (esperado: `inseguro`)\n\n"

              "O resultado é o real desta execução. `desconhecido` = limite esgotado, **não** significa seguro. "

              "O Spacer só decide: o traço vem do BMC. O traço do PDR vem do caminho do contra-exemplo "

              "(`concretiza` do professor) e o dos interpolantes do caso $A \\wedge B$ `sat` com $R = \\mathit{Init}$."),

        mo.ui.table([linha(sist_var.N, r, a) for r, a in zip(res_var, _avs)], selection=None),

    ] + _tracos)
    return


@app.cell
def _():
    mo.md(r"""
    ## 5. Comparação para $N$ crescente (sistema original)

    O **mesmo** SFOTS é entregue aos três algoritmos (o PDR e o Spacer recebem a sua tradução para o mesmo CFA),
    com o mesmo tempo limite.

    * **Tempo:** `time.perf_counter()` à volta da procura (sem construir o CFA, sem verificar, sem extrair traços).
    * **Iterações:** PDR = frames / obrigações; interpolantes = interpolantes calculados e $k$ final;
      Spacer = `SPACER max depth`. **Não são grandezas equivalentes.**
    * **Dimensão do invariante** (critério único, em booleanos, após `simplify`): nós distintos da fórmula (DAG) e
      conjuntos de topo. O invariante do PDR e do Spacer é traduzido de inteiros 0/1 para booleanos antes de medir.
    * **Invariante verificado:** as três consultas sobre o SFOTS (e o `e_modelo` do professor no PDR e no Spacer).
      `—` ou `NÃO` nunca é prova.
    """)
    return


@app.cell
def _(ALGORITMOS, avaliar, linha, n_max_ui, prazo_ui):
    _linhas = []

    for _n in range(2, n_max_ui.value + 1):

        _s = SFOTS(_n)

        for _f in ALGORITMOS:

            _r = _f(_s, prazo_ui.value)

            _linhas.append(linha(_n, _r, avaliar(_s, _r, prazo_ui.value)))

    mo.vstack([mo.md("Tempo limite por execução: " + str(prazo_ui.value) + " s."),

               mo.ui.table(_linhas, selection=None, page_size=30)])
    return


@app.cell
def _():
    mo.md(r"""
    ## 6. Notas Adicionais

    **Decisões.** (1) `entrar` faz $w_i$ passar a falso; `sair` só exige $c_i$; $N \ge 2$; erro $=\bigvee_{i<j}c_i\wedge c_j$.
    (2) $k$-indução: base por BMC incremental e passo sobre $k+1$ estados arbitrários; só há prova se ambos forem `unsat`.
    (3) A inacessibilidade do contraexemplo do passo é justificada por um invariante estrutural **verificado** (não
    assumido). (4) PDR: o `pdr_lia.py` é usado **sem alterações**; os booleanos são codificados como inteiros 0/1 e
    o tempo limite vem de uma subclasse que só acrescenta uma verificação de prazo. (5) Qualquer invariante é
    verificado sobre o SFOTS booleano e qualquer traço é validado passo a passo. (6) O Spacer recebe o mesmo CFA do PDR.

    **Limitações.**
    * O algoritmo da 1.ª parte **não foi fornecido**: a secção 3.2 é uma reconstrução (McMillan com interpolantes
      via CHC's), não o original.
    * O PDR do professor é didático (MBP linear sobre inteiros, sem indução relativa) e pode esgotar o tempo para
      $N$ moderado; aparece como `desconhecido`. O `spacer` do professor não expõe estatísticas, por isso o Spacer
      corre uma cópia das mesmas CHC's que devolve a profundidade.
    * O notebook depende de `pdr_lia.py` na mesma pasta e de o executar com `pdr_lia.app.run()`.
    * O interpolante é *um* modelo das CHC's (não o mais forte nem o mais fraco), e a dimensão do invariante depende disso.
    * Os contadores de iterações não são comparáveis entre algoritmos; os tempos dependem da máquina e da versão do Z3.

    **Transparência e apoio de LLM.** Este trabalho contou com o auxílio de um modelo de linguagem (LLM) no refinamento, depuração e estruturação de cinco componentes específicas do código:
    1. **Codificação e tradução entre domínios (`anel_para_cfa` e `para_bool`):** conversão das variáveis e fórmulas booleanas do SFOTS para inteiros $0/1$ com restrição explícita de domínio e tradução inversa das expressões lineares devolvidas pelo PDR/Spacer para fórmulas proposicionais.
    2. **Controlo de tempo sem alteração do código base (`PDRComPrazo`):** criação da subclasse que herda de `PDR` (`pdr_lia.py`) e interceta `tem_predecessor` para impor o prazo limite e sinalizar `desconhecido` por exceção sem modificar o ficheiro do docente.
    3. **Refinamento com interpolantes via CHC's (`interpolante_chc` e `imc`):** formulação das cláusulas de Horn ($A \to \mathit{Itp}$ e $\mathit{Itp} \wedge B \to \mathtt{False}$) sobre variáveis desdobradas, extração do modelo do interpolante e distinção entre erros reais ($R = \mathit{Init}$) e contraexemplos espúrios.
    4. **Verificação por $k$-indução e análise de inacessibilidade (`k_inducao` e `inv_estrutural`):** separação entre caso base incremental e passo indutivo sobre $k+1$ estados arbitrários, bem como a verificação independente do invariante estrutural que justifica a não-acessibilidade do contraexemplo.
    5. **Métricas de dimensão e validação de traços (`tamanho`, `regras_entre` e `validar_traco`):** contagem de nós distintos da fórmula em formato DAG após simplificação e validação passo a passo das transições concretas em cada contraexemplo.

    **Registo da conversa com o LLM:** https://share.gemini.google/5DFDO4vNoqNs
    """)
    return


@app.cell
def _():
    return


if __name__ == "__main__":
    app.run()
