# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium")

with app.setup:
    import math
    import time
    import marimo as mo
    import z3


# ==============================================================================
# SECÇÃO 0: Parâmetros e Programa Executável em Python
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 3 — Exercício 2: Raiz Quadrada Inteira

    ## Secção 0: Contexto, Parâmetros e Semântica Executável

    Pretende-se verificar formalmente, com recurso a **CFAs** (*Control Flow Automata*),
    **CHCs** (*Constrained Horn Clauses*) e ao motor **Spacer** do Z3, o programa que calcula
    a raiz quadrada inteira $\lfloor \sqrt{n} \rfloor$ usando apenas adições:

    ```python
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t          # usa o t JÁ atualizado, logo s' = s + t + 2
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    ### Modelo de Dados e Convenções
    - As variáveis $(n, r, s, t)$ são inteiros **sem sinal de $w$ bits** ($w$ par), com valores em $[0, L]$, onde $L = 2^w - 1$.
    - Considera-se **estado de erro (`error`)** o *overflow* na soma $s + t$ (com $t$ já atualizado), isto é, quando $s + t + 2 > L$.
    - Seguimos a convenção dos notebooks de referência da disciplina (`chc_multiplicacao_overflow_a_priori.py` e `chc_multiplicacao_bv6.py`):
      o *overflow* é testado **a priori** no local `do` antes de entrar no corpo do ciclo (`corpo`), garantindo que nenhuma variável excede $L$ durante a execução normal.

    Nesta secção definimos os parâmetros base e a função executável `executar_raiz(n, w)`, que reproduz fielmente a semântica do programa e devolve o estado final (`stop` ou `error`), o valor de `r` e o traço de execução.
    """)
    return


@app.cell
def _():
    # Parâmetros de exemplo (w par, B limite superior exclusivo, tipo "BitVec" ou "Int")
    W_DEMO = 4
    B_DEMO = 9
    TIPO_DEMO = "BitVec"

    def executar_raiz(n: int, w: int) -> tuple[str, int, list[dict]]:
        """
        Executa o programa em Python com inteiros sem sinal de w bits (L = 2^w - 1),
        testando o overflow a priori antes de atualizar (r, s, t).
        Devolve (estado_final, r, traco_estados).
        """
        assert w >= 2 and w % 2 == 0, "w deve ser par e >= 2"
        L = (1 << w) - 1
        assert 0 <= n <= L, f"n={n} fora do intervalo [0, {L}]"

        r, s, t = 0, 1, 1
        traco = [
            {"local": "system", "n": n, "r": 0, "s": 0, "t": 0},
            {"local": "do", "n": n, "r": r, "s": s, "t": t},
        ]

        while s <= n:
            # Teste de overflow a priori: o próximo s será s + (t + 2)
            if s + t + 2 > L:
                traco.append({"local": "error", "n": n, "r": r, "s": s, "t": t})
                return "error", r, traco

            traco.append({"local": "corpo", "n": n, "r": r, "s": s, "t": t})
            r = r + 1
            t = t + 2
            s = s + t  # usa o t já atualizado
            traco.append({"local": "do", "n": n, "r": r, "s": s, "t": t})

        traco.append({"local": "stop", "n": n, "r": r, "s": s, "t": t})
        return "stop", r, traco

    ex_ok = executar_raiz(8, W_DEMO)
    ex_err = executar_raiz(9, W_DEMO)
    return B_DEMO, TIPO_DEMO, W_DEMO, ex_err, ex_ok, executar_raiz


@app.cell(hide_code=True)
def _(W_DEMO, ex_err, ex_ok):
    mo.md(rf"""
    ### Interpretação da Secção 0

    O código executou `executar_raiz(n, w={W_DEMO})` (onde $L = 2^{W_DEMO} - 1 = {(1 << W_DEMO) - 1}$) para dois casos fronteira:
    - **$n = 8$:** termina em **`{ex_ok[0]}`** com $r = {ex_ok[1]}$ (correto, pois $2^2 = 4 \le 8 < 9 = 3^2$).
    - **$n = 9$:** termina em **`{ex_err[0]}`**. No local `do` com $(r, s, t) = (2, 9, 5)$, a guarda $s \le n$ ($9 \le 9$) é verdadeira, mas o passo seguinte calcularia $s' = 9 + (5 + 2) = 16 > 15$, pelo que o teste *a priori* desvia o controlo diretamente para `error`.

    Isto confirma que, para $w = 4$, o valor $n = 8$ é seguro e $n = 9$ é o primeiro valor que provoca *overflow*.
    """)
    return


# ==============================================================================
# SECÇÃO 1 (R1): CFA, Transformador wp(l, Q), Tabela e Diagrama
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 1 (R1): CFA e Transformador *Weakest Pre-condition* $\mathsf{wp}_\ell(Q)$

    ### Escolha dos Locais e Estrutura do CFA
    Seguindo o estilo dos notebooks de referência, definimos as constantes globais `NAMES`, `LOCS` e `EDGES` e a função `cfa(w, B, tipo)`:
    - **Variáveis (`NAMES`):** `["n", "r", "s", "t"]`.
    - **Locais (`LOCS`):** `["system", "do", "corpo", "stop", "error"]`.
      - `system`: estado inicial que faz `havoc(n)` (mantém $r, s, t$ iguais e permite qualquer $n$).
      - `do`: cabeça do ciclo (identidade nas variáveis), onde se decide sair para `stop`, avançar para `corpo` ou desviar para `error`.
      - `corpo`: corpo do ciclo, que executa atomicamente $(r', t', s') = (r+1, t+2, s+t+2)$ e regressa a `do`. Separar `do` e `corpo` replica a estrutura `do` / `even` / `odd` do professor e permite testar o *overflow* **a priori** em `do`.
      - `stop` e `error`: locais terminais (identidade).
    - **Ramos (`EDGES`):** `(system, do)`, `(do, corpo)`, `(corpo, do)`, `(do, stop)`, `(do, error)`.

    ### Codificação do *Overflow* em `BitVec` (Teste *a priori* vs Alternativas)
    Em `BitVec`, representamos as variáveis `(n, r, s, t)` com a largura exata do programa (**$w$ bits sem sinal**), tal como em `chc_multiplicacao_bv6.py`, em vez de alargar todas as variáveis ou recorrer a `BVAddNoOverflow`:
    - **Porquê teste *a priori* com `ZeroExt`?**
      1. Alargar todas as variáveis do estado para $2w+2$ bits multiplicaria o tamanho do espaço de estados ($2^{4(2w+2)}$ vs $2^{4w}$), degradando o desempenho do Spacer.
      2. `BVAddNoOverflow` apenas protege uma adição de cada vez e não resolve o problema da multiplicação $(r+1)^2$ na pós-condição $\varphi$.
      3. Com o teste *a priori* em `do`, estendemos apenas localmente `s` e `t` com `ZeroExt(2, ...)` para **$w + 2$ bits** para avaliar $s + t + 2 \le L$ sem *wrap-around* (já que $s, t \le 2^w - 1 \implies s + t + 2 \le 2^{w+1} < 2^{w+2}$). Como só entramos em `corpo` quando $s + t + 2 \le L$, nenhuma variável em `corpo` dá a volta em $w$ bits.
      4. Na pré-condição $n < B$, comparamos também em $w + 2$ bits para aceitar qualquer $B$ (mesmo $B = 2^w$).
      5. Na pós-condição $\varphi \equiv r^2 \le n < (r+1)^2$, estendemos `n` e `r` com `ZeroExt(w + 2, ...)` para **$2w + 2$ bits** (pois $(2^w)^2 = 2^{2w} < 2^{2w+2}$), garantindo que $(r+1)^2$ nunca dá a volta.

    ### Transformador $\mathsf{wp}_\ell(Q)$
    Para cada local não terminal $\ell$ e dicionário de predicados $Q$ (indexado por local), definimos:
    $$\mathsf{wp}_\ell(Q)(X) \;\equiv\; \forall X'.\; \mathsf{T}_\ell(X, X') \implies \bigwedge_{(\ell, m) \in \mathsf{EDGES}} \bigl(\mathsf{sw}_{\ell,m}(X') \implies Q_m(X')\bigr)$$

    Esta expressão liga-se diretamente às CHCs orientadas às pré-condições: exigir $P_\ell(X) \implies \mathsf{wp}_\ell(Q)(X)$ com $Q = P$ decompõe-se exatamente nas cláusulas por ramo $\mathsf{T}_\ell(X, X') \land \mathsf{sw}_{\ell,m}(X') \land P_\ell(X) \implies P_m(X')$.
    """)
    return


@app.cell
def _():
    NAMES = ["n", "r", "s", "t"]
    LOCS = ["system", "do", "corpo", "stop", "error"]
    EDGES = [
        ("system", "do"),
        ("do", "corpo"),
        ("corpo", "do"),
        ("do", "stop"),
        ("do", "error"),
    ]

    def cfa(w: int, B: int, tipo: str = "BitVec") -> dict:
        """
        Constrói o CFA parametrizado por w (par), B e tipo ('BitVec' ou 'Int').
        Devolve dicionário no formato de referência da disciplina.
        """
        assert w >= 2 and w % 2 == 0, "w deve ser par e >= 2"
        assert tipo in ("BitVec", "Int"), "tipo deve ser 'BitVec' ou 'Int'"

        L = (1 << w) - 1

        if tipo == "BitVec":
            sort = z3.BitVecSort(w)
            X = {nm: z3.BitVec(nm, w) for nm in NAMES}
            Xp = {nm: z3.BitVec(nm + "'", w) for nm in NAMES}
            c0, c1, c2 = z3.BitVecVal(0, w), z3.BitVecVal(1, w), z3.BitVecVal(2, w)
        else:
            sort = z3.IntSort()
            X = {nm: z3.Int(nm) for nm in NAMES}
            Xp = {nm: z3.Int(nm + "'") for nm in NAMES}
            c0, c1, c2 = z3.IntVal(0), z3.IntVal(1), z3.IntVal(2)

        def same(*vs):
            return z3.And([Xp[v] == X[v] for v in vs])

        # Relação de transição T_l(X, X') por local
        T = {
            "system": same("r", "s", "t"),  # havoc(n)
            "do": same(*NAMES),
            "corpo": z3.And(
                Xp["n"] == X["n"],
                Xp["r"] == X["r"] + c1,
                Xp["t"] == X["t"] + c2,
                Xp["s"] == X["s"] + X["t"] + c2,  # usa t já atualizado
            ),
            "stop": same(*NAMES),
            "error": same(*NAMES),
        }

        def sw(e: tuple[str, str], S: dict):
            """Guarda do ramo e=(l, m), avaliada no estado S (X ou Xp)."""
            if tipo == "BitVec":
                # Extensão para w+2 bits para evitar wrap-around em s+t+2 e na comparação com B
                n_e = z3.ZeroExt(2, S["n"])
                s_e = z3.ZeroExt(2, S["s"])
                t_e = z3.ZeroExt(2, S["t"])
                L_e = z3.BitVecVal(L, w + 2)
                B_e = z3.BitVecVal(B, w + 2)
                c2_e = z3.BitVecVal(2, w + 2)

                cond_init = z3.And(
                    S["r"] == c0,
                    S["s"] == c1,
                    S["t"] == c1,
                    z3.ULT(n_e, B_e),
                )
                s_le_n = z3.ULE(S["s"], S["n"])
                s_gt_n = z3.UGT(S["s"], S["n"])
                ovf = z3.UGT(s_e + t_e + c2_e, L_e)
            else:
                cond_init = z3.And(
                    S["r"] == 0,
                    S["s"] == 1,
                    S["t"] == 1,
                    S["n"] >= 0,
                    S["n"] < B,
                    S["n"] <= L,
                )
                s_le_n = S["s"] <= S["n"]
                s_gt_n = S["s"] > S["n"]
                ovf = S["s"] + S["t"] + 2 > L

            guardas = {
                ("system", "do"): cond_init,
                ("do", "corpo"): z3.And(s_le_n, z3.Not(ovf)),
                ("do", "error"): z3.And(s_le_n, ovf),
                ("corpo", "do"): z3.BoolVal(True),
                ("do", "stop"): s_gt_n,
            }
            return guardas[e]

        def phi(S: dict):
            """Pós-condição r^2 <= n < (r+1)^2 sem overflow na avaliação do quadrado."""
            if tipo == "BitVec":
                # Extensão para 2w+2 bits: (2^w)^2 = 2^(2w) < 2^(2w+2)
                n_l = z3.ZeroExt(w + 2, S["n"])
                r_l = z3.ZeroExt(w + 2, S["r"])
                rp1 = r_l + z3.BitVecVal(1, 2 * w + 2)
                return z3.And(z3.ULE(r_l * r_l, n_l), z3.ULT(n_l, rp1 * rp1))
            else:
                return z3.And(
                    S["r"] * S["r"] <= S["n"],
                    S["n"] < (S["r"] + 1) * (S["r"] + 1),
                )

        return dict(
            X=X,
            Xp=Xp,
            T=T,
            sw=sw,
            phi=phi,
            LOCS=LOCS,
            EDGES=EDGES,
            NAMES=NAMES,
            w=w,
            B=B,
            L=L,
            tipo=tipo,
            sort=sort,
        )

    def wp(l: str, Q: dict, M: dict):
        """
        Transformador weakest pre-condition para o local l:
        wp(l, Q) = ForAll X'. T_l(X, X') => And_{(l,m) in EDGES} (sw_{l,m}(X') => Q[m](X'))
        """
        Vp = [M["Xp"][nm] for nm in M["NAMES"]]
        saidas = [m for (orig, m) in M["EDGES"] if orig == l]
        if not saidas:
            # Locais terminais (stop, error)
            V = [M["X"][nm] for nm in M["NAMES"]]
            return Q[l](*V)
        conj = z3.And([z3.Implies(M["sw"]((l, m), M["Xp"]), Q[m](*Vp)) for m in saidas])
        return z3.ForAll(Vp, z3.Implies(M["T"][l], conj))

    M_demo = cfa(w=4, B=9, tipo="BitVec")
    return EDGES, LOCS, M_demo, NAMES, cfa, wp


@app.cell(hide_code=True)
def _(M_demo):
    mo.vstack(
        [
            mo.md(r"""
            ### Apresentação do CFA (Tabela, Diagrama e $\mathsf{wp}_\ell(Q)$)

            #### Tabela de Ramos e Guardas
            | Ramo $(\ell, \ell')$ | Guarda $\mathsf{sw}_{\ell,\ell'}(S)$ | Transição $\mathsf{T}_\ell(X, X')$ |
            | :--- | :--- | :--- |
            | `(system, do)` | $r = 0 \land s = 1 \land t = 1 \land 0 \le n < B \land n \le L$ | `havoc(n)`: $r'=r, s'=s, t'=t$ |
            | `(do, corpo)` | $s \le n \land s + t + 2 \le L$ | identidade: $X' = X$ |
            | `(corpo, do)` | $\mathtt{True}$ | $n'=n,\; r'=r+1,\; t'=t+2,\; s'=s+t+2$ |
            | `(do, stop)` | $s > n$ | identidade: $X' = X$ |
            | `(do, error)` | $s \le n \land s + t + 2 > L$ | identidade: $X' = X$ |

            #### Tabela de $\mathsf{wp}_\ell(Q)$ por Local
            | Local $\ell$ | $\mathsf{wp}_\ell(Q)(X)$ (simplificado após eliminar $X'$) |
            | :--- | :--- |
            | `system` | $\forall n'.\; (0 \le n' < B \land n' \le L \land r=0 \land s=1 \land t=1) \implies Q_{\text{do}}(n', 0, 1, 1)$ |
            | `do` | $(s \le n \land s+t+2 \le L \implies Q_{\text{corpo}}(X)) \land (s \le n \land s+t+2 > L \implies Q_{\text{error}}(X)) \land (s > n \implies Q_{\text{stop}}(X))$ |
            | `corpo` | $Q_{\text{do}}(n,\; r+1,\; s+t+2,\; t+2)$ |
            | `stop` | $Q_{\text{stop}}(X)$ (ponto terminal: exige $\varphi(X)$) |
            | `error` | $Q_{\text{error}}(X)$ (ponto terminal: exige $\bot$) |
            """),
            mo.mermaid(
                """
                flowchart TD
                    SYS(["system"]) -->|"r=0, s=1, t=1, 0 <= n < B"| DO(("do"))
                    DO -->|"s <= n e s+t+2 <= L"| CORPO["corpo: r'=r+1, t'=t+2, s'=s+t+2"]
                    CORPO -->|"True"| DO
                    DO -->|"s > n"| STOP(["stop: r^2 <= n < (r+1)^2"])
                    DO -->|"s <= n e s+t+2 > L"| ERR(["error"])
                """
            ),
            mo.md(
                f"CFA de demonstração instanciado para `w={M_demo['w']}`, `B={M_demo['B']}`, `L={M_demo['L']}`, `tipo='{M_demo['tipo']}'`."
            ),
        ]
    )
    return


# ==============================================================================
# SECÇÃO 2 (R2): Sistemas de CHCs (Pré e Pós) e Resolução com Spacer
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 2 (R2): Sistemas de CHCs e Resolução com Spacer

    Seguimos exatamente a formulação de CHCs dos notebooks de referência (`chc_multiplicacao_overflow_a_priori.py` e `chc_multiplicacao_bv6.py`):

    - **Sistema orientado às pré-condições (`chcs_pre(M)` $\equiv$ `chc_system(M, "pre")`):**
      Incógnitas $P_\ell(n, r, s, t)$ (estados alcançáveis **à entrada** de $\ell$):
      - Para cada ramo $(\ell, m) \in \mathsf{EDGES}$:
        $$\mathsf{T}_\ell(X, X') \land \mathsf{sw}_{\ell,m}(X') \land P_\ell(X) \implies P_m(X')$$
      - Iniciação: $\mathtt{True} \implies P_{\text{system}}(X)$
      - Terminais: $\neg \varphi(X) \land P_{\text{stop}}(X) \implies \mathtt{False}$ e $P_{\text{error}}(X) \implies \mathtt{False}$.

    - **Sistema orientado às pós-condições (`chcs_pos(M)` $\equiv$ `chc_system(M, "post")`):**
      Incógnitas $Q_\ell(n, r, s, t)$ (estados alcançáveis **à saída** de $\ell$):
      - Para cada ramo $(\ell, m) \in \mathsf{EDGES}$:
        $$\mathsf{T}_m(X, X') \land \mathsf{sw}_{\ell,m}(X) \land Q_\ell(X) \implies Q_m(X')$$
      - Iniciação: $\mathsf{T}_{\text{system}}(X, X') \implies Q_{\text{system}}(X')$
      - Terminais: $\neg \varphi(X) \land Q_{\text{stop}}(X) \implies \mathtt{False}$ e $Q_{\text{error}}(X) \implies \mathtt{False}$.

    ### Correspondência de Nomes
    | Nome no Enunciado | Nome no Código (Estilo do Professor) |
    | :--- | :--- |
    | `CFA` | `cfa(w, B, tipo)` (dicionário com `X`, `Xp`, `T`, `sw`, `phi`, `LOCS`, `EDGES`) |
    | `wp(l, Q)` | `wp(l, Q, M)` |
    | `chcs_pre(cfa)` | Wrapper de `chc_system(M, "pre")` |
    | `chcs_pos(cfa)` | Wrapper de `chc_system(M, "post")` |
    | `spacer(chcs, timeout)` | Resolve com `z3.SolverFor("HORN")` e ciclo de sementes (`random_seed`) |

    ### Modelo Candidato (para casos em que o Spacer devolve `unknown`)
    Tal como nos notebooks de referência, quando a aritmética é não-linear (invariante $s = (r+1)^2$ e pós-condição $r^2 \le n < (r+1)^2$), o Spacer pode devolver `unknown`. Nesses casos, fornecemos um **modelo candidato explícito** `modelo_candidato(M, abordagem)` e provamos cláusula a cláusula que `Not(substitute_funs(c, *subs))` é `unsat` num `z3.Solver()` normal.
    """)
    return


@app.cell
def _(EDGES, LOCS, NAMES):
    def chc_system(M: dict, abordagem: str):
        """
        Gera o sistema de CHCs no formato exato da disciplina.
        Devolve (R, clauses, allv, nomes).
        """
        X, Xp, T, sw, phi = M["X"], M["Xp"], M["T"], M["sw"], M["phi"]
        V = [X[nm] for nm in NAMES]
        Vp = [Xp[nm] for nm in NAMES]
        sort = M["sort"]
        pre = abordagem == "pre"
        pref = "P_" if pre else "Q_"
        R = {l: z3.Function(pref + l, *[sort] * len(NAMES), z3.BoolSort()) for l in LOCS}

        clauses, nomes = [], []
        for (l, m) in EDGES:
            if pre:
                # T_l(X, X') /\ sw_{l,m}(X') /\ P_l(X) -> P_m(X')
                clauses.append(
                    z3.Implies(z3.And(T[l], sw((l, m), Xp), R[l](*V)), R[m](*Vp))
                )
            else:
                # T_m(X, X') /\ sw_{l,m}(X) /\ Q_l(X) -> Q_m(X')
                clauses.append(
                    z3.Implies(z3.And(T[m], sw((l, m), X), R[l](*V)), R[m](*Vp))
                )
            nomes.append(f"ramo ({l},{m})")

        if pre:
            clauses.append(R["system"](*V))
        else:
            clauses.append(z3.Implies(T["system"], R["system"](*Vp)))

        clauses.append(z3.Implies(z3.And(z3.Not(phi(X)), R["stop"](*V)), False))
        clauses.append(z3.Implies(R["error"](*V), False))
        nomes += ["system", "stop: ¬φ ∧ · → False", "error: · → False"]

        return R, clauses, V + Vp, nomes

    def chcs_pre(M: dict):
        """Wrapper fino para o sistema orientado às pré-condições."""
        return chc_system(M, "pre")

    def chcs_pos(M: dict):
        """Wrapper fino para o sistema orientado às pós-condições."""
        return chc_system(M, "post")

    def spacer(chcs: tuple, timeout: int = 5_000, sementes=range(12)) -> dict:
        """
        Resolve o sistema de CHCs com z3.SolverFor('HORN') (motor Spacer),
        testando várias sementes aleatórias caso devolva unknown.
        chcs é o tuplo (R, clauses, allv, nomes) devolvido por chcs_pre/chcs_pos.
        """
        R, clauses, allv, _ = chcs
        t0 = time.perf_counter()
        res = z3.unknown
        seed_usada = 0
        solver_final = None

        for seed in sementes:
            s = z3.SolverFor("HORN")
            s.set("timeout", timeout)
            s.set("random_seed", seed)
            for c in clauses:
                s.add(z3.ForAll(allv, c))
            res = s.check()
            seed_usada = seed
            solver_final = s
            if res != z3.unknown:
                break

        dt = time.perf_counter() - t0
        modelo_por_local = None
        modelo_z3 = None
        if res == z3.sat and solver_final is not None:
            modelo_z3 = solver_final.model()
            modelo_por_local = {}
            for l, fn in R.items():
                interp = modelo_z3.get_interp(fn)
                modelo_por_local[l] = interp if interp is not None else z3.BoolVal(False)

        return dict(
            res=str(res),
            modelo=modelo_por_local,
            modelo_z3=modelo_z3,
            R=R,
            tempo=dt,
            semente=seed_usada,
        )

    def modelo_candidato(M: dict, abordagem: str) -> dict:
        """
        Interpretação explícita das variáveis de predicado para o caso seguro (B <= B_max(w)).
        Base do invariante: t = 2r + 1 /\ s = (r + 1)^2 /\ r^2 <= n /\ n < B.
        """
        X = M["X"]
        n, r, s, t = X["n"], X["r"], X["s"], X["t"]
        w, B, L = M["w"], M["B"], M["L"]
        T_val, F_val = z3.BoolVal(True), z3.BoolVal(False)

        if M["tipo"] == "BitVec":
            # Avaliar o invariante quadrático em 2w+2 bits para evitar wrap-around
            n_l = z3.ZeroExt(w + 2, n)
            r_l = z3.ZeroExt(w + 2, r)
            s_l = z3.ZeroExt(w + 2, s)
            t_l = z3.ZeroExt(w + 2, t)
            B_l = z3.BitVecVal(B, 2 * w + 2)
            c1_l = z3.BitVecVal(1, 2 * w + 2)
            c2_l = z3.BitVecVal(2, 2 * w + 2)

            base = z3.And(
                z3.ULT(n_l, B_l),
                t_l == c2_l * r_l + c1_l,
                s_l == (r_l + c1_l) * (r_l + c1_l),
                z3.ULE(r_l * r_l, n_l),
            )
            g_corpo = M["sw"](("do", "corpo"), X)
            g_stop = M["sw"](("do", "stop"), X)
        else:
            base = z3.And(
                n >= 0,
                n < B,
                n <= L,
                r >= 0,
                t == 2 * r + 1,
                s == (r + 1) * (r + 1),
                r * r <= n,
            )
            g_corpo = M["sw"](("do", "corpo"), X)
            g_stop = M["sw"](("do", "stop"), X)

        if abordagem == "pre":
            # P_l: estados à entrada de l
            return {
                "system": T_val,
                "do": base,
                "corpo": z3.And(base, g_corpo),
                "stop": z3.And(base, g_stop),
                "error": F_val,
            }
        else:
            # Q_l: estados à saída de l
            return {
                "system": T_val,
                "do": base,
                "corpo": base,
                "stop": z3.And(base, g_stop),
                "error": F_val,
            }

    def verifica_modelo(M: dict, abordagem: str, C: dict, timeout_ms: int = 30_000) -> list[dict]:
        """
        Substitui cada predicado R[l] pela sua interpretação C[l] usando z3.substitute_funs
        com z3.Var(i, sort) (exatamente como no notebook do professor) e prova que
        Not(clausula) é unsat num z3.Solver() normal.
        """
        R, clauses, _, nomes = chc_system(M, abordagem)
        V = [M["X"][nm] for nm in NAMES]
        sort = M["sort"]

        subs = []
        for l in LOCS:
            expr = C[l]
            if isinstance(expr, z3.FuncInterp):
                # Converter FuncInterp devolvido pelo Spacer em expressão com z3.Var(i, sort)
                vars_f = [z3.Var(i, sort) for i in range(len(NAMES))]
                corpo_interp = expr.else_value()
                for entry in reversed(expr.as_list()[:-1]):
                    cond = z3.And([vars_f[k] == entry[k] for k in range(len(NAMES))])
                    corpo_interp = z3.If(cond, entry[-1], corpo_interp)
                subs.append((R[l], corpo_interp))
            else:
                # Fórmula Z3 escrita sobre M["X"]
                expr_var = z3.substitute(
                    expr, *[(V[i], z3.Var(i, sort)) for i in range(len(NAMES))]
                )
                subs.append((R[l], expr_var))

        linhas = []
        for nome, c in zip(nomes, clauses):
            s = z3.Solver()
            s.set("timeout", timeout_ms)
            s.add(z3.Not(z3.substitute_funs(c, *subs)))
            t0 = time.perf_counter()
            r = s.check()
            linhas.append(
                {
                    "CHC": nome,
                    "válida": r == z3.unsat,
                    "z3": str(r),
                    "tempo (s)": round(time.perf_counter() - t0, 4),
                }
            )
        return linhas

    return chc_system, chcs_pos, chcs_pre, modelo_candidato, spacer, verifica_modelo


@app.cell
def _(cfa, chcs_pos, chcs_pre, spacer):
    # Experiência R2: testar Spacer em BitVec (w = 2, 4, 6) e Int (w = 2, 4, 6, 8) com B seguro
    def _b_seg(w):
        return ((1 << (w // 2)) - 1) ** 2

    exp_r2 = []
    for _tipo, _ws in [("BitVec", [2, 4, 6]), ("Int", [2, 4, 6, 8])]:
        for _w in _ws:
            _B = _b_seg(_w)
            _M = cfa(w=_w, B=_B, tipo=_tipo)
            _r_pre = spacer(chcs_pre(_M), timeout=4_000, sementes=range(3))
            _r_pos = spacer(chcs_pos(_M), timeout=4_000, sementes=range(3))
            exp_r2.append(
                {
                    "Domínio": _tipo,
                    "w": _w,
                    "B": _B,
                    "pre_res": _r_pre["res"],
                    "pre_tempo_s": round(_r_pre["tempo"], 3),
                    "pos_res": _r_pos["res"],
                    "pos_tempo_s": round(_r_pos["tempo"], 3),
                }
            )
    return (exp_r2,)


@app.cell(hide_code=True)
def _(exp_r2):
    _linhas = "\n".join(
        f"| `{r['Domínio']}` | {r['w']} | {r['B']} | **{r['pre_res']}** ({r['pre_tempo_s']} s) | **{r['pos_res']}** ({r['pos_tempo_s']} s) |"
        for r in exp_r2
    )
    mo.md(rf"""
    ### Interpretação e Limites da Secção 2 (R2)

    | Domínio | $w$ | $B = B_{{\max}}(w)$ | `chcs_pre` (Resultado / Tempo) | `chcs_pos` (Resultado / Tempo) |
    | :--- | :---: | :---: | :---: | :---: |
    {_linhas}

    **O que observamos e porquê:**
    1. **Não-linearidade em `Int`:** A pós-condição $\varphi \equiv r^2 \le n < (r+1)^2$ e o invariante necessário $s = (r+1)^2$ envolvem multiplicação de variáveis (aritmética não-linear — NIA). Como o motor Spacer usa interpolação essencialmente linear (LIA), mesmo para $w = 2$ não consegue sintetizar o invariante quadrático e devolve **`unknown`** (atingindo o *timeout*).
    2. **Custo combinatório em `BitVec`:** Em vetores de bits, o espaço de estados é finito e o problema é decidível, pelo que o Spacer resolve rapidamente para $w = 2$ e $w = 4$. Contudo, a multiplicação $r \cdot r$ na pós-condição (em $2w + 2$ bits) gera circuitos quadráticos em $w$, fazendo o tempo crescer rapidamente e levando a **`unknown`** a partir de $w = 6$.
    3. **Solução (estilo do professor):** Quando o Spacer devolve `unknown` num caso seguro, provamos a existência de modelo verificando explicitamente `modelo_candidato(M, abordagem)` cláusula a cláusula (ver Secções 3 e 5).
    """)
    return


# ==============================================================================
# SECÇÃO 3 (R3): Limite B_max(w), Segurança, Insegurança e Contra-Exemplo BMC
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 3 (R3): Determinação de $B_{\max}(w)$, Segurança e Insegurança

    ### Dedução Matemática de $B_{\max}(w)$
    Seja $w$ par e $m = 2^{w/2}$, logo $2^w = m^2$ e $L = 2^w - 1 = m^2 - 1$.

    No local `do`, o invariante do ciclo mantém, após $r \ge 0$ iterações:
    $$t = 2r + 1, \qquad s = (r + 1)^2, \qquad r^2 \le n$$

    Quando a guarda do ciclo $s \le n$ é satisfeita, o próximo valor de $s$ será:
    $$s' = s + (t + 2) = (r + 1)^2 + (2r + 3) = (r + 2)^2$$

    Ocorre **overflow** sse:
    $$s' > L \iff (r + 2)^2 \ge 2^w = m^2 \iff r + 2 \ge m \iff r \ge m - 2$$

    - **Segurança para $B = B_{\max}(w) = (m - 1)^2$:**
      Se $0 \le n < (m - 1)^2$, então sempre que o programa entra no ciclo temos $s = (r+1)^2 \le n < (m-1)^2$, donde $r + 1 < m - 1 \iff r + 2 \le m - 1$. Portanto:
      $$s' = (r + 2)^2 \le (m - 1)^2 \le m^2 - 1 = L \quad (\text{pois } 2m \ge 2 \text{ para } w \ge 2)$$
      Logo a guarda de `(do, error)` nunca se verifica e `error` é inacessível.

    - **Insegurança para $B = B_{\max}(w) + 1 = (m - 1)^2 + 1$:**
      O valor $n = (m - 1)^2$ passa a ser admissível. O ciclo executa $m - 2$ iterações seguras até atingir `do` com $r = m - 2$ e $s = (m - 1)^2 = n$. Como $s \le n$ é verdadeiro e $s' = m^2 > L$, o controlo segue o ramo `(do, error)`.

    Assim:
    $$B_{\max}(w) = \bigl(2^{w/2} - 1\bigr)^2$$

    ### Contra-exemplo por BMC sobre o CFA
    Seguindo exatamente o notebook do professor, implementamos `contraexemplo(M, max_passos)` por *Bounded Model Checking* (BMC) sobre `EDGES`, `T` e `sw`.
    Como cada iteração gasta **2 passos** (`do -> corpo -> do`), atingir `error` com $n = (m - 1)^2$ exige exatamente $2(m - 1) = 2(2^{w/2} - 1)$ passos. Por isso, ajustamos `max_passos` dinamicamente para `max(40, 2 * (1 << (w // 2)) + 4)`.

    > **Nota importante sobre `B_max(w) + 1`:** quando o Spacer devolve `unknown` devido à não-linearidade de $\varphi$, a existência de um traço válido obtido por BMC que termina em `error` constitui uma **prova construtiva de que não existe modelo** (logo o sistema é inseguro).
    """)
    return


@app.cell
def _(EDGES, LOCS, NAMES, cfa, chcs_pos, chcs_pre, modelo_candidato, spacer, verifica_modelo):
    def B_max(w: int) -> int:
        """Maior limite exclusivo B para o qual 0 <= n < B nunca provoca overflow em w bits."""
        assert w >= 2 and w % 2 == 0, "w deve ser par e >= 2"
        m = 1 << (w // 2)
        return (m - 1) ** 2

    def contraexemplo(M: dict, max_passos: int | None = None) -> dict | None:
        """
        BMC sobre o CFA (no estilo exato do professor): procura uma execução que chegue
        a `error` ou a `stop` com ¬φ.
        """
        w = M["w"]
        if max_passos is None:
            max_passos = max(40, 2 * (1 << (w // 2)) + 4)

        locs = list(LOCS)
        cod = {l: i for i, l in enumerate(locs)}

        def mk_var(nm, d):
            return z3.BitVec(f"{nm}_{d}", w) if M["tipo"] == "BitVec" else z3.Int(f"{nm}_{d}")

        def sub(f, A, B_st):
            return z3.substitute(
                f,
                *[(M["X"][nm], A[nm]) for nm in NAMES],
                *[(M["Xp"][nm], B_st[nm]) for nm in NAMES],
            )

        St = [{nm: mk_var(nm, 0) for nm in NAMES}]
        pc = [z3.Int("pc_0")]
        s = z3.Solver()
        s.add(pc[0] == cod["system"])

        for d in range(1, max_passos + 1):
            St.append({nm: mk_var(nm, d) for nm in NAMES})
            pc.append(z3.Int(f"pc_{d}"))
            s.add(
                z3.Or(
                    [
                        z3.And(
                            pc[d - 1] == cod[l],
                            pc[d] == cod[m],
                            sub(M["T"][l], St[d - 1], St[d]),
                            sub(M["sw"]((l, m), M["Xp"]), St[d - 1], St[d]),
                        )
                        for (l, m) in EDGES
                    ]
                )
            )
            mau = z3.Or(
                pc[d] == cod["error"],
                z3.And(
                    pc[d] == cod["stop"],
                    z3.Not(sub(M["phi"](M["X"]), St[d], St[d])),
                ),
            )
            s.push()
            s.add(mau)
            if s.check() == z3.sat:
                mdl = s.model()
                estados = [
                    {
                        "local": locs[mdl.eval(pc[i]).as_long()],
                        **{
                            nm: mdl.eval(St[i][nm], model_completion=True).as_long()
                            for nm in NAMES
                        },
                    }
                    for i in range(d + 1)
                ]
                return dict(path=[e["local"] for e in estados], estados=estados)
            s.pop()
        return None

    # Provas de segurança (B = B_max(w)) e insegurança (B = B_max(w) + 1) para w = 2, 4, 6
    provas_r3 = []
    for _w in [2, 4, 6]:
        _b = B_max(_w)

        # 1) Seguro em BitVec (Spacer + fallback/verificação de modelo candidato)
        _M_bv_seg = cfa(w=_w, B=_b, tipo="BitVec")
        _r_bv_seg = spacer(chcs_pre(_M_bv_seg), timeout=5_000, sementes=range(4))
        _cert_bv_pre = verifica_modelo(_M_bv_seg, "pre", modelo_candidato(_M_bv_seg, "pre"))
        _cert_bv_pos = verifica_modelo(_M_bv_seg, "post", modelo_candidato(_M_bv_seg, "post"))

        # 2) Seguro em Int (modelo candidato verificado para pré e pós)
        _M_int_seg = cfa(w=_w, B=_b, tipo="Int")
        _r_int_seg = spacer(chcs_pre(_M_int_seg), timeout=3_000, sementes=range(2))
        _cert_int_pre = verifica_modelo(_M_int_seg, "pre", modelo_candidato(_M_int_seg, "pre"))
        _cert_int_pos = verifica_modelo(_M_int_seg, "post", modelo_candidato(_M_int_seg, "post"))

        # 3) Inseguro em BitVec e Int com B_max(w) + 1
        _M_bv_inseg = cfa(w=_w, B=_b + 1, tipo="BitVec")
        _r_bv_inseg = spacer(chcs_pre(_M_bv_inseg), timeout=5_000, sementes=range(4))
        _cex_bv = contraexemplo(_M_bv_inseg)

        _M_int_inseg = cfa(w=_w, B=_b + 1, tipo="Int")
        _r_int_inseg = spacer(chcs_pre(_M_int_inseg), timeout=3_000, sementes=range(2))
        _cex_int = contraexemplo(_M_int_inseg)

        provas_r3.append(
            dict(
                w=_w,
                B_max=_b,
                M_bv_seg=_M_bv_seg,
                r_bv_seg=_r_bv_seg,
                cert_bv_pre=_cert_bv_pre,
                cert_bv_pos=_cert_bv_pos,
                M_int_seg=_M_int_seg,
                r_int_seg=_r_int_seg,
                cert_int_pre=_cert_int_pre,
                cert_int_pos=_cert_int_pos,
                M_bv_inseg=_M_bv_inseg,
                r_bv_inseg=_r_bv_inseg,
                cex_bv=_cex_bv,
                M_int_inseg=_M_int_inseg,
                r_int_inseg=_r_int_inseg,
                cex_int=_cex_int,
            )
        )
    return B_max, contraexemplo, provas_r3


@app.cell(hide_code=True)
def _(provas_r3):
    _rows = []
    for p in provas_r3:
        _ok_int = all(x["válida"] for x in p["cert_int_pre"]) and all(
            x["válida"] for x in p["cert_int_pos"]
        )
        _ok_bv = all(x["válida"] for x in p["cert_bv_pre"]) and all(
            x["válida"] for x in p["cert_bv_pos"]
        )
        _passos_bv = len(p["cex_bv"]["estados"]) - 1 if p["cex_bv"] else "—"
        _passos_int = len(p["cex_int"]["estados"]) - 1 if p["cex_int"] else "—"
        _rows.append(
            f"| {p['w']} | {p['B_max']} | `{p['r_bv_seg']['res']}` (cert: {_ok_bv}) | `{p['r_int_seg']['res']}` (cert: {_ok_int}) | `{p['r_bv_inseg']['res']}` (BMC: {_passos_bv} passos) | `{p['r_int_inseg']['res']}` (BMC: {_passos_int} passos) |"
        )

    _cex_w4 = provas_r3[1]["cex_bv"]  # w = 4
    _traco_txt = (
        "\n".join(
            f"  {i}. `{e['local']}`: n={e['n']}, r={e['r']}, s={e['s']}, t={e['t']}"
            for i, e in enumerate(_cex_w4["estados"])
        )
        if _cex_w4
        else "Sem contra-exemplo."
    )

    mo.md(rf"""
    ### Resultados e Interpretação da Secção 3 (R3)

    | $w$ | $B_{{\max}}(w)$ | Seguro `BitVec` | Seguro `Int` | Inseguro `BitVec` ($B_{{\max}}+1$) | Inseguro `Int` ($B_{{\max}}+1$) |
    | :---: | :---: | :---: | :---: | :---: | :---: |
    {chr(10).join(_rows)}

    **Traço concreto de contra-exemplo obtido por BMC para $w = 4$ com $B = B_{{\max}}(4) + 1 = 10$:**
    ```text
    {_traco_txt}
    ```

    - **Segurança ($B = B_{{\max}}(w)$):** Em todos os $w$ testados, o modelo candidato é validado a 100% para ambos os sistemas (`pre` e `post`), provando **simultaneamente** a inacessibilidade de `error` e a correção parcial $\varphi$ em `stop`, mesmo nos casos em que o Spacer devolve `unknown`.
    - **Insegurança ($B = B_{{\max}}(w) + 1$):** O BMC encontra sistematicamente o traço até `error` com input $n = B_{{\max}}(w)$ em exatamente $2(2^{{w/2}} - 1)$ passos. Nos casos em que o Spacer devolve `unknown` (`Int` para $w \ge 4$ e `BitVec` para $w = 6$), este traço válido no CFA prova construtivamente que não existe modelo.
    """)
    return


# ==============================================================================
# SECÇÃO 4 (R4): Prova de Terminação com Função de Ranking em CHCs
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 4 (R4): Prova de Terminação (Função de Ranking em CHCs)

    Para provar que o programa termina sempre para qualquer input seguro ($0 \le n < B_{\max}(w)$), definimos a seguinte **função de ranking** $\rho: \Sigma \to \mathbb{Z}$ no local `do`:

    $$\rho(n, r, s, t) = n - s + 1$$

    ### Por que razão $\rho$ garante a terminação?
    O conjunto $(\mathbb{N}, <)$ é uma **ordem bem-fundada** (*well-founded order*): não existe nenhuma sequência infinita estritamente decrescente de inteiros não negativos.
    Se, para todo o estado acessível no local `do` em que a guarda do ciclo $s \le n$ é verdadeira, se verificar:
    1. **Limite inferior:** $\rho(X) \ge 0$ (isto é, $\rho(X) \in \mathbb{N}$);
    2. **Decréscimo estrito por iteração (`do -> corpo -> do`):** $\rho(X') < \rho(X)$;

    então o ciclo só pode executar um número finito de iterações (no máximo $\rho(X_0) = n$ iterações, e na prática $\lfloor \sqrt{n} \rfloor + 1$).

    ### Verificação em CHCs (reaproveitando o invariante / síntese linear)
    A condição de não-negatividade decorre imediatamente da guarda $s \le n \implies n - s + 1 \ge 1 \ge 0$.
    Para o decréscimo estrito, como $s' = s + t + 2$, temos:
    $$\rho(X') - \rho(X) = (n - (s + t + 2) + 1) - (n - s + 1) = -(t + 2)$$
    que é estritamente negativo desde que $t \ge 1$ (facto garantido pelo invariante $t = 2r + 1$ com $r \ge 0$).

    Codificamos um sistema de CHCs sobre um predicado `Inv_do(n, r, s, t)` para verificar automaticamente ambas as condições de ranking com o Spacer (em aritmética linear `Int`, o Spacer sintetiza o invariante linear $t \ge 1$ instantaneamente) e confirmamos também que o nosso invariante exato da Secção 2 implica ambas as condições de ranking.
    """)
    return


@app.cell
def _(B_max, cfa, modelo_candidato):
    def verificar_terminacao_chc(w: int) -> dict:
        """
        Verifica a função de ranking rho(n, r, s, t) = n - s + 1 usando CHCs (Spacer)
        e verifica também diretamente sobre o invariante exato de `do`.
        """
        B = B_max(w)
        n, r, s, t = z3.Ints("n r s t")
        np, rp, sp, tp = z3.Ints("n' r' s' t'")

        def rho(vn, vr, vs, vt):
            return vn - vs + 1

        Inv = z3.Function(
            "Inv_do", z3.IntSort(), z3.IntSort(), z3.IntSort(), z3.IntSort(), z3.BoolSort()
        )

        # 1) Sistema de CHCs puramente linear para terminação
        s_horn = z3.SolverFor("HORN")
        s_horn.set("timeout", 5_000)

        # Iniciação em `do`
        s_horn.add(
            z3.ForAll([n], z3.Implies(z3.And(0 <= n, n < B), Inv(n, 0, 1, 1)))
        )
        # Transição de uma iteração completa: do -> corpo -> do
        trans_iter = z3.And(np == n, rp == r + 1, tp == t + 2, sp == s + t + 2)
        s_horn.add(
            z3.ForAll(
                [n, r, s, t, np, rp, sp, tp],
                z3.Implies(
                    z3.And(Inv(n, r, s, t), s <= n, trans_iter),
                    Inv(np, rp, sp, tp),
                ),
            )
        )
        # Condição 1: rho(X) >= 0 quando s <= n
        s_horn.add(
            z3.ForAll(
                [n, r, s, t],
                z3.Implies(z3.And(Inv(n, r, s, t), s <= n), rho(n, r, s, t) >= 0),
            )
        )
        # Condição 2: rho(X') < rho(X) após uma iteração
        s_horn.add(
            z3.ForAll(
                [n, r, s, t, np, rp, sp, tp],
                z3.Implies(
                    z3.And(Inv(n, r, s, t), s <= n, trans_iter),
                    rho(np, rp, sp, tp) < rho(n, r, s, t),
                ),
            )
        )

        t0 = time.perf_counter()
        res_chc = s_horn.check()
        dt_chc = time.perf_counter() - t0
        inv_spacer = (
            str(s_horn.model().get_interp(Inv))
            if res_chc == z3.sat
            else None
        )

        # 2) Verificação reaproveitando explicitamente o invariante da Secção 2
        M_int = cfa(w=w, B=B, tipo="Int")
        inv_do = modelo_candidato(M_int, "pre")["do"]
        X, Xp = M_int["X"], M_int["Xp"]
        trans_cfa = M_int["T"]["corpo"]
        g_ciclo = M_int["sw"](("do", "corpo"), X)

        s_inv = z3.Solver()
        cond_rank = z3.Implies(
            z3.And(inv_do, g_ciclo, trans_cfa),
            z3.And(
                rho(X["n"], X["r"], X["s"], X["t"]) >= 0,
                rho(Xp["n"], Xp["r"], Xp["s"], Xp["t"])
                < rho(X["n"], X["r"], X["s"], X["t"]),
            ),
        )
        s_inv.add(z3.Not(cond_rank))
        res_inv = s_inv.check()

        return dict(
            w=w,
            B=B,
            res_chc=str(res_chc),
            tempo_chc_s=round(dt_chc, 4),
            inv_spacer=inv_spacer,
            ranking_com_inv_valido=(res_inv == z3.unsat),
        )

    res_term_8 = verificar_terminacao_chc(8)
    res_term_64 = verificar_terminacao_chc(64)
    return res_term_64, res_term_8, verificar_terminacao_chc


@app.cell(hide_code=True)
def _(res_term_64, res_term_8):
    mo.md(rf"""
    ### Resultados e Interpretação da Secção 4 (R4)

    - **Para $w = 8$ ($B = {res_term_8['B']}$):**
      - CHC (Spacer): **`{res_term_8['res_chc']}`** em `{res_term_8['tempo_chc_s']} s`
      - Invariante linear sintetizado pelo Spacer: `{res_term_8['inv_spacer']}`
      - Verificação reaproveitando o invariante exato de `do`: **`{res_term_8['ranking_com_inv_valido']}`**
    - **Para $w = 64$:**
      - CHC (Spacer): **`{res_term_64['res_chc']}`** em `{res_term_64['tempo_chc_s']} s`
      - Verificação reaproveitando o invariante exato de `do`: **`{res_term_64['ranking_com_inv_valido']}`**

    **Conclusão:** Ao contrário da correção parcial (que exige $s = (r+1)^2$), a prova de terminação com $\rho(X) = n - s + 1$ depende apenas de relações lineares ($s \le n$ e $t \ge 1$). Por isso, o Spacer prova automaticamente a terminação em frações de segundo mesmo para $w = 64$.
    """)
    return


# ==============================================================================
# SECÇÃO 5: Validações Automáticas Obrigatórias
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 5: Validações Automáticas Obrigatórias

    Executamos quatro verificações automáticas (com `assert`) exigidas pelo enunciado:
    1. **Execução direta em Python para todos os $0 \le n < 2^w$ ($w \in \{2, 4, 6, 8, 10, 12\}$):**
       - sempre que termina em `stop`, o resultado coincide exatamente com `math.isqrt(n)`;
       - o menor $n$ que provoca `error` coincide exatamente com $B_{\max}(w) = (2^{w/2} - 1)^2$.
    2. **Validade independente do modelo do Spacer (quando `sat`):**
       - cada cláusula de `chcs_pre` com os predicados substituídos pelo modelo devolvido pelo Spacer é provada válida (`Not(...)` é `unsat`) num `z3.Solver()` normal.
    3. **Validade independente do modelo candidato (`pre` e `post`):**
       - todas as 8 CHCs são válidas em `BitVec` e em `Int`.
    4. **Validade dos traços de erro obtidos por BMC ($B = B_{\max}(w) + 1$):**
       - cada passo do traço respeita uma aresta `(l, m) in EDGES`, satisfaz `T[l]` e `sw((l, m), X')`, termina em `error`, e produz o mesmo desfecho que `executar_raiz(n, w)`.
    """)
    return


@app.cell
def _(B_max, EDGES, NAMES, executar_raiz, provas_r3, verifica_modelo):
    # 1. Força bruta em Python para w <= 12
    def validar_forca_bruta(ws=(2, 4, 6, 8, 10, 12)):
        resumo = []
        for w in ws:
            menor_erro = None
            for n in range(1 << w):
                est, r, _ = executar_raiz(n, w)
                if est == "stop":
                    assert r == math.isqrt(n), f"Erro em w={w}, n={n}: {r} != {math.isqrt(n)}"
                elif est == "error":
                    if menor_erro is None:
                        menor_erro = n
                else:
                    raise AssertionError(f"Estado inesperado: {est}")
            esp = B_max(w)
            assert menor_erro == esp, f"B_max falhou para w={w}: {menor_erro} != {esp}"
            resumo.append((w, 1 << w, menor_erro, esp))
        return resumo

    # 2. Validação passo a passo do traço de erro no CFA e comparação com Python
    def validar_traco_cfa(M: dict, cex: dict):
        assert cex is not None, "Contra-exemplo não encontrado!"
        estados = cex["estados"]
        assert estados[0]["local"] == "system"
        assert estados[-1]["local"] == "error"

        w = M["w"]

        def val(v):
            return z3.BitVecVal(v, w) if M["tipo"] == "BitVec" else z3.IntVal(v)

        for i in range(len(estados) - 1):
            a, b = estados[i], estados[i + 1]
            e = (a["local"], b["local"])
            assert e in EDGES, f"Ramo inválido no passo {i}: {e}"
            s = z3.Solver()
            s.add(M["T"][a["local"]])
            s.add(M["sw"](e, M["Xp"]))
            for nm in NAMES:
                s.add(M["X"][nm] == val(a[nm]))
                s.add(M["Xp"][nm] == val(b[nm]))
            assert s.check() == z3.sat, f"Transição inválida no passo {i}: {a} -> {b}"

        # Comparar input n do contra-exemplo com a execução direta em Python
        n_cex = estados[1]["n"]  # após system -> do
        est_py, _, traco_py = executar_raiz(n_cex, w)
        assert est_py == "error", f"Python não deu error para n={n_cex}, w={w}"
        assert [st["local"] for st in traco_py] == cex["path"], (
            f"Caminho BMC difere do Python para w={w}, n={n_cex}"
        )
        return n_cex

    rel_forca_bruta = validar_forca_bruta()

    # Validar modelos devolvidos pelo Spacer (quando sat), modelos candidatos e traços BMC
    modelos_spacer_validados = []
    for _p in provas_r3:
        # Modelo candidato em BitVec e Int (pre e post)
        assert all(x["válida"] for x in _p["cert_bv_pre"])
        assert all(x["válida"] for x in _p["cert_bv_pos"])
        assert all(x["válida"] for x in _p["cert_int_pre"])
        assert all(x["válida"] for x in _p["cert_int_pos"])

        # Se o Spacer devolveu sat, validar o próprio modelo do Spacer cláusula a cláusula
        if _p["r_bv_seg"]["res"] == "sat":
            _v_sp = verifica_modelo(_p["M_bv_seg"], "pre", _p["r_bv_seg"]["modelo"])
            assert all(x["válida"] for x in _v_sp), f"Modelo Spacer BitVec falhou em w={_p['w']}"
            modelos_spacer_validados.append((_p["w"], "BitVec", len(_v_sp)))

        if _p["r_int_seg"]["res"] == "sat":
            _v_sp_i = verifica_modelo(_p["M_int_seg"], "pre", _p["r_int_seg"]["modelo"])
            assert all(x["válida"] for x in _v_sp_i), f"Modelo Spacer Int falhou em w={_p['w']}"
            modelos_spacer_validados.append((_p["w"], "Int", len(_v_sp_i)))

        # Validar traços de erro BMC em BitVec e Int
        _n_bv = validar_traco_cfa(_p["M_bv_inseg"], _p["cex_bv"])
        _n_int = validar_traco_cfa(_p["M_int_inseg"], _p["cex_int"])
        assert _n_bv == _p["B_max"] and _n_int == _p["B_max"]

    validacao_global_ok = True
    return (
        modelos_spacer_validados,
        rel_forca_bruta,
        validacao_global_ok,
        validar_forca_bruta,
        validar_traco_cfa,
    )


@app.cell(hide_code=True)
def _(modelos_spacer_validados, rel_forca_bruta, validacao_global_ok):
    _linhas_fb = "\n".join(
        f"| {w} | {tot} | {menor} | {esp} | OK |"
        for (w, tot, menor, esp) in rel_forca_bruta
    )
    _sp_txt = (
        ", ".join(f"`w={w} ({dom}, {nc} CHCs)`" for (w, dom, nc) in modelos_spacer_validados)
        if modelos_spacer_validados
        else "Nenhum modelo Spacer `sat` nos parâmetros testados (validado via modelo candidato)."
    )
    mo.md(rf"""
    ### Relatório das Validações Automáticas (Estado Global: `{validacao_global_ok}`)

    | $w$ | Inputs Testados ($2^w$) | Menor $n$ com `error` | $B_{{\max}}(w)$ | Estado |
    | :---: | :---: | :---: | :---: | :---: |
    {_linhas_fb}

    - **Correção funcional ($w \le 12$):** 100% dos inputs sem *overflow* coincidiram com `math.isqrt(n)`.
    - **Modelos do Spacer validados independentemente:** {_sp_txt}
    - **Modelos candidatos (`pre` e `post`):** todas as 8 CHCs validadas cláusula a cláusula em `BitVec` e `Int`.
    - **Traços de erro BMC ($B_{{\max}}(w)+1$):** todos validados passo a passo no CFA e idênticos à sequência de locais da execução em Python.
    """)
    return


# ==============================================================================
# SECÇÃO 6 (Opcional): Escala (w = 32, 64) e Variante com Sinal
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 6 (Extensão Opcional): Escala ($w = 32, 64$) e Variante com Sinal

    ### 1. Escala para $w = 32$ e $w = 64$
    - **O que limita cada abordagem:**
      - Em `BitVec`, mesmo a verificação do modelo candidato para $w = 32$ ou $w = 64$ exige *bit-blasting* de multiplicações em $2w + 2$ bits (66 ou 130 bits), o que se torna pesado para o SAT solver.
      - Em `Int`, o Spacer não sintetiza o invariante quadrático, **mas** a verificação do modelo candidato (`verifica_modelo` sobre o CFA em `Int`) reduz cada CHC a uma fórmula `QF_NIA` pequena sem quantificadores, que o Z3 prova em milissegundos mesmo para $w = 64$!

    ### 2. Variante com Inteiros com Sinal (Complemento para Dois)
    Num inteiro com sinal de $w$ bits ($w$ par), o intervalo representável é $[-2^{w-1}, 2^{w-1} - 1]$, pelo que o limite máximo positivo passa a $L_s = 2^{w-1} - 1$.
    Como $w - 1$ é **ímpar**, $2^{w-1}$ não é um quadrado perfeito. Seja $k = \lfloor \sqrt{2^{w-1} - 1} \rfloor$; então $k^2 < 2^{w-1} < (k + 1)^2$.
    O *overflow* ocorre quando $s' = (r + 2)^2 \ge 2^{w-1} \iff r + 2 \ge k + 1 \iff r \ge k - 1$.
    A primeira iteração problemática tem $r = k - 1$ e $s = (r + 1)^2 = k^2$, que só é executada se $n \ge k^2$. Logo:
    $$B_{\max}^{\text{signed}}(w) = \left(\left\lfloor \sqrt{2^{w-1} - 1} \right\rfloor\right)^2$$
    """)
    return


@app.cell
def _(B_max, cfa, modelo_candidato, verifica_modelo):
    # 1. Prova de segurança e correção parcial para w = 32 e w = 64 em Int (via modelo candidato)
    escala_res = []
    for _w in [32, 64]:
        _M = cfa(w=_w, B=B_max(_w), tipo="Int")
        _t0 = time.perf_counter()
        _v_pre = verifica_modelo(_M, "pre", modelo_candidato(_M, "pre"))
        _v_pos = verifica_modelo(_M, "post", modelo_candidato(_M, "post"))
        _dt = time.perf_counter() - _t0
        escala_res.append(
            dict(
                w=_w,
                B_max=B_max(_w),
                pre_ok=all(x["válida"] for x in _v_pre),
                pos_ok=all(x["válida"] for x in _v_pos),
                tempo_total_s=round(_dt, 4),
            )
        )

    # 2. Validação por força bruta de B_max_signed(w) para w = 2..12
    def B_max_signed(w: int) -> int:
        assert w >= 2 and w % 2 == 0
        k = math.isqrt((1 << (w - 1)) - 1)
        return k * k

    signed_res = []
    for _w in [2, 4, 6, 8, 10, 12]:
        _Ls = (1 << (_w - 1)) - 1
        _primeiro_erro = None
        for _n in range(_Ls + 1):
            _r, _s, _t = 0, 1, 1
            while _s <= _n:
                if _s + _t + 2 > _Ls:
                    if _primeiro_erro is None:
                        _primeiro_erro = _n
                    break
                _r, _t = _r + 1, _t + 2
                _s = _s + _t
        _esp = B_max_signed(_w)
        assert _primeiro_erro == _esp
        signed_res.append((_w, _Ls, _primeiro_erro, _esp))

    return B_max_signed, escala_res, signed_res


@app.cell(hide_code=True)
def _(escala_res, signed_res):
    _linhas_esc = "\n".join(
        f"| {r['w']} | `{r['B_max']}` | `{r['pre_ok']}` | `{r['pos_ok']}` | {r['tempo_total_s']} s |"
        for r in escala_res
    )
    _linhas_sig = "\n".join(
        f"| {w} | {Ls} | {err} | {esp} | OK |"
        for (w, Ls, err, esp) in signed_res
    )
    mo.md(rf"""
    ### Resultados da Secção 6 (Escala e Variante com Sinal)

    #### Escala em `Int` (Verificação do Modelo Candidato para `pre` e `post`)
    | $w$ | $B_{{\max}}(w)$ | `chcs_pre` válidas | `chcs_pos` válidas | Tempo Total |
    | :---: | :---: | :---: | :---: | :---: |
    {_linhas_esc}

    #### Variante com Sinal (Complemento para Dois)
    | $w$ | $L_s = 2^{{w-1}} - 1$ | Menor $n$ com `error` | $B_{{\max}}^{{\text{{signed}}}}(w)$ | Estado |
    | :---: | :---: | :---: | :---: | :---: |
    {_linhas_sig}

    A verificação em `Int` com modelo candidato escala sem dificuldade até $w = 64$, confirmando que o verdadeiro gargalo é a síntese automática de invariantes não-lineares e não a verificação das cláusulas. Na variante com sinal, a perda de 1 bit para o sinal reduz $B_{{\max}}$ aproximadamente para metade (passando de $(2^{{w/2}} - 1)^2$ para $(\lfloor\sqrt{{2^{{w-1}}-1}}\rfloor)^2$).
    """)
    return
# ==============================================================================
# SECÇÃO 7: Documentação e Entrega
# ==============================================================================


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Secção 7: Documentação e Entrega

    ### Porque escolhemos o Z3 (Spacer e SMT) para este problema?
    Utilizámos o **Z3 Solver** — através do motor **Spacer** (`SolverFor("HORN")`) para síntese automática de invariantes em CHCs e do solver SMT clássico (`Solver()`) para verificação de modelos candidatos e *Bounded Model Checking* (BMC) — porque nos permitiu modelar o CFA, testar o *overflow* a priori em `BitVec` e `Int`, e provar de forma formal a correção parcial, a segurança e a terminação do algoritmo.

    ### Porque é que a combinação Spacer + Modelo Candidato + BMC é importante?
    A pós-condição $r^2 \le n < (r+1)^2$ e o invariante $s = (r+1)^2$ introduzem aritmética não-linear, o que leva o Spacer a devolver `unknown` em `Int` e em `BitVec` para $w \ge 6$. A verificação independente de um **modelo candidato** (cláusula a cláusula) permitiu fechar a prova de segurança e escalar até $w = 64$, enquanto o **BMC sobre o CFA** forneceu provas construtivas (traços concretos até `error`) da insegurança para $B_{\max}(w) + 1$.

    ### Uso de Ferramentas LLM (Registo de Diálogo)
    O link para o diálogo integral com o LLM está disponível aqui: **[INSERIR LINK AQUI]**

    Durante o desenvolvimento, o uso do LLM focou-se em três pilares:
    1. **Modelação e Alinhamento com a Disciplina:** Estruturação do CFA (`T`, `sw`, `phi`), do transformador `wp(l, Q)`, da codificação do *overflow* a priori em `BitVec` com `ZeroExt` e dos sistemas de CHCs (`chcs_pre` e `chcs_pos`).
    2. **Verificação e Prova:** Apoio na implementação da verificação independente de modelos (`substitute_funs` com `z3.Var`), do BMC sobre o CFA para extração de contra-exemplos e da função de ranking $\rho(X) = n - s + 1$ para terminação.
    3. **Depuração e Formatação em Marimo:** Correção de sintaxe em diagramas Mermaid, escapes de LaTeX em *f-strings* e validação automática de todos os requisitos contra execução direta em Python.
    """)
    return


if __name__ == "__main__":
    app.run()
