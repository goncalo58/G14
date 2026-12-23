# /// script
# dependencies = ["marimo", "z3-solver", "matplotlib", "pytest"]
# requires-python = ">=3.12"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import pytest
    from fractions import Fraction
    import matplotlib.pyplot as plt
    from z3 import (
        And, Bool, Const, EnumSort, If, Implies, Int, Not, Or, Q, Real,
        Solver, is_true, sat, unsat,
    )

    # Parâmetros base do enunciado (racionais exatos)
    PARAMS_BASE = {
        "P": Fraction(10),
        "rho": Fraction("0.01"),
        "d_min": Fraction("0.1"),
        "d_max": Fraction("0.5"),
        "K": 3,
    }

    # Tipos enumerados para modos e rótulos de sincronização
    ModoCanal, (LIVRE, TRANSITO) = EnumSort("ModoCanal", ["LIVRE", "TRANSITO"])
    ModoSensor, (SINC, DESSINC) = EnumSort("ModoSensor", ["SINC", "DESSINC"])
    Rotulo, (ENVIA, ENTREGA, TEMPO) = EnumSort("Rotulo", ["envia", "entrega", "tempo"])


@app.function
def q(f):
    """Converte um Fraction (ou inteiro) em constante racional exata do Z3."""
    f = Fraction(f)
    return Q(f.numerator, f.denominator)


@app.function
def fmt_n(v, casas=4):
    """Formata um número real sem zeros finais desnecessários."""
    s = f"{v:.{casas}f}".rstrip("0").rstrip(".")
    return "0" if s in ("", "-0") else s


@app.function
def fmt_s(v, casas=4):
    """Formata um desvio com sinal, sem zeros finais desnecessários."""
    s = f"{v:.{casas}f}".rstrip("0").rstrip(".")
    if s in ("", "-0", "0"):
        return "0"
    return s if s.startswith("-") else f"+{s}"


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Trabalho Prático 4 — Exercício 2: Sincronização de relógios numa rede de sensores

    ## 1. Autómatos Híbridos e Composição por Rótulos

    Modelamos a rede como a composição paralela de quatro autómatos híbridos:
    $$\mathcal{H} \equiv \text{Mestre} \parallel \text{Canal} \parallel \text{Sensor}_1 \parallel \text{Sensor}_2$$

    ### Mudança de variável: desvio $e_i$ em vez de relógio absoluto $c_i$
    Como o tempo real $T$ e os relógios locais $c_i$ crescem sem limite, trabalhamos com o **desvio** de cada sensor face ao tempo de referência:
    $$e_i = c_i - T$$

    * **Fluxo contínuo:** como $\dot c_i \in [1 - \rho,\, 1 + \rho]$ e $\dot T = 1$, obtemos a dinâmica linear:
      $$\dot e_i \in [-\rho,\, \rho] \implies e_i - \rho\tau \le e_i' \le e_i + \rho\tau \quad (\tau > 0)$$
    * **Acerto na receção (`entrega`):** se o mestre enviou a mensagem no instante $T_0$ e o canal a entrega após atraso $y \in [d_{\min}, d_{\max}]$, o tempo real é $T = T_0 + y$. Ao acertar $c_i' = T_0 + d_{\min}$, o novo desvio é:
      $$e_i' = c_i' - T = (T_0 + d_{\min}) - (T_0 + y) = d_{\min} - y$$
    * **Propriedade de segurança:** como $c_1 - c_2 = e_1 - e_2$, a propriedade $\varphi_\delta$ escreve-se diretamente em termos dos desvios:
      $$\varphi_\delta \equiv (\text{modo}_1 = \mathtt{SINC} \land \text{modo}_2 = \mathtt{SINC}) \rightarrow |e_1 - e_2| \le \delta$$

    Os parâmetros base do enunciado são $P = 10$, $\rho = 0{,}01$, $d_{\min} = 0{,}1$, $d_{\max} = 0{,}5$ e $K = 3$.
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Diagramas dos quatro autómatos híbridos

    Seguindo a convenção do Capítulo 5, cada modo mostra diretamente o seu **fluxo contínuo** e **invariante** (que impede o tempo de ultrapassar $P$ no Mestre e $d_{\max}$ no Canal); as setas representam as transições discretas (`envia` e `entrega`) com as respetivas guardas e *resets*. Em todos os modos existe a transição global `tempo(τ)` ($\tau > 0$) que evolui segundo o fluxo e o invariante indicados.
    """)
    return


@app.cell
def _():
    _diag_mestre = mo.mermaid("""
    stateDiagram-v2
        direction LR
        [*] --> ATIVO : x = 0
        ATIVO --> ATIVO : envia [x = P] / x' = 0
        ATIVO : ATIVO  ẋ = 1, 0 ≤ x ≤ P
    """)

    _diag_canal = mo.mermaid("""
    stateDiagram-v2
        direction LR
        [*] --> LIVRE : y = 0
        LIVRE --> TRANSITO : envia / y' = 0
        TRANSITO --> LIVRE : entrega [y ≥ d_min] / y' = 0
        LIVRE : LIVRE  ẏ = 0
        TRANSITO : TRANSITO  ẏ = 1, 0 ≤ y ≤ d_max
    """)

    def _mermaid_sensor(i):
        return mo.mermaid(f"""
        stateDiagram-v2
            direction LR
            [*] --> SINC : e{i} = 0, f{i} = 0
            SINC --> SINC : entrega [R ou P, f{i}+1≤K−1]
            SINC --> DESSINC : entrega [P, f{i}+1=K]
            DESSINC --> SINC : entrega [R]
            DESSINC --> DESSINC : entrega [P]
            SINC : SINC  ė{i} ∈ [-ρ, ρ], ḟ{i} = 0
            DESSINC : DESSINC  ė{i} ∈ [-ρ, ρ], ḟ{i} = 0
        """)

    _legenda_sensores = mo.md(r"""
    *Ações de `entrega` em cada $\text{Sensor}_i$ ($i \in \{1, 2\}$):*

    | Ramo | Guarda | Reset |
    |---|---|---|
    | **R** (recebe) | — | $e_i' = d_{\min} - y,\ f_i' = 0$ (passa/fica em `SINC`) |
    | **P** (perde, em `SINC`) | $f_i + 1 \le K - 1$ | $e_i' = e_i,\ f_i' = f_i + 1$ (fica em `SINC`) |
    | **P** (perde, em `SINC`) | $f_i + 1 = K$ | $e_i' = e_i,\ f_i' = K$ (passa a `DESSINC`) |
    | **P** (perde, em `DESSINC`) | — | $e_i' = e_i,\ f_i' = K$ (fica em `DESSINC`) |
    """)

    mo.vstack([
        mo.md("**Mestre** *(em cada modo, `tempo(τ)` com `τ > 0` evolui segundo o fluxo e o invariante indicados)*"),
        _diag_mestre,
        mo.md("**Canal**"),
        _diag_canal,
        mo.md("**Sensor 1**"),
        _mermaid_sensor(1),
        mo.md("**Sensor 2**"),
        _mermaid_sensor(2),
        _legenda_sensores,
    ])
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Definição da composição paralela por rótulos

    O alfabeto global é $\Sigma = \{\mathtt{envia}, \mathtt{entrega}, \mathtt{tempo}\}$. Não são necessários rótulos adicionais: cada transição discreta sincroniza exatamente os componentes envolvidos e o passo `tempo(τ)` avança todos os componentes com a mesma duração $\tau > 0$.

    | Rótulo $a \in \Sigma$ | Participantes $P(a)$ | Componentes inativos (mantêm estado) |
    |---|---|---|
    | `envia` | Mestre, Canal | Sensor$_1$, Sensor$_2$ |
    | `entrega` | Canal, Sensor$_1$, Sensor$_2$ | Mestre |
    | `tempo` ($\tau > 0$) | Mestre, Canal, Sensor$_1$, Sensor$_2$ | — |

    $$\mathbf{trans}(\mathsf{X}, \mathsf{X}') \;\equiv\; \bigvee_{a \in \Sigma} \left( (\ell' = a) \;\land\; \bigwedge_{C \in P(a)} T_C^{(a)}(\mathsf{X}, \mathsf{X}') \;\land\; \bigwedge_{C \notin P(a)} \mathsf{id}_C(\mathsf{X}, \mathsf{X}') \right)$$
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Codificação do Sistema Composto como FOTS

    Seguindo a estrutura modular pedida no enunciado (R1), cada componente encapsula as suas variáveis locais e a função `relacoes(X, Y)`, que devolve o dicionário `{rótulo: relação_local}`:

    | Requisito sugerido (R1) | Implementação neste notebook |
    |---|---|
    | `mestre(X, X')`, `canal(X, X')`, `sensor(i, X, X')` | `mestre(params)`, `canal(params)`, `sensor(i, params)` devolvem `{"nome", "vars", "relacoes"}` onde `relacoes(X, Y)` mapeia cada rótulo à relação local |
    | `compoe(componentes)` | `compoe(componentes, com_w=False)` conjuga as relações dos participantes em cada rótulo e preserva automaticamente as variáveis `vars` dos restantes |
    | `cria_sistema(P)` | `cria_sistema(params, sem_perdas=False, com_w=False)` devolve o FOTS com `estado(k)`, `init`, `trans` e `trans_por_rotulo` |

    Guardamos ainda o tempo global $t$ (para reconstruir os relógios absolutos $c_i = t + e_i$ na tabela dos traços), a duração $\tau$ e os booleanos `rec1`, `rec2` (indicando quem recebeu/perdeu em `entrega`). Os invariantes indutivos não dependem de $t$.
    """)
    return


@app.function
def estado_base(k, com_w=False):
    """Cria as variáveis de estado do passo k."""
    X = {
        "rot": Const(f"rot_{k}", Rotulo),
        "tau": Real(f"tau_{k}"),
        "t": Real(f"t_{k}"),
        "x": Real(f"x_{k}"),
        "c_modo": Const(f"c_modo_{k}", ModoCanal),
        "y": Real(f"y_{k}"),
        "s1_modo": Const(f"s1_modo_{k}", ModoSensor),
        "e1": Real(f"e1_{k}"),
        "f1": Int(f"f1_{k}"),
        "rec1": Bool(f"rec1_{k}"),
        "s2_modo": Const(f"s2_modo_{k}", ModoSensor),
        "e2": Real(f"e2_{k}"),
        "f2": Int(f"f2_{k}"),
        "rec2": Bool(f"rec2_{k}"),
    }
    if com_w:
        X["w"] = Real(f"w_{k}")
    return X

# [LLM START]
@app.function
def mestre(params):
    """Componente Mestre: variáveis ('x',) e transições locais para envia e tempo."""
    P = q(params["P"])

    def relacoes(X, Y):
        tau = Y["tau"]
        return {
            ENVIA: And(X["x"] == P, Y["x"] == 0),
            TEMPO: And(tau > 0, Y["x"] == X["x"] + tau, X["x"] >= 0, Y["x"] <= P),
        }

    return {"nome": "Mestre", "vars": ("x",), "relacoes": relacoes}


@app.function
def canal(params):
    """Componente Canal: variáveis ('c_modo', 'y') e transições locais."""
    d_min, d_max = q(params["d_min"]), q(params["d_max"])

    def relacoes(X, Y):
        tau = Y["tau"]
        return {
            ENVIA: And(X["c_modo"] == LIVRE, Y["c_modo"] == TRANSITO, Y["y"] == 0),
            ENTREGA: And(
                X["c_modo"] == TRANSITO, Y["c_modo"] == LIVRE,
                X["y"] >= d_min, X["y"] <= d_max, Y["y"] == 0,
            ),
            TEMPO: And(
                tau > 0,
                Or(
                    And(X["c_modo"] == LIVRE, Y["c_modo"] == LIVRE, Y["y"] == X["y"]),
                    And(
                        X["c_modo"] == TRANSITO, Y["c_modo"] == TRANSITO,
                        Y["y"] == X["y"] + tau, X["y"] >= 0, Y["y"] <= d_max,
                    ),
                ),
            ),
        }

    return {"nome": "Canal", "vars": ("c_modo", "y"), "relacoes": relacoes}
# [LLM END]

@app.function
def sensor(i, params, sem_perdas=False):
    """Componente Sensor_i (i=1 ou 2): variáveis locais e transições para entrega e tempo."""
    rho = q(params["rho"])
    d_min = q(params["d_min"])
    K = params["K"]
    m_k, e_k, f_k, r_k = f"s{i}_modo", f"e{i}", f"f{i}", f"rec{i}"

    def relacoes(X, Y):
        tau = Y["tau"]
        recebe = And(
            Y[r_k] == True,
            Y[m_k] == SINC,
            Y[e_k] == d_min - X["y"],
            Y[f_k] == 0,
        )
        prox_f = If(X[f_k] + 1 >= K, K, X[f_k] + 1)
        prox_m = If(Or(X[m_k] == DESSINC, X[f_k] + 1 >= K), DESSINC, SINC)
        perde = And(
            Y[r_k] == False,
            Y[e_k] == X[e_k],
            Y[f_k] == prox_f,
            Y[m_k] == prox_m,
        )
        entrega_rel = recebe if sem_perdas else Or(recebe, perde)
        tempo_rel = And(
            tau > 0,
            Y[m_k] == X[m_k],
            Y[f_k] == X[f_k],
            Y[e_k] >= X[e_k] - rho * tau,
            Y[e_k] <= X[e_k] + rho * tau,
        )
        return {ENTREGA: entrega_rel, TEMPO: tempo_rel}

    return {"nome": f"Sensor{i}", "vars": (m_k, e_k, f_k), "relacoes": relacoes}


@app.function
#[LLM START]
def compoe(componentes, com_w=False):
    """Constrói a relação de transição global sincronizada por rótulo."""
    rotulos = (ENVIA, ENTREGA, TEMPO)

    def trans_por_rotulo(X, Y):
        rels_comp = [(c["vars"], c["relacoes"](X, Y)) for c in componentes]
        por_rot = {}
        for r in rotulos:
            conjs = [Y["rot"] == r]
            if r == TEMPO:
                conjs.append(Y["tau"] > 0)
                conjs.append(Y["t"] == X["t"] + Y["tau"])
                if com_w:
                    conjs.append(Y["w"] == If(X["s1_modo"] == DESSINC, X["w"] + Y["tau"], X["w"]))
            else:
                conjs.append(Y["tau"] == 0)
                conjs.append(Y["t"] == X["t"])
                if com_w:
                    conjs.append(Y["w"] == X["w"])
            for vs, d in rels_comp:
                if r in d:
                    conjs.append(d[r])
                else:
                    conjs.extend(Y[v] == X[v] for v in vs)
            por_rot[r] = And(conjs)
        return por_rot

    def trans(X, Y):
        return Or(list(trans_por_rotulo(X, Y).values()))

    return trans, trans_por_rotulo
#[LLM END]


@app.function
def cria_sistema(params=None, sem_perdas=False, com_w=False):
    """Devolve o FOTS composto <estado, init, trans, ...> para os parâmetros dados."""
    p = dict(PARAMS_BASE)
    if params:
        p.update(params)
    comps = [mestre(p), canal(p), sensor(1, p, sem_perdas), sensor(2, p, sem_perdas)]
    trans, trans_por_rotulo = compoe(comps, com_w=com_w)

    def init(X):
        base = [
            X["t"] == 0, X["tau"] == 0, X["x"] == 0,
            X["c_modo"] == LIVRE, X["y"] == 0,
            X["s1_modo"] == SINC, X["e1"] == 0, X["f1"] == 0,
            X["s2_modo"] == SINC, X["e2"] == 0, X["f2"] == 0,
        ]
        if com_w:
            base.append(X["w"] == 0)
        return And(base)

    return {
        "params": p,
        "componentes": comps,
        "estado": lambda k: estado_base(k, com_w=com_w),
        "init": init,
        "trans": trans,
        "trans_por_rotulo": trans_por_rotulo,
        "com_w": com_w,
    }


@app.function
def phi_delta(X, delta):
    """Propriedade de segurança φ_δ: ambos em SINC => |e1 - e2| ≤ δ."""
    d = q(delta)
    return Implies(
        And(X["s1_modo"] == SINC, X["s2_modo"] == SINC),
        And(X["e1"] - X["e2"] <= d, X["e2"] - X["e1"] <= d),
    )


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Verificação por BMC ($\delta = 0{,}5$ e $\delta = 1$)

    Implementamos `bmc(S, prop, K)` de forma incremental com `push`/`pop` no Z3, tal como nos notebooks do Capítulo 5. Quando encontra uma violação ($\neg\mathsf{prop}(\mathsf{X}_k)$), extrai o traço completo com o rótulo, $\tau$, quem recebeu/perdeu na `entrega`, $x$, $y$, $c_i = t + e_i$, $e_i$ e $f_i$, apresenta-o numa tabela Markdown e traça a evolução de $e_1(t)$, $e_2(t)$ e $|e_1 - e_2|$ em `matplotlib`.
    """)
    return


@app.function
def val_f(m, v):
    """Avalia uma expressão Z3 num modelo e devolve float (quando possível) ou str."""
    r = m.eval(v, model_completion=True)
    try:
        return float(r.as_fraction())
    except Exception:
        return str(r)


@app.function
def extrai_traco(m, estados, com_w=False):
    """Extrai a lista de registos de um traço a partir do modelo Z3."""
    traco = []
    for j, X in enumerate(estados):
        rot = "" if j == 0 else str(m.eval(X["rot"], model_completion=True))
        tau = 0.0 if j == 0 else val_f(m, X["tau"])
        t = val_f(m, X["t"])
        e1, e2 = val_f(m, X["e1"]), val_f(m, X["e2"])
        det = "—" if j == 0 else rot
        if rot == "tempo":
            det = f"tempo({fmt_n(tau)})"
        elif rot == "entrega":
            r1 = "R" if is_true(m.eval(X["rec1"], model_completion=True)) else "P"
            r2 = "R" if is_true(m.eval(X["rec2"], model_completion=True)) else "P"
            det = f"entrega (S1:{r1}, S2:{r2})"
        lit = {k: m.eval(X[k], model_completion=True) for k in X}
        reg = {
            "k": j, "rot": rot, "acao": det, "tau": tau, "t": t,
            "x": val_f(m, X["x"]),
            "canal": str(m.eval(X["c_modo"], model_completion=True)),
            "y": val_f(m, X["y"]),
            "s1": str(m.eval(X["s1_modo"], model_completion=True)),
            "e1": e1, "c1": t + e1,
            "f1": m.eval(X["f1"], model_completion=True).as_long(),
            "s2": str(m.eval(X["s2_modo"], model_completion=True)),
            "e2": e2, "c2": t + e2,
            "f2": m.eval(X["f2"], model_completion=True).as_long(),
            "desvio": abs(e1 - e2),
            "lit": lit,
        }
        if com_w:
            reg["w"] = val_f(m, X["w"])
        traco.append(reg)
    return traco


@app.function
def bmc(S, prop, K=16, init_fn=None):
    """BMC incremental com push/pop. Devolve (k, traco) da primeira violação de prop, ou None."""
    estados = [S["estado"](0)]
    s = Solver()
    s.add((init_fn or S["init"])(estados[0]))
    for k in range(K + 1):
        s.push()
        s.add(Not(prop(estados[k])))
        if s.check() == sat:
            m = s.model()
            return k, extrai_traco(m, estados, com_w=S["com_w"])
        s.pop()
        if k < K:
            estados.append(S["estado"](k + 1))
            s.add(S["trans"](estados[k], estados[k + 1]))
    return None


@app.function
def tabela_traco(traco, com_w=False):
    """Formata um traço do BMC em tabela Markdown (sem barras '|' dentro dos cabeçalhos)."""
    if not traco:
        return "_Sem contraexemplo encontrado._"
    extra_h = " w |" if com_w else ""
    extra_s = "---|" if com_w else ""
    cab = (
        f"| k | ação | x | canal | y | S1 | c1 (e1) | f1 | S2 | c2 (e2) | f2 | desvio |{extra_h}\n"
        f"|---|---|---|---|---|---|---|---|---|---|---|---|{extra_s}\n"
    )
    linhas = []
    for r in traco:
        ew = f" {fmt_n(r['w'])} |" if com_w else ""
        linhas.append(
            f"| {r['k']} | {r['acao']} | {fmt_n(r['x'])} | {r['canal']} | {fmt_n(r['y'])} "
            f"| {r['s1']} | {fmt_n(r['c1'], 5)} ({fmt_s(r['e1'], 5)}) | {r['f1']} "
            f"| {r['s2']} | {fmt_n(r['c2'], 5)} ({fmt_s(r['e2'], 5)}) | {r['f2']} | {fmt_n(r['desvio'], 5)} |{ew}"
        )
    return cab + "\n".join(linhas)


@app.function
def plot_desvios(traco, delta, titulo):
    """Desenha e1(t), e2(t) e |e1(t) - e2(t)| ao longo de um contraexemplo."""
    ts = [r["t"] for r in traco]
    e1s = [r["e1"] for r in traco]
    e2s = [r["e2"] for r in traco]
    ds = [r["desvio"] for r in traco]
    d_val = float(delta)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.2))
    ax1.plot(ts, e1s, "o-", ms=3.5, label="e₁ = c₁ − T")
    ax1.plot(ts, e2s, "s-", ms=3.5, label="e₂ = c₂ − T")
    ax1.axhline(0, color="gray", ls=":", lw=1)
    ax1.set_xlabel("t")
    ax1.set_ylabel("desvio local")
    ax1.set_title(f"{titulo} — desvios individuais")
    ax1.legend(loc="best")

    ax2.plot(ts, ds, "o-", ms=3.5, color="tab:purple", label="|e₁ − e₂|")
    ax2.axhline(d_val, color="tab:red", ls="--", lw=1.2, label=f"limite δ = {fmt_n(d_val)}")
    ax2.set_xlabel("t")
    ax2.set_ylabel("|e₁ − e₂|")
    ax2.set_title(f"{titulo} — desvio entre sensores")
    ax2.legend(loc="best")

    fig.tight_layout()
    return fig


@app.cell
def _():
    S_base = cria_sistema(PARAMS_BASE)
    res_05 = bmc(S_base, lambda X: phi_delta(X, Fraction("0.5")), K=16)
    res_10 = bmc(S_base, lambda X: phi_delta(X, Fraction("1")), K=16)

    _blocos = [mo.md("### Resultados do BMC ($P = 10$, $K_{bmc} = 16$)")]
    if res_05:
        _k05, _tr05 = res_05
        _ult05 = _tr05[-1]
        _blocos.append(mo.md(f"**$\\delta = 0{{,}}5$:** violação em **$k = {_k05}$** passos (`desvio = {fmt_n(_ult05['desvio'], 5)} > 0.5`).\n\n" + tabela_traco(_tr05)))
        _blocos.append(plot_desvios(_tr05, Fraction("0.5"), "P = 10, δ = 0,5"))
        _blocos.append(mo.md(
            f"**Interpretação do contraexemplo ($\\delta = 0{{,}}5$):** "
            f"os sensores derivam em sentidos opostos durante o período $P = 10$ e o atraso do canal "
            f"até $d_{{\\max}} = 0{{,}}5$. Na entrega final (`{_ult05['acao']}`), um sensor acerta o relógio "
            f"para $d_{{\\min}} - y$ (dando $e_1 = {fmt_s(_ult05['e1'], 5)}$) enquanto o outro perde a mensagem "
            f"e mantém o desvio acumulado ($e_2 = {fmt_s(_ult05['e2'], 5)}$). Ambos continuam em `SINC` "
            f"($f_1 = {_ult05['f1']}, f_2 = {_ult05['f2']} < 3$), mas $|e_1 - e_2| = {fmt_n(_ult05['desvio'], 5)} > 0{{,}}5$."
        ))
    else:
        _blocos.append(mo.md("**$\\delta = 0{{,}}5$:** sem violação até $K = 16$."))

    _txt_10 = (
        f"violação em **$k = {res_10[0]}$** passos."
        if res_10 else "**sem violação** até $K = 16$ (seguro dentro do horizonte)."
    )
    _blocos.append(mo.md(f"**$\\delta = 1$:** {_txt_10}"))
    mo.vstack(_blocos)
    return (S_base,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Maior Desvio Alcançável e Majorante Analítico

    ### Dedução do majorante analítico
    Quando um sensor recebe uma mensagem entregue com atraso $y \in [d_{\min}, d_{\max}]$, o seu desvio passa a:
    $$e_i = d_{\min} - y \in [-(d_{\max} - d_{\min}),\, 0]$$
    Como $x$ e $y$ são postos a zero em simultâneo no `envia`, temos $x = y$ sempre que o canal está em `TRANSITO`.
    Um sensor em `SINC` tem no máximo $f_i \le K - 1$ perdas consecutivas. Antes de atingir $K$ perdas (isto é, até ao instante imediatamente anterior à $K$-ésima entrega, em `TRANSITO` com $y \le d_{\max}$), o tempo decorrido desde a última receção é no máximo $A_{\max} = K P + d_{\max}$.

    Logo, para qualquer sensor em `SINC`:
    $$-(d_{\max} - d_{\min}) - \rho (K P + d_{\max}) \;\le\; e_i \;\le\; \rho (K P + d_{\max})$$
    Subtraindo os extremos, obtemos o **majorante analítico**:
    $$\Delta_{\text{analítico}} = (d_{\max} - d_{\min}) + 2\rho (K P + d_{\max})$$

    Para os parâmetros base ($P=10, \rho=0{,}01, d_{\min}=0{,}1, d_{\max}=0{,}5, K=3$):
    $$\Delta_{\text{analítico}} = 0{,}4 + 0{,}02 \times 30{,}5 = 1{,}01$$

    Abaixo estimamos por **pesquisa binária** (`maior_desvio`) o maior desvio efetivamente alcançável em $k$ passos e comparamo-lo com $\Delta_{\text{analítico}}$.
    """)
    return


@app.function
def majorante_analitico(params):
    """Majorante analítico Δ = (d_max - d_min) + 2·ρ·(K·P + d_max)."""
    P = Fraction(params["P"])
    rho = Fraction(params["rho"])
    d_min = Fraction(params["d_min"])
    d_max = Fraction(params["d_max"])
    K = params["K"]
    return (d_max - d_min) + 2 * rho * (K * P + d_max)


@app.function
def maior_desvio(S, k=16, precisao=Fraction("0.005")):
    """Pesquisa binária sobre δ: devolve o menor δ (com a precisão dada) sem violação até k passos."""
    lo = Fraction(0)
    hi = majorante_analitico(S["params"])
    while hi - lo > precisao:
        mid = (lo + hi) / 2
        if bmc(S, lambda X, d=mid: phi_delta(X, d), K=k) is None:
            hi = mid
        else:
            lo = mid
    return hi


@app.cell
def _(S_base):
    maj_base = majorante_analitico(PARAMS_BASE)
    est_desvio = maior_desvio(S_base, k=12, precisao=Fraction("0.005"))
    mo.md(
        f"| grandeza | valor |\n|---|---|\n"
        f"| Majorante analítico $\\Delta_{{\\text{{analítico}}}}$ | `{fmt_n(float(maj_base), 4)}` (`{maj_base}`) |\n"
        f"| Estimativa por pesquisa binária ($k = 12$, precisão $0{{,}}005$) | `{fmt_n(float(est_desvio), 5)}` |\n\n"
        "O desvio máximo real alcançável até 3 períodos ($t = 30{,}5$, antes da 3.ª entrega em `k = 12`) "
        "é **$0{,}905$**: um sensor perde as duas primeiras mensagens ($f = 2$, $e = +0{,}305$ após $30{,}5$ u.t.) "
        "enquanto o outro recebe na 1.ª entrega com atraso $d_{\\max} = 0{,}5$ ($e = -0{,}4$ em $t = 10{,}5$) "
        "e perde a 2.ª ($f = 1$, acumulando mais $20$ u.t. até $e = -0{,}600$). "
        "O majorante analítico ($1{,}01$) fica acima desse valor porque sobre-aproxima ambos os sensores "
        "no pior instante de deriva $K P + d_{\\max}$ em simultâneo — conservador, mas direto de provar por 1-indução."
    )
    return (maj_base,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Prova de Segurança por Invariante Indutivo

    Definimos `e_invariante(S, inv, prop)` para verificar as três obrigações de 1-indução no Z3:
    1. **Base:** $\mathbf{init}(\mathsf{X}) \land \neg \mathsf{inv}(\mathsf{X})$ é `unsat`;
    2. **Preservação:** $\mathsf{inv}(\mathsf{X}) \land \mathbf{trans}(\mathsf{X}, \mathsf{X}') \land \neg \mathsf{inv}(\mathsf{X}')$ é `unsat`;
    3. **Implicação:** $\mathsf{inv}(\mathsf{X}) \land \neg \mathsf{prop}(\mathsf{X})$ é `unsat`.

    ### Construção do invariante indutivo
    Definindo o majorante do tempo desde a última receção do sensor $i$:
    $$A_i(\mathsf{X}) = \begin{cases} f_i \cdot P + x, & \text{se Canal} = \mathtt{LIVRE} \\ (f_i + 1) \cdot P + x, & \text{se Canal} = \mathtt{TRANSITO} \end{cases}$$
    impomos:
    * **Estrutura dos relógios:** $0 \le x \le P$, em `LIVRE` $y = 0$, e em `TRANSITO` $0 \le y \le d_{\max}$ e $x = y$ (pois $x$ e $y$ fazem reset juntos em `envia`);
    * **Limites por sensor $i \in \{1, 2\}$:** $0 \le f_i \le K$, $(\text{modo}_i = \mathtt{DESSINC} \implies f_i = K)$, e $(\text{modo}_i = \mathtt{SINC} \implies f_i \le K - 1 \land -(d_{\max} - d_{\min}) - \rho A_i(\mathsf{X}) \le e_i \le \rho A_i(\mathsf{X}))$.
    """)
    return


@app.function
def e_invariante(S, inv, prop, init_fn=None):
    """Verifica base, preservação e implicação de um invariante indutivo."""
    X, Y = S["estado"]("X"), S["estado"]("Y")
    s_init, s_step, s_prop = Solver(), Solver(), Solver()
    s_init.add((init_fn or S["init"])(X), Not(inv(X)))
    s_step.add(inv(X), S["trans"](X, Y), Not(inv(Y)))
    s_prop.add(inv(X), Not(prop(X)))
    r_init, r_step, r_prop = s_init.check(), s_step.check(), s_prop.check()
    return {
        "init": r_init,
        "passo": r_step,
        "prop": r_prop,
        "valido": (r_init == unsat and r_step == unsat and r_prop == unsat),
    }


@app.function
def inv_seguranca(X, params):
    #[LLM START]
    """Invariante indutivo que prova φ_Δ para qualquer número de passos."""
    P = q(params["P"])
    rho = q(params["rho"])
    d_min = q(params["d_min"])
    d_max = q(params["d_max"])
    K = params["K"]
    gap = d_max - d_min

    est_canal = And(
        X["x"] >= 0, X["x"] <= P,
        Implies(X["c_modo"] == LIVRE, X["y"] == 0),
        Implies(X["c_modo"] == TRANSITO, And(X["y"] >= 0, X["y"] <= d_max, X["x"] == X["y"])),
    )

    sensores = []
    for i in (1, 2):
        m_i, e_i, f_i = X[f"s{i}_modo"], X[f"e{i}"], X[f"f{i}"]
        A_i = If(X["c_modo"] == LIVRE, f_i * P + X["x"], (f_i + 1) * P + X["x"])
        sensores.append(And(
            f_i >= 0, f_i <= K,
            Implies(m_i == DESSINC, f_i == K),
            Implies(m_i == SINC, And(
                f_i <= K - 1,
                e_i >= -gap - rho * A_i,
                e_i <= rho * A_i,
            )),
        ))
    return And(est_canal, *sensores)
#[LLM END]

@app.cell
def _(S_base, maj_base):
    res_inv_seg = e_invariante(
        S_base,
        lambda X: inv_seguranca(X, PARAMS_BASE),
        lambda X: phi_delta(X, maj_base),
    )
    _msg = (
        r"Invariante indutivo válido ✅ — prova $\varphi_{\Delta}$ para qualquer número de passos."
        if res_inv_seg["valido"] else "Falhou ❌"
    )
    mo.md(
        f"| obrigação | resultado |\n|---|---|\n"
        f"| Base ($\\mathbf{{init}} \\land \\neg I$) | `{res_inv_seg['init']}` |\n"
        f"| Preservação ($I \\land \\mathbf{{trans}} \\land \\neg I'$) | `{res_inv_seg['passo']}` |\n"
        f"| Implicação ($I \\land \\neg \\varphi_{{\\Delta}}$) | `{res_inv_seg['prop']}` |\n\n"
        f"**Conclusão:** {_msg}"
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 6. Recuperação de um Sensor `DESSINC` sem Perdas

    Suponhamos que, a partir de um instante arbitrário em que o Sensor$_1$ está em `DESSINC`, o canal deixa de perder mensagens (`sem_perdas=True`). Introduzimos o relógio auxiliar $w$ (iniciado a $0$), que avança com $\dot w = 1$ enquanto $\text{modo}_1 = \mathtt{DESSINC}$ e pára assim que o sensor volta a `SINC`.

    A propriedade de recuperação em no máximo $L$ unidades de tempo formula-se como **segurança**:
    $$\psi_L \;\equiv\; (\text{modo}_1 = \mathtt{DESSINC}) \rightarrow w \le L$$

    * **Prova para $L = P + d_{\max}$:** usamos o invariante indutivo:
      $$I_{\text{rec}} \equiv (\text{modo}_1 = \mathtt{DESSINC}) \rightarrow \Bigl( (\text{Canal}=\mathtt{LIVRE} \land 0 \le w \le x \le P) \lor (\text{Canal}=\mathtt{TRANSITO} \land 0 \le y \le d_{\max} \land 0 \le w \le P + y) \Bigr)$$
    * **Contraexemplo para $L = P$:** por BMC, mesmo começando logo após uma `entrega` falhada (com o canal em `LIVRE` e $x \in [d_{\min}, d_{\max}]$), o sensor tem de esperar $P - x$ até ao próximo `envia` e até $d_{\max}$ até à próxima `entrega`, ultrapassando $w = P$ (até $P - d_{\min} + d_{\max} = 10{,}4$, ou $P + d_{\max} = 10{,}5$ se partisse de $x = 0$).
    """)
    return


@app.function
def init_recuperacao(X, params):
    #[LLM START]
    """Estado inicial válido da fase sem perdas: Sensor 1 em DESSINC, w = 0 e Sensor 2 consistente."""
    P, d_max = q(params["P"]), q(params["d_max"])
    K = params["K"]
    return And(
        X["t"] == 0, X["tau"] == 0, X["w"] == 0,
        X["s1_modo"] == DESSINC, X["f1"] == K,
        X["f2"] >= 0, X["f2"] <= K,
        Implies(X["s2_modo"] == DESSINC, X["f2"] == K),
        Implies(X["s2_modo"] == SINC, X["f2"] <= K - 1),
        X["x"] >= 0, X["x"] <= P,
        Or(
            And(X["c_modo"] == LIVRE, X["y"] == 0),
            And(X["c_modo"] == TRANSITO, X["y"] >= 0, X["y"] <= d_max, X["x"] == X["y"]),
        ),
    )


@app.function
def inv_recuperacao(X, params):
    """Invariante indutivo para provar recuperação em no máximo P + d_max."""
    P, d_max = q(params["P"]), q(params["d_max"])
    return Implies(
        X["s1_modo"] == DESSINC,
        Or(
            And(X["c_modo"] == LIVRE, X["x"] >= 0, X["x"] <= P, X["w"] >= 0, X["w"] <= X["x"]),
            And(X["c_modo"] == TRANSITO, X["y"] >= 0, X["y"] <= d_max, X["w"] >= 0, X["w"] <= P + X["y"]),
        ),
    )
#[LLM END]


@app.cell
def _():
    S_rec = cria_sistema(PARAMS_BASE, sem_perdas=True, com_w=True)
    _lim_ok = PARAMS_BASE["P"] + PARAMS_BASE["d_max"]
    res_inv_rec = e_invariante(
        S_rec,
        lambda X: inv_recuperacao(X, PARAMS_BASE),
        lambda X: Implies(X["s1_modo"] == DESSINC, X["w"] <= q(_lim_ok)),
        init_fn=lambda X: init_recuperacao(X, PARAMS_BASE),
    )
    res_rec_P = bmc(
        S_rec,
        lambda X: Implies(X["s1_modo"] == DESSINC, X["w"] <= q(PARAMS_BASE["P"])),
        K=6,
        init_fn=lambda X: init_recuperacao(X, PARAMS_BASE),
    )
    _tab_rec = tabela_traco(res_rec_P[1], com_w=True) if res_rec_P else "Sem contraexemplo."
    mo.md(
        f"### Prova de recuperação ($L = P + d_{{\\max}} = {fmt_n(float(_lim_ok))}$)\n\n"
        f"| obrigação | resultado |\n|---|---|\n"
        f"| Base | `{res_inv_rec['init']}` |\n"
        f"| Preservação | `{res_inv_rec['passo']}` |\n"
        f"| Implicação ($w \\le P + d_{{\\max}}$) | `{res_inv_rec['prop']}` |\n\n"
        f"### Contraexemplo para o limite $L = P = {int(PARAMS_BASE['P'])}$\n\n"
        f"{_tab_rec}"
    )
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 7. Violação da Especificação com $P = 12$ e $\delta = 1$

    Fixando $\delta = 1$ e aumentando o período de difusão para $P = 12$, o tempo entre sincronizações cresce o suficiente para que a deriva acumulada dos sensores (juntamente com a diferença de atraso na entrega) ultrapasse $\delta = 1$ com ambos os sensores ainda em `SINC`.
    """)
    return


@app.cell
def _():
    #[LLM START]
    params_p12 = dict(PARAMS_BASE, P=Fraction(12))
    S_p12 = cria_sistema(params_p12)
    res_p12 = bmc(S_p12, lambda X: phi_delta(X, Fraction(1)), K=16)

    _blocos = [mo.md("### Resultado do BMC ($P = 12$, $\\delta = 1$)")]
    if res_p12:
        _k12, _tr12 = res_p12
        _ult12 = _tr12[-1]
        _blocos.append(mo.md(
            f"Violação de $\\varphi_1$ encontrada em **$k = {_k12}$** passos "
            f"(`desvio = {fmt_n(_ult12['desvio'], 5)} > 1`).\n\n" + tabela_traco(_tr12)
        ))
        _blocos.append(plot_desvios(_tr12, Fraction(1), "P = 12, δ = 1"))
        _blocos.append(mo.md(
            f"**Explicação:** com $P = 12$, cada período permite uma deriva relativa de até $2\\rho P = 0{{,}}24$. "
            f"Combinando uma receção com atraso próximo de $d_{{\\max}}$ num sensor com perdas consecutivas nos "
            f"períodos seguintes (mantendo-se ambos em `SINC` com $f_1 = {_ult12['f1']}, f_2 = {_ult12['f2']} < 3$), "
            f"o desvio atinge $|e_1 - e_2| = {fmt_n(_ult12['desvio'], 5)} > 1$."
        ))
    else:
        _blocos.append(mo.md("Sem violação encontrada até $K = 16$."))
    mo.vstack(_blocos)
    #[LLM END]
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 8. Testes Automáticos (`pytest`)

    Validamos automaticamente todos os requisitos do enunciado:
    * os traços devolvidos pelo BMC satisfazem o FOTS (`init` e `trans`) e, em cada passo, apenas os componentes participantes no rótulo mudam de estado;
    * todos os invariantes passam em `e_invariante`;
    * o maior desvio estimado por pesquisa binária não excede o majorante analítico (e `P = 10` respeita $\varphi_1$ até `K = 16`);
    * com $P = 12$, o BMC encontra uma violação de $\varphi_1$.
    """)
    return


@app.function
def verifica_traco_fots(S, traco, init_fn=None):
    """Valida que o traço satisfaz init e trans do FOTS e que só os participantes mudam."""
    participantes = {
        "envia": {"x", "canal", "y"},
        "entrega": {"canal", "y", "s1", "e1", "f1", "s2", "e2", "f2"},
        "tempo": {"x", "canal", "y", "s1", "e1", "f1", "s2", "e2", "f2"},
    }
    todas = {"x", "canal", "y", "s1", "e1", "f1", "s2", "e2", "f2"}

    # 1. Estado inicial satisfaz init
    X0 = S["estado"](0)
    s0 = Solver()
    s0.add((init_fn or S["init"])(X0))
    for nome, expr in traco[0]["lit"].items():
        s0.add(X0[nome] == expr)
    assert s0.check() == sat, "Estado inicial não satisfaz init"

    # 2. Cada transição preserva não-participantes e satisfaz trans no Z3
    for a, b in zip(traco, traco[1:]):
        rot = b["rot"]
        assert rot in participantes
        for v in todas - participantes[rot]:
            assert a[v] == pytest.approx(b[v]) if isinstance(a[v], float) else a[v] == b[v]

        X, Y = S["estado"](0), S["estado"](1)
        st = Solver()
        st.add(S["trans"](X, Y))
        for nome, expr in a["lit"].items():
            st.add(X[nome] == expr)
        for nome, expr in b["lit"].items():
            st.add(Y[nome] == expr)
        assert st.check() == sat, f"Transição {a['k']} -> {b['k']} ({rot}) não satisfaz trans"
    return True


@app.class_definition
class TestSincronizacaoRelogios:
    """Testes pytest: `pytest sincronizacao_relogios.py`."""

    def test_bmc_delta_05_e_traco_valido(self):
        S = cria_sistema(PARAMS_BASE)
        res = bmc(S, lambda X: phi_delta(X, Fraction("0.5")), K=16)
        assert res is not None
        k, traco = res
        assert k >= 1 and traco[-1]["desvio"] > 0.5
        assert verifica_traco_fots(S, traco)

    def test_majorante_e_p10_delta_1(self):
        assert majorante_analitico(PARAMS_BASE) == Fraction(101, 100)
        S = cria_sistema(PARAMS_BASE)
        assert bmc(S, lambda X: phi_delta(X, Fraction(1)), K=16) is None

    def test_invariante_seguranca(self):
        S = cria_sistema(PARAMS_BASE)
        maj = majorante_analitico(PARAMS_BASE)
        res = e_invariante(S, lambda X: inv_seguranca(X, PARAMS_BASE), lambda X: phi_delta(X, maj))
        assert res["valido"]

    def test_pesquisa_binaria_abaixo_majorante(self):
        S = cria_sistema(PARAMS_BASE)
        maj = majorante_analitico(PARAMS_BASE)
        est = maior_desvio(S, k=8, precisao=Fraction("0.05"))
        assert est <= maj

    def test_recuperacao_e_contraexemplo_P(self):
        S_rec = cria_sistema(PARAMS_BASE, sem_perdas=True, com_w=True)
        lim = PARAMS_BASE["P"] + PARAMS_BASE["d_max"]
        init_rec = lambda X: init_recuperacao(X, PARAMS_BASE)
        res_inv = e_invariante(
            S_rec,
            lambda X: inv_recuperacao(X, PARAMS_BASE),
            lambda X: Implies(X["s1_modo"] == DESSINC, X["w"] <= q(lim)),
            init_fn=init_rec,
        )
        assert res_inv["valido"]
        res_ce = bmc(
            S_rec,
            lambda X: Implies(X["s1_modo"] == DESSINC, X["w"] <= q(PARAMS_BASE["P"])),
            K=6,
            init_fn=init_rec,
        )
        assert res_ce is not None and res_ce[1][-1]["w"] > float(PARAMS_BASE["P"])
        assert verifica_traco_fots(S_rec, res_ce[1], init_fn=init_rec)

    def test_p12_viola_delta_1(self):
        S = cria_sistema(dict(PARAMS_BASE, P=Fraction(12)))
        res = bmc(S, lambda X: phi_delta(X, Fraction(1)), K=16)
        assert res is not None and res[1][-1]["desvio"] > 1.0
        assert verifica_traco_fots(S, res[1])


@app.cell
def _():
    mo.md(r"""
    ## 9. Documentação e Entrega

    ### Porque escolhemos o Z3 (LRA e SMT) para este problema?
    Utilizámos o **Z3 Solver** — em **aritmética linear real (LRA)** com constantes racionais exatas (`Fraction` / `Q`) e tipos enumerados (`EnumSort`) para modos e rótulos — porque nos permitiu modelar fielmente a composição paralela dos quatro autómatos híbridos ($\text{Mestre} \parallel \text{Canal} \parallel \text{Sensor}_1 \parallel \text{Sensor}_2$), executar *Bounded Model Checking* (BMC) incremental com `push`/`pop` e provar formalmente invariantes indutivos por 1-indução.

    ### Porque é que a combinação BMC + Pesquisa Binária + Invariantes Indutivos é importante?
    O **BMC** permite encontrar contraexemplos concretos (como a violação de $\varphi_{0,5}$, a insuficiência do limite $P$ na recuperação e a violação de $\varphi_1$ com $P = 12$) e suporta a **pesquisa binária** para estimar o maior desvio alcançável num horizonte finito. No entanto, o BMC não prova segurança para qualquer número de passos: é a mudança de variável para o desvio relativo $e_i = c_i - T$ aliada aos **invariantes indutivos** (`e_invariante`) que fecha a prova de segurança ($\varphi_\Delta$) e o tempo máximo de recuperação ($P + d_{\max}$) para todo o horizonte infinito.

    ### Uso de Ferramentas LLM (Registo de Diálogo)
    O link para o diálogo integral com o LLM está disponível aqui: **https://share.gemini.google/KTXcZfBHEJzl**


    Durante o desenvolvimento, o uso do LLM focou-se em três pilares:
    1. **Modelação e Composição Paralela:** Desenho dos quatro autómatos híbridos em Mermaid, mudança de variável $e_i = c_i - T$ para manter o sistema em LRA, e implementação modular de `mestre`, `canal`, `sensor(i)` e `compoe` sincronizada por rótulos (`envia`, `entrega`, `tempo`).
    2. **Verificação e Provas Formais:** Implementação do BMC incremental (`push`/`pop`), pesquisa binária (`maior_desvio`), dedução do majorante analítico $\Delta_{\text{analítico}}$, construção do invariante indutivo de segurança e formulação da recuperação como segurança com o relógio auxiliar $w$.
    3. **Validação e Formatação em Marimo:** Alinhamento com a estrutura do Capítulo 5 (`with app.setup:`, uma definição por célula), apresentação dos traços em tabelas Markdown e gráficos `matplotlib`, e validação automática de todos os requisitos com `pytest`.
    """)
    return


if __name__ == "__main__":
    app.run()
