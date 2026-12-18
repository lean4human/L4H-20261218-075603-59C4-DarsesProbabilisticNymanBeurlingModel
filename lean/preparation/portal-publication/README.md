# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Darses’s probabilistic Nyman–Beurling model

## Original statement

    Does there exist a model as specified and a single sequence $(\alpha_n,\beta_n)_{n\ge1}$ of positive real parameter pairs with the following properties?
    
    For every fixed $s\in\mathbb C$ with $1/2<\Re(s)<1$, the same sequence satisfies
    
    $$\lim_{n\to\infty}r_{n,\alpha_n,\beta_n}(s)=0,\qquad\text{(3)}$$
    
    $$\liminf_{n\to\infty}|\mathcal T_{n,\alpha_n,\beta_n}(s)|>0.\qquad\text{(4)}$$
    
    For all $j\ge1$ and $\alpha,\beta>0$, there are real bounds $a_{j,\alpha,\beta}$ and $b_{j,\alpha}$, the latter depending only on $j$ and $\alpha$, with
    
    $$\frac{A_{j,\alpha,\beta}}{A_{j-1,\alpha,\beta}}\le a_{j,\alpha,\beta}<b_{j,\alpha}\le\frac{B_{j,\alpha}}{B_{j-1,\alpha}}.\qquad\text{(6)}$$
    
    For every such triple there is $\varepsilon_{j,\alpha,\beta}\in(0,1)$ satisfying $a_{j,\alpha,\beta}\le(1-\varepsilon_{j,\alpha,\beta})b_{j,\alpha}$. Along the same sequence require
    
    $$\liminf_{n\to\infty}\|T_{\beta_n}\|_{\mathcal H}^2\prod_{j=2}^n(1-\varepsilon_{j,\alpha_n,\beta_n})=0.\qquad\text{(7)}$$
    
    Conditions (6) and (7) are required unconditionally.

## Source or original work

    Sébastien Darses, Study GRH via pNB (S’il vous plaît), arXiv:2612.18792v1 (2026), pp. 1–3. The question is in Section 4 on p. 3.

## Definitions and assumptions

    Take any probability space $(\Omega,\mathcal F,\mathbb P)$. For every $k\ge1$ and $\alpha>0$, the real random variable $X_{k,\alpha}$ is integrable and positive almost surely. For every $\beta>0$, $T_\beta$ belongs to the real Hilbert space $\mathcal H=L^2(\Omega\times(0,\infty),\mathbb P\otimes dt)$.
    
    Write $e_{k,\alpha}(\omega,t)=\{X_{k,\alpha}(\omega)/t\}$, where $\{u\}=u-\lfloor u\rfloor$. Define the Gram determinants in $\mathcal H$ by $A_{j,\alpha,\beta}=\operatorname{Gram}_{\mathcal H}(T_\beta,e_{1,\alpha},\ldots,e_{j,\alpha})$ and $B_{j,\alpha}=\operatorname{Gram}_{\mathcal H}(e_{1,\alpha},\ldots,e_{j,\alpha})$. Both must be positive at every size and for every positive parameter pair. At size zero, $A_{0,\alpha,\beta}=\|T_\beta\|_{\mathcal H}^2$ and $B_{0,\alpha}=1$.
    
    For $n\ge1$ let $\Theta_{n,\alpha}=\max_{1\le k\le n}X_{k,\alpha}$ and $I_{n,\alpha}=\mathbf 1_{\{\Theta_{n,\alpha}\le1\}}$. Define
    
    $$r_{n,\alpha,\beta}(s)=\max\left(\mathbb E\left|\int_1^\infty I_{n,\alpha}T_\beta(t)t^{s-1}\,dt\right|^2,\ \mathbb E\int_1^\infty I_{n,\alpha}|T_\beta(t)|^2\,dt\right),$$
    
    $$\mathcal T_{n,\alpha,\beta}(s)=\mathbb E\int_0^\infty I_{n,\alpha}T_\beta(t)t^{s-1}\,dt.$$
    
    For every $n\ge1$ and $s\in\mathbb C$ with $1/2<\Re(s)<1$, at the common pair $(\alpha(n),\beta(n))$ the event-weighted time integrals exist almost surely and the expectations are finite.
