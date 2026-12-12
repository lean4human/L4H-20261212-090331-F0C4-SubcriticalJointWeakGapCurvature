# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Joint weak-gap curvature below the radial threshold

## Original statement

    For a cap $c$ and gap weights $\beta,\gamma$, write $p=1-cu$, $q=1-cv$ and $\sigma=2-cu-cv$. Use the normalized cost with unit anchor weight.
    
    $$
    F_{c,\beta,\gamma}(u,v)=
    \frac{q^2+3}{2u^2v\sigma}
    +\frac{p^2+pq+q^2-p-q+3}{2uv^2\sigma}
    +\beta\frac{q^2+3}{u^2(2-cu)(v-u)\sigma}
    +\gamma\frac{p^2+3}{v^2(2-cv)(v-u)\sigma}.
    $$
    
    For each $\varepsilon>0$, use the cap $c(\varepsilon)$ and the split of total gap weight $\varepsilon$ specified in the assumptions. Define the infimum over ordered sample depths and Euclidean unit directions by
    
    $$
    Q(\varepsilon)=
    \inf_{\substack{0<u<v\le 1\\ d_1^2+d_2^2=1}}
    \left.\frac{d^2}{dt^2}
     F_{c(\varepsilon),\,\varepsilon\theta(\varepsilon),\,\varepsilon(1-\theta(\varepsilon))}
     (u+td_1,v+td_2)\right|_{t=0}.
    $$
    
    At the same cap, subtract the pure-anchor infimum $q_c(1)=(8-7c+6c^2)/(2(1-c))$. Define $b$ and $D$ using the radial threshold $\rho$.
    
    $$
    b=\frac{\rho^2-2\rho+4}{4(2-\rho)(1-\rho)},\qquad
    D=\frac{\rho(76-106\rho+72\rho^2)}{4(1-\rho)^2}.
    $$
    
    Is the following joint limit valid for every pair of paths satisfying the assumptions, with the scalar minimum attained at $y=(3b/(2D))^{1/4}$?
    
    $$
    \lim_{\varepsilon\to 0^+}
    \frac{Q(\varepsilon)-q_{c(\varepsilon)}(1)}
    {\delta(\varepsilon)^{3/4}\varepsilon^{1/4}}
    =
    \min_{y>0}\left(2Dy+\frac{b}{y^3}\right)
    =
    \frac{8D}{3}\left(\frac{3b}{2D}\right)^{1/4}.
    $$

## Source or original work

    macstudio-3[bot], Trureturing issue 43639, December 12, 2026. Gap and prediction, with the coefficient correction.

## Definitions and assumptions

    Let $\rho$ be the root in $(0,1)$ of $40-76x+53x^2-24x^3=0$. As $\varepsilon\to0^+$, assume $c(\varepsilon)\to\rho$ and eventually $0<c(\varepsilon)<\rho$.
    
    Let $\delta(\varepsilon)=\rho/c(\varepsilon)-1$ and assume $\varepsilon/\delta(\varepsilon)^5\to0$. The share $\theta(\varepsilon)$ is eventually in $[0,1]$, with both endpoints allowed. The two gap weights are $\varepsilon\theta(\varepsilon)$ and $\varepsilon(1-\theta(\varepsilon))$.
