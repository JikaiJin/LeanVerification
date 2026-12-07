# The corrected paper and its Lean formalization — cate_lr_nov22

For each result of the corrected paper: its statement, the Lean declaration that states it, whether that declaration is proved, and how the two statements correspond phrase by phrase. A result stated differently from the original paper is marked "corrected"; the report says what changed and why.

## Lemma 2.4

**Statement.** \label{lem:mixed-bias} Hold a nuisance pair $(\hat g,\hat m)$ fixed, and put $\nu_g=\hat g-g_0$ and $\nu_a=\hat a-a_0$. Then \begin{equation}\label{eq:exact-bias} \begin{aligned} b(X)&:=\E[Y_{\rm DR}(Z;\hat g,\hat a)\mid X]-\theta_0(X) =-\E[\nu_a(D,X)\nu_g(D,X)\mid X]\\ &=\{\hat m(X)-m_0(X)\}\Bigl\{\frac{\nu_g(1,X)}{\hat m(X)} +\frac{\nu_g(0,X)}{1-\hat m(X)}\Bigr\}. \end{aligned} \end{equation}

**Lean.** `Papers.CateLrNov22.Results.mixedBias` — `lean/Papers/CateLrNov22/Helpers/MixedBias.lean:39`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Hold a nuisance pair $(\hat g,\hat m)$ fixed, | `hatG : Bool → X → ℝ`<br>`hatM : X → ℝ` |
| and put $\nu_g=\hat g-g_0$ | then `Assumptions.pin1 S hatG hatM` |
| and $\nu_a=\hat a-a_0$. | then `Assumptions.pin1 S hatG hatM` |
| Then \begin{equation} \begin{aligned} b(X)&:=\E[Y_{\rm DR}(Z;\hat g,\hat a)\mid X]-\theta_0(X) =-\E[\nu_a(D,X)\nu_g(D,X)\mid X]\\ &=\{\hat m(X)-m_0(X)\}\Bigl\{\frac{\nu_g(1,X)}{\hat m(X)} +\frac{\nu_g(0,X)}{1-\hat m(X)}\Bigr\}. \end{aligned} \end{equation} | then `Assumptions.pin1 S hatG hatM` |

Lean also declares what the paper leaves implicit (the objects and their types): `P : Causalean.PO.POSystem`, `X : Type*`, `MeasurableSpace X`, `S : Prior.ObservationSystem (P := P) (X := X)`, `co Ymin Ymax : ℝ`.

Lean assumes conditions that the paper's text does not state: `hco : 0 < co`, `hfixed : Assumptions.mixedBiasFixed hatG hatM co Ymin Ymax`, `hconsistency : Assumptions.unconfoundednessConsistency S`, `hindependence : Assumptions.unconfoundednessIndependence S`, `hoverlap : Assumptions.constantOverlap S`, `houtcome : Assumptions.outcomeBounded S Ymin Ymax (Ymax-Ymin)`, `hpredictions : Assumptions.predictionsMeasurable (fun _ : Fin 1 => (Finset.univ : Finset (Fin 1))) (fun _ p => hatG p.2.1 p.2.2) (fun _ p => hatM p.2)`, `hpin : Assumptions.pin11 S`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- hypothesis added to the Lean statement (faithful-refinement): 0 < co: the nuisance propensity clipping constant is positive.
- definition of the paper: Throughout, $\gH\subset L_2(P_X)$ is a closed convex target class, $\Pi_\gH$ is the $L_2(P_X)$-projection onto $\gH$, and $\theta_0^\gH:=\Pi_\gH\theta_0$ is the projected CATE target. → `projectedCate` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:34`)
- definition of the paper: $\theta_0(x)=\E[Y(1)-Y(0)\mid X=x]=g_0(1,x)-g_0(0,x)$ for $P_X$-a.e.\ $x$. → `cateIdentificationBundle` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:220`)
- definition of the paper: We observe i.i.d.\ copies $Z_i=(X_i,D_i,Y_i)$, $i=1,\ldots,n$, of $Z=(X,D,Y)$, where $X\in\gX\subset\R^d$ ($d\ge1$) is a covariate vector, $D\in\{0,1\}$ is a binary treatment and $Y$ is the outcome. Write $m_0(x)=\E[D\mid X=x]$ for the propensity score and $g_0(a,x)=\E[Y\mid D=a,X=x]$ for the outcome regression, so that \begin{equation} \label{model} \begin{aligned} Y &= g_0(D,X) + U, &&\E[U\mid D,X]=0, \\ D &= m_0(X) + V, &&\E[V\mid X]=0. \end{aligned} \end{equation} We write $P_X$ for the law of $X$, $P_{DX}$ for the law of $(D,X)$, $\gZ=\gX\times\{0,1\}\times\gY$ for the sample space and $P_{m,g}$ for the law of one observation. → `observationModel` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:66`)
- definition of the paper: Write the Riesz representer as $a_0(D,X)=\tfrac{D}{m_0(X)}-\tfrac{1-D}{1-m_0(X)}$ and the doubly robust pseudo-outcome as $Y_{\mathrm{DR}}(Z;g,a)=g(1,X)-g(0,X)+a(D,X)(Y-g(D,X))$. → `drPseudoOutcome` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:28`)
- definition of the paper: put $\nu_g=\hat g-g_0$ and $\nu_a=\hat a-a_0$. → `mixedBiasErrors` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:38`)
- condition of the paper: Hold a nuisance pair $(\hat g,\hat m)$ fixed, → `Assumptions.mixedBiasFixed` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:49`)
- condition of the paper: The potential outcomes satisfy consistency, $Y=D Y(1)+(1-D)Y(0)$ → `Assumptions.unconfoundednessConsistency` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:29`)
- condition of the paper: $(Y(1),Y(0))\perp D\mid X$ → `Assumptions.unconfoundednessIndependence` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:37`)
- condition of the paper: \label{asmp:constant-overlap} There exists a constant $c_o\in(0,1/2)$ such that $c_o\le m_0(x)\le 1-c_o$ a.s. → `Assumptions.constantOverlap` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:82`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- condition of the paper: For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, → `Assumptions.outcomeBounded` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:43`)
- condition of the paper: We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. → `Assumptions.predictionsMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:66`)

## Theorem 3.4

**Statement.** \label{thm:lr-minimax} Fix $r\in[2,\infty]$, $R>0$, $\gamma\in(0,1/2)$, $c\in(0,1/4)$ and the kernel parameters, take $\gH=H_R$, and let $\mathcal C$ be a family of reference pairs as in Section~\ref{sec:setup}. Consider one of the following cases. \begin{enumerate}[label=(\roman*),leftmargin=*] \item Polynomial-spectrum case. Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty} hold, together with either Assumption~\ref{asmp:tiled-packet}, or $r=2$ and Assumptions~\ref{asmp:localized-packet} and~\ref{asmp:capacity-two-sided}, all with the same $p$. Put $S_n=S_{\rm poly}$ and $N_r=N_{{\rm poly},r}$. \item Gaussian case. $H$ is the RKHS of $K_\sigma$ on $[0,1]^d$. Put $S_n=S_{\rm gau}$ and $N_r=N_{{\rm gau},r}$. \end{enumerate} For all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, \begin{equation}\label{eq:lr-minimax} \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\{\varepsilon_g,\,S_n+N_r\}. \end{equation} The upper bound is attained by the procedure that returns $\theta_{\rm ref}$ when $\varepsilon_g\le S_n+N_r$ and otherwise runs the DR-learner~\eqref{eq:general-dr} with the reference pair as its nuisances ($L=1$). The DR-learner alone attains~\eqref{eq:lr-minimax} whenever $\varepsilon_g\ge c_0S_n$ for a fixed $c_0>0$. The constants depend on the fixed kernel, $R,r,c,\gamma,c_0$ and the constants in the assumptions.

**Lean.** `Papers.CateLrNov22.Results.lrMinimax` — `lean/Papers/CateLrNov22/T1.lean:34`

**Status.** proved in Lean, under 10 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$, | `r : ℝ≥0∞`<br>`hr : 2 ≤ r`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| $R>0$, | `R c gamma c0 : ℝ`<br>`hR : 0 < R`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| $\gamma\in(0,1/2)$, | `R c gamma c0 : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2` |
| $c\in(0,1/4)$ and the kernel parameters, take $\gH=H_R$, | `R c gamma c0 : ℝ`<br>`hc : 0 < c`<br>`hc1 : c < 1/4`<br>`p cLambda CLambda CInfinity sigma : ℝ`<br>then `rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc` |
| and let $\mathcal C$ be a family of reference pairs as in Section~\ref{sec:setup}. | `C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}`<br>`hfamily : referenceFamily c C`<br>`hmeas : ∀ ref ∈ C.1, measurablePair ref` |
| Consider one of the following cases. | `Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| \begin{enumerate}[label=(\roman*),leftmargin=*] \item Polynomial-spectrum case. | — (no Lean counterpart recorded) |
| Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty} hold, together with either Assumption~\ref{asmp:tiled-packet}, or $r=2$ and Assumptions~\ref{asmp:localized-packet} and~\ref{asmp:capacity-two-sided}, all with the same $p$. | `Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| Put $S_n=S_{\rm poly}$ | `∀ sc : Scales`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| and $N_r=N_{{\rm poly},r}$. | `∀ sc : Scales`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| \item Gaussian case. | — (no Lean counterpart recorded) |
| $H$ is the RKHS of $K_\sigma$ on $[0,1]^d$. | `d : ℕ`<br>`H : Type*`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| Put $S_n=S_{\rm gau}$ | `∀ sc : Scales`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| and $N_r=N_{{\rm gau},r}$. \end{enumerate} | `∀ sc : Scales`<br>`Assumptions.pin2 data r R p cLambda CLambda CInfinity sigma sc` |
| For all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, | then `rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc` |
| \begin{equation} \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\{\varepsilon_g,\,S_n+N_r\}. \end{equation} | then `rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc` |
| The upper bound is attained by the procedure that returns $\theta_{\rm ref}$ when $\varepsilon_g\le S_n+N_r$ and otherwise runs the DR-learner~\eqref{eq:general-dr} with the reference pair as its nuisances ($L=1$). | then `rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc` |
| The DR-learner alone attains~\eqref{eq:lr-minimax} whenever $\varepsilon_g\ge c_0S_n$ for a fixed $c_0>0$. | `R c gamma c0 : ℝ`<br>`hc0 : 0 < c0`<br>then `rkhsMinimaxConclusion r R c gamma c0 (kernelBound H) (priorKernelSetup H hk) hR hc hc1 C.1 sc` |
| The constants depend on the fixed kernel, $R,r,c,\gamma,c_0$ and the constants in the assumptions. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `let data := mercer_system (cubeMeasure d) eigen`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: On $\mathcal E_{\rm nuis}$, the four displayed bounds hold for every $k\in\{1,\ldots,L\}$ and every $s\in[1,r]$, with $2^{1/\infty}:=1$. → `Assumptions.pin13` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:100`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- condition of the paper: \label{asmp:l-infty} For the exponent $p$ of Assumption~\ref{asmp:capacity-cond} there is $C_\infty<\infty$ such that $\|f\|_\infty\le C_\infty\|f\|_H^{p}\|f\|_2^{1-p}$ for every $f\in H$. → `Assumptions.lInfty` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:53`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- condition of the paper: \label{asmp:capacity-two-sided} There are $0<c_\lambda\le C_\lambda<\infty$ and $p\in(0,1)$ such that $c_\lambda j^{-1/p}\le\lambda_j\le C_\lambda j^{-1/p}$ for every $j\ge1$. → `Assumptions.capacityTwoSided` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:44`)
- definition of the paper: \begin{equation}\label{eq:sa-global-risk} \begin{aligned} \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &:=\inf_{\hat\theta}\sup_{(\bar g,\bar m)\in\mathcal C} \sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma}\\ &\hspace{3em}\left(\dist_\gH\bigl(\hat\theta(Z_1,\ldots,Z_n;\bar g,\bar m), \theta_0\bigr)\right). \end{aligned} \end{equation} → `saGlobalRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:45`)
- definition of the paper: We let $\mathcal C$ be any family of reference pairs satisfying Assumption~\ref{asmp:estimator-bounded} that contains the constant pair $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. → `referenceFamily` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:28`)
- definition of the paper: Let $\theta_{\rm ref}:=\Pi_\gH\{\bar g(1,\cdot)-\bar g(0,\cdot)\}$ be the projection of its outcome difference. → `referenceEstimator` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:50`)
- definition of the paper: \begin{equation}\label{eq:reference-upper} \dist_\gH(\theta_{\rm ref},\theta_0) \le2\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_2\le2\varepsilon_g . \end{equation} → `referenceUpper` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:83`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- condition of the paper: \label{asmp:estimator-bounded} The reference functions satisfy $2c\le\bar m,\bar g(0,\cdot),\bar g(1,\cdot)\le1-2c$ almost surely. → `Assumptions.estimatorBounded` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:23`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)

## Theorem 3.5

**Statement.** \label{thm:lr-rkhs-upper} Let $r\in[2,\infty]$, and assume that Assumptions~\ref{asmp:unconfoundedness}, \ref{asmp:constant-overlap} and~\ref{asmp:nuisance-error} hold and that the outcome lies in an interval of length $M_Y$. Let $P_X$ be uniform on $[0,1]^d$ and $\gH=H_R$. In the polynomial-spectrum case assume Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty}, and put $(S_n,N_r)=(S_{\rm poly},N_{{\rm poly},r})$. In the Gaussian case let $H$ be the RKHS of $K_\sigma$ on $[0,1]^d$, and put $(S_n,N_r)=(S_{\rm gau},N_{{\rm gau},r})$. For all $n\ge n_0$ and $0<\delta<1$, the cross-fitted DR-learner satisfies, with probability at least $1-\delta-\delta_{\rm nuis}$, \begin{equation}\label{eq:lr-final-rate} \|\hat\theta-\theta_0^\gH\|_2 \le C\left\{S_n+\sqrt{\frac{\log(8L/\delta)}n}+N_r\right\}. \end{equation} The constants $C,n_0$ depend only on the fixed kernel, $R,L,c_o,M_Y,r$ and the constants in the assumptions.

**Lean.** `Papers.CateLrNov22.Results.lrRkhsUpper` — `lean/Papers/CateLrNov22/T2.lean:35`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $r\in[2,\infty]$, | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| and assume that Assumptions~\ref{asmp:unconfoundedness}, \ref{asmp:constant-overlap} and~\ref{asmp:nuisance-error} hold and that the outcome lies in an interval of length $M_Y$. | `eg em delta dn : ℝ`<br>`Assumptions.unconfoundednessConsistency S`<br>`Assumptions.unconfoundednessIndependence S`<br>`Prior.overlapAt S co`<br>`Assumptions.nuisanceErrorIndex r`<br>`∀ hEvent : Assumptions.nuisanceErrorEvent S r (Prior.clippedRegression fold rawG Ymin Ymax) (Prior.clippedPropensity fold rawM co) eg em dn`<br>`Assumptions.nuisanceErrorRadii eg em`<br>`Assumptions.lrRkhsUpperOutcomes S Ymin Ymax MY`<br>`Assumptions.pin11 S` |
| Let $P_X$ be uniform on $[0,1]^d$ and $\gH=H_R$. | `d : ℕ`<br>`Assumptions.lrRkhsUpperDesign (H := H) (Prior.designLaw S) (Prior.kernelL2 (Prior.designLaw S) '' {f : H | ‖f‖ ≤ R}) R` |
| In the polynomial-spectrum case assume Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty}, | `p Cl Ci sigma : ℝ`<br>`hcase : Prior.assumption_pin_1 data.1 r R p Cl Ci sigma sc` |
| and put $(S_n,N_r)=(S_{\rm poly},N_{{\rm poly},r})$. | `sc : Prior.Scales`<br>`hcase : Prior.assumption_pin_1 data.1 r R p Cl Ci sigma sc` |
| In the Gaussian case let $H$ be the RKHS of $K_\sigma$ on $[0,1]^d$, | `H : Type*`<br>`p Cl Ci sigma : ℝ`<br>`hcase : Prior.assumption_pin_1 data.1 r R p Cl Ci sigma sc` |
| and put $(S_n,N_r)=(S_{\rm gau},N_{{\rm gau},r})$. | `sc : Prior.Scales`<br>`hcase : Prior.assumption_pin_1 data.1 r R p Cl Ci sigma sc` |
| For all $n\ge n_0$ | then `∃ n0 : ℕ,`<br>`n : ℕ`<br>`n0 ≤ n` |
| and $0<\delta<1$, the cross-fitted DR-learner satisfies, | `∀ fold : Fin L → Finset (Fin n)`<br>`∀ T : Prior.rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax`<br>`eg em delta dn : ℝ`<br>`0 < delta`<br>`delta < 1` |
| with probability at least $1-\delta-\delta_{\rm nuis}$, | then `ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s | ‖Prior.kernelL2 (cubeMeasure d) (T.1 s)- Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))‖ ≤ C*(sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n)+sc.2 eg em)}` |
| \begin{equation} \\|\hat\theta-\theta_0^\gH\\|_2 \le C\left\{S_n+\sqrt{\frac{\log(8L/\delta)}n}+N_r\right\}. \end{equation} | then `∃ C : ℝ,`<br>then `ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s | ‖Prior.kernelL2 (cubeMeasure d) (T.1 s)- Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))‖ ≤ C*(sc.1 n+Real.sqrt (Real.log (8*(L : ℝ)/delta)/n)+sc.2 eg em)}` |
| The constants $C,n_0$ depend only on the fixed kernel, $R,L,c_o,M_Y,r$ and the constants in the assumptions. | `R co MY : ℝ`<br>`L : ℕ`<br>then `∃ C : ℝ,`<br>then `∃ n0 : ℕ,` |

Lean also declares what the paper leaves implicit (the objects and their types): `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `∀ Ymin Ymax : ℝ`, `P : Causalean.PO.POSystem.{0,0,0}`, `S : Prior.ObservationSystem (P := P) (X := Cube d)`, `∀ input : Prior.NuisanceInput (X := Cube d) fold`, `let rawG := Prior.nuisanceRegression fold input`, `let rawM := Prior.nuisancePropensity fold input`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hR : 0 < R`, `hL : 1 ≤ L`, `hk : Assumptions.rkhsSetup H`, `1 ≤ n`, `Prior.balancedFolds fold`, `Assumptions.predictionsMeasurable fold rawG rawM`, `Assumptions.learnerMeasurable (cubeMeasure d) (fun s => Prior.kernelL2 (cubeMeasure d) (T.1 s))`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: On $\mathcal E_{\rm nuis}$, the four displayed bounds hold for every $k\in\{1,\ldots,L\}$ and every $s\in[1,r]$, with $2^{1/\infty}:=1$. → `Assumptions.pin13` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:100`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- definition of the paper: Throughout, $\gH\subset L_2(P_X)$ is a closed convex target class, $\Pi_\gH$ is the $L_2(P_X)$-projection onto $\gH$, and $\theta_0^\gH:=\Pi_\gH\theta_0$ is the projected CATE target. → `projectedCate` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:34`)
- definition of the paper: $\theta_0(x)=\E[Y(1)-Y(0)\mid X=x]=g_0(1,x)-g_0(0,x)$ for $P_X$-a.e.\ $x$. → `cateIdentificationBundle` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:220`)
- definition of the paper: We observe i.i.d.\ copies $Z_i=(X_i,D_i,Y_i)$, $i=1,\ldots,n$, of $Z=(X,D,Y)$, where $X\in\gX\subset\R^d$ ($d\ge1$) is a covariate vector, $D\in\{0,1\}$ is a binary treatment and $Y$ is the outcome. Write $m_0(x)=\E[D\mid X=x]$ for the propensity score and $g_0(a,x)=\E[Y\mid D=a,X=x]$ for the outcome regression, so that \begin{equation} \label{model} \begin{aligned} Y &= g_0(D,X) + U, &&\E[U\mid D,X]=0, \\ D &= m_0(X) + V, &&\E[V\mid X]=0. \end{aligned} \end{equation} We write $P_X$ for the law of $X$, $P_{DX}$ for the law of $(D,X)$, $\gZ=\gX\times\{0,1\}\times\gY$ for the sample space and $P_{m,g}$ for the law of one observation. → `observationModel` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:66`)
- condition of the paper: The potential outcomes satisfy consistency, $Y=D Y(1)+(1-D)Y(0)$ → `Assumptions.unconfoundednessConsistency` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:29`)
- condition of the paper: $(Y(1),Y(0))\perp D\mid X$ → `Assumptions.unconfoundednessIndependence` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:37`)
- condition of the paper: \label{asmp:constant-overlap} There exists a constant $c_o\in(0,1/2)$ such that $c_o\le m_0(x)\le 1-c_o$ a.s. → `Assumptions.constantOverlap` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:82`)
- condition of the paper: Fix $r\in[1,\infty]$. → `Assumptions.nuisanceErrorIndex` (`lean/Papers/CateLrNov22/Basic.lean:46`)
- condition of the paper: There is an event $\mathcal E_{\rm nuis}$ of probability at least $1-\delta_{\rm nuis}$ on which the nuisance estimates satisfy \begin{equation}\label{eq:lr-nuisance-event} \max_{k\le L}\max_{a\in\{0,1\}}\|\hat g^{(-k)}(a,\cdot)-g_0(a,\cdot)\|_{P_X,r} \le\varepsilon_g, \qquad \max_{k\le L}\|\hat m^{(-k)}-m_0\|_{P_X,r}\le\varepsilon_m . \end{equation} → `Assumptions.nuisanceErrorEvent` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:58`)
- condition of the paper: The error radii $\varepsilon_g,\varepsilon_m\ge0$ are nonrandom. → `Assumptions.nuisanceErrorRadii` (`lean/Papers/CateLrNov22/Basic.lean:51`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- definition of the paper: Write the Riesz representer as $a_0(D,X)=\tfrac{D}{m_0(X)}-\tfrac{1-D}{1-m_0(X)}$ and the doubly robust pseudo-outcome as $Y_{\mathrm{DR}}(Z;g,a)=g(1,X)-g(0,X)+a(D,X)(Y-g(D,X))$. → `drPseudoOutcome` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:28`)
- condition of the paper: We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. → `Assumptions.predictionsMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:66`)
- condition of the paper: We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `Assumptions.learnerMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:73`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- condition of the paper: \label{asmp:l-infty} For the exponent $p$ of Assumption~\ref{asmp:capacity-cond} there is $C_\infty<\infty$ such that $\|f\|_\infty\le C_\infty\|f\|_H^{p}\|f\|_2^{1-p}$ for every $f\in H$. → `Assumptions.lInfty` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:53`)
- condition of the paper: and that the outcome lies in an interval of length $M_Y$. → `Assumptions.lrRkhsUpperOutcomes` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:48`)
- condition of the paper: Let $P_X$ be uniform on $[0,1]^d$ and $\gH=H_R$. → `Assumptions.lrRkhsUpperDesign` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:119`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: Throughout this subsection $\gH=H_R$, $\theta_*=\theta_0^\gH$, and the constants may depend on $R,L,\kappa,c_o,M_Y$ and the fixed kernel. → `rkhsUpperTarget` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:127`)
- definition of the paper: \begin{equation}\label{eq:fold-nuisance-norms} \|\nu_{a,k}\|_{P_{DX},s}\le c_o^{-2}\varepsilon_m,\quad \|\nu_{g,k}\|_{P_{DX},s}\le2^{1/s}\varepsilon_g,\quad \|\nu_{a,k}\|_\infty\le 1/c_o,\quad \|\nu_{g,k}\|_\infty\le M_Y, \end{equation} → `foldNuisanceNorms` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:87`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)

## Theorem 3.6

**Statement.** \label{thm:lr-rkhs-lower} Fix $d\ge1$, $r\in[2,\infty]$, $\gamma\in(0,1/2)$, $R>0$ and $c\in(0,1/4)$, and take $\gH=H_R$. In the polynomial-spectrum case assume Assumption~\ref{asmp:localized-packet} and put $N_r=N_{{\rm poly},r}$. In the Gaussian case put $N_r=N_{{\rm gau},r}$. For every $n\ge1$ and all sufficiently small $\varepsilon_g,\varepsilon_m>0$, \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_rN_r . \] The constant and the threshold on the error radii depend on the fixed class and on $R,r,c,\gamma$.

**Lean.** `Papers.CateLrNov22.Results.lrRkhsLower` — `lean/Papers/CateLrNov22/T3.lean:34`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $d\ge1$, | `d : ℕ`<br>`hd : 1 ≤ d` |
| $r\in[2,\infty]$, | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| $\gamma\in(0,1/2)$, | `R c gamma p sigma : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2` |
| $R>0$ | `R c gamma p sigma : ℝ`<br>`hR : 0 < R` |
| and $c\in(0,1/4)$, | `R c gamma p sigma : ℝ`<br>`hc : 0 < c`<br>`hc1 : c < 1/4` |
| and take $\gH=H_R$. | `H : Type*`<br>then `ENNReal.ofReal (cr*sc.2 eg em) ≤ localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| In the polynomial-spectrum case assume Assumption~\ref{asmp:localized-packet} and put $N_r=N_{{\rm poly},r}$. | `∀ sc : Scales`<br>`Assumptions.localizedPacketIndex p`<br>`Assumptions.localizedPacket (H := H) (cubeMeasure d) p`<br>`sc = polynomialScales r R p` |
| In the Gaussian case put $N_r=N_{{\rm gau},r}$. | `∀ sc : Scales`<br>`assumption_lr_minimax_gaussian_case d sigma (H := H)`<br>`sc = gaussianScales r R d` |
| For every $n\ge1$ and all sufficiently small $\varepsilon_g,\varepsilon_m>0$, | then `∃ cr eps0 : ℝ,`<br>then `0 < eps0`<br>`∀ n : ℕ`<br>`1 ≤ n`<br>`∀ eg em : ℝ`<br>`0 < eg`<br>`eg ≤ eps0`<br>`0 < em`<br>`em ≤ eps0` |
| \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_rN_r . \] | then `∃ cr eps0 : ℝ,`<br>then `0 < cr`<br>then `ENNReal.ofReal (cr*sc.2 eg em) ≤ localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| The constant and the threshold on the error radii depend on the fixed class and on $R,r,c,\gamma$. | then `∃ cr eps0 : ℝ,` |

Lean also declares what the paper leaves implicit (the objects and their types): `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`.

Lean assumes conditions that the paper's text does not state: `hk : Assumptions.rkhsSetup H`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Proposition 3.8

**Statement.** \label{prop:rkhs-sampling-lb} Fix $r\in[2,\infty]$ and $\gamma\in(0,1/2)$, take $\gH=H_R$, and let the reference pair satisfy Assumptions~\ref{asmp:estimator-bounded} and~\ref{asmp:projection-nondegenerate}. In the polynomial-spectrum case assume Assumption~\ref{asmp:tiled-packet}, or $r=2$ and Assumption~\ref{asmp:capacity-two-sided}. In the Gaussian case let $H$ be the RKHS of $K_\sigma$ on $[0,1]^d$. There is $n_0$ such that for all $n\ge n_0$ and all $\varepsilon_g>0$, $\varepsilon_m\ge0$, \begin{align} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) &\gtrsim\min\{\varepsilon_g,\rho_H^{p/(1+p)}n^{-1/(2(1+p))}\}, &&\text{polynomial spectrum},\label{eq:rkhs-sampling-lb-poly}\\ \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) &\gtrsim\min\{\varepsilon_g,n^{-1/2}\ell(n\rho_H^2)^{d/2}\}, &&\text{Gaussian}.\label{eq:rkhs-sampling-lb-gauss} \end{align} The constants depend on the fixed kernel, $r,c,R,\gamma$ and the constants in the assumptions, and $n_0$ depends also on $\rho_H$.

**Lean.** `Papers.CateLrNov22.Results.rkhsSamplingLb` — `lean/Papers/CateLrNov22/T4.lean:36`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| and $\gamma\in(0,1/2)$, take $\gH=H_R$, | `R c gamma : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2`<br>then `ENNReal.ofReal (a*min eg (S rhoH n)) ≤ localMinimaxRisk n gamma r c eg em ref (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| and let the reference pair satisfy Assumptions~\ref{asmp:estimator-bounded} and~\ref{asmp:projection-nondegenerate}. | `∀ rhoH : ℝ`<br>`0 < rhoH`<br>`rhoH ≤ R`<br>`∀ ref : Candidate (Cube d)`<br>`Assumptions.estimatorBounded (cubeMeasure d) c ref`<br>`Assumptions.projectionNondegenerate (H := H) (cubeMeasure d) R rhoH ref.2` |
| In the polynomial-spectrum case assume Assumption~\ref{asmp:tiled-packet}, or $r=2$ and Assumption~\ref{asmp:capacity-two-sided}. | `Assumptions.tiledPacketIndex p`<br>`Assumptions.tiledPacket (H := H) (cubeMeasure d) p`<br>`r = 2`<br>`Assumptions.capacityTwoSided data.1 p cLambda CLambda` |
| In the Gaussian case let $H$ be the RKHS of $K_\sigma$ on $[0,1]^d$. | `assumption_lr_minimax_gaussian_case d sigma (H := H)` |
| There is $n_0$ such that for all $n\ge n_0$ and all $\varepsilon_g>0$, $\varepsilon_m\ge0$, | then `∃ n0 : ℕ,`<br>`∀ n : ℕ`<br>`n0 ≤ n`<br>`∀ eg em : ℝ`<br>`0 < eg`<br>`0 ≤ em` |
| \begin{align} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) &\gtrsim\min\{\varepsilon_g,\rho_H^{p/(1+p)}n^{-1/(2(1+p))}\}, &&\text{polynomial spectrum},\\ | `S = fun (rhoH : ℝ) (n : ℕ) => rhoH^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p)))`<br>then `∃ a : ℝ,`<br>then `0 < a`<br>then `ENNReal.ofReal (a*min eg (S rhoH n)) ≤ localMinimaxRisk n gamma r c eg em ref (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) &\gtrsim\min\{\varepsilon_g,n^{-1/2}\ell(n\rho_H^2)^{d/2}\}, &&\text{Gaussian}. \end{align} | `S = fun (rhoH : ℝ) (n : ℕ) => (n : ℝ)^(-1/2:ℝ)*gauss_scale (n*rhoH^2)^((d : ℝ)/2)`<br>then `∃ a : ℝ,`<br>then `0 < a`<br>then `ENNReal.ofReal (a*min eg (S rhoH n)) ≤ localMinimaxRisk n gamma r c eg em ref (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| The constants depend on the fixed kernel, $r,c,R,\gamma$ and the constants in the assumptions, | — (no Lean counterpart recorded) |
| and $n_0$ depends also on $\rho_H$. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `p cLambda CLambda sigma : ℝ`, `let data := mercer_system (cubeMeasure d) eigen`, `∀ S : ℝ → ℕ → ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hR : 0 < R`, `hk : Assumptions.rkhsSetup H`, `measurablePair ref`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- hypothesis added to the Lean statement (faithful-refinement): Supply certified ordered Mercer data instead of choosing a system internally.
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- condition of the paper: \label{asmp:estimator-bounded} The reference functions satisfy $2c\le\bar m,\bar g(0,\cdot),\bar g(1,\cdot)\le1-2c$ almost surely. → `Assumptions.estimatorBounded` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:23`)
- condition of the paper: \label{asmp:projection-nondegenerate} The outcome difference of the reference pair $\bar\theta=\bar g(1,\cdot)-\bar g(0,\cdot)$ satisfies $\|\bar\theta\|_H\le R-\rho_H$ for a fixed $\rho_H\in(0,R]$. → `Assumptions.projectionNondegenerate` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:61`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- condition of the paper: \label{asmp:capacity-two-sided} There are $0<c_\lambda\le C_\lambda<\infty$ and $p\in(0,1)$ such that $c_\lambda j^{-1/p}\le\lambda_j\le C_\lambda j^{-1/p}$ for every $j\ge1$. → `Assumptions.capacityTwoSided` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:44`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)

## Proposition 3.9

**Statement.** \label{prop:rkhs-confidence-lb} Fix $r\in[2,\infty]$, $R>0$ and $c\in(0,1/4)$, and take $\gH=H_R$. For all $n\ge1$, $\gamma\in(0,1/16]$, $\varepsilon_m\ge0$ and all sufficiently small $\varepsilon_g\ge0$, \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \gtrsim\min\Bigl\{\varepsilon_g,\,\sqrt{\frac{\log(1/\gamma)}n}\Bigr\}. \] The constant and the bound on $\varepsilon_g$ depend on the fixed kernel, $R$ and $c$, but not on $\gamma$.

**Lean.** `Papers.CateLrNov22.Results.rkhsConfidenceLb` — `lean/Papers/CateLrNov22/T5.lean:26`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$, | `∀ r : ℝ≥0∞`<br>`2 ≤ r` |
| $R>0$ | `R c : ℝ`<br>`hR : 0 < R` |
| and $c\in(0,1/4)$, | `R c : ℝ`<br>`hc : 0 < c`<br>`hc1 : c < 1/4` |
| and take $\gH=H_R$. | then `ENNReal.ofReal (a*min eg (Real.sqrt (Real.log (1/gamma)/n))) ≤ localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d)) (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| For all $n\ge1$, | `∀ n : ℕ`<br>`1 ≤ n` |
| $\gamma\in(0,1/16]$, | `∀ gamma eg em : ℝ`<br>`0 < gamma`<br>`gamma ≤ 1/16` |
| $\varepsilon_m\ge0$ and all sufficiently small $\varepsilon_g\ge0$, | then `∃ a eps0 : ℝ,`<br>then `0 < eps0`<br>`∀ gamma eg em : ℝ`<br>`0 ≤ eg`<br>`eg ≤ eps0`<br>`0 ≤ em` |
| \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \gtrsim\min\Bigl\{\varepsilon_g,\,\sqrt{\frac{\log(1/\gamma)}n}\Bigr\}. \] | then `∃ a eps0 : ℝ,`<br>then `0 < a`<br>then `ENNReal.ofReal (a*min eg (Real.sqrt (Real.log (1/gamma)/n))) ≤ localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d)) (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| The constant and the bound on $\varepsilon_g$ depend on the fixed kernel, $R$ and $c$, but not on $\gamma$. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Theorem 3.10

**Statement.** \label{thm:lr-rkhs-matching-lower} Fix $r\in[2,\infty]$, $R>0$, $c\in(0,1/4)$, $\gamma_1\in(0,1/2)$ and $c_0>0$, take $\gH=H_R$, and let case (i) or (ii) of Theorem~\ref{thm:lr-minimax} hold, with its $S_n$ and $N_r$. There are constants $c_1,\varepsilon_0,n_0>0$ such that for all $n\ge n_0$, $\gamma\in(0,\gamma_1]$ and $\varepsilon_g,\varepsilon_m\in[0,\varepsilon_0]$, \begin{equation}\label{eq:lr-matching-lower-min} \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_1\Bigl[\min\Bigl\{\varepsilon_g,\, S_n+\sqrt{\frac{\log(1/\gamma)}n}\Bigr\}+N_r\Bigr]. \end{equation} In particular, if $\varepsilon_g\ge c_0\{S_n+\sqrt{\log(1/\gamma)/n}\}$, then \begin{equation}\label{eq:lr-matching-lower} \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_1\min\{1,c_0\}\left\{S_n+\sqrt{\frac{\log(1/\gamma)}n}+N_r\right\}. \end{equation} The constants depend on the fixed kernel, $R,r,c,\gamma_1$ and the constants in the assumptions, but not on $\gamma$.

**Lean.** `Papers.CateLrNov22.Results.lrRkhsMatchingLower` — `lean/Papers/CateLrNov22/T6.lean:33`

**Status.** proved in Lean, under 7 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$, | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| $R>0$, | `R c gamma1 : ℝ`<br>`hR : 0 < R` |
| $c\in(0,1/4)$, | `R c gamma1 : ℝ`<br>`hc : 0 < c`<br>`hc1 : c < 1/4` |
| $\gamma_1\in(0,1/2)$ | `R c gamma1 : ℝ`<br>`hg : 0 < gamma1`<br>`hg1 : gamma1 < 1/2` |
| and $c_0>0$, take $\gH=H_R$, | then `ENNReal.ofReal (c1*(min eg sampling + sc.2 eg em)) ≤ risk`<br>`∀ c0 : ℝ`<br>`0 < c0`<br>then `ENNReal.ofReal (c1*min 1 c0*(sampling+sc.2 eg em)) ≤ risk` |
| and let case | — (no Lean counterpart recorded) |
| (i) or (ii) of Theorem~\ref{thm:lr-minimax} hold, | `hcase : Assumptions.pin2 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc` |
| with its $S_n$ and $N_r$. | `sc : Scales`<br>`hcase : Assumptions.pin2 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc` |
| There are constants $c_1,\varepsilon_0,n_0>0$ such that for all $n\ge n_0$, | then `∃ c1 eps0 : ℝ,`<br>then `0 < c1`<br>then `0 < eps0`<br>then `∃ n0 : ℕ,`<br>`∀ n : ℕ`<br>`n0 ≤ n` |
| $\gamma\in(0,\gamma_1]$ | `∀ gamma : ℝ`<br>`0 < gamma`<br>`gamma ≤ gamma1` |
| and $\varepsilon_g,\varepsilon_m\in[0,\varepsilon_0]$, | `∀ eg em : ℝ`<br>`0 ≤ eg`<br>`eg ≤ eps0`<br>`0 ≤ em`<br>`em ≤ eps0` |
| \begin{equation} \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_1\Bigl[\min\Bigl\{\varepsilon_g,\, S_n+\sqrt{\frac{\log(1/\gamma)}n}\Bigr\}+N_r\Bigr]. \end{equation} | then `ENNReal.ofReal (c1*(min eg sampling + sc.2 eg em)) ≤ risk` |
| In particular, if $\varepsilon_g\ge c_0\{S_n+\sqrt{\log(1/\gamma)/n}\}$, | `c0*sampling ≤ eg` |
| then \begin{equation} \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge c_1\min\{1,c_0\}\left\{S_n+\sqrt{\frac{\log(1/\gamma)}n}+N_r\right\}. \end{equation} | then `ENNReal.ofReal (c1*min 1 c0*(sampling+sc.2 eg em)) ≤ risk` |
| The constants depend on the fixed kernel, $R,r,c,\gamma_1$ and the constants in the assumptions, but not on $\gamma$. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `p cLambda CLambda CInfinity sigma : ℝ`, `let risk := localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)`, `let sampling := sc.1 n+Real.sqrt (Real.log (1/gamma)/n)`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- reading: In the polynomial-spectrum case, Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty} hold together with either Assumption~\ref{asmp:tiled-packet}, or $r=2$ and Assumptions~\ref{asmp:localized-packet} and~\ref{asmp:capacity-two-sided}, all with the same $p$, and $(S_n,N_r)=(S_{\rm poly},N_{{\rm poly},r})$; in the Gaussian case, $H$ is the RKHS of $K_\sigma$ on $[0,1]^d$ and $(S_n,N_r)=(S_{\rm gau},N_{{\rm gau},r})$. → `Assumptions.pin2` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:110`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- hypothesis added to the Lean statement (faithful-refinement): Supply certified ordered Mercer eigen-system data instead of choosing a system internally.
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- condition of the paper: \label{asmp:l-infty} For the exponent $p$ of Assumption~\ref{asmp:capacity-cond} there is $C_\infty<\infty$ such that $\|f\|_\infty\le C_\infty\|f\|_H^{p}\|f\|_2^{1-p}$ for every $f\in H$. → `Assumptions.lInfty` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:53`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- condition of the paper: \label{asmp:capacity-two-sided} There are $0<c_\lambda\le C_\lambda<\infty$ and $p\in(0,1)$ such that $c_\lambda j^{-1/p}\le\lambda_j\le C_\lambda j^{-1/p}$ for every $j\ge1$. → `Assumptions.capacityTwoSided` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:44`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$, restricted to the cube. → `gaussianKernel` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:85`)

## Theorem 4.2

**Statement.** \label{thm:lr-blp-minimax} Suppose the features satisfy Assumption~\ref{asmp:eta-tails}, and if $r=\infty$ assume also $\max_{\omega\in\{-1,1\}^{d_\eta}}\|\omega^\top Z_\eta\|_\infty \le\bar K_\infty\sqrt{d_\eta}$ for a constant $\bar K_\infty$. Let $\mathcal C$ be as in Theorem~\ref{thm:lr-minimax} and put $\mathfrak P^\circ_{\eta,r}:=\mathfrak P_{\eta,r}(\varepsilon_m/2,\varepsilon_g/2;c/4,c/8)$. For fixed $r\in[2,\infty]$ and $\gamma\in(0,1/2)$, sufficiently small error radii, and $n\ge C_\gamma d_\eta$, \[ \mathfrak M^{{\rm sa,BLP},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\Bigl\{\varepsilon_g,\sqrt{d_\eta/n}+\mathfrak P^\circ_{\eta,r}\Bigr\}. \] The upper bound is attained by returning $\theta_{\rm ref}$ when $\varepsilon_g\le\sqrt{d_\eta/n}+\mathfrak P^\circ_{\eta,r}$ and the DR-learner otherwise. The DR-learner alone attains this rate whenever $\varepsilon_g\ge c_0\sqrt{d_\eta/n}$ for a fixed $c_0>0$. The constants depend on $c,\gamma,r,c_0$ and the constants in the feature assumptions.

**Lean.** `Papers.CateLrNov22.Results.lrBlpMinimax` — `lean/Papers/CateLrNov22/T7.lean:27`

**Status.** proved in Lean, under 9 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose the features satisfy Assumption~\ref{asmp:eta-tails}, | `c gamma c0 K2 Kbar : ℝ`<br>`eta : Cube d → Euclid k`<br>`Assumptions.etaTails (cubeMeasure d) eta K2` |
| and if $r=\infty$ assume also $\max_{\omega\in\{-1,1\}^{d_\eta}}\\|\omega^\top Z_\eta\\|_\infty \le\bar K_\infty\sqrt{d_\eta}$ for a constant $\bar K_\infty$. | `c gamma c0 K2 Kbar : ℝ`<br>`Assumptions.blpInfinityFeature (cubeMeasure d) eta r Kbar` |
| Let $\mathcal C$ be as in Theorem~\ref{thm:lr-minimax} and put $\mathfrak P^\circ_{\eta,r}:=\mathfrak P_{\eta,r}(\varepsilon_m/2,\varepsilon_g/2;c/4,c/8)$. | `hc : 0 < c`<br>`hc1 : c < 1/4`<br>`∀ C : {C : Set (Prior.Candidate (Cube d)) // Prior.constantPair (Cube d) ∈ C}`<br>`referenceFamily c C`<br>`∀ ref ∈ C.1`<br>`Prior.measurablePair ref`<br>`let product := blpProductInterior (cubeMeasure d) eta r eg em c hlinear` |
| For fixed $r\in[2,\infty]$ | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| and $\gamma\in(0,1/2)$, sufficiently small error radii, | `hg : 0 < gamma`<br>`hg1 : gamma < 1/2`<br>then `∃ a b eps0 Cgamma : ℝ,`<br>then `0 < eps0`<br>`∀ eg em : ℝ`<br>`0 ≤ eg`<br>`eg ≤ eps0`<br>`0 ≤ em`<br>`em ≤ eps0` |
| and $n\ge C_\gamma d_\eta$, | then `∃ a b eps0 Cgamma : ℝ,`<br>then `0 < Cgamma`<br>`∀ n : ℕ`<br>`Cgamma*k ≤ n` |
| \[ \mathfrak M^{{\rm sa,BLP},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\Bigl\{\varepsilon_g,\sqrt{d_\eta/n}+\mathfrak P^\circ_{\eta,r}\Bigr\}. \] | then `∃ a b eps0 Cgamma : ℝ,`<br>then `0 < a`<br>then `0 < b`<br>`let scale := min (ENNReal.ofReal eg) (ENNReal.ofReal (Real.sqrt (k/(n : ℝ)))+product)`<br>then `ENNReal.ofReal a*scale ≤ blpGlobalRisk eta C.1 n gamma r c eg em`<br>then `blpGlobalRisk eta C.1 n gamma r c eg em ≤ ENNReal.ofReal b*scale` |
| The upper bound is attained by returning $\theta_{\rm ref}$ when $\varepsilon_g\le\sqrt{d_\eta/n}+\mathfrak P^\circ_{\eta,r}$ and the DR-learner otherwise. | `T : Prior.Candidate (Cube d) → Sample (Cube d) n → Euclid k`<br>`hT : Prior.referenceBLPAdmissible eta c n T`<br>then `Prior.procedureRisk n gamma r c eg em C.1 proj (Prior.switchProcedure n eg (Real.sqrt (k/(n : ℝ))+product.toReal) proj (Prior.referenceBLP eta c n T hT)) ≤ ENNReal.ofReal b*scale` |
| The DR-learner alone attains this rate whenever $\varepsilon_g\ge c_0\sqrt{d_\eta/n}$ for a fixed $c_0>0$. | `hc0 : 0 < c0`<br>`T : Prior.Candidate (Cube d) → Sample (Cube d) n → Euclid k`<br>`hT : Prior.referenceBLPAdmissible eta c n T`<br>`c0*Real.sqrt (k/(n : ℝ)) ≤ eg`<br>then `Prior.procedureRisk n gamma r c eg em C.1 proj (Prior.referenceBLP eta c n T hT) ≤ ENNReal.ofReal b*scale` |
| The constants depend on $c,\gamma,r,c_0$ and the constants in the feature assumptions. | `c gamma c0 K2 Kbar : ℝ`<br>then `∃ a b eps0 Cgamma : ℝ,` |

Lean also declares what the paper leaves implicit (the objects and their types): `d k : ℕ`, `∀ K4 Kr : ℝ≥0∞`, `let proj := Prior.featureProjection (cubeMeasure d) eta`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `Measurable eta`, `∀ hlinear : linearClass (cubeMeasure d) eta`, `Assumptions.bkOwner2 (cubeMeasure d) eta r hlinear hr K4 Kr`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $M_Y>0$. → `Assumptions.bk1` (`lean/Papers/CateLrNov22/Basic.lean:56`)
- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- condition of the paper: \label{asmp:eta-tails} There is a constant $K_2\ge1$ such that the whitened feature $Z_\eta$ satisfies $\sup_{\|u\|_2=1}\|\langle u,Z_\eta\rangle\|_{\psi_2}\le K_2$. → `Assumptions.etaTails` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:32`)
- condition of the paper: if $r=\infty$ assume also $\max_{\omega\in\{-1,1\}^{d_\eta}}\|\omega^\top Z_\eta\|_\infty \le\bar K_\infty\sqrt{d_\eta}$ for a constant $\bar K_\infty$. → `Assumptions.blpInfinityFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:37`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: We let $\mathcal C$ be any family of reference pairs satisfying Assumption~\ref{asmp:estimator-bounded} that contains the constant pair $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. → `referenceFamily` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:28`)
- definition of the paper: For the linear class of Section~\ref{subsec:blp-classes}, let $\mathfrak M^{{\rm sa,BLP},(r)}_{n,\gamma}$ denote the global risk~\eqref{eq:sa-global-risk} with this $\gH$. → `blpGlobalRisk` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:62`)
- definition of the paper: Let $\theta_{\rm ref}:=\Pi_\gH\{\bar g(1,\cdot)-\bar g(0,\cdot)\}$ be the projection of its outcome difference. → `referenceEstimator` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:50`)
- definition of the paper: \begin{equation}\label{eq:reference-upper} \dist_\gH(\theta_{\rm ref},\theta_0) \le2\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_2\le2\varepsilon_g . \end{equation} → `referenceUpper` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:83`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- definition of the paper: put $\mathfrak P^\circ_{\eta,r}:=\mathfrak P_{\eta,r}(\varepsilon_m/2,\varepsilon_g/2;c/4,c/8)$. → `blpProductInterior` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:83`)
- definition of the paper: Its constants are expressed through \[ K_4:=\sup_{\|u\|_2=1}\E[(u^\top Z_\eta)^4],\qquad \bar K_r:=d_\eta^{-1/2}\max_{\omega\in\{-1,1\}^{d_\eta}}\|\omega^\top Z_\eta\|_r, \quad r\in[2,\infty]. \] → `linearSamplingConstants` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:207`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: \label{asmp:estimator-bounded} The reference functions satisfy $2c\le\bar m,\bar g(0,\cdot),\bar g(1,\cdot)\le1-2c$ almost surely. → `Assumptions.estimatorBounded` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:23`)
- condition of the paper: The displayed formulas define $K_4$ and $\bar K_r$ when $d_\eta\ge1$. When $d_\eta=0$, where the supremum and the maximum range over an empty or degenerate index set, we set $K_4:=1$ and $\bar K_r:=1$. → `Assumptions.bkOwner2` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:215`)

## Proposition 4.3

**Statement.** \label{prop:lr-blp-upper} Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. Under Assumptions~\ref{asmp:unconfoundedness}, \ref{asmp:constant-overlap}, \ref{asmp:nuisance-error} and~\ref{asmp:eta-tails}, with outcomes in an interval of length $M_Y$, for $n\ge C\{d_\eta+\log(8L/\delta)\}$, with probability at least $1-\delta-\delta_{\rm nuis}$, \begin{equation}\label{eq:lr-blp-upper} \|\hat v-v^\star\|_{\Sigma_\eta} \le C\left\{\sqrt{\frac{d_\eta+\log(8L/\delta)}n} +\mathfrak P_{\eta,r} \left(\varepsilon_m,\frac{2\varepsilon_g}{c_o}; 1,\frac{2M_Y}{c_o}\right)\right\}, \end{equation} with constants depending only on $L,K_2,c_o,M_Y$.

**Lean.** `Papers.CateLrNov22.Results.lrBlpUpper` — `lean/Papers/CateLrNov22/T8.lean:27`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. | `r : ℝ≥0∞`<br>`2 ≤ r`<br>`linearClass (Prior.designLaw S) eta` |
| Under Assumptions~\ref{asmp:unconfoundedness}, \ref{asmp:constant-overlap}, \ref{asmp:nuisance-error} and~\ref{asmp:eta-tails}, | `Assumptions.etaTails (Prior.designLaw S) eta K2`<br>`Assumptions.unconfoundednessConsistency S`<br>`Assumptions.unconfoundednessIndependence S`<br>`Prior.overlapAt S co`<br>`Assumptions.nuisanceErrorIndex r`<br>`∀ hEvent : Assumptions.nuisanceErrorEvent S r (Prior.clippedRegression fold rawG Ymin Ymax) (Prior.clippedPropensity fold rawM co) eg em dn`<br>`Assumptions.nuisanceErrorRadii eg em`<br>`Assumptions.overlapKnown co`<br>`Assumptions.pin11 S` |
| with outcomes in an interval of length $M_Y$, for $n\ge C\{d_\eta+\log(8L/\delta)\}$, | `n : ℕ`<br>`Assumptions.lrBlpUpperOutcomes S Ymin Ymax MY`<br>`C*(k+Real.log (8*(L : ℝ)/delta)) ≤ n` |
| with probability at least $1-\delta-\delta_{\rm nuis}$, | then `ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s | ENNReal.ofReal (Prior.coefficientNorm (Prior.designLaw S) eta (choice.1 s-(Prior.blp (Prior.designLaw S) eta (Prior.candidateTargetGeneral (Prior.designLaw S) (Prior.outcomeRegression S))).1)) ≤ ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt ((k+Real.log (8*(L : ℝ)/delta))/n)) + blpProduct (Prior.designLaw S) eta r em (2*eg/co) 1 (2*MY/co))}` |
| \begin{equation} \\|\hat v-v^\star\\|_{\Sigma_\eta} \le C\left\{\sqrt{\frac{d_\eta+\log(8L/\delta)}n} +\mathfrak P_{\eta,r} \left(\varepsilon_m,\frac{2\varepsilon_g}{c_o}; 1,\frac{2M_Y}{c_o}\right)\right\}, \end{equation} | then `ENNReal.ofReal (1-delta-dn) ≤ sampleLaw S.P_Z n {s | ENNReal.ofReal (Prior.coefficientNorm (Prior.designLaw S) eta (choice.1 s-(Prior.blp (Prior.designLaw S) eta (Prior.candidateTargetGeneral (Prior.designLaw S) (Prior.outcomeRegression S))).1)) ≤ ENNReal.ofReal C*(ENNReal.ofReal (Real.sqrt ((k+Real.log (8*(L : ℝ)/delta))/n)) + blpProduct (Prior.designLaw S) eta r em (2*eg/co) 1 (2*MY/co))}` |
| with constants depending only on $L,K_2,c_o,M_Y$. | then `∃ C : ℝ,` |

Lean also declares what the paper leaves implicit (the objects and their types): `L : ℕ`, `K2 co MY : ℝ`, `P : Causalean.PO.POSystem.{0,0,0}`, `X : Type`, `MeasurableSpace X`, `S : Prior.ObservationSystem (P := P) (X := X)`, `k : ℕ`, `eta : X → Euclid k`, `Ymin Ymax : ℝ`, `∀ u : Euclid k`, `fold : Fin L → Finset (Fin n)`, `∀ input : Prior.NuisanceInput (X := X) fold`, `let rawG := Prior.nuisanceRegression fold input`, `let rawM := Prior.nuisancePropensity fold input`, `∀ choice : {v : Sample X n → Euclid k // Measurable v ∧ ∀ s beta, Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s (v s) ≤ Prior.leastSquaresLoss eta (Prior.foldPseudoOutcomes fold rawG rawM co Ymin Ymax) s beta}`, `eg em delta dn : ℝ`.

Lean assumes conditions that the paper's text does not state: `hL : 1 ≤ L`, `Measurable eta`, `Assumptions.pin16 (Prior.designLaw S) ⟨2,Or.inr rfl⟩ (fun x => inner ℝ u (whitenedFeature (Prior.designLaw S) eta x))`, `1 ≤ n`, `Prior.balancedFolds fold`, `Assumptions.predictionsMeasurable fold rawG rawM`, `Assumptions.learnerMeasurable (Prior.designLaw S) (fun s => ∑ j, (choice.1 s) j • Prior.featureL2 (Prior.designLaw S) eta j)`, `Assumptions.bk1 MY`, `0 < delta`, `delta < 1`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $M_Y>0$. → `Assumptions.bk1` (`lean/Papers/CateLrNov22/Basic.lean:56`)
- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- definition of the paper: Throughout, $\gH\subset L_2(P_X)$ is a closed convex target class, $\Pi_\gH$ is the $L_2(P_X)$-projection onto $\gH$, and $\theta_0^\gH:=\Pi_\gH\theta_0$ is the projected CATE target. → `projectedCate` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:34`)
- definition of the paper: $\theta_0(x)=\E[Y(1)-Y(0)\mid X=x]=g_0(1,x)-g_0(0,x)$ for $P_X$-a.e.\ $x$. → `cateIdentificationBundle` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:220`)
- definition of the paper: We observe i.i.d.\ copies $Z_i=(X_i,D_i,Y_i)$, $i=1,\ldots,n$, of $Z=(X,D,Y)$, where $X\in\gX\subset\R^d$ ($d\ge1$) is a covariate vector, $D\in\{0,1\}$ is a binary treatment and $Y$ is the outcome. Write $m_0(x)=\E[D\mid X=x]$ for the propensity score and $g_0(a,x)=\E[Y\mid D=a,X=x]$ for the outcome regression, so that \begin{equation} \label{model} \begin{aligned} Y &= g_0(D,X) + U, &&\E[U\mid D,X]=0, \\ D &= m_0(X) + V, &&\E[V\mid X]=0. \end{aligned} \end{equation} We write $P_X$ for the law of $X$, $P_{DX}$ for the law of $(D,X)$, $\gZ=\gX\times\{0,1\}\times\gY$ for the sample space and $P_{m,g}$ for the law of one observation. → `observationModel` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:66`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- condition of the paper: The potential outcomes satisfy consistency, $Y=D Y(1)+(1-D)Y(0)$ → `Assumptions.unconfoundednessConsistency` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:29`)
- condition of the paper: $(Y(1),Y(0))\perp D\mid X$ → `Assumptions.unconfoundednessIndependence` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:37`)
- condition of the paper: \label{asmp:constant-overlap} There exists a constant $c_o\in(0,1/2)$ such that $c_o\le m_0(x)\le 1-c_o$ a.s. → `Assumptions.constantOverlap` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:82`)
- condition of the paper: Fix $r\in[1,\infty]$. → `Assumptions.nuisanceErrorIndex` (`lean/Papers/CateLrNov22/Basic.lean:46`)
- condition of the paper: There is an event $\mathcal E_{\rm nuis}$ of probability at least $1-\delta_{\rm nuis}$ on which the nuisance estimates satisfy \begin{equation}\label{eq:lr-nuisance-event} \max_{k\le L}\max_{a\in\{0,1\}}\|\hat g^{(-k)}(a,\cdot)-g_0(a,\cdot)\|_{P_X,r} \le\varepsilon_g, \qquad \max_{k\le L}\|\hat m^{(-k)}-m_0\|_{P_X,r}\le\varepsilon_m . \end{equation} → `Assumptions.nuisanceErrorEvent` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:58`)
- condition of the paper: The error radii $\varepsilon_g,\varepsilon_m\ge0$ are nonrandom. → `Assumptions.nuisanceErrorRadii` (`lean/Papers/CateLrNov22/Basic.lean:51`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- definition of the paper: Write the Riesz representer as $a_0(D,X)=\tfrac{D}{m_0(X)}-\tfrac{1-D}{1-m_0(X)}$ and the doubly robust pseudo-outcome as $Y_{\mathrm{DR}}(Z;g,a)=g(1,X)-g(0,X)+a(D,X)(Y-g(D,X))$. → `drPseudoOutcome` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:28`)
- condition of the paper: We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. → `Assumptions.predictionsMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:66`)
- condition of the paper: We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `Assumptions.learnerMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:73`)
- condition of the paper: \label{asmp:eta-tails} There is a constant $K_2\ge1$ such that the whitened feature $Z_\eta$ satisfies $\sup_{\|u\|_2=1}\|\langle u,Z_\eta\rangle\|_{\psi_2}\le K_2$. → `Assumptions.etaTails` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:32`)
- condition of the paper: with outcomes in an interval of length $M_Y$ → `Assumptions.lrBlpUpperOutcomes` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:53`)
- definition of the paper: For this class the DR-learner~\eqref{eq:general-dr} is $\hat\theta=\hat v^\top\eta$, where $\hat v$ is a least-squares coefficient of the pseudo-outcomes $\tilde Y_i:=Y_{\rm DR}(Z_i;\hat g^{(-k)},\hat a^{(-k)})$, $i\in I_k$, on $\eta(X_i)$. When $\hat\Sigma_\eta:=n^{-1}\sum_{i}\eta(X_i)\eta(X_i)^\top$ is invertible, $\hat v=\hat\Sigma_\eta^{-1}n^{-1}\sum_i\tilde Y_i\eta(X_i)$. → `blpEstimator` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:254`)
- definition of the paper: The contribution of fold $k$ enters with weight $w_k:=|I_k|/n$, and $|I_k|\ge n/(2L)$ when $n\ge2L$. We use the following notation and bounds for fold $k$. Write $\nu_{g,k}=\hat g^{(-k)}-g_0$ and $\nu_{a,k}=\hat a^{(-k)}-a_0$ for the nuisance errors, and $b_k$ for the conditional bias~\eqref{eq:exact-bias} of its pseudo-outcome. → `crossFittingNotation` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:144`)
- definition of the paper: \begin{equation}\label{eq:pseudo-outcome-bound} |Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o). \end{equation} → `pseudoOutcomeBound` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:104`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- definition of the paper: For a real random variable $V$ and $a\in\{1,2\}$, $\|V\|_{\psi_a}=\inf\{t>0:\E\exp(|V|^a/t^a)\le2\}$ denotes the sub-exponential norm ($a=1$) and the sub-Gaussian norm ($a=2$). → `orliczNorms` (`lean/Papers/CateLrNov22/Basic.lean:60`)
- condition of the paper: and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. → `Assumptions.overlapKnown` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:79`)

## Proposition 4.4

**Statement.** \label{prop:lr-blp-nuisance-lb} Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. If the features have finite second moments and $P_X$ is uniform on $[0,1]^d$, then for every $n\ge1$, \begin{equation}\label{eq:lr-blp-lower} \mathfrak M_{n,\gamma} \bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge\frac14\mathfrak P_{\eta,r} \left(\frac{\varepsilon_m}{2},\frac{\varepsilon_g}{2}; \frac c4,\frac c8\right). \end{equation}

**Lean.** `Papers.CateLrNov22.Results.lrBlpNuisanceLb` — `lean/Papers/CateLrNov22/T9.lean:26`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. | `hclass : linearClass (cubeMeasure d) eta`<br>`r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| If the features have finite second moments and $P_X$ is uniform on $[0,1]^d$, | `hmom : Assumptions.lrBlpLowerDesign (cubeMeasure d) eta` |
| then for every $n\ge1$, | `n : ℕ`<br>`hn : 1 ≤ n` |
| \begin{equation} \mathfrak M_{n,\gamma} \bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge\frac14\mathfrak P_{\eta,r} \left(\frac{\varepsilon_m}{2},\frac{\varepsilon_g}{2}; \frac c4,\frac c8\right). \end{equation} | then `(1/4 : ℝ≥0∞) * blp_product (cubeMeasure d) eta r (em/2) (eg/2) (c/4) (c/8) ≤ localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (featureProjection (cubeMeasure d) eta)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d k : ℕ`, `eta : Cube d → Euclid k`, `c gamma eg em : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `heta : Measurable eta`, `hc : 0 < c`, `hc1 : c < 1 / 4`, `hg : 0 < gamma`, `hg1 : gamma < 1 / 2`, `heg : 0 ≤ eg`, `hem : 0 ≤ em`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- condition of the paper: If the features have finite second moments and $P_X$ is uniform on $[0,1]^d$, → `Assumptions.lrBlpLowerDesign` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:42`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition 4.5

**Statement.** \label{prop:lr-blp-sampling-lb} Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. Under the feature assumptions of Theorem~\ref{thm:lr-blp-minimax}, there are $c_\gamma,\varepsilon_0,n_0>0$ such that $\mathfrak M_{n,\gamma}(\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)) \ge c_\gamma\min\{\varepsilon_g,\sqrt{d_\eta/n}\}$ for $0<\varepsilon_g\le\varepsilon_0$, $\varepsilon_m\ge0$ and $n\ge n_0d_\eta$.

**Lean.** `Papers.CateLrNov22.Results.lrBlpSamplingLb` — `lean/Papers/CateLrNov22/T10.lean:26`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ and let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. | `r : ℝ≥0∞`<br>`hr : 2 ≤ r`<br>`∀ hlinear : linearClass (cubeMeasure d) eta` |
| Under the feature assumptions of Theorem~\ref{thm:lr-blp-minimax}, there are $c_\gamma,\varepsilon_0,n_0>0$ such that $\mathfrak M_{n,\gamma}(\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)) \ge c_\gamma\min\{\varepsilon_g,\sqrt{d_\eta/n}\}$ for $0<\varepsilon_g\le\varepsilon_0$, | then `∃ cg eps0 n0 : ℝ,`<br>then `0 < cg`<br>then `0 < eps0`<br>then `0 < n0`<br>`Assumptions.etaTails (cubeMeasure d) eta K2`<br>`Assumptions.blpInfinityFeature (cubeMeasure d) eta r Kbar`<br>`∀ eg em : ℝ`<br>`0 < eg`<br>`eg ≤ eps0`<br>then `ENNReal.ofReal (cg*min eg (Real.sqrt (k/(n : ℝ)))) ≤ localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d)) (Prior.featureProjection (cubeMeasure d) eta)` |
| $\varepsilon_m\ge0$ | `∀ eg em : ℝ`<br>`0 ≤ em` |
| and $n\ge n_0d_\eta$. | `∀ n : ℕ`<br>`n0*k ≤ n` |

Lean also declares what the paper leaves implicit (the objects and their types): `K2 : ℝ`, `c gamma Kbar : ℝ`, `d k : ℕ`, `∀ eta : Cube d → Euclid k`, `∀ K4 Kr : ℝ≥0∞`.

Lean assumes conditions that the paper's text does not state: `hc : 0 < c`, `hc1 : c < 1/4`, `hg : 0 < gamma`, `hg1 : gamma < 1/2`, `1 ≤ d`, `Measurable eta`, `Assumptions.bkOwner2 (cubeMeasure d) eta r hlinear hr K4 Kr`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- condition of the paper: \label{asmp:eta-tails} There is a constant $K_2\ge1$ such that the whitened feature $Z_\eta$ satisfies $\sup_{\|u\|_2=1}\|\langle u,Z_\eta\rangle\|_{\psi_2}\le K_2$. → `Assumptions.etaTails` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:32`)
- condition of the paper: if $r=\infty$ assume also $\max_{\omega\in\{-1,1\}^{d_\eta}}\|\omega^\top Z_\eta\|_\infty \le\bar K_\infty\sqrt{d_\eta}$ for a constant $\bar K_\infty$. → `Assumptions.blpInfinityFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:37`)
- definition of the paper: Its constants are expressed through \[ K_4:=\sup_{\|u\|_2=1}\E[(u^\top Z_\eta)^4],\qquad \bar K_r:=d_\eta^{-1/2}\max_{\omega\in\{-1,1\}^{d_\eta}}\|\omega^\top Z_\eta\|_r, \quad r\in[2,\infty]. \] → `linearSamplingConstants` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:207`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: The displayed formulas define $K_4$ and $\bar K_r$ when $d_\eta\ge1$. When $d_\eta=0$, where the supremum and the maximum range over an empty or degenerate index set, we set $K_4:=1$ and $\bar K_r:=1$. → `Assumptions.bkOwner2` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:215`)

## Proposition 4.6

**Statement.** \label{prop:lr-blp-comparison} Let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. For $2<r\le\infty$, with $r/(r-2):=1$ at $r=\infty$, \begin{equation}\label{eq:lr-blp-holder} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) \le\varepsilon_g\varepsilon_m \sup_{\|a\|_2=1}\|a^\top Z_\eta\|_{r/(r-2)}. \end{equation}

**Lean.** `Papers.CateLrNov22.Results.lrBlpComparison` — `lean/Papers/CateLrNov22/T11.lean:25`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $\gH$ be the linear class of Section~\ref{subsec:blp-classes}. | `hclass : linearClass PX eta` |
| For $2<r\le\infty$, | `r : ℝ≥0∞`<br>`hr : 2 < r` |
| with $r/(r-2):=1$ at $r=\infty$, | then `blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (eg*em) * ⨆ a : {a : Euclid k // ‖a‖ = 1}, eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x)) (if r = ⊤ then 1 else r/(r-2)) PX` |
| \begin{equation} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) \le\varepsilon_g\varepsilon_m \sup_{\\|a\\|_2=1}\\|a^\top Z_\eta\\|_{r/(r-2)}. \end{equation} | then `blp_product PX eta r em eg Mm Mg ≤ ENNReal.ofReal (eg*em) * ⨆ a : {a : Euclid k // ‖a‖ = 1}, eLpNorm (fun x => inner ℝ a.1 (whitenedFeature PX eta x)) (if r = ⊤ then 1 else r/(r-2)) PX` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `PX : Measure X`, `IsProbabilityMeasure PX`, `k : ℕ`, `eta : X → Euclid k`, `eg em Mm Mg : ℝ`.

Lean assumes conditions that the paper's text does not state: `heta : Measurable eta`, `hem : 0 ≤ em`, `heg : 0 ≤ eg`, `hMm : 0 < Mm`, `hMg : 0 < Mg`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Corollary 4.7

**Statement.** \label{cor:lr-blp-product} Suppose the features satisfy Assumption~\ref{asmp:eta-tails}, and let $\mathfrak P^\circ_{\eta,r}$ be as in Theorem~\ref{thm:lr-blp-minimax}. If $r\in(2,\infty]$, or if $r=2$ and the whitened features are bounded, then for all sufficiently small error radii $\varepsilon_g,\varepsilon_m\ge0$, \[ \mathfrak P^\circ_{\eta,r}\asymp\varepsilon_g\varepsilon_m . \] The constants depend on $K_2$ and $r$, and at $r=2$ also on $\Lambda_{\rm BLP}$. The bound on the error radii depends on $K_2$ and $c$.

**Lean.** `Papers.CateLrNov22.Results.lrBlpProduct` — `lean/Papers/CateLrNov22/T12.lean:32`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose the features satisfy Assumption~\ref{asmp:eta-tails}, | `K2 : ℝ`<br>`eta : X → Euclid k`<br>`Assumptions.etaTails PX eta K2`<br>`eta : X → Euclid k`<br>`Assumptions.etaTails PX eta K2` |
| and let $\mathfrak P^\circ_{\eta,r}$ be as in Theorem~\ref{thm:lr-blp-minimax}. | — (no Lean counterpart recorded) |
| If $r\in(2,\infty]$, or if $r=2$ and the whitened features are bounded, | `∀ r : ℝ≥0∞`<br>`2 < r`<br>`Assumptions.blpProductRegimes PX eta r`<br>`Assumptions.blpProductRegimes PX eta 2` |
| then for all sufficiently small error radii $\varepsilon_g,\varepsilon_m\ge0$, | then `∃ eps0 : ℝ → ℝ,`<br>then `0 < eps0 c`<br>then `productComparisonAt PX eta r c a b (eps0 c) hlinear`<br>then `productComparisonAt PX eta 2 c a b (eps0 c) hlinear` |
| \[ \mathfrak P^\circ_{\eta,r}\asymp\varepsilon_g\varepsilon_m . \] | then `∃ a b : ℝ,`<br>then `0 < a`<br>then `0 < b`<br>then `productComparisonAt PX eta r c a b (eps0 c) hlinear`<br>then `∃ a b : ℝ,`<br>then `0 < a`<br>then `0 < b`<br>then `productComparisonAt PX eta 2 c a b (eps0 c) hlinear` |
| The constants depend on $K_2$ and $r$, | then `∃ a b : ℝ,`<br>then `∃ a b : ℝ,` |
| and at $r=2$ also on $\Lambda_{\rm BLP}$. | `∀ Lambda : ℝ`<br>then `∃ a b : ℝ,`<br>`(blpLeverage PX eta 0).1 = ENNReal.ofReal Lambda` |
| The bound on the error radii depends on $K_2$ and $c$. | then `∃ eps0 : ℝ → ℝ,`<br>`∀ c : ℝ`<br>`c : ℝ`<br>`c : ℝ` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type`, `MeasurableSpace X`, `PX : Measure X`, `IsProbabilityMeasure PX`, `k : ℕ`, `X : Type`, `MeasurableSpace X`, `PX : Measure X`, `IsProbabilityMeasure PX`, `k : ℕ`.

Lean assumes conditions that the paper's text does not state: `0 < c`, `c < 1/4`, `0 < c`, `c < 1/4`, `Measurable eta`, `∀ hlinear : linearClass PX eta`, `Assumptions.bkOwner1 k`, `0 ≤ Lambda`, `0 < c`, `c < 1/4`, `Measurable eta`, `∀ hlinear : linearClass PX eta`, `Assumptions.bkOwner1 k`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: $\Sigma_\eta^{-1/2}$ is the inverse of the unique symmetric positive definite square root of $\Sigma_\eta$. → `Assumptions.pin12` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:96`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- definition of the paper: Our conditions on the features are stated for the whitened feature $Z_\eta:=\Sigma_\eta^{-1/2}\eta(X)$, which satisfies $\E[Z_\eta Z_\eta^\top]=I_{d_\eta}$. → `whitenedFeature` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:47`)
- definition of the paper: Perturbing the CATE by a function $f\in L_2(P_X)$ moves the BLP coefficient by $\Sigma_\eta^{-1}\E[\eta f]$, whose prediction norm is $T_\eta(f):=\|\E[Z_\eta f(X)]\|_2=\|\Pi_\gH f\|_{P_X,2}$. → `blpProjectionNorm` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:52`)
- definition of the paper: \begin{equation}\label{eq:lr-blp-product} \mathfrak P_{\eta,r}(\varepsilon_m,\varepsilon_g;M_m,M_g) =\sup_{\substack{\|u\|_r\le\varepsilon_m,\ \|u\|_\infty\le M_m\\ \|v\|_r\le\varepsilon_g,\ \|v\|_\infty\le M_g}} T_\eta(uv), \end{equation} → `blpProduct` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:57`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)
- condition of the paper: \label{asmp:eta-tails} There is a constant $K_2\ge1$ such that the whitened feature $Z_\eta$ satisfies $\sup_{\|u\|_2=1}\|\langle u,Z_\eta\rangle\|_{\psi_2}\le K_2$. → `Assumptions.etaTails` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:32`)
- definition of the paper: put $\mathfrak P^\circ_{\eta,r}:=\mathfrak P_{\eta,r}(\varepsilon_m/2,\varepsilon_g/2;c/4,c/8)$. → `blpProductInterior` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:83`)
- condition of the paper: If $r\in(2,\infty]$, or if $r=2$ and the whitened features are bounded, → `Assumptions.blpProductRegimes` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:90`)
- definition of the paper: $\Lambda_{\mathrm{BLP}}:=\sup\{T_\eta(\psi):\|\psi\|_{P_X,1}\le1\}$ and $\Lambda_{\mathrm{BLP}}^{+}(t):=\sup\{T_\eta(\psi):\|\psi\|_{P_X,1}\le1,\ \|\psi\|_{P_X,\infty}\le t\}$. → `blpLeverage` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:224`)
- definition of the paper: Specifically, for $\varepsilon_m,\varepsilon_g>0$, \begin{equation}\label{eq:product-modulus-leverage-comparison} \varepsilon_m\varepsilon_g\, \Lambda_{\mathrm{BLP}}^{+}\!\Bigl(\min\Bigl\{\frac{M_m^2}{\varepsilon_m^2},\frac{M_g^2}{\varepsilon_g^2}\Bigr\}\Bigr) \le \mathfrak P_\eta(\varepsilon_m,\varepsilon_g;M_m,M_g) \le \varepsilon_m\varepsilon_g\, \Lambda_{\mathrm{BLP}}^{+}\!\Bigl(\frac{M_mM_g}{\varepsilon_m\varepsilon_g}\Bigr) \le \varepsilon_m\varepsilon_g\,\Lambda_{\mathrm{BLP}}. \end{equation} → `blpLeverageComparison` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:233`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: The feature dimension satisfies $d_\eta\ge1$. → `Assumptions.bkOwner1` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:66`)

## Corollary 5.1

**Statement.** \label{cor:l2-nuisance-lb} Under the hypotheses of Theorem~\ref{thm:lr-rkhs-lower} with $r=2$, for every $n\ge1$ and all sufficiently small $\varepsilon_g,\varepsilon_m>0$, \begin{align} \mathfrak M_{n,\gamma}\bigl(\gF_\circ(\varepsilon_g,\varepsilon_m)\bigr) &\gtrsim\min\left\{\varepsilon_g,\varepsilon_m,R^{p/(1+p)}(\varepsilon_g\varepsilon_m)^{1/(1+p)}\right\}, &&\text{polynomial spectrum},\label{eq:poly-lb-final}\\ \mathfrak M_{n,\gamma}\bigl(\gF_\circ(\varepsilon_g,\varepsilon_m)\bigr) &\gtrsim\min\left\{\varepsilon_g,\varepsilon_m, \varepsilon_g\varepsilon_m\ell\!\left(\frac{R}{\varepsilon_g\varepsilon_m}\right)^d\right\}, &&\text{Gaussian}.\label{eq:gauss-lb-final} \end{align}

**Lean.** `Papers.CateLrNov22.Results.l2NuisanceLb` — `lean/Papers/CateLrNov22/T13.lean:35`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under the hypotheses of Theorem~\ref{thm:lr-rkhs-lower} with $r=2$, for every $n\ge1$ and all sufficiently small $\varepsilon_g,\varepsilon_m>0$, | ≈ `hd : 1 ≤ d`<br>≈ `hR : 0 < R`<br>≈ `hc : 0 < c`<br>≈ `hc1 : c < 1/4`<br>≈ `hg : 0 < gamma`<br>≈ `hg1 : gamma < 1/2`<br>≈ `hk : Assumptions.rkhsSetup H`<br>≈ `hpin : Assumptions.pin3 (H := H) p sigma`<br>≈ `Assumptions.localizedPacketIndex p`<br>≈ `Assumptions.localizedPacket (H := H) (cubeMeasure d) p`<br>then `∃ a eps0 : ℝ,`<br>≈ then `0 < eps0`<br>≈ `∀ n : ℕ`<br>≈ `1 ≤ n`<br>≈ `∀ eg em : ℝ`<br>≈ `0 < eg`<br>≈ `eg ≤ eps0`<br>≈ `0 < em`<br>≈ `em ≤ eps0`<br>then `∃ a eps0 : ℝ,`<br>≈ then `0 < eps0`<br>≈ `∀ n : ℕ`<br>≈ `1 ≤ n`<br>≈ `∀ eg em : ℝ`<br>≈ `0 < eg`<br>≈ `eg ≤ eps0`<br>≈ `0 < em`<br>≈ `em ≤ eps0` |
| \begin{align} \mathfrak M_{n,\gamma}\bigl(\gF_\circ(\varepsilon_g,\varepsilon_m)\bigr) &\gtrsim\min\left\{\varepsilon_g,\varepsilon_m,R^{p/(1+p)}(\varepsilon_g\varepsilon_m)^{1/(1+p)}\right\}, &&\text{polynomial spectrum},\\ | then `∃ a eps0 : ℝ,`<br>then `0 < a`<br>then `ENNReal.ofReal (a*min eg (min em (R^(p/(1+p))*(eg*em)^(1/(1+p))))) ≤ localMinimaxRisk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| \mathfrak M_{n,\gamma}\bigl(\gF_\circ(\varepsilon_g,\varepsilon_m)\bigr) &\gtrsim\min\left\{\varepsilon_g,\varepsilon_m, \varepsilon_g\varepsilon_m\ell\!\left(\frac{R}{\varepsilon_g\varepsilon_m}\right)^d\right\}, &&\text{Gaussian}. \end{align} | `assumption_lr_minimax_gaussian_case d sigma (H := H)`<br>then `∃ a eps0 : ℝ,`<br>then `0 < a`<br>then `ENNReal.ofReal (a*min eg (min em (eg*em*gauss_scale (R/(eg*em))^(d : ℝ)))) ≤ localMinimaxRisk n gamma 2 c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |

A row marked ≈ was given these phrases with many rows of its result at once, not on its own.

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `R c gamma p sigma : ℝ`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: Each displayed bound inherits only its corresponding case of Theorem~\ref{thm:lr-rkhs-lower}, with $r=2$: Assumption~\ref{asmp:localized-packet} with its $p\in(0,1)$ in the polynomial-spectrum case, and the RKHS of $K_\sigma$ on $[0,1]^d$ in the Gaussian case, retaining the theorem's restrictions on $d,R,c,\gamma$. → `Assumptions.pin3` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:59`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Corollary 5.2

**Statement.** \label{cor:matching-rates-rkhs} Under the hypotheses of Theorem~\ref{thm:lr-minimax} with $r=2$, for all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, \begin{align} \mathfrak M^{\rm sa}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &\asymp\min\{\varepsilon_g,S_{\rm poly}+N_{{\rm poly},2}\}, &&\text{polynomial spectrum},\label{eq:matching-rkhs-poly}\\ \mathfrak M^{\rm sa}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &\asymp\min\{\varepsilon_g,S_{\rm gau}+N_{{\rm gau},2}\}, &&\text{Gaussian}.\label{eq:matching-rkhs-gauss} \end{align}

**Lean.** `Papers.CateLrNov22.Results.matchingRatesRkhs` — `lean/Papers/CateLrNov22/T14.lean:34`

**Status.** proved in Lean, under 11 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under the hypotheses of Theorem~\ref{thm:lr-minimax} with $r=2$, for all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, | ≈ `d : ℕ`<br>≈ `H : Type*`<br>≈ `hd : 1 ≤ d`<br>≈ `R c gamma : ℝ`<br>≈ `hR : 0 < R`<br>≈ `hc : 0 < c`<br>≈ `hc1 : c < 1/4`<br>≈ `hg : 0 < gamma`<br>≈ `hg1 : gamma < 1/2`<br>≈ `hk : Assumptions.rkhsSetup H`<br>≈ `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`<br>≈ `p cLambda CLambda CInfinity sigma : ℝ`<br>≈ `C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}`<br>≈ `hcase : Assumptions.pin4 (mercer_system (cubeMeasure d) eigen) R p cLambda CLambda CInfinity sigma sc c C`<br>≈ `hfamily : referenceFamily c C`<br>≈ `hmeas : ∀ ref ∈ C.1, measurablePair ref`<br>then `∃ a b eps0 : ℝ,`<br>≈ then `0 < eps0`<br>≈ then `∃ n0 : ℕ,`<br>≈ `∀ n : ℕ`<br>≈ `n0 ≤ n`<br>≈ `∀ eg em : ℝ`<br>≈ `0 ≤ eg`<br>≈ `eg ≤ eps0`<br>≈ `0 ≤ em`<br>≈ `em ≤ eps0` |
| \begin{align} \mathfrak M^{\rm sa}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &\asymp\min\{\varepsilon_g,S_{\rm poly}+N_{{\rm poly},2}\}, &&\text{polynomial spectrum},\\ | then `∃ a b eps0 : ℝ,`<br>≈ then `0 < a`<br>≈ then `0 < b`<br>≈ `let risk := saGlobalRisk n gamma 2 c eg em C.1 (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)`<br>≈ then `ENNReal.ofReal (a*min eg (sc.1 n+sc.2 eg em)) ≤ risk`<br>≈ then `risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em))` |
| \mathfrak M^{\rm sa}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &\asymp\min\{\varepsilon_g,S_{\rm gau}+N_{{\rm gau},2}\}, &&\text{Gaussian}. \end{align} | then `∃ a b eps0 : ℝ,`<br>≈ then `0 < a`<br>≈ then `0 < b`<br>≈ `let risk := saGlobalRisk n gamma 2 c eg em C.1 (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)`<br>≈ then `ENNReal.ofReal (a*min eg (sc.1 n+sc.2 eg em)) ≤ risk`<br>≈ then `risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+sc.2 eg em))` |

A row marked ≈ was given these phrases with many rows of its result at once, not on its own.

Lean also declares what the paper leaves implicit (the objects and their types): `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `sc : Scales`.

Lean assumes conditions that the paper's text does not state: `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: On $\mathcal E_{\rm nuis}$, the four displayed bounds hold for every $k\in\{1,\ldots,L\}$ and every $s\in[1,r]$, with $2^{1/\infty}:=1$. → `Assumptions.pin13` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:100`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- reading: With $r=2$ and the fixed parameters of Theorem~\ref{thm:lr-minimax}, the polynomial-spectrum conclusion assumes Assumptions~\ref{asmp:capacity-cond} and~\ref{asmp:l-infty}, together with either Assumption~\ref{asmp:tiled-packet} or both Assumptions~\ref{asmp:localized-packet} and~\ref{asmp:capacity-two-sided}, all with the same $p$; the Gaussian conclusion instead assumes that $H$ is the RKHS of $K_\sigma$ on $[0,1]^d$. Both use the reference family $\mathcal C$ specified in that theorem. → `Assumptions.pin4` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:124`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- condition of the paper: \label{asmp:l-infty} For the exponent $p$ of Assumption~\ref{asmp:capacity-cond} there is $C_\infty<\infty$ such that $\|f\|_\infty\le C_\infty\|f\|_H^{p}\|f\|_2^{1-p}$ for every $f\in H$. → `Assumptions.lInfty` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:53`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- condition of the paper: \label{asmp:capacity-two-sided} There are $0<c_\lambda\le C_\lambda<\infty$ and $p\in(0,1)$ such that $c_\lambda j^{-1/p}\le\lambda_j\le C_\lambda j^{-1/p}$ for every $j\ge1$. → `Assumptions.capacityTwoSided` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:44`)
- definition of the paper: We let $\mathcal C$ be any family of reference pairs satisfying Assumption~\ref{asmp:estimator-bounded} that contains the constant pair $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. → `referenceFamily` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:28`)
- definition of the paper: \begin{equation}\label{eq:sa-global-risk} \begin{aligned} \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &:=\inf_{\hat\theta}\sup_{(\bar g,\bar m)\in\mathcal C} \sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma}\\ &\hspace{3em}\left(\dist_\gH\bigl(\hat\theta(Z_1,\ldots,Z_n;\bar g,\bar m), \theta_0\bigr)\right). \end{aligned} \end{equation} → `saGlobalRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:45`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$, restricted to the cube. → `gaussianKernel` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:85`)
- condition of the paper: \label{asmp:estimator-bounded} The reference functions satisfy $2c\le\bar m,\bar g(0,\cdot),\bar g(1,\cdot)\le1-2c$ almost surely. → `Assumptions.estimatorBounded` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:23`)

## Corollary 5.3

**Statement.** \label{cor:l4-rates} Under the hypotheses of Theorem~\ref{thm:lr-minimax} with $r\in[4,\infty]$, for all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, \[ \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\{\varepsilon_g,\,S_n+\varepsilon_g\varepsilon_m\}. \]

**Lean.** `Papers.CateLrNov22.Results.l4Rates` — `lean/Papers/CateLrNov22/T15.lean:34`

**Status.** proved in Lean, under 11 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under the hypotheses of Theorem~\ref{thm:lr-minimax} with $r\in[4,\infty]$, for all sufficiently large $n$ and all sufficiently small $\varepsilon_g,\varepsilon_m\ge0$, | `hd : 1 ≤ d`<br>`r : ℝ≥0∞`<br>`hR : 0 < R`<br>`hc : 0 < c`<br>`hc1 : c < 1/4`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2`<br>`hk : Assumptions.rkhsSetup H`<br>`C : {C : Set (Candidate (Cube d)) // constantPair (Cube d) ∈ C}`<br>`hcase : Assumptions.pin5 (mercer_system (cubeMeasure d) eigen) r R p cLambda CLambda CInfinity sigma sc c C`<br>`hfamily : referenceFamily c C`<br>`hmeas : ∀ ref ∈ C.1, measurablePair ref`<br>then `∃ a b eps0 : ℝ,`<br>then `0 < eps0`<br>then `∃ n0 : ℕ,`<br>`∀ n : ℕ`<br>`n0 ≤ n`<br>`∀ eg em : ℝ`<br>`0 ≤ eg`<br>`eg ≤ eps0`<br>`0 ≤ em`<br>`em ≤ eps0` |
| \[ \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) \asymp\min\{\varepsilon_g,\,S_n+\varepsilon_g\varepsilon_m\}. \] | then `∃ a b eps0 : ℝ,`<br>then `0 < a`<br>then `0 < b`<br>then `ENNReal.ofReal (a*min eg (sc.1 n+eg*em)) ≤ risk`<br>then `risk ≤ ENNReal.ofReal (b*min eg (sc.1 n+eg*em))` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `R c gamma : ℝ`, `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `p cLambda CLambda CInfinity sigma : ℝ`, `sc : Scales`, `let risk := saGlobalRisk n gamma r c eg em C.1 (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)`.

Lean assumes conditions that the paper's text does not state: `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: On $\mathcal E_{\rm nuis}$, the four displayed bounds hold for every $k\in\{1,\ldots,L\}$ and every $s\in[1,r]$, with $2^{1/\infty}:=1$. → `Assumptions.pin13` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:100`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- reading: For each fixed $r\in[4,\infty]$ and the other fixed parameters of Theorem~\ref{thm:lr-minimax}, either Assumptions~\ref{asmp:capacity-cond}, \ref{asmp:l-infty} and~\ref{asmp:tiled-packet} hold with the same $p$, with $S_n=S_{\rm poly}$, or $H$ is the RKHS of $K_\sigma$ on $[0,1]^d$, with $S_n=S_{\rm gau}$; in either case $\mathcal C$ is the reference family specified in that theorem. → `Assumptions.pin5` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:133`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- condition of the paper: \label{asmp:l-infty} For the exponent $p$ of Assumption~\ref{asmp:capacity-cond} there is $C_\infty<\infty$ such that $\|f\|_\infty\le C_\infty\|f\|_H^{p}\|f\|_2^{1-p}$ for every $f\in H$. → `Assumptions.lInfty` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:53`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- definition of the paper: We let $\mathcal C$ be any family of reference pairs satisfying Assumption~\ref{asmp:estimator-bounded} that contains the constant pair $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. → `referenceFamily` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:28`)
- definition of the paper: \begin{equation}\label{eq:sa-global-risk} \begin{aligned} \mathfrak M^{{\rm sa},(r)}_{n,\gamma}(\varepsilon_g,\varepsilon_m) &:=\inf_{\hat\theta}\sup_{(\bar g,\bar m)\in\mathcal C} \sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma}\\ &\hspace{3em}\left(\dist_\gH\bigl(\hat\theta(Z_1,\ldots,Z_n;\bar g,\bar m), \theta_0\bigr)\right). \end{aligned} \end{equation} → `saGlobalRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:45`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$, restricted to the cube. → `gaussianKernel` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:85`)
- condition of the paper: \label{asmp:estimator-bounded} The reference functions satisfy $2c\le\bar m,\bar g(0,\cdot),\bar g(1,\cdot)\le1-2c$ almost surely. → `Assumptions.estimatorBounded` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:23`)

## Corollary 5.4

**Statement.** \label{cor:l4-weakest} Under the hypotheses of Theorem~\ref{thm:lr-rkhs-lower}, fix $r\in[1,4)$ and $n\ge1$, where for $r<2$ the local class $\gF^{(r)}_\circ$ is defined by~\eqref{local-set-2} with this $r$. Then \[ \lim_{\varepsilon\downarrow0}\ \varepsilon^{-2}\, \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon,\varepsilon)\bigr) =\infty . \]

**Lean.** `Papers.CateLrNov22.Results.l4Weakest` — `lean/Papers/CateLrNov22/T16.lean:27`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under the hypotheses of Theorem~\ref{thm:lr-rkhs-lower}, fix $r\in[1,4)$ | ≈ `hd : 1 ≤ d`<br>≈ `R c gamma p sigma : ℝ`<br>≈ `hR : 0 < R`<br>≈ `hc : 0 < c`<br>≈ `hc1 : c < 1/4`<br>≈ `hg : 0 < gamma`<br>≈ `hg1 : gamma < 1/2`<br>≈ `hk : Assumptions.rkhsSetup H`<br>≈ `hpin : Assumptions.pin6 (H := H) p sigma`<br>≈ `r : ℝ≥0∞`<br>≈ `hr : 1 ≤ r`<br>≈ `hr4 : r < 4` |
| and $n\ge1$, | `n : ℕ`<br>`hn : 1 ≤ n` |
| where for $r<2$ the local class $\gF^{(r)}_\circ$ is defined by~\eqref{local-set-2} with this $r$. | — (no Lean counterpart recorded) |
| Then \[ \lim_{\varepsilon\downarrow0}\ \varepsilon^{-2}\, \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon,\varepsilon)\bigr) =\infty . \] | then `Filter.Tendsto (fun eps : ℝ => ENNReal.ofReal (eps^(-2 : ℤ)) * localMinimaxRisk n gamma r c eps eps (Prior.constantPair (Cube d)) (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ⊤)` |

A row marked ≈ was given these phrases with many rows of its result at once, not on its own.

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: With $n\ge1$ fixed as $\varepsilon\downarrow0$, retain the corresponding polynomial-spectrum or Gaussian kernel hypotheses of Theorem~\ref{thm:lr-rkhs-lower}; apply that theorem at the stated $r$ for $2\le r<4$, and at index $2$ followed by $\gF_\circ^{(2)}(\varepsilon,\varepsilon)\subseteq\gF_\circ^{(r)}(\varepsilon,\varepsilon)$ for $1\le r<2$. → `Assumptions.pin6` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:67`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: For $r\ge2$ put \[ \bar r:=\min\{r,4\},\qquad \alpha_r:=\frac4{\bar r}-1,\qquad q:=\varepsilon_g\varepsilon_m, \] and let $\varepsilon_-:=\min\{\varepsilon_g,\varepsilon_m\}$ and $\varepsilon_+:=\max\{\varepsilon_g,\varepsilon_m\}$. → `lrRateParameters` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:30`)
- definition of the paper: \begin{equation}\label{eq:general-poly-nuisance} S_{\rm poly}=R^{p/(1+p)}n^{-1/(2(1+p))},\qquad N_{{\rm poly},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, R^{p\alpha_r/(1+p\alpha_r)}q^{1/(1+p\alpha_r)}\Bigr\}. \end{equation} → `polyRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:91`)
- definition of the paper: When $q=0$ we set $N_{{\rm poly},r}=0$. → `polyZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:40`)
- definition of the paper: \begin{equation}\label{eq:general-gauss-nuisance} S_{\rm gau}=n^{-1/2}\ell(nR^2)^{d/2},\qquad N_{{\rm gau},r} =\min\Bigl\{\varepsilon_-\varepsilon_+^{\bar r/2-1},\, q\,\ell(R/q)^{d\alpha_r}\Bigr\}. \end{equation} → `gaussRates` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:99`)
- definition of the paper: When $q=0$ we set $N_{{\rm gau},r}=0$. → `gaussZeroConvention` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:45`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Lemma 6.1

**Statement.** \label{lem:crit-spectral} For every $\rho>0$, \[ \mathfrak R_N(\mathcal V_\rho) \le\sqrt2\,\Bigl\{\frac1N\sum_j\min(\rho^2,4R^2\lambda_j)\Bigr\}^{1/2}. \]

**Lean.** `Papers.CateLrNov22.Results.critSpectral` — `lean/Papers/CateLrNov22/Helpers/Complexity/Spectral.lean:61`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For every $\rho>0$, | `rho : ℝ`<br>`hrho : 0 < rho` |
| \[ \mathfrak R_N(\mathcal V_\rho) \le\sqrt2\,\Bigl\{\frac1N\sum_j\min(\rho^2,4R^2\lambda_j)\Bigr\}^{1/2}. \] | then `rademacherAverage (cubeMeasure d) N (ballRademacherLocalization (cubeMeasure d) R (projectedNativeCenter H hk R hR theta0) rho hrho) (fun f hf => shiftedBall_memLp R hk hR _ f hf.1) (fun f hf => (Prior.master_shifted_ball_class (kernelBound H) R (priorKernelSetup H hk) hR _).2.2.1 f hf.1) ≤ ENNReal.ofReal (Real.sqrt 2 * Real.sqrt ((∑' j, min (rho^2) (4*R^2*data.1 j))/(N : ℝ)))` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `R : ℝ`, `eigen : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `theta0 : L2 (cubeMeasure d)`, `N : ℕ`, `let data := mercer_system (cubeMeasure d) eigen`.

Lean assumes conditions that the paper's text does not state: `hk : Assumptions.rkhsSetup H`, `hR : 0 < R`, `hN : 1 ≤ N`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: Throughout this subsection $\gH=H_R$, $\theta_*=\theta_0^\gH$, and the constants may depend on $R,L,\kappa,c_o,M_Y$ and the fixed kernel. → `rkhsUpperTarget` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:127`)
- definition of the paper: Let $\mathfrak R_N(\mathcal V)=\E\sup_{f\in\mathcal V}|N^{-1}\sum_{i=1}^N\epsilon_i f(X_i)|$ be the expected absolute Rademacher average, with independent Rademacher signs $\epsilon_i$, → `rademacherAverage` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:97`)
- definition of the paper: and for $\rho>0$ put $\mathcal V_\rho=\{\theta-\theta_*:\theta\in H_R,\ \|\theta-\theta_*\|_2\le\rho\}$. → `localizedRkhsClass` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:297`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Lemma 6.2

**Statement.** \label{lem:critical-radii} For $0<\delta<1$ and all $n\ge n_0$, the following bounds hold. \begin{enumerate}[label=(\roman*),leftmargin=*] \item Under Assumption~\ref{asmp:capacity-cond}, \begin{equation}\label{eq:poly-critical} \rho_{n,\delta}^2\le C\left\{ R^{2p/(1+p)}n^{-1/(1+p)}+\frac{\log(8L/\delta)}n\right\}. \end{equation} \item For the Gaussian kernel on $[0,1]^d$ under uniform design, \begin{equation}\label{eq:gauss-critical} \rho_{n,\delta}^2\le C\left\{ \frac{\ell(nR^2)^d}{n}+\frac{\log(8L/\delta)}n\right\}. \end{equation} \end{enumerate}

**Lean.** `Papers.CateLrNov22.Results.criticalRadii` — `lean/Papers/CateLrNov22/Helpers/Complexity/CriticalRadii.lean:26`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For $0<\delta<1$ and all $n\ge n_0$, the following bounds hold. | then `∃ n0 : ℕ,`<br>`∀ n : ℕ`<br>`n0 ≤ n`<br>`∀ delta : ℝ`<br>`∀ hd : 0 < delta`<br>`∀ hd1 : delta < 1`<br>then `∃ n0 : ℕ,`<br>`∀ n : ℕ`<br>`n0 ≤ n`<br>`∀ delta : ℝ`<br>`∀ hd : 0 < delta`<br>`∀ hd1 : delta < 1` |
| \begin{enumerate}[label=(\roman*),leftmargin=*] \item Under Assumption~\ref{asmp:capacity-cond}, | `Assumptions.capacityCond data.1.1 p Cl` |
| \begin{equation} \rho_{n,\delta}^2\le C\left\{ R^{2p/(1+p)}n^{-1/(1+p)}+\frac{\log(8L/\delta)}n\right\}. \end{equation} | then `∃ C : ℝ,`<br>then `(criticalRadius H hk (cubeMeasure d) data R C0 hR hC0 L n hL hn delta hd hd1).2^2 ≤ C*(R^(2*p/(1+p))*(n : ℝ)^(-1/(1+p))+Real.log (8*L/delta)/n)` |
| \item For the Gaussian kernel on $[0,1]^d$ under uniform design, | `Prior.assumption_lr_minimax_gaussian_case d sigma (H := H)` |
| \begin{equation} \rho_{n,\delta}^2\le C\left\{ \frac{\ell(nR^2)^d}{n}+\frac{\log(8L/\delta)}n\right\}. \end{equation} \end{enumerate} | then `∃ C : ℝ,`<br>then `(criticalRadius H hk (cubeMeasure d) data R C0 hR hC0 L n hL hn delta hd hd1).2^2 ≤ C*(gaussScale (n*R^2)^d/n+Real.log (8*L/delta)/n)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `R C0 : ℝ`, `L : ℕ`, `p Cl sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hdim : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`, `hR : 0 < R`, `hC0 : 0 < C0`, `hL : 1 ≤ L`, `∀ hn : 1 ≤ n`, `∀ hn : 1 ≤ n`.

Lean concludes what the paper's text does not state: `0 < C`, `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- hypothesis added to the Lean statement (faithful-refinement): 1 ≤ d
- definition of the paper: Fix a constant $C_0>0$ depending only on $L,R,\kappa,c_o,M_Y$. Its value is specified in the proof of Lemma~\ref{lem:master} below. We define the critical radius $\rho_n$ as the smallest $\rho>0$ satisfying the first inequality below, and the confidence radius $\rho_{n,\delta}$ by the second relation: \begin{equation}\label{eq:critical-radius} C_0\left\{\frac1n\sum_j\min(\rho^2,4R^2\lambda_j)\right\}^{1/2} \le\rho^2, \qquad \rho_{n,\delta}=\rho_n+\sqrt{\frac{C_0\log(8L/\delta)}n}. \end{equation} → `criticalRadius` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:74`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)

## Lemma 6.3

**Statement.** \label{lem:master} There is a constant $C_0$ in~\eqref{eq:critical-radius} such that, for $n\ge2L$ and $0<\delta<1$, with probability at least $1-\delta$, the cross-fitted DR-learner satisfies, with $f=\hat\theta-\theta_*$, \begin{equation}\label{eq:master-bound} \|f\|_2^2\le C\rho_{n,\delta}^2 +C\sum_k w_k|\E[\nu_{a,k}\nu_{g,k}f]|, \end{equation} where the expectation integrates a fresh $(D,X)$ with the fitted nuisances and $f$ held fixed.

**Lean.** `Papers.CateLrNov22.Results.master` — `lean/Papers/CateLrNov22/Helpers/Upper/Master.lean:29`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| There is a constant $C_0$ in~\eqref{eq:critical-radius} such that, for $n\ge2L$ | then `∃ C0 : ℝ,`<br>then `0 < C0`<br>`n : ℕ`<br>`2*L ≤ n` |
| and $0<\delta<1$, | `∀ delta : ℝ`<br>`0 < delta`<br>`delta < 1` |
| with probability at least $1-\delta$, the cross-fitted DR-learner satisfies, | `∀ T : Prior.rkhsDrChoice (H := H) R fold rawG rawM co Ymin Ymax`<br>then `ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s | let f := Prior.kernelL2 (cubeMeasure d) (T.1 s)-center ‖f‖^2 ≤ C*(Prior.critical_radius data.1.1 R C0 L n delta).2^2 + C*∑ k, ((fold k).card : ℝ)/n * |∫ dx, (Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k) dx.1 dx.2 - Prior.trueWeight S dx.1 dx.2) * (Prior.clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2- Prior.outcomeRegression S dx.1 dx.2)*f dx.2 ∂Prior.treatmentDesignLaw S|}` |
| with $f=\hat\theta-\theta_*$, | then `ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s | let f := Prior.kernelL2 (cubeMeasure d) (T.1 s)-center ‖f‖^2 ≤ C*(Prior.critical_radius data.1.1 R C0 L n delta).2^2 + C*∑ k, ((fold k).card : ℝ)/n * |∫ dx, (Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k) dx.1 dx.2 - Prior.trueWeight S dx.1 dx.2) * (Prior.clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2- Prior.outcomeRegression S dx.1 dx.2)*f dx.2 ∂Prior.treatmentDesignLaw S|}` |
| \begin{equation} \\|f\\|_2^2\le C\rho_{n,\delta}^2 +C\sum_k w_k\|\E[\nu_{a,k}\nu_{g,k}f]\|, \end{equation} | then `∃ C : ℝ,`<br>then `ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s | let f := Prior.kernelL2 (cubeMeasure d) (T.1 s)-center ‖f‖^2 ≤ C*(Prior.critical_radius data.1.1 R C0 L n delta).2^2 + C*∑ k, ((fold k).card : ℝ)/n * |∫ dx, (Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k) dx.1 dx.2 - Prior.trueWeight S dx.1 dx.2) * (Prior.clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2- Prior.outcomeRegression S dx.1 dx.2)*f dx.2 ∂Prior.treatmentDesignLaw S|}` |
| where the expectation integrates a fresh $(D,X)$ with the fitted nuisances and $f$ held fixed. | then `ENNReal.ofReal (1-delta) ≤ sampleLaw S.P_Z n {s | let f := Prior.kernelL2 (cubeMeasure d) (T.1 s)-center ‖f‖^2 ≤ C*(Prior.critical_radius data.1.1 R C0 L n delta).2^2 + C*∑ k, ((fold k).card : ℝ)/n * |∫ dx, (Prior.inducedWeight (Prior.clippedPropensity fold rawM co s k) dx.1 dx.2 - Prior.trueWeight S dx.1 dx.2) * (Prior.clippedRegression fold rawG Ymin Ymax s k dx.1 dx.2- Prior.outcomeRegression S dx.1 dx.2)*f dx.2 ∂Prior.treatmentDesignLaw S|}` |

Lean also declares what the paper leaves implicit (the objects and their types): `R kappa co MY : ℝ`, `L : ℕ`, `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`, `∀ Ymin Ymax : ℝ`, `P : Causalean.PO.POSystem.{0,0,0}`, `S : Prior.ObservationSystem (P := P) (X := Cube d)`, `∀ fold : Fin L → Finset (Fin n)`, `rawG : Prior.FoldRegression (X := Cube d) fold`, `rawM : Prior.FoldPropensity (X := Cube d) fold`, `let center := Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR (Prior.candidateTarget (Prior.propensity S,Prior.outcomeRegression S))`.

Lean assumes conditions that the paper's text does not state: `hR : 0 < R`, `hL : 1 ≤ L`, `hd : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`, `kernelBound H = kappa`, `Prior.designLaw S = cubeMeasure d`, `Prior.overlapAt S co`, `Assumptions.unconfoundednessConsistency S`, `Assumptions.unconfoundednessIndependence S`, `Assumptions.pin11 S`, `Assumptions.outcomeBounded S Ymin Ymax MY`, `Assumptions.overlapKnown co`, `Prior.balancedFolds fold`, `Assumptions.predictionsMeasurable fold rawG rawM`, `Assumptions.learnerMeasurable (cubeMeasure d) (fun s => Prior.kernelL2 (cubeMeasure d) (T.1 s))`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For each fixed $(\hat g,\hat m)$, all equalities in \eqref{eq:exact-bias} hold $P_X$-almost surely. → `Assumptions.pin1` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:99`)
- reading: $Y=D Y(1)+(1-D)Y(0)$ almost surely. → `Assumptions.pin11` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:56`)
- reading: For each $k\in\{1,\ldots,L\}$, $|Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o)$ almost surely under the conditional law of a fresh observation $Z$ given the training observations outside $I_k$. → `Assumptions.pin14` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:115`)
- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- definition of the paper: Throughout, $\gH\subset L_2(P_X)$ is a closed convex target class, $\Pi_\gH$ is the $L_2(P_X)$-projection onto $\gH$, and $\theta_0^\gH:=\Pi_\gH\theta_0$ is the projected CATE target. → `projectedCate` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:34`)
- definition of the paper: $\theta_0(x)=\E[Y(1)-Y(0)\mid X=x]=g_0(1,x)-g_0(0,x)$ for $P_X$-a.e.\ $x$. → `cateIdentificationBundle` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:220`)
- definition of the paper: We observe i.i.d.\ copies $Z_i=(X_i,D_i,Y_i)$, $i=1,\ldots,n$, of $Z=(X,D,Y)$, where $X\in\gX\subset\R^d$ ($d\ge1$) is a covariate vector, $D\in\{0,1\}$ is a binary treatment and $Y$ is the outcome. Write $m_0(x)=\E[D\mid X=x]$ for the propensity score and $g_0(a,x)=\E[Y\mid D=a,X=x]$ for the outcome regression, so that \begin{equation} \label{model} \begin{aligned} Y &= g_0(D,X) + U, &&\E[U\mid D,X]=0, \\ D &= m_0(X) + V, &&\E[V\mid X]=0. \end{aligned} \end{equation} We write $P_X$ for the law of $X$, $P_{DX}$ for the law of $(D,X)$, $\gZ=\gX\times\{0,1\}\times\gY$ for the sample space and $P_{m,g}$ for the law of one observation. → `observationModel` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:66`)
- definition of the paper: Fix $L\ge 1$ and a deterministic partition of $\{1,\dots,n\}$ into folds $I_1,\dots,I_L$ with sizes differing by at most one. For each $k$, nuisance estimates $(\hat g^{(-k)},\hat m^{(-k)})$ are trained on the observations outside $I_k$. When $L=1$, they are deterministic functions supplied to the learner. We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. The learner clips these estimates to the ranges of the functions they estimate. For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. The clipped estimates are \[ \hat m_c(x):=\min\{\max(\hat m(x),c_o),1-c_o\},\qquad \hat g_c(a,x):=\min\{\max(\hat g(a,x),Y_{\min}),Y_{\max}\}. \] The learner then forms the weight $\hat a(D,X):=D/\hat m_c(X)-(1-D)/(1-\hat m_c(X))$, so that $\|\hat a\|_{\infty}\le 1/c_o$ and $\|\hat g_c-g_0\|_{\infty}\le M_Y$. From now on $\hat m$, $\hat g$ and $\hat a$ denote these clipped objects. The cross-fitted DR-learner is a minimizer \begin{equation} \label{eq:general-dr} \hat\theta\in\arg\min_{\theta\in\gH}\; \frac1n\sum_{k=1}^L\sum_{i\in I_k}\big(Y_{\mathrm{DR}}(Z_i; \hat g^{(-k)},\hat a^{(-k)})-\theta(X_i)\big)^2. \end{equation} For an RKHS ball the minimum is attained, by weak compactness of $\gH$ and weak continuity of point evaluations. We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `generalDr` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:33`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: Fix a constant $C_0>0$ depending only on $L,R,\kappa,c_o,M_Y$. Its value is specified in the proof of Lemma~\ref{lem:master} below. We define the critical radius $\rho_n$ as the smallest $\rho>0$ satisfying the first inequality below, and the confidence radius $\rho_{n,\delta}$ by the second relation: \begin{equation}\label{eq:critical-radius} C_0\left\{\frac1n\sum_j\min(\rho^2,4R^2\lambda_j)\right\}^{1/2} \le\rho^2, \qquad \rho_{n,\delta}=\rho_n+\sqrt{\frac{C_0\log(8L/\delta)}n}. \end{equation} → `criticalRadius` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:74`)
- definition of the paper: The contribution of fold $k$ enters with weight $w_k:=|I_k|/n$, and $|I_k|\ge n/(2L)$ when $n\ge2L$. We use the following notation and bounds for fold $k$. Write $\nu_{g,k}=\hat g^{(-k)}-g_0$ and $\nu_{a,k}=\hat a^{(-k)}-a_0$ for the nuisance errors, and $b_k$ for the conditional bias~\eqref{eq:exact-bias} of its pseudo-outcome. → `crossFittingNotation` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:144`)
- definition of the paper: Throughout this subsection $\gH=H_R$, $\theta_*=\theta_0^\gH$, and the constants may depend on $R,L,\kappa,c_o,M_Y$ and the fixed kernel. → `rkhsUpperTarget` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:127`)
- definition of the paper: \begin{equation}\label{eq:pseudo-outcome-bound} |Y_{\dr}(Z;\hat g^{(-k)},\hat a^{(-k)})|\le M_Y(1+1/c_o). \end{equation} → `pseudoOutcomeBound` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:104`)
- definition of the paper: \begin{equation}\label{eq:proj-variational} \big\langle \theta_0-\theta_0^\gH,\ \theta-\theta_0^\gH\big\rangle_{L_2(P_X)}\le 0, \qquad \forall \theta\in\gH. \end{equation} → `projectionVariational` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:69`)
- definition of the paper: and for $\rho>0$ put $\mathcal V_\rho=\{\theta-\theta_*:\theta\in H_R,\ \|\theta-\theta_*\|_2\le\rho\}$. → `localizedRkhsClass` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:297`)
- condition of the paper: For this purpose we assume that the outcome lies almost surely in a known interval $[Y_{\min},Y_{\max}]$ of length $M_Y:=Y_{\max}-Y_{\min}$, → `Assumptions.outcomeBounded` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:43`)
- condition of the paper: We assume throughout that each prediction is jointly measurable in its training observations and its evaluation point, so that the pseudo-outcomes are random variables. → `Assumptions.predictionsMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:66`)
- condition of the paper: We assume throughout that the minimizer is chosen as a measurable function of the data, so that the error of $\hat\theta$ is a random variable. → `Assumptions.learnerMeasurable` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:73`)
- condition of the paper: The potential outcomes satisfy consistency, $Y=D Y(1)+(1-D)Y(0)$ → `Assumptions.unconfoundednessConsistency` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:29`)
- condition of the paper: $(Y(1),Y(0))\perp D\mid X$ → `Assumptions.unconfoundednessIndependence` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:37`)
- condition of the paper: \label{asmp:constant-overlap} There exists a constant $c_o\in(0,1/2)$ such that $c_o\le m_0(x)\le 1-c_o$ a.s. → `Assumptions.constantOverlap` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:82`)
- condition of the paper: and that the overlap constant $c_o$ of Assumption~\ref{asmp:constant-overlap} is known. → `Assumptions.overlapKnown` (`lean/Papers/CateLrNov22/Helpers/CrossFitting.lean:79`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)

## Lemma A.1

**Statement.** \label{fano-method} Let $P_0$ and $P_\varsigma$, $\varsigma\in S$, be laws of one observation, and let $\pi$ be a probability measure on the index set $S$. Suppose that $P_0$ has target $T_0$ and that every $P_\varsigma$ has the same target $T_1$, where $T_0$ and $T_1$ are points of a metric space with metric $\mathsf d$ and $\mathsf d(T_0,T_1)\ge2\Delta_0$. Put $Q_n=\int P_\varsigma^{\otimes n}\,\mathrm d\pi(\varsigma)$. Then every estimator $\hat T$ based on $n$ observations satisfies \[ \max\Bigl\{P_0^{\otimes n}\{\mathsf d(\hat T,T_0)\ge\Delta_0\},\; \sup_{\varsigma\in S}P_\varsigma^{\otimes n}\{\mathsf d(\hat T,T_1)\ge\Delta_0\}\Bigr\} \ge\frac{1-\operatorname{TV}(P_0^{\otimes n},Q_n)}2. \]

**Lean.** `Papers.CateLrNov22.Results.fanoMethod` — `lean/Papers/CateLrNov22/Helpers/Testing/Mixture.lean:24`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $P_0$ and $P_\varsigma$, $\varsigma\in S$, be laws of one observation, | `P0 : Measure Z`<br>`Q : I → Measure Z`<br>`hlaws : Assumptions.mixtureLaws P0 Q pi` |
| and let $\pi$ be a probability measure on the index set $S$. | `pi : Measure I`<br>`hlaws : Assumptions.mixtureLaws P0 Q pi` |
| Suppose that $P_0$ has target $T_0$ and that every $P_\varsigma$ has the same target $T_1$, | `hsep : Assumptions.mixtureTargets P0 Q experiment T0 T1 Delta` |
| where $T_0$ and $T_1$ are points of a metric space with metric $\mathsf d$ and $\mathsf d(T_0,T_1)\ge2\Delta_0$. | `T0 T1 : T`<br>`hsep : Assumptions.mixtureTargets P0 Q experiment T0 T1 Delta` |
| Put $Q_n=\int P_\varsigma^{\otimes n}\,\mathrm d\pi(\varsigma)$. | — (no Lean counterpart recorded) |
| Then every estimator $\hat T$ based on $n$ observations satisfies | `T_hat : (Fin n → Z) → T` |
| \[ \max\Bigl\{P_0^{\otimes n}\{\mathsf d(\hat T,T_0)\ge\Delta_0\}, | then `ENNReal.ofReal ((1-totalVariation (sampleLaw P0 n) (mixtureLaw Q pi n))/2) ≤ max (sampleLaw P0 n {s | Delta ≤ dist (T_hat s) T0}) (⨆ i, sampleLaw (Q i) n {s | Delta ≤ dist (T_hat s) T1})` |
| \; \sup_{\varsigma\in S}P_\varsigma^{\otimes n}\{\mathsf d(\hat T,T_1)\ge\Delta_0\}\Bigr\} \ge\frac{1-\operatorname{TV}(P_0^{\otimes n},Q_n)}2. \] | then `ENNReal.ofReal ((1-totalVariation (sampleLaw P0 n) (mixtureLaw Q pi n))/2) ≤ max (sampleLaw P0 n {s | Delta ≤ dist (T_hat s) T0}) (⨆ i, sampleLaw (Q i) n {s | Delta ≤ dist (T_hat s) T1})` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z I T : Type*`, `MeasurableSpace Z`, `MeasurableSpace I`, `MeasurableSpace T`, `MetricSpace T`, `BorelSpace T`, `Delta : ℝ`, `n : ℕ`, `experiment : Option I → Measure Z × T`.

Lean assumes conditions that the paper's text does not state: `hmix : Assumptions.bk2 Q pi n`, `hT : Measurable T_hat`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- condition of the paper: Let $P_0$ and $P_\varsigma$, $\varsigma\in S$, be laws of one observation, and let $\pi$ be a probability measure on the index set $S$. → `Assumptions.mixtureLaws` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:64`)
- condition of the paper: Suppose that $P_0$ has target $T_0$ and that every $P_\varsigma$ has the same target $T_1$, where $T_0$ and $T_1$ are points of a metric space with metric $\mathsf d$ and $\mathsf d(T_0,T_1)\ge2\Delta_0$. → `Assumptions.mixtureTargets` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:82`)
- definition of the paper: Put $Q_n=\int P_\varsigma^{\otimes n}\,\mathrm d\pi(\varsigma)$. → `mixtureLaw` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:76`)
- definition of the paper: $\operatorname{TV}(P,Q)=\sup_A|P(A)-Q(A)|$ denotes the total variation distance. → `totalVariation` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:60`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma A.2

**Statement.** \label{lemma:nuisance-radius-1} For every sign vector $\varsigma$, the pair~\eqref{eq:cate-main-construction} belongs to $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$.

**Lean.** `Papers.CateLrNov22.Results.nuisanceRadius1` — `lean/Papers/CateLrNov22/Helpers/Lower/NuisanceMembership.lean:34`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For every sign vector $\varsigma$, the pair~\eqref{eq:cate-main-construction} belongs to $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$. | `∀ lam : Fin N → Bool`<br>then `∃ z : local_set_2 r c eg em (constantPair (Cube d)), z.pair.1 = cate_main_construction c u v N hd hN cellOf hpartition lam` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `r : ℝ≥0∞`, `c eg em : ℝ`, `u v : Cube d → ℝ`, `N : ℕ`, `cellOf : Cube d → Fin N`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hc : 0 < c`, `hc1 : c < 1/4`, `heg : 0 ≤ eg`, `hem : 0 ≤ em`, `h : Assumptions.lrLowerConstraints r c eg em u v`, `hN : 1 ≤ N`, `hpartition : equalMassPartition N cellOf`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Partition the cube into $N$ measurable cells $B_1,\ldots,B_N$ of equal probability, for example by equal intervals in the first coordinate. For a sign vector $\varsigma=(\varsigma_1,\ldots,\varsigma_N)\in\{-1,1\}^N$, put $\Delta_\varsigma(x)=\sum_{j=1}^N\varsigma_j\mathbf{1}\{x\in B_j\}$ and \begin{equation}\label{eq:cate-main-construction} \begin{split} m_\varsigma&=\tfrac12+u\Delta_\varsigma,\\ g_\varsigma(0,\cdot)&=\tfrac12+(\tfrac12+u\Delta_\varsigma)v\Delta_\varsigma,\\ g_\varsigma(1,\cdot)&=\tfrac12+(\tfrac12-u\Delta_\varsigma)v\Delta_\varsigma. \end{split} \end{equation} Because $\Delta_\varsigma^2=1$, the CATE of this pair is $\theta_\varsigma=g_\varsigma(1,\cdot)-g_\varsigma(0,\cdot)=-2uv$, which does not depend on the signs. Let $P_\varsigma=P_{m_\varsigma,g_\varsigma}$, and let $P_\circ$ be the law of the constant reference pair. We draw the signs $\varsigma_1,\ldots,\varsigma_N$ independently and uniformly from $\{-1,1\}$, and write $\E_\varsigma$ for the expectation over them. → `signPerturbations` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:63`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma A.3

**Statement.** \label{prop:lambda-avg-1} For every $x$ and $a,y\in\{0,1\}$, \[ \E_\varsigma P_\varsigma(D=a,Y=y\mid X=x)=\tfrac14 . \]

**Lean.** `Papers.CateLrNov22.Results.lambdaAvg1` — `lean/Papers/CateLrNov22/Helpers/Lower/SignAverage.lean:33`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For every $x$ and $a,y\in\{0,1\}$, | `x : Cube d`<br>`a y : Bool` |
| \[ \E_\varsigma P_\varsigma(D=a,Y=y\mid X=x)=\tfrac14 . \] | then `(∑ lam : Fin N → Bool, binaryMeasure (cate_main_construction c u v N hd hN cellOf hpartition lam) x {(a,y)}) / (2 : ℝ≥0∞)^N = 1/4` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `r : ℝ≥0∞`, `c eg em : ℝ`, `u v : Cube d → ℝ`, `N : ℕ`, `cellOf : Cube d → Fin N`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hc : 0 < c`, `hc1 : c < 1/4`, `h : Assumptions.lrLowerConstraints r c eg em u v`, `hN : 1 ≤ N`, `hpartition : equalMassPartition N cellOf`, `hkernel : assumption_pin_11 c u v N hd hN cellOf hpartition`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: Partition the cube into $N$ measurable cells $B_1,\ldots,B_N$ of equal probability, for example by equal intervals in the first coordinate. For a sign vector $\varsigma=(\varsigma_1,\ldots,\varsigma_N)\in\{-1,1\}^N$, put $\Delta_\varsigma(x)=\sum_{j=1}^N\varsigma_j\mathbf{1}\{x\in B_j\}$ and \begin{equation}\label{eq:cate-main-construction} \begin{split} m_\varsigma&=\tfrac12+u\Delta_\varsigma,\\ g_\varsigma(0,\cdot)&=\tfrac12+(\tfrac12+u\Delta_\varsigma)v\Delta_\varsigma,\\ g_\varsigma(1,\cdot)&=\tfrac12+(\tfrac12-u\Delta_\varsigma)v\Delta_\varsigma. \end{split} \end{equation} Because $\Delta_\varsigma^2=1$, the CATE of this pair is $\theta_\varsigma=g_\varsigma(1,\cdot)-g_\varsigma(0,\cdot)=-2uv$, which does not depend on the signs. Let $P_\varsigma=P_{m_\varsigma,g_\varsigma}$, and let $P_\circ$ be the law of the constant reference pair. We draw the signs $\varsigma_1,\ldots,\varsigma_N$ independently and uniformly from $\{-1,1\}$, and write $\E_\varsigma$ for the expectation over them. → `signPerturbations` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:63`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)

## Lemma A.4

**Statement.** \label{lemma:ate-case1-hellinger-bound} Let $Q_n=\E_\varsigma P_\varsigma^{\otimes n}$. Then \begin{equation}\label{eq:collision-tv} \operatorname{TV}(P_\circ^{\otimes n},Q_n)\le\frac{n(n-1)}{2N}. \end{equation}

**Lean.** `Papers.CateLrNov22.Results.ateCase1HellingerBound` — `lean/Papers/CateLrNov22/Helpers/Lower/Collision.lean:33`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $Q_n=\E_\varsigma P_\varsigma^{\otimes n}$. | then `total_variation (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n) (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool, sampleLaw (observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam)) n) ≤ (n : ℝ)*(n-1)/(2*N)` |
| Then \begin{equation} \operatorname{TV}(P_\circ^{\otimes n},Q_n)\le\frac{n(n-1)}{2N}. \end{equation} | then `total_variation (sampleLaw (observationLaw (cubeMeasure d) (constantPair (Cube d))) n) (((2 : ℝ≥0∞)^N)⁻¹ • ∑ lam : Fin N → Bool, sampleLaw (observationLaw (cubeMeasure d) (cate_main_construction c u v N hd hN cellOf hpartition lam)) n) ≤ (n : ℝ)*(n-1)/(2*N)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `r : ℝ≥0∞`, `c eg em : ℝ`, `u v : Cube d → ℝ`, `N : ℕ`, `cellOf : Cube d → Fin N`, `n : ℕ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hc : 0 < c`, `hc1 : c < 1/4`, `h : Assumptions.lrLowerConstraints r c eg em u v`, `hN : 1 ≤ N`, `hpartition : equalMassPartition N cellOf`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: Partition the cube into $N$ measurable cells $B_1,\ldots,B_N$ of equal probability, for example by equal intervals in the first coordinate. For a sign vector $\varsigma=(\varsigma_1,\ldots,\varsigma_N)\in\{-1,1\}^N$, put $\Delta_\varsigma(x)=\sum_{j=1}^N\varsigma_j\mathbf{1}\{x\in B_j\}$ and \begin{equation}\label{eq:cate-main-construction} \begin{split} m_\varsigma&=\tfrac12+u\Delta_\varsigma,\\ g_\varsigma(0,\cdot)&=\tfrac12+(\tfrac12+u\Delta_\varsigma)v\Delta_\varsigma,\\ g_\varsigma(1,\cdot)&=\tfrac12+(\tfrac12-u\Delta_\varsigma)v\Delta_\varsigma. \end{split} \end{equation} Because $\Delta_\varsigma^2=1$, the CATE of this pair is $\theta_\varsigma=g_\varsigma(1,\cdot)-g_\varsigma(0,\cdot)=-2uv$, which does not depend on the signs. Let $P_\varsigma=P_{m_\varsigma,g_\varsigma}$, and let $P_\circ$ be the law of the constant reference pair. We draw the signs $\varsigma_1,\ldots,\varsigma_N$ independently and uniformly from $\{-1,1\}$, and write $\E_\varsigma$ for the expectation over them. → `signPerturbations` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:63`)
- definition of the paper: $\operatorname{TV}(P,Q)=\sup_A|P(A)-Q(A)|$ denotes the total variation distance. → `totalVariation` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:60`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)

## Lemma A.5

**Statement.** \label{lem:generic-product-lower} Let $\gH$ be an RKHS ball $H_R$ or a linear class, and fix $r\in[2,\infty]$, $\gamma\in(0,1/2)$ and $n\ge1$. For all bounded measurable functions $u$ and $v$ that satisfy~\eqref{eq:lr-lower-constraints}, \begin{equation}\label{eq:generic-product-lower} \mathfrak M_{n,\gamma}(\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)) \ge\frac14\,\|\Pi_\gH(2uv)\|_2 . \end{equation}

**Lean.** `Papers.CateLrNov22.Results.genericProductLower` — `lean/Papers/CateLrNov22/Helpers/Lower/Product.lean:40`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $\gH$ be an RKHS ball $H_R$ or a linear class, | `H : Type*`<br>`R : ℝ` |
| and fix $r\in[2,\infty]$, | `r : ℝ≥0∞`<br>`hr : 2 ≤ r` |
| $\gamma\in(0,1/2)$ | `c gamma eg em : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2` |
| and $n\ge1$. | `n : ℕ`<br>`hn : 1 ≤ n` |
| For all bounded measurable functions $u$ and $v$ that satisfy~\eqref{eq:lr-lower-constraints}, | `u v : Cube d → ℝ`<br>`hu : Measurable u`<br>`hv : Measurable v`<br>`h : Assumptions.lrLowerConstraints r c eg em u v` |
| \begin{equation} \mathfrak M_{n,\gamma}(\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)) \ge\frac14\,\\|\Pi_\gH(2uv)\\|_2 . \end{equation} | then `ENNReal.ofReal ((1/4)*‖Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR (Prior.candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖) ≤ localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d)) (Prior.ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)`<br>then `ENNReal.ofReal ((1/4)*‖Prior.featureProjection (cubeMeasure d) eta (Prior.candidateTarget (fun _ => 1/2, fun a x => if a then 2*u x*v x else 0))‖) ≤ localMinimaxRisk n gamma r c eg em (Prior.constantPair (Cube d)) (Prior.featureProjection (cubeMeasure d) eta)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `k : ℕ`, `eta : Cube d → Euclid k`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hc : 0 < c`, `hc1 : c < 1/4`, `heg : 0 ≤ eg`, `hem : 0 ≤ em`, `hR : 0 < R`, `hk : Assumptions.rkhsSetup H`, `Measurable eta`, `linearClass (cubeMeasure d) eta`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: For every $x\in[0,1]^d$ and $a,y\in\{0,1\}$, $P_\varsigma(D=a,Y=y\mid X=x)=m_\varsigma(x)^a(1-m_\varsigma(x))^{1-a}g_\varsigma(a,x)^y(1-g_\varsigma(a,x))^{1-y}$. → `Assumptions.pin7` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:78`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: \subsection{Linear target classes}\label{subsec:blp-classes} Let $\eta:\gX\to\R^{d_\eta}$ be a feature map chosen by the analyst. We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, and take $\gH=\operatorname{span}\{\eta_1,\ldots,\eta_{d_\eta}\}$. The BLP of the CATE is $\theta_{\rm BLP}=(v^\star)^\top\eta$ with $v^\star:=\Sigma_\eta^{-1}\E[\eta(X)\theta_0(X)]$, and error is measured in $\|\beta\|_{\Sigma_\eta}=(\beta^\top\Sigma_\eta\beta)^{1/2}$, so that $\|\beta^\top\eta\|_{P_X,2}=\|\beta\|_{\Sigma_\eta}$. → `linearClass` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:77`)
- condition of the paper: \begin{equation}\label{eq:lr-lower-constraints} \|u\|_r\le\varepsilon_m/2,\quad \|u\|_\infty\le c/4, \qquad \|v\|_r\le\varepsilon_g/2,\quad \|v\|_\infty\le c/8. \end{equation} → `Assumptions.lrLowerConstraints` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:49`)
- definition of the paper: Partition the cube into $N$ measurable cells $B_1,\ldots,B_N$ of equal probability, for example by equal intervals in the first coordinate. For a sign vector $\varsigma=(\varsigma_1,\ldots,\varsigma_N)\in\{-1,1\}^N$, put $\Delta_\varsigma(x)=\sum_{j=1}^N\varsigma_j\mathbf{1}\{x\in B_j\}$ and \begin{equation}\label{eq:cate-main-construction} \begin{split} m_\varsigma&=\tfrac12+u\Delta_\varsigma,\\ g_\varsigma(0,\cdot)&=\tfrac12+(\tfrac12+u\Delta_\varsigma)v\Delta_\varsigma,\\ g_\varsigma(1,\cdot)&=\tfrac12+(\tfrac12-u\Delta_\varsigma)v\Delta_\varsigma. \end{split} \end{equation} Because $\Delta_\varsigma^2=1$, the CATE of this pair is $\theta_\varsigma=g_\varsigma(1,\cdot)-g_\varsigma(0,\cdot)=-2uv$, which does not depend on the signs. Let $P_\varsigma=P_{m_\varsigma,g_\varsigma}$, and let $P_\circ$ be the law of the constant reference pair. We draw the signs $\varsigma_1,\ldots,\varsigma_N$ independently and uniformly from $\{-1,1\}$, and write $\E_\varsigma$ for the expectation over them. → `signPerturbations` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:63`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- condition of the paper: We assume that its second-moment matrix $\Sigma_\eta:=\E[\eta(X)\eta(X)^\top]$ is finite and positive definite, → `Assumptions.linearMomentMatrix` (`lean/Papers/CateLrNov22/Helpers/Linear.lean:70`)

## Lemma A.6

**Statement.** \label{lem:bernoulli-kl} Let $(m,g)$ and $(m,g')$ be two pairs with values in $(0,1)$ that have the same propensity score and the same control-arm regression, $g(0,\cdot)=g'(0,\cdot)$. Then \[ \KL\bigl(P_{m,g}^{\otimes n},P_{m,g'}^{\otimes n}\bigr) \le n\,\E\Bigl[m(X)\, \frac{\{g(1,X)-g'(1,X)\}^2}{g'(1,X)\{1-g'(1,X)\}}\Bigr]. \]

**Lean.** `Papers.CateLrNov22.Results.bernoulliKl` — `lean/Papers/CateLrNov22/Helpers/Testing/BernoulliKL.lean:191`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $(m,g)$ and $(m,g')$ be two pairs with values in $(0,1)$ that have the same propensity score and the same control-arm regression, $g(0,\cdot)=g'(0,\cdot)$. | `m : Cube d → ℝ`<br>`g g' : Bool → Cube d → ℝ`<br>`hpairs : Assumptions.bernoulliKlPairs m g g'` |
| Then \[ \KL\bigl(P_{m,g}^{\otimes n},P_{m,g'}^{\otimes n}\bigr) \le n\,\E\Bigl[m(X)\, \frac{\{g(1,X)-g'(1,X)\}^2}{g'(1,X)\{1-g'(1,X)\}}\Bigr]. \] | then `InformationTheory.klDiv (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g)) n) (sampleLaw (Prior.observationLaw (cubeMeasure d) (m,g')) n) ≤ (n : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (m x * (g true x - g' true x)^2 / (g' true x * (1-g' true x))) ∂cubeMeasure d` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `n : ℕ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hn : 1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- condition of the paper: Let $(m,g)$ and $(m,g')$ be two pairs with values in $(0,1)$ that have the same propensity score and the same control-arm regression, $g(0,\cdot)=g'(0,\cdot)$. → `Assumptions.bernoulliKlPairs` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:53`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: We observe i.i.d.\ copies $Z_i=(X_i,D_i,Y_i)$, $i=1,\ldots,n$, of $Z=(X,D,Y)$, where $X\in\gX\subset\R^d$ ($d\ge1$) is a covariate vector, $D\in\{0,1\}$ is a binary treatment and $Y$ is the outcome. Write $m_0(x)=\E[D\mid X=x]$ for the propensity score and $g_0(a,x)=\E[Y\mid D=a,X=x]$ for the outcome regression, so that \begin{equation} \label{model} \begin{aligned} Y &= g_0(D,X) + U, &&\E[U\mid D,X]=0, \\ D &= m_0(X) + V, &&\E[V\mid X]=0. \end{aligned} \end{equation} We write $P_X$ for the law of $X$, $P_{DX}$ for the law of $(D,X)$, $\gZ=\gX\times\{0,1\}\times\gY$ for the sample space and $P_{m,g}$ for the law of one observation. → `observationModel` (`lean/Papers/CateLrNov22/Helpers/Observation.lean:66`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma A.7

**Statement.** \label{lem:localized-rkhs-packing} Fix $r\in[2,\infty]$ and $R_0,c_\infty>0$, and put $R_*=\min\{R_0,c_\infty/(1+\kappa)\}$. For $t>0$ let \[ \Theta_r(t)=\{f\in H:\ \|f\|_H\le R_0,\ \|f\|_r\le t,\ \|f\|_\infty\le c_\infty\}, \] and let $P_f$, $f\in\Theta_r(t)$, be laws of one observation with $\KL(P_f^{\otimes n},P_{f'}^{\otimes n})\le C_{\rm KL}n\|f-f'\|_2^2$ for all $f,f'\in\Theta_r(t)$. Suppose that there are functions $\psi_1,\ldots,\psi_J\in H$, $J\ge1$, and positive constants $c_R,C_R,\Gamma,\Lambda$ such that, for all $b\in\R^J$ and $\omega\in\{-1,1\}^J$, \begin{equation}\label{eq:flat-family} c_R\|b\|_2^2\le\Bigl\|\sum_kb_k\psi_k\Bigr\|_2^2\le C_R\|b\|_2^2,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_r\le\Gamma\sqrt J,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_H^2\le\Lambda J, \end{equation} and that $J\Lambda\le nR_*^2$. Then for each $\gamma\in(0,1/2)$ there is a constant $c_\gamma>0$, depending only on $\gamma,C_{\rm KL},c_R,C_R$, such that \[ \inf_{\hat f}\sup_{f\in\Theta_r(t)} \gQ_{P_f^{\otimes n},1-\gamma}(\|\hat f-f\|_2) \ge c_\gamma\min\{t/\Gamma,\sqrt{J/n}\}. \]

**Lean.** `Papers.CateLrNov22.Results.localizedRkhsPacking` — `lean/Papers/CateLrNov22/Helpers/Testing/FlatPacking.lean:26`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ | `r : ℝ≥0∞`<br>`2 ≤ r` |
| and $R_0,c_\infty>0$, | `R0 ci t : ℝ`<br>`0 < R0`<br>`0 < ci` |
| and put $R_*=\min\{R_0,c_\infty/(1+\kappa)\}$. | — (no Lean counterpart recorded) |
| For $t>0$ let | `R0 ci t : ℝ`<br>`0 < t` |
| \[ \Theta_r(t)=\{f\in H:\ \\|f\\|_H\le R_0, | — (no Lean counterpart recorded) |
| \ \\|f\\|_r\le t, | — (no Lean counterpart recorded) |
| \ \\|f\\|_\infty\le c_\infty\}, \] | — (no Lean counterpart recorded) |
| and let $P_f$, $f\in\Theta_r(t)$, be laws of one observation with $\KL(P_f^{\otimes n},P_{f'}^{\otimes n})\le C_{\rm KL}n\\|f-f'\\|_2^2$ for all $f,f'\in\Theta_r(t)$. | `gamma CKL cR CR : ℝ`<br>`P : H → Measure Z`<br>`Assumptions.flatKl PX r R0 ci t CKL n P` |
| Suppose that there are functions $\psi_1,\ldots,\psi_J\in H$, $J\ge1$, | `n J : ℕ`<br>`psi : Fin J → H`<br>`Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| and positive constants $c_R,C_R,\Gamma,\Lambda$ such that, for all $b\in\R^J$ | `gamma CKL cR CR : ℝ`<br>`hcR : 0 < cR`<br>`hCR : 0 < CR`<br>`Gamma Lambda : ℝ`<br>`Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| and $\omega\in\{-1,1\}^J$, | `Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| \begin{equation} c_R\\|b\\|_2^2\le\Bigl\\|\sum_kb_k\psi_k\Bigr\\|_2^2\le C_R\\|b\\|_2^2,\qquad | `Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| \Bigl\\|\sum_k\omega_k\psi_k\Bigr\\|_r\le\Gamma\sqrt J,\qquad | `Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| \Bigl\\|\sum_k\omega_k\psi_k\Bigr\\|_H^2\le\Lambda J, \end{equation} | `Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| and that $J\Lambda\le nR_*^2$. | `Assumptions.flatFamily PX r n J psi cR CR Gamma Lambda (flatRadius R0 ci (kernelBound H))` |
| Then for each $\gamma\in(0,1/2)$ there is a constant $c_\gamma>0$, depending only on $\gamma,C_{\rm KL},c_R,C_R$, such that | `gamma CKL cR CR : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma < 1/2`<br>then `∃ cg : ℝ,`<br>then `0 < cg` |
| \[ \inf_{\hat f}\sup_{f\in\Theta_r(t)} \gQ_{P_f^{\otimes n},1-\gamma}(\\|\hat f-f\\|_2) \ge c_\gamma\min\{t/\Gamma,\sqrt{J/n}\}. \] | then `ENNReal.ofReal (cg*min (t/Gamma) (Real.sqrt (J/(n : ℝ)))) ≤ ⨅ T : {T : (Fin n → Z) → L2 PX // Measurable T}, ⨆ f ∈ Prior.auxiliaryClass PX r R0 ci t, Prior.nonnegativeQuantile (sampleLaw (P f) n) (1-gamma) (fun s => ‖T.1 s-Prior.kernelL2 PX f‖)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H Z : Type*`, `MeasurableSpace Z`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `PX : Measure (Cube d)`, `IsProbabilityMeasure PX`.

Lean assumes conditions that the paper's text does not state: `hKL : 0 < CKL`, `hk : Assumptions.rkhsSetup H`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: put $R_*=\min\{R_0,c_\infty/(1+\kappa)\}$. → `flatRadius` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:171`)
- definition of the paper: For $t>0$ let \[ \Theta_r(t)=\{f\in H:\ \|f\|_H\le R_0,\ \|f\|_r\le t,\ \|f\|_\infty\le c_\infty\}, \] → `flatLocalClass` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:181`)
- condition of the paper: and let $P_f$, $f\in\Theta_r(t)$, be laws of one observation with $\KL(P_f^{\otimes n},P_{f'}^{\otimes n})\le C_{\rm KL}n\|f-f'\|_2^2$ for all $f,f'\in\Theta_r(t)$. → `Assumptions.flatKl` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:217`)
- condition of the paper: Suppose that there are functions $\psi_1,\ldots,\psi_J\in H$, $J\ge1$, and positive constants $c_R,C_R,\Gamma,\Lambda$ such that, for all $b\in\R^J$ and $\omega\in\{-1,1\}^J$, \begin{equation}\label{eq:flat-family} c_R\|b\|_2^2\le\Bigl\|\sum_kb_k\psi_k\Bigr\|_2^2\le C_R\|b\|_2^2,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_r\le\Gamma\sqrt J,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_H^2\le\Lambda J, \end{equation} and that $J\Lambda\le nR_*^2$. → `Assumptions.flatFamily` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:45`)
- definition of the paper: Let $\gQ_{P,u}(W)=\inf\{t:P(W\le t)\ge u\}$. → `quantile` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:35`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Lemma A.8

**Statement.** \label{lem:sampling-families} Fix $R_*>0$ and put $n_*=nR_*^2$. In each of the following three cases there are constants $c_R,C_R,\Gamma,c_S>0$, depending only on the fixed kernel and on the constants of the assumptions cited, and a number $n_0$, depending also on $R_*$, with the following property. For every $n\ge n_0$ there are $J\ge1$, $\Lambda>0$ and functions $\psi_1,\ldots,\psi_J\in H$ that satisfy~\eqref{eq:flat-family}, with $J\Lambda\le n_*$ and with the stated lower bound on $\sqrt{J/n}$. \begin{enumerate}[label=(\alph*),leftmargin=*] \item Assumption~\ref{asmp:capacity-two-sided} holds and $r=2$. Then $\sqrt{J/n}\ge c_SR_*^{p/(1+p)}n^{-1/(2(1+p))}$. \item Assumption~\ref{asmp:tiled-packet} holds and $r\in[2,\infty]$. Then $\sqrt{J/n}\ge c_SR_*^{p/(1+p)}n^{-1/(2(1+p))}$. \item $H$ is the RKHS of the Gaussian kernel on $[0,1]^d$ under uniform design, and $r\in[2,\infty]$. Then $\sqrt{J/n}\ge c_Sn^{-1/2}\ell(n_*)^{d/2}$. \end{enumerate}

**Lean.** `Papers.CateLrNov22.Results.samplingFamilies` — `lean/Papers/CateLrNov22/Helpers/Lower/SamplingFamilies.lean:45`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $R_*>0$ and put $n_*=nR_*^2$. | `∀ Rs : ℝ`<br>`0 < Rs`<br>`∀ Rs : ℝ`<br>`0 < Rs`<br>`∀ Rs : ℝ`<br>`0 < Rs` |
| In each of the following three cases there are constants $c_R,C_R,\Gamma,c_S>0$, depending only on the fixed kernel and on the constants of the assumptions cited, | then `∃ cR CR Gamma cS : ℝ,`<br>then `0 < cR`<br>then `0 < CR`<br>then `0 < Gamma`<br>then `0 < cS`<br>then `∃ cR CR Gamma cS : ℝ,`<br>then `0 < cR`<br>then `0 < CR`<br>then `0 < Gamma`<br>then `0 < cS`<br>then `∃ cR CR Gamma cS : ℝ,`<br>then `0 < cR`<br>then `0 < CR`<br>then `0 < Gamma`<br>then `0 < cS` |
| and a number $n_0$, depending also on $R_*$, | then `∃ n0 : ℕ,`<br>then `∃ n0 : ℕ,`<br>then `∃ n0 : ℕ,` |
| with the following property. | — (no Lean counterpart recorded) |
| For every $n\ge n_0$ there are $J\ge1$, $\Lambda>0$ and functions $\psi_1,\ldots,\psi_J\in H$ that satisfy~\eqref{eq:flat-family}, | ≈ `∀ n : ℕ`<br>≈ `n0 ≤ n`<br>≈ then `∃ J : ℕ,`<br>≈ then `1 ≤ J`<br>≈ then `∃ Lambda : ℝ,`<br>≈ then `0 < Lambda`<br>≈ then `∃ psi : Fin J → H,`<br>then `Assumptions.pin15 PX 2 J psi cR CR Gamma Lambda`<br>≈ `∀ n : ℕ`<br>≈ `n0 ≤ n`<br>≈ then `∃ J : ℕ,`<br>≈ then `1 ≤ J`<br>≈ then `∃ Lambda : ℝ,`<br>≈ then `0 < Lambda`<br>≈ then `∃ psi : Fin J → H,`<br>≈ then `Assumptions.pin15 PX r J psi cR CR Gamma Lambda`<br>≈ `∀ n : ℕ`<br>≈ `n0 ≤ n`<br>≈ then `∃ J : ℕ,`<br>≈ then `1 ≤ J`<br>≈ then `∃ Lambda : ℝ,`<br>≈ then `0 < Lambda`<br>≈ then `∃ psi : Fin J → H,`<br>≈ then `Assumptions.pin15 PX r J psi cR CR Gamma Lambda` |
| with $J\Lambda\le n_*$ and with the stated lower bound on $\sqrt{J/n}$. | then `(J : ℝ)*Lambda ≤ n*Rs^2`<br>then `(J : ℝ)*Lambda ≤ n*Rs^2`<br>then `(J : ℝ)*Lambda ≤ n*Rs^2` |
| \begin{enumerate}[label=(\alph*),leftmargin=*] \item Assumption~\ref{asmp:capacity-two-sided} holds and $r=2$. | `Assumptions.capacityTwoSided data.1.1 p cl Cl`<br>then `Assumptions.pin15 PX 2 J psi cR CR Gamma Lambda` |
| Then $\sqrt{J/n}\ge c_SR_*^{p/(1+p)}n^{-1/(2(1+p))}$. | then `cS*Rs^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))` |
| \item Assumption~\ref{asmp:tiled-packet} holds and $r\in[2,\infty]$. | `Assumptions.tiledPacketIndex p`<br>`Assumptions.tiledPacket (H := H) PX p`<br>`∀ r : ℝ≥0∞`<br>`2 ≤ r` |
| Then $\sqrt{J/n}\ge c_SR_*^{p/(1+p)}n^{-1/(2(1+p))}$. | then `cS*Rs^(p/(1+p))*(n : ℝ)^(-1/(2*(1+p))) ≤ Real.sqrt (J/(n : ℝ))` |
| \item $H$ is the RKHS of the Gaussian kernel on $[0,1]^d$ under uniform design, | `Prior.assumption_lr_minimax_gaussian_case d sigma (H := H)`<br>`PX = cubeMeasure d` |
| and $r\in[2,\infty]$. | `∀ r : ℝ≥0∞`<br>`2 ≤ r` |
| Then $\sqrt{J/n}\ge c_Sn^{-1/2}\ell(n_*)^{d/2}$. \end{enumerate} | then `cS*(n : ℝ)^(-1/2:ℝ)*gaussScale (n*Rs^2)^((d : ℝ)/2) ≤ Real.sqrt (J/(n : ℝ))` |

A row marked ≈ was given these phrases with many rows of its result at once, not on its own.

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `PX : Measure (Cube d)`, `IsProbabilityMeasure PX`, `p cl Cl sigma : ℝ`, `∀ data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer PX data}`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hk : Assumptions.rkhsSetup H`, `1 ≤ n`, `1 ≤ n`, `1 ≤ n`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- reading: The inequalities in~\eqref{eq:flat-family} hold for every $b\in\R^J$ and every $\omega\in\{-1,1\}^J$, with every sum ranging over $k=1,\ldots,J$. → `Assumptions.pin15` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:60`)
- definition of the paper: Fix $R_*>0$ and put $n_*=nR_*^2$. → `samplingEffectiveSize` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:49`)
- definition of the paper: \begin{equation}\label{eq:flat-family} c_R\|b\|_2^2\le\Bigl\|\sum_kb_k\psi_k\Bigr\|_2^2\le C_R\|b\|_2^2,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_r\le\Gamma\sqrt J,\qquad \Bigl\|\sum_k\omega_k\psi_k\Bigr\|_H^2\le\Lambda J, \end{equation} → `flatFamilyRelations` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:197`)
- condition of the paper: \label{asmp:capacity-two-sided} There are $0<c_\lambda\le C_\lambda<\infty$ and $p\in(0,1)$ such that $c_\lambda j^{-1/p}\le\lambda_j\le C_\lambda j^{-1/p}$ for every $j\ge1$. → `Assumptions.capacityTwoSided` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:44`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.tiledPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:32`)
- condition of the paper: There are constants $\tau_0,c_N>0$ and $C_H<\infty$ such that for every $\tau\in(0,\tau_0]$ there exist $N\ge c_N\tau^{-2p}$ functions $h_1,\ldots,h_N\in H$ with pairwise disjoint supports, each satisfying the bounds of Assumption~\ref{asmp:localized-packet} at scale $\tau$ with constants that do not depend on $\tau$ or $k$, and \[ \Bigl\|\sum_{k=1}^Nb_kh_k\Bigr\|_H^2\le C_H\sum_{k=1}^Nb_k^2 \qquad\text{for all }b\in\R^N. \] → `Assumptions.tiledPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:130`)
- condition of the paper: Let $p\in(0,1)$. → `Assumptions.localizedPacketIndex` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:26`)
- condition of the paper: There are constants $\tau_0>0$ and $0<c_h\le C_h<\infty$ such that for every $\tau\in(0,\tau_0]$ there is a function $h\in H$ with \[ \|h\|_H\le1,\qquad c_h\tau\le\|h\|_2\le C_h\tau,\qquad c_h\tau^{1+p}\le\|h\|_1\le C_h\tau^{1+p},\qquad \|h\|_\infty\le C_h\tau^{1-p}. \] → `Assumptions.localizedPacket` (`lean/Papers/CateLrNov22/Helpers/Localization.lean:73`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)

## Lemma A.9

**Statement.** \label{lem:confidence-two-point} Fix $r\in[2,\infty]$ and a bounded $h_0\in H$ with $\|h_0\|_2=1$, and put $B_\infty=\|h_0\|_\infty$ and $B_H=\|h_0\|_H$. For all $n\ge1$, $\gamma\in(0,1/16]$, $\varepsilon_m\ge0$ and $0\le\varepsilon_g\le\min\{c/2,RB_\infty/B_H\}$, \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge\frac12\min\Bigl\{\frac{\varepsilon_g}{B_\infty},\, \sqrt{\frac{\log(1/\gamma)}{8n}}\Bigr\}. \]

**Lean.** `Papers.CateLrNov22.Results.confidenceTwoPoint` — `lean/Papers/CateLrNov22/Helpers/Lower/Confidence.lean:43`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $r\in[2,\infty]$ and a bounded $h_0\in H$ with $\\|h_0\\|_2=1$, | `r : ℝ≥0∞`<br>`h0 : H`<br>`hdir : Assumptions.confidenceDirection (cubeMeasure d) r h0` |
| and put $B_\infty=\\|h_0\\|_\infty$ | `hcap : eg ≤ min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖)`<br>then `ENNReal.ofReal (1/2*min (eg/kernelNorm (cubeMeasure d) ⊤ h0) (Real.sqrt (Real.log (1/gamma)/(8*n)))) ≤ localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |
| and $B_H=\\|h_0\\|_H$. | `hcap : eg ≤ min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖)` |
| For all $n\ge1$, | `n : ℕ`<br>`hn : 1 ≤ n` |
| $\gamma\in(0,1/16]$, | `gamma eg em : ℝ`<br>`hg : 0 < gamma`<br>`hg1 : gamma ≤ 1/16` |
| $\varepsilon_m\ge0$ | `gamma eg em : ℝ`<br>`hem : 0 ≤ em` |
| and $0\le\varepsilon_g\le\min\{c/2,RB_\infty/B_H\}$, | `gamma eg em : ℝ`<br>`heg : 0 ≤ eg`<br>`hcap : eg ≤ min (c/2) (R*kernelNorm (cubeMeasure d) ⊤ h0/‖h0‖)` |
| \[ \mathfrak M_{n,\gamma}\bigl(\gF_\circ^{(r)}(\varepsilon_g,\varepsilon_m)\bigr) \ge\frac12\min\Bigl\{\frac{\varepsilon_g}{B_\infty},\, \sqrt{\frac{\log(1/\gamma)}{8n}}\Bigr\}. \] | then `ENNReal.ofReal (1/2*min (eg/kernelNorm (cubeMeasure d) ⊤ h0) (Real.sqrt (Real.log (1/gamma)/(8*n)))) ≤ localMinimaxRisk n gamma r c eg em (constantPair (Cube d)) (ballProjection H (kernelBound H) R (priorKernelSetup H hk) hR)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type*`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `R c : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hR : 0 < R`, `hc : 0 < c`, `hc1 : c < 1/4`, `hk : Assumptions.rkhsSetup H`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every measurable sample event $A$, the function $\varsigma\mapsto P_\varsigma^{\otimes n}(A)$ is $\pi$-measurable. → `Assumptions.bk2` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:70`)
- reading: The displayed divergence inequality is interpreted in $[0,+\infty]$, including the nonnegative expectation on its right-hand side. → `Assumptions.pin8` (`lean/Papers/CateLrNov22/Basic.lean:77`)
- definition of the paper: \begin{equation}\label{local-set-2} \begin{split} \gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)=\bigl\{(m,g):\;& P_X=\operatorname{Uniform}([0,1]^d),\quad D\mid X\sim\operatorname{Bernoulli}(m(X)),\\ &Y\mid D=a,X\sim\operatorname{Bernoulli}(g(a,X)),\\ &\max_{a\in\{0,1\}}\|g(a,\cdot)-\bar g(a,\cdot)\|_r\le\varepsilon_g, \quad\|m-\bar m\|_r\le\varepsilon_m,\\ &c\le m,g(0,\cdot),g(1,\cdot)\le1-c\quad P_X\text{-a.s.}\bigr\}. \end{split} \end{equation} → `localSet` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:36`)
- definition of the paper: $\bar m_\circ\equiv\tfrac12$, $\bar g_\circ(0,\cdot)=\bar g_\circ(1,\cdot)\equiv\tfrac12$. We write $\gF^{(r)}_\circ(\varepsilon_g,\varepsilon_m)$ for the local class of this constant pair. → `constantReference` (`lean/Papers/CateLrNov22/Helpers/BinaryModel.lean:44`)
- definition of the paper: \begin{equation}\label{ATE-minimax-risk} \mathfrak M_{n,\gamma}(\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)) =\inf_{\hat\theta}\sup_{(m,g)\in\gF^{(r)}_{\bar g,\bar m}(\varepsilon_g,\varepsilon_m)} \gQ_{P_{m,g}^{\otimes n},1-\gamma} \!\left(\dist_\gH(\hat\theta,\theta_0)\right). \end{equation} → `localMinimaxRisk` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:40`)
- definition of the paper: For $f,g\in L_2(P_X)$, the projected distance is $\dist_{\gH}(f,g):=\|\Pi_\gH f-\Pi_\gH g\|_{P_X,2}$. → `projectedDistance` (`lean/Papers/CateLrNov22/Helpers/Projection.lean:42`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- condition of the paper: Fix $r\in[2,\infty]$ and a bounded $h_0\in H$ with $\|h_0\|_2=1$, → `Assumptions.confidenceDirection` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:30`)
- definition of the paper: put $B_\infty=\|h_0\|_\infty$ and $B_H=\|h_0\|_H$. → `confidenceDirectionNorms` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:103`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Lemma B.3

**Statement.** \label{lem:bounded-eigen-interp} Suppose Assumption~\ref{asmp:capacity-cond} holds and the Mercer eigenfunctions satisfy $B_\phi:=\sup_j\|\phi_j\|_\infty<\infty$. Then Assumption~\ref{asmp:l-infty} holds with a constant $C_\infty$ depending only on $B_\phi,C_\lambda,p$.

**Lean.** `Papers.CateLrNov22.Results.boundedEigenInterp` — `lean/Papers/CateLrNov22/Helpers/Complexity/Interpolation.lean:25`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose Assumption~\ref{asmp:capacity-cond} holds and the Mercer eigenfunctions satisfy $B_\phi:=\sup_j\\|\phi_j\\|_\infty<\infty$. | `Assumptions.capacityCond data.1.1 p Cl`<br>`Assumptions.boundedEigenfunctions (cubeMeasure d) data.1 Bphi` |
| Then Assumption~\ref{asmp:l-infty} holds with a constant $C_\infty$ depending only on $B_\phi,C_\lambda,p$. | `p Cl Bphi : ℝ`<br>then `∃ Ci : ℝ,`<br>then `0 < Ci`<br>then `Assumptions.lInfty (cubeMeasure d) H p Ci` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `H : Type`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `data : {data : (ℕ → ℝ) × (ℕ → H) // Prior.orderedMercer (cubeMeasure d) data}`.

Lean assumes conditions that the paper's text does not state: `hk : Assumptions.rkhsSetup H`.

**Conditions and readings, and the Lean definitions that carry them.**

- condition of the paper: the Mercer eigenfunctions satisfy $B_\phi:=\sup_j\|\phi_j\|_\infty<\infty$. → `Assumptions.boundedEigenfunctions` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:62`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- condition of the paper: \label{asmp:capacity-cond} For some $p\in(0,1)$ and $C_\lambda<\infty$, $\lambda_j\le C_\lambda j^{-1/p}$ for all $j\ge1$. → `Assumptions.capacityCond` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:35`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)

## Lemma B.4

**Statement.** \label{lem:ti-rkhs-norm} Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ with spectral density $\mu$. Then $H(K)$ consists of the functions \[ f(x)=(2\pi)^{-d}\int_{\R^d}e^{ix\cdot\xi}g(\xi)\,\mathrm d\xi, \] where $g:\R^d\to\mathbb C$ satisfies $g(-\xi)=\overline{g(\xi)}$ and $\int_{\R^d}|g(\xi)|^2/\mu(\xi)\,\mathrm d\xi<\infty$, and \[ \|f\|_{H(K)}^2=(2\pi)^{-d}\int_{\R^d}\frac{|g(\xi)|^2}{\mu(\xi)}\,\mathrm d\xi . \] In particular, a real-valued $f\in\gS(\R^d)$ for which the integral $\int_{\R^d}|\widehat f(\xi)|^2/\mu(\xi)\,\mathrm d\xi$ is finite belongs to $H(K)$, and $\|f\|_{H(K)}^2$ equals $(2\pi)^{-d}$ times this integral.

**Lean.** `Papers.CateLrNov22.Results.tiRkhsNorm` — `lean/Papers/CateLrNov22/Helpers/Fourier/Norm.lean:42`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ with spectral density $\mu$. | `d : ℕ`<br>`Phi mu : Euclid d → ℝ`<br>`hk : Assumptions.tiKernel d Phi mu` |
| Then $H(K)$ consists of the functions | `∀ f : Euclid d → ℝ`<br>then `(∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔ ∃ g : weightedFourierSpace d mu, fourierSymmetry d mu g ∧ inverseAngularReal d g.1 = f`<br>`∀ F : Prior.WholeNative d Phi` |
| \[ f(x)=(2\pi)^{-d}\int_{\R^d}e^{ix\cdot\xi}g(\xi)\,\mathrm d\xi, \] | then `(∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔ ∃ g : weightedFourierSpace d mu, fourierSymmetry d mu g ∧ inverseAngularReal d g.1 = f`<br>`∀ x`<br>`F x = inverseAngularReal d g.1 x` |
| where $g:\R^d\to\mathbb C$ satisfies $g(-\xi)=\overline{g(\xi)}$ | then `(∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔ ∃ g : weightedFourierSpace d mu, fourierSymmetry d mu g ∧ inverseAngularReal d g.1 = f`<br>`g : weightedFourierSpace d mu`<br>`fourierSymmetry d mu g` |
| and $\int_{\R^d}\|g(\xi)\|^2/\mu(\xi)\,\mathrm d\xi<\infty$, | then `(∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔ ∃ g : weightedFourierSpace d mu, fourierSymmetry d mu g ∧ inverseAngularReal d g.1 = f`<br>`g : weightedFourierSpace d mu` |
| and \[ \\|f\\|_{H(K)}^2=(2\pi)^{-d}\int_{\R^d}\frac{\|g(\xi)\|^2}{\mu(\xi)}\,\mathrm d\xi . \] | then `‖F‖^2 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, ‖g.1 xi‖^2/mu xi` |
| In particular, a real-valued $f\in\gS(\R^d)$ for which the integral $\int_{\R^d}\|\widehat f(\xi)\|^2/\mu(\xi)\,\mathrm d\xi$ is finite belongs to $H(K)$, | `∀ f : schwartzSpace d`<br>`Integrable (fun xi => ‖(fourierConventions d).1 f xi‖^2/mu xi) volume`<br>then `∃ F : Prior.WholeNative d Phi,`<br>`∀ x`<br>then `F x = f x` |
| and $\\|f\\|_{H(K)}^2$ equals $(2\pi)^{-d}$ times this integral. | then `‖F‖^2 = (2*Real.pi)^(-(d : ℤ)) * ∫ xi, ‖(fourierConventions d).1 f xi‖^2/mu xi` |

Lean also declares what the paper leaves implicit (the objects and their types): `Fact (IsKernelFun (fun x y => Phi (x-y)))`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The Fourier-side space $\mathcal G$ consists of equivalence classes of $g$ modulo Lebesgue-almost-everywhere equality. → `Assumptions.pin9` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:255`)
- condition of the paper: Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ with spectral density $\mu$. → `Assumptions.tiKernel` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:45`)
- definition of the paper: We use the following conventions. The Fourier transform is $\widehat f(\xi)=\int_{\R^d}e^{-i x\cdot\xi}f(x)\,\mathrm dx$, and $\gS(\R^d)$ denotes the Schwartz space of rapidly decreasing smooth functions. A continuous real-valued kernel $K(x,y)=\Phi(x-y)$ on $\R^d$ has spectral density $\mu$ if $\mu:\R^d\to(0,\infty)$ is integrable and $\Phi(x)=(2\pi)^{-d}\int_{\R^d}e^{ix\cdot\xi}\mu(\xi)\,\mathrm d\xi$. → `fourierConventions` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:76`)
- definition of the paper: We write $H(K)$ for the RKHS of $K$ on $\R^d$. For a set $\Omega\subset\R^d$, we write $H_\Omega$ for the RKHS of the restriction of $K$ to $\Omega$, and call it the restricted RKHS. Its elements are the restrictions to $\Omega$ of the functions in $H(K)$, and $\|f\|_{H_\Omega}=\inf\{\|F\|_{H(K)}:F\in H(K),\ F|_\Omega=f\}$. → `restrictedRkhs` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:238`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition B.5

**Statement.** \label{prop:TI-packet} Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ whose spectral density $\mu$ satisfies, for some $\alpha>d/2$ and $0<c_-\le c_+<\infty$, \begin{equation}\label{eq:poly-spectral} c_-(1+\|\xi\|^2)^{-\alpha}\le\mu(\xi)\le c_+(1+\|\xi\|^2)^{-\alpha} \qquad\text{for all }\xi\in\R^d. \end{equation} Let $\Omega\subset\R^d$ be a bounded measurable set with nonempty interior and Lebesgue-null boundary, and let $P_X$ have a density $p_X$ on $\Omega$ with $0<c_X\le p_X\le C_X<\infty$. Then there is a constant $\eps_0>0$, depending only on $K$, $\Omega$ and $p_X$, such that for every $\eps\in(0,\eps_0]$ there is a function $h_\eps\in H_\Omega$ with \begin{equation}\label{eq:TI-unit-H} \|h_\eps\|_{H_\Omega}\le 1,\qquad \|h_\eps\|_2\asymp\eps^{\alpha},\qquad \|h_\eps\|_1\asymp\eps^{\alpha+d/2},\qquad \|h_\eps\|_\infty\lesssim\eps^{\alpha-d/2}, \end{equation} with constants that do not depend on $\eps$. In particular, $H_\Omega$ satisfies Assumption~\ref{asmp:localized-packet} with $p=d/(2\alpha)$.

**Lean.** `Papers.CateLrNov22.Results.tiPacket` — `lean/Papers/CateLrNov22/T17.lean:25`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ whose spectral density $\mu$ satisfies, for some $\alpha>d/2$ | `d : ℕ`<br>`Phi mu : Euclid d → ℝ`<br>`alpha cm cp cx Cx : ℝ`<br>`hspectrum : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp` |
| and $0<c_-\le c_+<\infty$, | `alpha cm cp cx Cx : ℝ`<br>`hspectrum : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp` |
| \begin{equation} c_-(1+\\|\xi\\|^2)^{-\alpha}\le\mu(\xi)\le c_+(1+\\|\xi\\|^2)^{-\alpha} \qquad | `hspectrum : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp` |
| \text{for all }\xi\in\R^d. \end{equation} | `hspectrum : Assumptions.tiPacketSpectrum d Phi mu alpha cm cp` |
| Let $\Omega\subset\R^d$ be a bounded measurable set with nonempty interior and Lebesgue-null boundary, | `Omega : Set (Euclid d)`<br>`hdomain : Assumptions.tiPacketDomain d Omega` |
| and let $P_X$ have a density $p_X$ on $\Omega$ with $0<c_X\le p_X\le C_X<\infty$. | `alpha cm cp cx Cx : ℝ`<br>`PX : Measure (Euclid d)`<br>`pX : Euclid d → ℝ`<br>`hdesign : Assumptions.tiPacketDesign d PX Omega pX cx Cx` |
| Then there is a constant $\eps_0>0$, depending only on $K$, $\Omega$ and $p_X$, such that for every $\eps\in(0,\eps_0]$ there is a function $h_\eps\in H_\Omega$ with | then `∃ eps0 ch Ch : ℝ,`<br>then `0 < eps0`<br>`∀ eps : ℝ`<br>`0 < eps`<br>`eps ≤ eps0`<br>then `∃ h : restrictedRkhs d Phi Omega,` |
| \begin{equation} \\|h_\eps\\|_{H_\Omega}\le 1,\qquad | then `Prior.nativeRestrictionNorm d Phi Omega h.1 ≤ 1` |
| \\|h_\eps\\|_2\asymp\eps^{\alpha},\qquad | then `0 < ch`<br>then `ch*eps^alpha ≤ Prior.populationNorm (PX.comap Subtype.val) 2 h.1`<br>then `Prior.normBound (PX.comap Subtype.val) 2 h.1 (Ch*eps^alpha)` |
| \\|h_\eps\\|_1\asymp\eps^{\alpha+d/2},\qquad | then `ch*eps^(alpha+(d : ℝ)/2) ≤ Prior.populationNorm (PX.comap Subtype.val) 1 h.1`<br>then `Prior.normBound (PX.comap Subtype.val) 1 h.1 (Ch*eps^(alpha+(d : ℝ)/2))` |
| \\|h_\eps\\|_\infty\lesssim\eps^{\alpha-d/2}, \end{equation} | then `Prior.normBound (PX.comap Subtype.val) ⊤ h.1 (Ch*eps^(alpha-(d : ℝ)/2))` |
| with constants that do not depend on $\eps$. | then `∃ eps0 ch Ch : ℝ,` |
| In particular, $H_\Omega$ satisfies Assumption~\ref{asmp:localized-packet} with $p=d/(2\alpha)$. | then `Prior.restrictionLocalization d PX Omega (Prior.matern_rkhs d Phi Omega) (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Fact (IsKernelFun (fun x y => Phi (x-y)))`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

Lean concludes what the paper's text does not state: `ch ≤ Ch`, `Measurable h.1`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The Fourier-side space $\mathcal G$ consists of equivalence classes of $g$ modulo Lebesgue-almost-everywhere equality. → `Assumptions.pin9` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:255`)
- condition of the paper: Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ whose spectral density $\mu$ satisfies, for some $\alpha>d/2$ and $0<c_-\le c_+<\infty$, \begin{equation}\label{eq:poly-spectral} c_-(1+\|\xi\|^2)^{-\alpha}\le\mu(\xi)\le c_+(1+\|\xi\|^2)^{-\alpha} \qquad\text{for all }\xi\in\R^d. \end{equation} → `Assumptions.tiPacketSpectrum` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:171`)
- condition of the paper: Let $\Omega\subset\R^d$ be a bounded measurable set with nonempty interior and Lebesgue-null boundary, → `Assumptions.tiPacketDomain` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:181`)
- condition of the paper: and let $P_X$ have a density $p_X$ on $\Omega$ with $0<c_X\le p_X\le C_X<\infty$. → `Assumptions.tiPacketDesign` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:193`)
- definition of the paper: We write $H(K)$ for the RKHS of $K$ on $\R^d$. For a set $\Omega\subset\R^d$, we write $H_\Omega$ for the RKHS of the restriction of $K$ to $\Omega$, and call it the restricted RKHS. Its elements are the restrictions to $\Omega$ of the functions in $H(K)$, and $\|f\|_{H_\Omega}=\inf\{\|F\|_{H(K)}:F\in H(K),\ F|_\Omega=f\}$. → `restrictedRkhs` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:238`)
- definition of the paper: We use the following conventions. The Fourier transform is $\widehat f(\xi)=\int_{\R^d}e^{-i x\cdot\xi}f(x)\,\mathrm dx$, and $\gS(\R^d)$ denotes the Schwartz space of rapidly decreasing smooth functions. A continuous real-valued kernel $K(x,y)=\Phi(x-y)$ on $\R^d$ has spectral density $\mu$ if $\mu:\R^d\to(0,\infty)$ is integrable and $\Phi(x)=(2\pi)^{-d}\int_{\R^d}e^{ix\cdot\xi}\mu(\xi)\,\mathrm d\xi$. → `fourierConventions` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:76`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition B.7

**Statement.** \label{prop:sobolev-as-propTI} Let $s>d/2$, and let $K$ be a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. Let $\Omega$ and $P_X$ satisfy the conditions of Proposition~\ref{prop:TI-packet}. Then $H(K)=H^s(\R^d)$ and $H_\Omega=H^s(\Omega)$ as sets of functions, and in both cases the two norms are equivalent: \begin{equation}\label{eq:equiv-norms} c_1\|f\|_{H^s(\Omega)}\le\|f\|_{H_\Omega}\le c_2\|f\|_{H^s(\Omega)} \qquad\text{for all }f\in H^s(\Omega), \end{equation} with constants $0<c_1\le c_2<\infty$. Consequently, $H_\Omega$ satisfies Assumption~\ref{asmp:localized-packet} with $p=d/(2s)$.

**Lean.** `Papers.CateLrNov22.Results.sobolevAsPropti` — `lean/Papers/CateLrNov22/T18.lean:25`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $s>d/2$, | `d : ℕ`<br>`s : {s : ℝ // 0 ≤ s}`<br>`hs : Assumptions.sobolevSmoothness d s.1`<br>`hkernel : Assumptions.sobolevKernel d Phi mu s.1 cm cp` |
| and let $K$ be a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. | `Phi mu : Euclid d → ℝ`<br>`cm cp cx Cx : ℝ`<br>`hkernel : Assumptions.sobolevKernel d Phi mu s.1 cm cp`<br>`hspectrum : Assumptions.maternSpectrum d mu s.1 cm cp` |
| Let $\Omega$ and $P_X$ satisfy the conditions of Proposition~\ref{prop:TI-packet}. | `cm cp cx Cx : ℝ`<br>`PX : Measure (Euclid d)`<br>`Omega : Set (Euclid d)`<br>`pX : Euclid d → ℝ`<br>`hdomain : Assumptions.tiPacketDomain d Omega`<br>`hdesign : Assumptions.tiPacketDesign d PX Omega pX cx Cx` |
| Then $H(K)=H^s(\R^d)$ | `∀ f : Euclid d → ℝ`<br>then `(∃ F : Prior.WholeNative d Phi, (fun x => F x) = f) ↔ ∃ u : sobolevElement d s, (fun x => Prior.sobolevContinuous d s hs u x) = f` |
| and $H_\Omega=H^s(\Omega)$ as sets of functions, | then `Prior.matern_rkhs d Phi Omega = Prior.sobolevRestriction d s hs Omega` |
| and in both cases the two norms are equivalent: | then `∃ c1 c2 : ℝ,`<br>then `0 < c1`<br>`F : Prior.WholeNative d Phi`<br>`u : sobolevElement d s`<br>`∀ x`<br>`F x = Prior.sobolevContinuous d s hs u x`<br>then `c1*Prior.sobolevNorm d s u ≤ ‖F‖`<br>then `‖F‖ ≤ c2*Prior.sobolevNorm d s u`<br>then `∃ c1 c2 : ℝ,`<br>then `0 < c1`<br>`∀ f ∈ Prior.sobolevRestriction d s hs Omega`<br>then `c1*Prior.sobolevRestrictionNorm d s hs Omega f ≤ Prior.nativeRestrictionNorm d Phi Omega f`<br>then `Prior.nativeRestrictionNorm d Phi Omega f ≤ c2*Prior.sobolevRestrictionNorm d s hs Omega f` |
| \begin{equation} c_1\\|f\\|_{H^s(\Omega)}\le\\|f\\|_{H_\Omega}\le c_2\\|f\\|_{H^s(\Omega)} \qquad | then `c1*Prior.sobolevRestrictionNorm d s hs Omega f ≤ Prior.nativeRestrictionNorm d Phi Omega f`<br>then `Prior.nativeRestrictionNorm d Phi Omega f ≤ c2*Prior.sobolevRestrictionNorm d s hs Omega f` |
| \text{for all }f\in H^s(\Omega), \end{equation} | `∀ f ∈ Prior.sobolevRestriction d s hs Omega` |
| with constants $0<c_1\le c_2<\infty$. | then `∃ c1 c2 : ℝ,`<br>then `0 < c1`<br>then `c1 ≤ c2` |
| Consequently, $H_\Omega$ satisfies Assumption~\ref{asmp:localized-packet} with $p=d/(2s)$. | then `Prior.restrictionLocalization d PX Omega (Prior.matern_rkhs d Phi Omega) (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*s.1))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Fact (IsKernelFun (fun x y => Phi (x-y)))`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

Lean concludes what the paper's text does not state: `c1 ≤ c2`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The Fourier-side space $\mathcal G$ consists of equivalence classes of $g$ modulo Lebesgue-almost-everywhere equality. → `Assumptions.pin9` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:255`)
- condition of the paper: Let $s>d/2$, → `Assumptions.sobolevSmoothness` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:202`)
- condition of the paper: and let $K$ be a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. → `Assumptions.sobolevKernel` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:55`)
- condition of the paper: \begin{equation}\label{eq:matern-spectrum} c_-(1+\|\xi\|^2)^{-s}\le\mu(\xi)\le c_+(1+\|\xi\|^2)^{-s} \qquad\text{for all }\xi\in\R^d. \end{equation} → `Assumptions.maternSpectrum` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:211`)
- condition of the paper: Let $\Omega\subset\R^d$ be a bounded measurable set with nonempty interior and Lebesgue-null boundary, → `Assumptions.tiPacketDomain` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:181`)
- condition of the paper: and let $P_X$ have a density $p_X$ on $\Omega$ with $0<c_X\le p_X\le C_X<\infty$. → `Assumptions.tiPacketDesign` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:193`)
- definition of the paper: \label{def:sobolev-bessel} For $s\ge0$, the Sobolev space $H^s(\R^d)$ consists of the real-valued tempered distributions $f$ on $\R^d$ whose Fourier transform is a function with \[ \|f\|_{H^s(\R^d)}^2:=\int_{\R^d}(1+\|\xi\|^2)^s |\widehat f(\xi)|^2\,\mathrm d\xi<\infty . \] For $s>d/2$ every element of $H^s(\R^d)$ has a continuous representative, with which we identify it. For $\Omega$ as in Proposition~\ref{prop:TI-packet}, the space $H^s(\Omega)$ consists of the restrictions to $\Omega$ of the functions in $H^s(\R^d)$, with the norm $\|f\|_{H^s(\Omega)}:=\inf\{\|F\|_{H^s(\R^d)}:F|_\Omega=f\}$. → `sobolevBessel` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:131`)
- definition of the paper: We write $H(K)$ for the RKHS of $K$ on $\R^d$. For a set $\Omega\subset\R^d$, we write $H_\Omega$ for the RKHS of the restriction of $K$ to $\Omega$, and call it the restricted RKHS. Its elements are the restrictions to $\Omega$ of the functions in $H(K)$, and $\|f\|_{H_\Omega}=\inf\{\|F\|_{H(K)}:F\in H(K),\ F|_\Omega=f\}$. → `restrictedRkhs` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:238`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma B.8

**Statement.** \label{lem:lattice-count} Enumerate the points of $\mathbb Z^d$ as $k_1,k_2,\ldots$ in order of nondecreasing Euclidean norm. Then $(1+\|k_j\|^2)^{1/2}\asymp j^{1/d}$ for $j\ge1$, with constants depending only on $d$.

**Lean.** `Papers.CateLrNov22.Results.latticeCount` — `lean/Papers/CateLrNov22/Helpers/Fourier/Lattice.lean:89`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Enumerate the points of $\mathbb Z^d$ as $k_1,k_2,\ldots$ in order of nondecreasing Euclidean norm. | `d : ℕ`<br>`∀ e : ℕ ≃ (Fin d → ℤ)`<br>`Monotone (fun j => ‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖)` |
| Then $(1+\\|k_j\\|^2)^{1/2}\asymp j^{1/d}$ for $j\ge1$, | then `∃ c C : ℝ,`<br>then `0 < c`<br>then `0 < C`<br>`∀ j : ℕ`<br>then `c*((j+1 : ℕ) : ℝ)^(1/(d : ℝ)) ≤ Real.sqrt (1+‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖^2)`<br>then `Real.sqrt (1+‖WithLp.toLp 2 (fun i => (e j i : ℝ))‖^2) ≤ C*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))` |
| with constants depending only on $d$. | then `∃ c C : ℝ,` |

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition B.9

**Statement.** \label{prop:sobolev-cube} Let $\Omega=(0,1)^d$, let $P_X$ be uniform on $[0,1]^d$, fix $s>d/2$, and let $H=H_\Omega$ be the restricted RKHS of a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. Then Assumptions~\ref{asmp:capacity-cond}, \ref{asmp:l-infty}, \ref{asmp:localized-packet} and~\ref{asmp:tiled-packet} hold with $p=d/(2s)$.

**Lean.** `Papers.CateLrNov22.Results.sobolevCube` — `lean/Papers/CateLrNov22/T19.lean:27`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $\Omega=(0,1)^d$, let $P_X$ be uniform on $[0,1]^d$, fix $s>d/2$, | `d : ℕ`<br>`s cm cp : ℝ`<br>`PX : Measure (Euclid d)`<br>`Omega : Set (Euclid d)`<br>`hsetting : Assumptions.sobolevCubeSetting d PX Omega Phi mu s cm cp` |
| and let $H=H_\Omega$ be the restricted RKHS of a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. | `Phi mu : Euclid d → ℝ`<br>`s cm cp : ℝ`<br>`hsetting : Assumptions.sobolevCubeSetting d PX Omega Phi mu s cm cp`<br>`hspectrum : Assumptions.maternSpectrum d mu s cm cp`<br>`let H := Prior.CubeNativeH d Phi` |
| Then Assumptions~\ref{asmp:capacity-cond}, \ref{asmp:l-infty}, \ref{asmp:localized-packet} and~\ref{asmp:tiled-packet} hold with $p=d/(2s)$. | then `∃ Cl Ci : ℝ,`<br>then `Assumptions.capacityCond data.1.1 ((d : ℝ)/(2*s)) Cl`<br>then `Assumptions.lInfty (cubeMeasure d) H ((d : ℝ)/(2*s)) Ci`<br>then `Assumptions.localizedPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s))`<br>then `Assumptions.tiledPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Fact (IsKernelFun (fun x y => Phi (x-y)))`, `data : {data : (ℕ → ℝ) × (ℕ → Prior.CubeNativeH d Phi) // Prior.orderedMercer (cubeMeasure d) data}`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The Fourier-side space $\mathcal G$ consists of equivalence classes of $g$ modulo Lebesgue-almost-everywhere equality. → `Assumptions.pin9` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:255`)
- hypothesis added to the Lean statement (faithful-refinement): Supply data certified by Prior.orderedMercer (cubeMeasure d), replacing the internally chosen Mercer system.
- condition of the paper: Let $\Omega=(0,1)^d$, let $P_X$ be uniform on $[0,1]^d$, fix $s>d/2$, and let $H=H_\Omega$ be the restricted RKHS of a translation-invariant kernel whose spectral density satisfies~\eqref{eq:matern-spectrum}. → `Assumptions.sobolevCubeSetting` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:66`)
- condition of the paper: \begin{equation}\label{eq:matern-spectrum} c_-(1+\|\xi\|^2)^{-s}\le\mu(\xi)\le c_+(1+\|\xi\|^2)^{-s} \qquad\text{for all }\xi\in\R^d. \end{equation} → `Assumptions.maternSpectrum` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:211`)
- definition of the paper: \label{def:sobolev-bessel} For $s\ge0$, the Sobolev space $H^s(\R^d)$ consists of the real-valued tempered distributions $f$ on $\R^d$ whose Fourier transform is a function with \[ \|f\|_{H^s(\R^d)}^2:=\int_{\R^d}(1+\|\xi\|^2)^s |\widehat f(\xi)|^2\,\mathrm d\xi<\infty . \] For $s>d/2$ every element of $H^s(\R^d)$ has a continuous representative, with which we identify it. For $\Omega$ as in Proposition~\ref{prop:TI-packet}, the space $H^s(\Omega)$ consists of the restrictions to $\Omega$ of the functions in $H^s(\R^d)$, with the norm $\|f\|_{H^s(\Omega)}:=\inf\{\|F\|_{H^s(\R^d)}:F|_\Omega=f\}$. → `sobolevBessel` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:131`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition B.10

**Statement.** \label{prop:periodic-sobolev} Let $d\ge1$ and $s>d/2$, and let $P_X$ be uniform on the cube. The space $H^s_{\rm per}$ is an RKHS, and it satisfies Assumptions~\ref{asmp:capacity-cond}, \ref{asmp:capacity-two-sided}, \ref{asmp:l-infty} and~\ref{asmp:localized-packet} with $p=d/(2s)$.

**Lean.** `Papers.CateLrNov22.Results.periodicSobolev` — `lean/Papers/CateLrNov22/T20.lean:26`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $d\ge1$ | `d : ℕ`<br>`hsetting : Assumptions.periodicSobolevSetting d PX s` |
| and $s>d/2$, | `s : ℝ`<br>`hsetting : Assumptions.periodicSobolevSetting d PX s` |
| and let $P_X$ be uniform on the cube. | `PX : Measure (Cube d)`<br>`hsetting : Assumptions.periodicSobolevSetting d PX s` |
| The space $H^s_{\rm per}$ is an RKHS, | `let H := periodicSobolev d s hsetting.2.1` |
| and it satisfies Assumptions~\ref{asmp:capacity-cond}, \ref{asmp:capacity-two-sided}, \ref{asmp:l-infty} and~\ref{asmp:localized-packet} with $p=d/(2s)$. | then `∃ cl Cl Ci : ℝ,`<br>then `Assumptions.capacityCond data.1.1 ((d : ℝ)/(2*s)) Cl`<br>then `Assumptions.capacityTwoSided data.1.1 ((d : ℝ)/(2*s)) cl Cl`<br>then `Assumptions.lInfty (cubeMeasure d) H ((d : ℝ)/(2*s)) Ci`<br>then `Assumptions.localizedPacket (H := H) (cubeMeasure d) ((d : ℝ)/(2*s))` |

Lean also declares what the paper leaves implicit (the objects and their types): `let data := paddedMercer H (periodicCurrentSetup d s hsetting.2.1)`.

**Conditions and readings, and the Lean definitions that carry them.**

- condition of the paper: Let $d\ge1$ and $s>d/2$, and let $P_X$ be uniform on the cube. → `Assumptions.periodicSobolevSetting` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:219`)
- definition of the paper: For $s>d/2$, let $H^s_{\rm per}$ be the space of real-valued functions in $L_2([0,1]^d)$ with \[ \|f\|_{H^s_{\rm per}}^2 :=\sum_{k\in\mathbb Z^d}(1+4\pi^2\|k\|^2)^s|\widehat f(k)|^2<\infty, \qquad \widehat f(k)=\int_{[0,1]^d}f(x)e^{-2\pi i k\cdot x}\,\mathrm dx . \] Since $2s>d$, the Fourier series of such a function converges absolutely, and we identify the function with its continuous $1$-periodic representative. → `periodicSobolev` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:162`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition B.11

**Statement.** \label{prop:tiled-packet} In each of the following cases, Assumption~\ref{asmp:tiled-packet} holds with $p=d/(2\alpha)$. \begin{enumerate}[label=(\roman*),leftmargin=*] \item $H=H_\Omega$ for a translation-invariant kernel whose spectral density satisfies~\eqref{eq:poly-spectral}, with $\Omega$ and $P_X$ as in Proposition~\ref{prop:TI-packet}. \item $H$ is the periodic Sobolev space of Proposition~\ref{prop:periodic-sobolev} under uniform design, with $\alpha=s$. \end{enumerate}

**Lean.** `Papers.CateLrNov22.Results.tiledPacket` — `lean/Papers/CateLrNov22/T21.lean:27`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| In each of the following cases, Assumption~\ref{asmp:tiled-packet} holds with $p=d/(2\alpha)$. | then `restrictionTiling d PX Omega (Prior.matern_rkhs d Phi Omega) (Prior.nativeRestrictionNorm d Phi Omega) ((d : ℝ)/(2*alpha))`<br>then `Assumptions.tiledPacket (H := periodicSobolev d s hs.2.1) (cubeMeasure d) ((d : ℝ)/(2*s))` |
| \begin{enumerate}[label=(\roman*),leftmargin=*] \item $H=H_\Omega$ for a translation-invariant kernel whose spectral density satisfies~\eqref{eq:poly-spectral}, | `Phi mu : Euclid d → ℝ`<br>`Assumptions.tiPacketSpectrum d Phi mu alpha cm cp` |
| with $\Omega$ and $P_X$ as in Proposition~\ref{prop:TI-packet}. | `PX : Measure (Euclid d)`<br>`Omega : Set (Euclid d)`<br>`Assumptions.tiPacketDomain d Omega`<br>`Assumptions.tiPacketDesign d PX Omega pX cx Cx` |
| \item $H$ is the periodic Sobolev space of Proposition~\ref{prop:periodic-sobolev} under uniform design, | `PX : Measure (Cube d)`<br>`hs : Assumptions.periodicSobolevSetting d PX s` |
| with $\alpha=s$. \end{enumerate} | `s : ℝ`<br>then `Assumptions.tiledPacket (H := periodicSobolev d s hs.2.1) (cubeMeasure d) ((d : ℝ)/(2*s))` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `Fact (IsKernelFun (fun x y => Phi (x-y)))`, `alpha cm cp cx Cx : ℝ`, `pX : Euclid d → ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The Fourier-side space $\mathcal G$ consists of equivalence classes of $g$ modulo Lebesgue-almost-everywhere equality. → `Assumptions.pin9` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:255`)
- condition of the paper: Let $K(x,y)=\Phi(x-y)$ be a continuous real-valued kernel on $\R^d$ whose spectral density $\mu$ satisfies, for some $\alpha>d/2$ and $0<c_-\le c_+<\infty$, \begin{equation}\label{eq:poly-spectral} c_-(1+\|\xi\|^2)^{-\alpha}\le\mu(\xi)\le c_+(1+\|\xi\|^2)^{-\alpha} \qquad\text{for all }\xi\in\R^d. \end{equation} → `Assumptions.tiPacketSpectrum` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:171`)
- condition of the paper: Let $\Omega\subset\R^d$ be a bounded measurable set with nonempty interior and Lebesgue-null boundary, → `Assumptions.tiPacketDomain` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:181`)
- condition of the paper: and let $P_X$ have a density $p_X$ on $\Omega$ with $0<c_X\le p_X\le C_X<\infty$. → `Assumptions.tiPacketDesign` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:193`)
- condition of the paper: Let $d\ge1$ and $s>d/2$, and let $P_X$ be uniform on the cube. → `Assumptions.periodicSobolevSetting` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:219`)
- definition of the paper: For $s>d/2$, let $H^s_{\rm per}$ be the space of real-valued functions in $L_2([0,1]^d)$ with \[ \|f\|_{H^s_{\rm per}}^2 :=\sum_{k\in\mathbb Z^d}(1+4\pi^2\|k\|^2)^s|\widehat f(k)|^2<\infty, \qquad \widehat f(k)=\int_{[0,1]^d}f(x)e^{-2\pi i k\cdot x}\,\mathrm dx . \] Since $2s>d$, the Fourier series of such a function converges absolutely, and we identify the function with its continuous $1$-periodic representative. → `periodicSobolev` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:162`)
- definition of the paper: We write $H(K)$ for the RKHS of $K$ on $\R^d$. For a set $\Omega\subset\R^d$, we write $H_\Omega$ for the RKHS of the restriction of $K$ to $\Omega$, and call it the restricted RKHS. Its elements are the restrictions to $\Omega$ of the functions in $H(K)$, and $\|f\|_{H_\Omega}=\inf\{\|F\|_{H(K)}:F\in H(K),\ F|_\Omega=f\}$. → `restrictedRkhs` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:238`)
- definition of the paper: We use the following conventions. The Fourier transform is $\widehat f(\xi)=\int_{\R^d}e^{-i x\cdot\xi}f(x)\,\mathrm dx$, and $\gS(\R^d)$ denotes the Schwartz space of rapidly decreasing smooth functions. A continuous real-valued kernel $K(x,y)=\Phi(x-y)$ on $\R^d$ has spectral density $\mu$ if $\mu:\R^d\to(0,\infty)$ is integrable and $\Phi(x)=(2\pi)^{-d}\int_{\R^d}e^{ix\cdot\xi}\mu(\xi)\,\mathrm d\xi$. → `fourierConventions` (`lean/Papers/CateLrNov22/Helpers/Fourier/Definitions.lean:76`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma C.1

**Statement.** \label{lem:ell-properties} The function $\ell$ of~\eqref{eq:gauss-scale} is nondecreasing and satisfies $\ell\ge1$. Moreover, for every $z\ge0$, \begin{enumerate}[label=(\roman*),leftmargin=*] \item $\ell(z)\le\ell(bz)\le(1+\log b)\,\ell(z)$ for every $b\ge1$, and \item $\tfrac12\log(e+z)\le\ell(z)\log(e+\ell(z))\le6\log(e+z)$. \end{enumerate} In particular, $\ell(bz)\asymp\ell(z)$ for each fixed $b>0$.

**Lean.** `Papers.CateLrNov22.Results.ellProperties` — `lean/Papers/CateLrNov22/Helpers/Gaussian/Scale.lean:144`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| The function $\ell$ of~\eqref{eq:gauss-scale} is nondecreasing and satisfies $\ell\ge1$. | then `MonotoneOn gaussScale (Set.Ici 0)`<br>`∀ z : ℝ`<br>then `1 ≤ gaussScale z` |
| Moreover, for every $z\ge0$, | `∀ z b : ℝ`<br>`0 ≤ z`<br>`∀ z : ℝ`<br>`0 ≤ z` |
| \begin{enumerate}[label=(\roman*),leftmargin=*] \item $\ell(z)\le\ell(bz)\le(1+\log b)\,\ell(z)$ for every $b\ge1$, | `∀ z b : ℝ`<br>`1 ≤ b`<br>then `gaussScale z ≤ gaussScale (b*z)`<br>then `gaussScale (b*z) ≤ (1+Real.log b)*gaussScale z` |
| and \item $\tfrac12\log(e+z)\le\ell(z)\log(e+\ell(z))\le6\log(e+z)$. \end{enumerate} | then `(1/2)*Real.log (Real.exp 1+z) ≤ gaussScale z*Real.log (Real.exp 1+gaussScale z)`<br>then `gaussScale z*Real.log (Real.exp 1+gaussScale z) ≤ 6*Real.log (Real.exp 1+z)` |
| In particular, $\ell(bz)\asymp\ell(z)$ for each fixed $b>0$. | then `Assumptions.pin10` |

Lean assumes conditions that the paper's text does not state: `0 ≤ z`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma C.2

**Statement.** \label{lem:gauss-feature-tail} Let $f\in H_\sigma$ have norm at most $R$, and let $f_m$ be its feature expansion restricted to the multi-indices with $0\le\alpha_j\le m$ for every $j$. Then $f_m=w_\sigma P_m$, where $P_m$ is a polynomial of degree at most $m$ in each coordinate, and \begin{equation}\label{eq:gauss-feature-tail} \|f-f_m\|_\infty\le C R e^{-c m\log(e+m)}. \end{equation}

**Lean.** `Papers.CateLrNov22.Results.gaussFeatureTail` — `lean/Papers/CateLrNov22/Helpers/Gaussian/FeatureTail.lean:34`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $f\in H_\sigma$ have norm at most $R$, | `∀ R : ℝ`<br>`∀ f : GaussianH d sigma`<br>`Assumptions.gaussFeatureFunction d sigma f R` |
| and let $f_m$ be its feature expansion restricted to the multi-indices with $0\le\alpha_j\le m$ for every $j$. | `∀ m : ℕ` |
| Then $f_m=w_\sigma P_m$, | `∀ x`<br>then `RKHS.coeCLM ℝ (featureTruncation d sigma f m) x = gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) (truncationPolynomial d sigma f m)` |
| where $P_m$ is a polynomial of degree at most $m$ in each coordinate, | then `Assumptions.weightedPolyDegree d (truncationPolynomial d sigma f m) m` |
| and \begin{equation} \\|f-f_m\\|_\infty\le C R e^{-c m\log(e+m)}. \end{equation} | then `∃ C c : ℝ,`<br>then `normBound (cubeMeasure d) ⊤ (fun x => RKHS.coeCLM ℝ f x - RKHS.coeCLM ℝ (featureTruncation d sigma f m) x) (C*R*Real.exp (-c*m*Real.log (Real.exp 1+m)))` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hsigma : 0 < sigma`, `0 < R`.

Lean concludes what the paper's text does not state: `0 < C`, `0 < c`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: For a multi-index $\alpha\in\mathbb N_0^d$, put $w_\sigma(x)=e^{-\|x\|^2/(2\sigma^2)}$ and $b_\alpha(x)=w_\sigma(x)x^\alpha/(\sigma^{|\alpha|}\sqrt{\alpha!})$. The Taylor expansion of $\exp(x\cdot y/\sigma^2)$ gives the identity $K_\sigma(x,y)=\sum_\alpha b_\alpha(x)b_\alpha(y)$, which is a feature representation of the kernel. By the description of an RKHS through a feature map \citep[Theorem~4.21]{steinwart2008support}, $H_\sigma$ consists of the functions $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2<\infty$, and $\|f\|_{H_\sigma}^2$ is the infimum of $\sum_\alpha a_\alpha^2$ over all such representations of $f$. The infimum is attained, because the coefficient sequences that represent a given $f$ form a closed affine subspace of the space of square-summable sequences. Every $f\in H_\sigma$ therefore has a representation $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2=\|f\|_{H_\sigma}^2$, and every function of this form satisfies $\|f\|_{H_\sigma}^2\le\sum_\alpha a_\alpha^2$. → `gaussFeaturesBundle` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:223`)
- definition of the paper: and let $f_m$ be its feature expansion restricted to the multi-indices with $0\le\alpha_j\le m$ for every $j$. → `gaussFeatureTruncation` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:243`)
- condition of the paper: Let $f\in H_\sigma$ have norm at most $R$, → `Assumptions.gaussFeatureFunction` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:30`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition C.3

**Statement.** \label{prop:gauss-spectrum} The ordered Mercer eigenvalues under uniform measure on the cube satisfy \begin{equation}\label{eq:gauss-eig} c_1 e^{-C_1 j^{1/d}\log(e+j)} \le\lambda_j\le C_2 e^{-c_2 j^{1/d}\log(e+j)},\qquad j\ge1. \end{equation}

**Lean.** `Papers.CateLrNov22.Results.gaussSpectrum` — `lean/Papers/CateLrNov22/T22.lean:25`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| The ordered Mercer eigenvalues under uniform measure on the cube satisfy | `let data := paddedMercer (Prior.GaussianH d sigma) (gaussianCurrentSetup d sigma hs)` |
| \begin{equation} c_1 e^{-C_1 j^{1/d}\log(e+j)} \le\lambda_j\le C_2 e^{-c_2 j^{1/d}\log(e+j)},\qquad | then `∃ c1 C1 C2 c2 : ℝ,`<br>then `c1*Real.exp (-C1*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1))) ≤ data.1.1 j`<br>then `data.1.1 j ≤ C2*Real.exp (-c2*((j+1 : ℕ) : ℝ)^(1/(d : ℝ))*Real.log (Real.exp 1+(j+1)))` |
| j\ge1. \end{equation} | `∀ j : ℕ` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hs : 0 < sigma`.

Lean concludes what the paper's text does not state: `0 < c1`, `0 < C1`, `0 < C2`, `0 < c2`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: For a multi-index $\alpha\in\mathbb N_0^d$, put $w_\sigma(x)=e^{-\|x\|^2/(2\sigma^2)}$ and $b_\alpha(x)=w_\sigma(x)x^\alpha/(\sigma^{|\alpha|}\sqrt{\alpha!})$. The Taylor expansion of $\exp(x\cdot y/\sigma^2)$ gives the identity $K_\sigma(x,y)=\sum_\alpha b_\alpha(x)b_\alpha(y)$, which is a feature representation of the kernel. By the description of an RKHS through a feature map \citep[Theorem~4.21]{steinwart2008support}, $H_\sigma$ consists of the functions $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2<\infty$, and $\|f\|_{H_\sigma}^2$ is the infimum of $\sum_\alpha a_\alpha^2$ over all such representations of $f$. The infimum is attained, because the coefficient sequences that represent a given $f$ form a closed affine subspace of the space of square-summable sequences. Every $f\in H_\sigma$ therefore has a representation $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2=\|f\|_{H_\sigma}^2$, and every function of this form satisfies $\|f\|_{H_\sigma}^2\le\sum_\alpha a_\alpha^2$. → `gaussFeaturesBundle` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:223`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma C.4

**Statement.** \label{lem:weighted-poly} If $P$ is a polynomial of degree at most $m$ in each coordinate, then $\|w_\sigma P\|_\infty\le C(m+1)^d\|w_\sigma P\|_2$.

**Lean.** `Papers.CateLrNov22.Results.weightedPoly` — `lean/Papers/CateLrNov22/Helpers/Gaussian/Polynomial.lean:32`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| If $P$ is a polynomial of degree at most $m$ in each coordinate, | `∀ m : ℕ`<br>`∀ P : MvPolynomial (Fin d) ℝ`<br>`Assumptions.weightedPolyDegree d P m` |
| then $\\|w_\sigma P\\|_\infty\le C(m+1)^d\\|w_\sigma P\\|_2$. | then `∃ C : ℝ,`<br>then `normBound (cubeMeasure d) ⊤ (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P) (C*(m+1)^d*populationNorm (cubeMeasure d) 2 (fun x => gaussianWeight d sigma x * MvPolynomial.eval (fun j => (x j : ℝ)) P))` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hsigma : 0 < sigma`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: For a multi-index $\alpha\in\mathbb N_0^d$, put $w_\sigma(x)=e^{-\|x\|^2/(2\sigma^2)}$ and $b_\alpha(x)=w_\sigma(x)x^\alpha/(\sigma^{|\alpha|}\sqrt{\alpha!})$. The Taylor expansion of $\exp(x\cdot y/\sigma^2)$ gives the identity $K_\sigma(x,y)=\sum_\alpha b_\alpha(x)b_\alpha(y)$, which is a feature representation of the kernel. By the description of an RKHS through a feature map \citep[Theorem~4.21]{steinwart2008support}, $H_\sigma$ consists of the functions $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2<\infty$, and $\|f\|_{H_\sigma}^2$ is the infimum of $\sum_\alpha a_\alpha^2$ over all such representations of $f$. The infimum is attained, because the coefficient sequences that represent a given $f$ form a closed affine subspace of the space of square-summable sequences. Every $f\in H_\sigma$ therefore has a representation $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2=\|f\|_{H_\sigma}^2$, and every function of this form satisfies $\|f\|_{H_\sigma}^2\le\sum_\alpha a_\alpha^2$. → `gaussFeaturesBundle` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:223`)
- condition of the paper: If $P$ is a polynomial of degree at most $m$ in each coordinate, → `Assumptions.weightedPolyDegree` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:36`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition C.5

**Statement.** \label{prop:gauss-interpolation} Every $f\in H_\sigma$ with $\|f\|_{H_\sigma}\le R$ and $f\ne0$ satisfies $\|f\|_\infty\le C\|f\|_2\ell(R/\|f\|_2)^d$.

**Lean.** `Papers.CateLrNov22.Results.gaussInterpolation` — `lean/Papers/CateLrNov22/T23.lean:26`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Every $f\in H_\sigma$ with $\\|f\\|_{H_\sigma}\le R$ | `∀ R : ℝ`<br>`∀ f : Prior.GaussianH d sigma`<br>`Assumptions.gaussInterpolationFunction d sigma R f` |
| and $f\ne0$ satisfies $\\|f\\|_\infty\le C\\|f\\|_2\ell(R/\\|f\\|_2)^d$. | then `∃ C : ℝ,`<br>`Assumptions.gaussInterpolationFunction d sigma R f`<br>then `Prior.normBound (cubeMeasure d) ⊤ (fun x => f x) (C*Prior.kernelNorm (cubeMeasure d) 2 f*gaussScale (R/Prior.kernelNorm (cubeMeasure d) 2 f)^d)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hs : 0 < sigma`, `0 < R`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every fixed $b>0$, there exist $c,C>0$, depending only on $b$, such that $c\ell(z)\le\ell(bz)\le C\ell(z)$ for every $z\ge0$. → `Assumptions.pin10` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:53`)
- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: \begin{equation}\label{eq:gauss-scale} \ell(t)=1+\frac{\log(e+t)}{\log(e+\log(e+t))},\qquad t\ge0 . \end{equation} → `gaussScale` (`lean/Papers/CateLrNov22/Helpers/Rates.lean:35`)
- condition of the paper: Every $f\in H_\sigma$ with $\|f\|_{H_\sigma}\le R$ and $f\ne0$ → `Assumptions.gaussInterpolationFunction` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:42`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma C.6

**Statement.** \label{lem:fejer-kernel} For an integer $m\ge2$ put \[ \Phi_m(t)=\Bigl\{\frac{\sin(mt/2)}{m\sin(t/2)}\Bigr\}^4,\qquad t\in\R, \] with the value $1$ where $t\in2\pi\mathbb Z$. This function is even and $2\pi$-periodic, and it has the following properties. \begin{enumerate}[label=(\roman*),leftmargin=*] \item There are coefficients $\beta_j\ge0$ with $\sum_j\beta_j=1$ such that $\Phi_m(t)=\sum_{j=0}^{2m-2}\beta_j\cos(jt)$. \item $0\le\Phi_m\le1$. Moreover, $\Phi_m(t)\le\{\pi/(m|t|)\}^4$ for $0<|t|\le\pi$, and $\Phi_m(t)\ge(2/\pi)^4$ for $|t|\le1/m$. \item The absolute values of the monomial coefficients of $T_j(2x-1)$ sum to at most $7^j$. Consequently, $q_m(x):=\sum_{j=0}^{2m-2}\beta_jT_j(2x-1)$ is a polynomial of degree at most $2m-2$, the absolute values of its monomial coefficients sum to at most $7^{2m-2}$, and $q_m((1+\cos t)/2)=\Phi_m(t)$. \end{enumerate}

**Lean.** `Papers.CateLrNov22.Results.fejerKernel` — `lean/Papers/CateLrNov22/Helpers/Gaussian/Fejer.lean:101`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For an integer $m\ge2$ put | `m : ℕ`<br>`hm : 2 ≤ m` |
| \[ \Phi_m(t)=\Bigl\{\frac{\sin(mt/2)}{m\sin(t/2)}\Bigr\}^4,\qquad | — (no Lean counterpart recorded) |
| t\in\R, \] | — (no Lean counterpart recorded) |
| with the value $1$ where $t\in2\pi\mathbb Z$. | — (no Lean counterpart recorded) |
| This function is even and $2\pi$-periodic, | then `Function.Even (fejerKernel m hm)`<br>then `Function.Periodic (fejerKernel m hm) (2*Real.pi)` |
| and it has the following properties. | — (no Lean counterpart recorded) |
| \begin{enumerate}[label=(\roman*),leftmargin=*] \item There are coefficients $\beta_j\ge0$ with $\sum_j\beta_j=1$ such that $\Phi_m(t)=\sum_{j=0}^{2m-2}\beta_j\cos(jt)$. | then `∃ beta : Fin (2*m-1) → ℝ,`<br>`∀ j`<br>then `0 ≤ beta j`<br>then `(∑ j, beta j) = 1`<br>`∀ t : ℝ`<br>then `fejerKernel m hm t = ∑ j, beta j*Real.cos ((j : ℕ)*t)` |
| \item $0\le\Phi_m\le1$. | `∀ t : ℝ`<br>then `0 ≤ fejerKernel m hm t`<br>then `fejerKernel m hm t ≤ 1` |
| Moreover, $\Phi_m(t)\le\{\pi/(m\|t\|)\}^4$ for $0<\|t\|\le\pi$, | `∀ t : ℝ`<br>`0 < |t|`<br>`|t| ≤ Real.pi`<br>then `fejerKernel m hm t ≤ (Real.pi/(m*|t|))^4` |
| and $\Phi_m(t)\ge(2/\pi)^4$ for $\|t\|\le1/m$. | `∀ t : ℝ`<br>`|t| ≤ 1/(m : ℝ)`<br>then `(2/Real.pi)^4 ≤ fejerKernel m hm t` |
| \item The absolute values of the monomial coefficients of $T_j(2x-1)$ sum to at most $7^j$. | `∀ j : ℕ`<br>then `coefficientSum ((Polynomial.Chebyshev.T ℝ j).comp (2*Polynomial.X-1)) ≤ 7^j` |
| Consequently, $q_m(x):=\sum_{j=0}^{2m-2}\beta_jT_j(2x-1)$ is a polynomial of degree at most $2m-2$, the absolute values of its monomial coefficients sum to at most $7^{2m-2}$, | then `(cosinePolynomial m beta).natDegree ≤ 2*m-2`<br>then `coefficientSum (cosinePolynomial m beta) ≤ 7^(2*m-2)` |
| and $q_m((1+\cos t)/2)=\Phi_m(t)$. \end{enumerate} | `∀ t : ℝ`<br>then `(cosinePolynomial m beta).eval ((1+Real.cos t)/2) = fejerKernel m hm t` |

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: For an integer $m\ge2$ put \[ \Phi_m(t)=\Bigl\{\frac{\sin(mt/2)}{m\sin(t/2)}\Bigr\}^4,\qquad t\in\R, \] with the value $1$ where $t\in2\pi\mathbb Z$. → `fejerKernel` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:50`)
- definition of the paper: Here $T_j$ denotes the Chebyshev polynomial of degree $j$, defined by $T_j(\cos t)=\cos(jt)$. → `chebyshev` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:249`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition C.7

**Statement.** \label{prop:gaussian-packet} For each integer $m\ge2$ there is a nonnegative function $F_m\in H_\sigma$ with \[ \|F_m\|_{H_\sigma}\le e^{C m\log(e+m)},\qquad \|F_m\|_1\asymp m^{-2d},\qquad \|F_m\|_2\asymp m^{-d},\qquad \|F_m\|_\infty\asymp1 . \]

**Lean.** `Papers.CateLrNov22.Results.gaussianPacket` — `lean/Papers/CateLrNov22/T24.lean:25`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For each integer $m\ge2$ there is a nonnegative function $F_m\in H_\sigma$ with | `∀ m : ℕ`<br>`2 ≤ m`<br>`let F := Prior.GaussianPacket.packetMember d sigma m`<br>`∀ x`<br>then `0 ≤ F x` |
| \[ \\|F_m\\|_{H_\sigma}\le e^{C m\log(e+m)},\qquad | then `∃ C c1 C1 c2 C2 ci Ci : ℝ,`<br>then `0 < C`<br>then `‖F‖ ≤ Real.exp (C*m*Real.log (Real.exp 1+m))` |
| \\|F_m\\|_1\asymp m^{-2d},\qquad | then `∃ C c1 C1 c2 C2 ci Ci : ℝ,`<br>then `0 < c1`<br>then `0 < C1`<br>then `c1*(m : ℝ)^(-2*(d : ℝ)) ≤ Prior.kernelNorm (cubeMeasure d) 1 F`<br>then `Prior.normBound (cubeMeasure d) 1 (fun x => F x) (C1*(m : ℝ)^(-2*(d : ℝ)))` |
| \\|F_m\\|_2\asymp m^{-d},\qquad | then `∃ C c1 C1 c2 C2 ci Ci : ℝ,`<br>then `0 < c2`<br>then `0 < C2`<br>then `c2*(m : ℝ)^(-(d : ℝ)) ≤ Prior.kernelNorm (cubeMeasure d) 2 F`<br>then `Prior.normBound (cubeMeasure d) 2 (fun x => F x) (C2*(m : ℝ)^(-(d : ℝ)))` |
| \\|F_m\\|_\infty\asymp1 . \] | then `∃ C c1 C1 c2 C2 ci Ci : ℝ,`<br>then `0 < ci`<br>then `0 < Ci`<br>then `ci ≤ Prior.kernelNorm (cubeMeasure d) ⊤ F`<br>then `Prior.normBound (cubeMeasure d) ⊤ (fun x => F x) Ci` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`, `letI : Fact (0 < sigma) := ⟨hsigma⟩`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hsigma : 0 < sigma`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: For a multi-index $\alpha\in\mathbb N_0^d$, put $w_\sigma(x)=e^{-\|x\|^2/(2\sigma^2)}$ and $b_\alpha(x)=w_\sigma(x)x^\alpha/(\sigma^{|\alpha|}\sqrt{\alpha!})$. The Taylor expansion of $\exp(x\cdot y/\sigma^2)$ gives the identity $K_\sigma(x,y)=\sum_\alpha b_\alpha(x)b_\alpha(y)$, which is a feature representation of the kernel. By the description of an RKHS through a feature map \citep[Theorem~4.21]{steinwart2008support}, $H_\sigma$ consists of the functions $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2<\infty$, and $\|f\|_{H_\sigma}^2$ is the infimum of $\sum_\alpha a_\alpha^2$ over all such representations of $f$. The infimum is attained, because the coefficient sequences that represent a given $f$ form a closed affine subspace of the space of square-summable sequences. Every $f\in H_\sigma$ therefore has a representation $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2=\|f\|_{H_\sigma}^2$, and every function of this form satisfies $\|f\|_{H_\sigma}^2\le\sum_\alpha a_\alpha^2$. → `gaussFeaturesBundle` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:223`)
- definition of the paper: \begin{equation}\label{eq:gauss-poly-norm} \Bigl\|w_\sigma\sum_\alpha c_\alpha x^\alpha\Bigr\|_{H_\sigma}^2 \le\sum_\alpha c_\alpha^2\,\sigma^{2|\alpha|}\alpha! \end{equation} → `gaussPolyNorm` (`lean/Papers/CateLrNov22/Helpers/Gaussian/PolynomialNorm.lean:27`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Proposition C.8

**Statement.** \label{prop:gauss-flat-family} There are constants $A_1\ge2$, $m_0\ge1$ and $c_R,C_R,\Gamma,C>0$ with the following property. For every integer $m\ge m_0$, put $J_1=\lfloor m/A_1\rfloor$ and $J=J_1^d$. Then $J\ge(m/(2A_1))^d$, and there are functions $\psi_{\mathbf k}\in H_\sigma$, $\mathbf k\in\{1,\ldots,J_1\}^d$, and a number $\Lambda_m$ with $J\Lambda_m\le e^{Cm\log(e+m)}$, such that for all $b\in\R^J$ and $\omega\in\{-1,1\}^J$, \[ c_R\|b\|_2^2\le\Bigl\|\sum_{\mathbf k} b_{\mathbf k}\psi_{\mathbf k}\Bigr\|_2^2 \le C_R\|b\|_2^2,\qquad \Bigl\|\sum_{\mathbf k}\omega_{\mathbf k}\psi_{\mathbf k}\Bigr\|_\infty\le\Gamma\sqrt J,\qquad \Bigl\|\sum_{\mathbf k}\omega_{\mathbf k}\psi_{\mathbf k}\Bigr\|_{H_\sigma}^2\le J\Lambda_m . \]

**Lean.** `Papers.CateLrNov22.Results.gaussFlatFamily` — `lean/Papers/CateLrNov22/T25.lean:31`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| There are constants $A_1\ge2$, | then `∃ A1 : ℝ,`<br>then `2 ≤ A1` |
| $m_0\ge1$ | then `∃ m0 : ℕ,` |
| and $c_R,C_R,\Gamma,C>0$ with the following property. | then `∃ cR CR Gamma C : ℝ,`<br>then `0 < cR`<br>then `0 < CR`<br>then `0 < Gamma`<br>then `0 < C` |
| For every integer $m\ge m_0$, put $J_1=\lfloor m/A_1\rfloor$ | `∀ m : ℕ`<br>`m0 ≤ m`<br>`let J1 := ⌊(m : ℝ)/A1⌋₊` |
| and $J=J_1^d$. | `let J := J1^d` |
| Then $J\ge(m/(2A_1))^d$, | then `((m : ℝ)/(2*A1))^d ≤ J` |
| and there are functions $\psi_{\mathbf k}\in H_\sigma$, $\mathbf k\in\{1,\ldots,J_1\}^d$, | then `∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ,` |
| and a number $\Lambda_m$ with $J\Lambda_m\le e^{Cm\log(e+m)}$, such that for all $b\in\R^J$ | then `∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ,`<br>then `Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda`<br>then `(J : ℝ)*Lambda ≤ Real.exp (C*m*Real.log (Real.exp 1+m))` |
| and $\omega\in\{-1,1\}^J$, | then `Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda` |
| \[ c_R\\|b\\|_2^2\le\Bigl\\|\sum_{\mathbf k} b_{\mathbf k}\psi_{\mathbf k}\Bigr\\|_2^2 \le C_R\\|b\\|_2^2,\qquad | then `Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda` |
| \Bigl\\|\sum_{\mathbf k}\omega_{\mathbf k}\psi_{\mathbf k}\Bigr\\|_\infty\le\Gamma\sqrt J,\qquad | then `Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda` |
| \Bigl\\|\sum_{\mathbf k}\omega_{\mathbf k}\psi_{\mathbf k}\Bigr\\|_{H_\sigma}^2\le J\Lambda_m . \] | then `Assumptions.pin15 (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `sigma : ℝ`.

Lean assumes conditions that the paper's text does not state: `hd : 1 ≤ d`, `hsigma : 0 < sigma`.

Lean concludes what the paper's text does not state: `max 7 (2*A1) ≤ m0`, `0 < Lambda`.

**Conditions and readings, and the Lean definitions that carry them.**

- definition of the paper: Throughout this appendix, $P_X$ is uniform on $[0,1]^d$, $K_\sigma(x,y)=\exp\{-\|x-y\|^2/(2\sigma^2)\}$ with $\sigma>0$, and $H_\sigma$ is the RKHS of the restriction of $K_\sigma$ to the cube. → `gaussianSetup` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:58`)
- definition of the paper: For a multi-index $\alpha\in\mathbb N_0^d$, put $w_\sigma(x)=e^{-\|x\|^2/(2\sigma^2)}$ and $b_\alpha(x)=w_\sigma(x)x^\alpha/(\sigma^{|\alpha|}\sqrt{\alpha!})$. The Taylor expansion of $\exp(x\cdot y/\sigma^2)$ gives the identity $K_\sigma(x,y)=\sum_\alpha b_\alpha(x)b_\alpha(y)$, which is a feature representation of the kernel. By the description of an RKHS through a feature map \citep[Theorem~4.21]{steinwart2008support}, $H_\sigma$ consists of the functions $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2<\infty$, and $\|f\|_{H_\sigma}^2$ is the infimum of $\sum_\alpha a_\alpha^2$ over all such representations of $f$. The infimum is attained, because the coefficient sequences that represent a given $f$ form a closed affine subspace of the space of square-summable sequences. Every $f\in H_\sigma$ therefore has a representation $f=\sum_\alpha a_\alpha b_\alpha$ with $\sum_\alpha a_\alpha^2=\|f\|_{H_\sigma}^2$, and every function of this form satisfies $\|f\|_{H_\sigma}^2\le\sum_\alpha a_\alpha^2$. → `gaussFeaturesBundle` (`lean/Papers/CateLrNov22/Helpers/Gaussian/Definitions.lean:223`)
- definition of the paper: \begin{equation}\label{eq:gauss-poly-norm} \Bigl\|w_\sigma\sum_\alpha c_\alpha x^\alpha\Bigr\|_{H_\sigma}^2 \le\sum_\alpha c_\alpha^2\,\sigma^{2|\alpha|}\alpha! \end{equation} → `gaussPolyNorm` (`lean/Papers/CateLrNov22/Helpers/Gaussian/PolynomialNorm.lean:27`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma D.1

**Statement.** \label{cor:vector-bernstein-iid} Let $W_1,\ldots,W_N\in\mathbb R^k$ be independent and mean zero, and suppose that $\sup_i\sup_{\|u\|_2=1}\|u^\top W_i\|_{\psi_1}\le A$. For $0<\delta<1$, with probability at least $1-\delta$, \[ \left\|\frac1N\sum_{i=1}^N W_i\right\|_2 \le CA\left\{\sqrt{\frac{k+\log(2/\delta)}N} +\frac{k+\log(2/\delta)}N\right\}. \]

**Lean.** `Papers.CateLrNov22.Results.vectorBernsteinIid` — `lean/Papers/CateLrNov22/Helpers/Concentration/Vector.lean:23`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $W_1,\ldots,W_N\in\mathbb R^k$ be independent and mean zero, | `N k : ℕ`<br>`W : Fin N → Ω → Euclid k`<br>`Assumptions.vectorIndependent mu W` |
| and suppose that $\sup_i\sup_{\\|u\\|_2=1}\\|u^\top W_i\\|_{\psi_1}\le A$. | `A : ℝ`<br>`Assumptions.vectorTails mu W A` |
| For $0<\delta<1$, | `∀ delta : ℝ`<br>`0 < delta`<br>`delta < 1` |
| with probability at least $1-\delta$, | then `ENNReal.ofReal (1-delta) ≤ mu {w | ‖(N : ℝ)⁻¹ • ∑ i, W i w‖ ≤ C*A*(Real.sqrt ((k+Real.log (2/delta))/N) + (k+Real.log (2/delta))/N)}` |
| \[ \left\\|\frac1N\sum_{i=1}^N W_i\right\\|_2 \le CA\left\{\sqrt{\frac{k+\log(2/\delta)}N} +\frac{k+\log(2/\delta)}N\right\}. \] | then `∃ C : ℝ,`<br>then `ENNReal.ofReal (1-delta) ≤ mu {w | ‖(N : ℝ)⁻¹ • ∑ i, W i w‖ ≤ C*A*(Real.sqrt ((k+Real.log (2/delta))/N) + (k+Real.log (2/delta))/N)}` |

Lean also declares what the paper leaves implicit (the objects and their types): `Ω : Type`, `MeasurableSpace Ω`, `mu : Measure Ω`, `IsProbabilityMeasure mu`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- condition of the paper: Let $W_1,\ldots,W_N\in\mathbb R^k$ be independent and mean zero, → `Assumptions.vectorIndependent` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:45`)
- condition of the paper: suppose that $\sup_i\sup_{\|u\|_2=1}\|u^\top W_i\|_{\psi_1}\le A$. → `Assumptions.vectorTails` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:52`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- definition of the paper: For a real random variable $V$ and $a\in\{1,2\}$, $\|V\|_{\psi_a}=\inf\{t>0:\E\exp(|V|^a/t^a)\le2\}$ denotes the sub-exponential norm ($a=1$) and the sub-Gaussian norm ($a=2$). → `orliczNorms` (`lean/Papers/CateLrNov22/Basic.lean:60`)

## Lemma D.2

**Statement.** \label{lem:local-loss-process} Let $(X_i,\xi_i)_{i=1}^N$, $N\ge1$, be independent copies of $(X,\xi)$, with joint law $P$ and empirical measure $P_N$, and suppose that $|\xi|\le A$ almost surely. Let $\mathcal V$ be a class of measurable functions of $X$ that is star-shaped about zero and has envelope $B$, in the sense that, outside one $P_X$-null set, $|f(x)|\le B$ for every $f\in\mathcal V$. For $\rho>0$ write $\mathcal V_\rho=\{f\in\mathcal V:\|f\|_2\le\rho\}$, and let $\mathfrak R_N(\mathcal V_\rho)$ be the expected absolute Rademacher average of this class. Assume that the suprema over $f\in\mathcal V_\rho$ of the empirical processes and of the Rademacher averages indexed by $\pm f^2$ and $\pm\xi f$ are measurable. Then there are constants $c_{A,B},C_{A,B}>0$, depending only on $A$ and $B$, with the following property. If $0<\delta<1$, $\mathfrak R_N(\mathcal V_\rho)\le c_{A,B}\rho^2$ and $\rho^2\ge C_{A,B}\log(8/\delta)/N$, then with probability at least $1-\delta$, simultaneously for every $f\in\mathcal V$, \begin{equation}\label{eq:local-loss-process} \left|(P-P_N)\{f^2+2\xi f\}\right| \le\tfrac14\|f\|_2^2+C_{A,B}\rho^2. \end{equation}

**Lean.** `Papers.CateLrNov22.Results.localLossProcess` — `lean/Papers/CateLrNov22/Helpers/Concentration/LocalLoss.lean:24`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $(X_i,\xi_i)_{i=1}^N$, $N\ge1$, be independent copies of $(X,\xi)$, | `N : ℕ`<br>`∀ hN : 1 ≤ N`<br>`Assumptions.localLossSample P N hN (sampleLaw P N) id (fun s => Prior.empiricalMeasure hN s)` |
| with joint law $P$ and empirical measure $P_N$, | `P : Measure (X × ℝ)`<br>`Assumptions.localLossSample P N hN (sampleLaw P N) id (fun s => Prior.empiricalMeasure hN s)` |
| and suppose that $\|\xi\|\le A$ almost surely. | `A B : ℝ`<br>`Assumptions.localLossNoise P A` |
| Let $\mathcal V$ be a class of measurable functions of $X$ that is star-shaped about zero and has envelope $B$, in the sense that, outside one $P_X$-null set, $\|f(x)\|\le B$ for every $f\in\mathcal V$. | `A B : ℝ`<br>`V : Set (X → ℝ)`<br>`Assumptions.localLossClass (P.map Prod.fst) V B` |
| For $\rho>0$ write $\mathcal V_\rho=\{f\in\mathcal V:\\|f\\|_2\le\rho\}$, | `rho delta : ℝ`<br>`0 < rho` |
| and let $\mathfrak R_N(\mathcal V_\rho)$ be the expected absolute Rademacher average of this class. | — (no Lean counterpart recorded) |
| Assume that the suprema over $f\in\mathcal V_\rho$ of the empirical processes and of the Rademacher averages indexed by $\pm f^2$ and $\pm\xi f$ are measurable. | `Assumptions.localLossMeasurability P V rho N`<br>`Assumptions.bkOwner3 P V rho N` |
| Then there are constants $c_{A,B},C_{A,B}>0$, depending only on $A$ and $B$, | then `∃ cAB CAB : ℝ,`<br>then `0 < cAB`<br>then `0 < CAB` |
| with the following property. | — (no Lean counterpart recorded) |
| If $0<\delta<1$, | `rho delta : ℝ`<br>`0 < delta`<br>`delta < 1`<br>`Assumptions.localLossRadius (P.map Prod.fst) V cAB CAB rho delta N` |
| $\mathfrak R_N(\mathcal V_\rho)\le c_{A,B}\rho^2$ | `Assumptions.localLossRadius (P.map Prod.fst) V cAB CAB rho delta N` |
| and $\rho^2\ge C_{A,B}\log(8/\delta)/N$, | `Assumptions.localLossRadius (P.map Prod.fst) V cAB CAB rho delta N` |
| then with probability at least $1-\delta$, simultaneously for every $f\in\mathcal V$, | then `ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ V, |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) - Prior.empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤ (1/4)*Prior.populationNorm (P.map Prod.fst) 2 f^2 + CAB*rho^2}` |
| \begin{equation} \left\|(P-P_N)\{f^2+2\xi f\}\right\| \le\tfrac14\\|f\\|_2^2+C_{A,B}\rho^2. \end{equation} | then `ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ V, |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) - Prior.empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤ (1/4)*Prior.populationNorm (P.map Prod.fst) 2 f^2 + CAB*rho^2}` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type`, `MeasurableSpace X`.

Lean assumes conditions that the paper's text does not state: `hA : 0 ≤ A`, `hB : 0 ≤ B`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The infimum defining $\|V\|_{\psi_a}$ is taken in $[0,+\infty]$, with $\inf\varnothing=+\infty$. → `Assumptions.pin16` (`lean/Papers/CateLrNov22/Basic.lean:67`)
- condition of the paper: Let $(X_i,\xi_i)_{i=1}^N$, $N\ge1$, be independent copies of $(X,\xi)$, with joint law $P$ and empirical measure $P_N$, → `Assumptions.localLossSample` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:60`)
- condition of the paper: suppose that $|\xi|\le A$ almost surely. → `Assumptions.localLossNoise` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:27`)
- condition of the paper: Let $\mathcal V$ be a class of measurable functions of $X$ that is star-shaped about zero and has envelope $B$, in the sense that, outside one $P_X$-null set, $|f(x)|\le B$ for every $f\in\mathcal V$. → `Assumptions.localLossClass` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:69`)
- condition of the paper: Assume that the suprema over $f\in\mathcal V_\rho$ of the empirical processes and of the Rademacher averages indexed by $\pm f^2$ and $\pm\xi f$ are measurable. → `Assumptions.localLossMeasurability` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:77`)
- condition of the paper: If $0<\delta<1$, $\mathfrak R_N(\mathcal V_\rho)\le c_{A,B}\rho^2$ and $\rho^2\ge C_{A,B}\log(8/\delta)/N$, → `Assumptions.localLossRadius` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:32`)
- definition of the paper: For $\rho>0$ write $\mathcal V_\rho=\{f\in\mathcal V:\|f\|_2\le\rho\}$, and let $\mathfrak R_N(\mathcal V_\rho)$ be the expected absolute Rademacher average of this class. → `localLossLocalization` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:118`)
- definition of the paper: Let $\mathfrak R_N(\mathcal V)=\E\sup_{f\in\mathcal V}|N^{-1}\sum_{i=1}^N\epsilon_i f(X_i)|$ be the expected absolute Rademacher average, with independent Rademacher signs $\epsilon_i$, → `rademacherAverage` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:97`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)
- definition of the paper: For a real random variable $V$ and $a\in\{1,2\}$, $\|V\|_{\psi_a}=\inf\{t>0:\E\exp(|V|^a/t^a)\le2\}$ denotes the sub-exponential norm ($a=1$) and the sub-Gaussian norm ($a=2$). → `orliczNorms` (`lean/Papers/CateLrNov22/Basic.lean:60`)
- condition of the paper: The measurability assumption is understood for every supremum over $\mathcal V_\rho$ that the proof of the cited concentration inequality uses, on the product spaces carrying the sample, an independent copy of the sample, and the Rademacher signs: for each of the classes $\{f\}$, $\{f^2\}$, $\{\xi f\}$ with $f\in\mathcal V_\rho$, and their negatives, the suprema of the centered empirical process, of its leave-one-out versions (one observation removed), of the Rademacher average and of its absolute value, and of the two-sample differences $N^{-1}\sum_i\epsilon_i\{g(Z_i)-g(Z_i^\prime)\}$, with and without the signs $\epsilon_i$, are measurable. → `Assumptions.bkOwner3` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:84`)

## Lemma D.3

**Statement.** \label{lem:measurability} Let $H$, $\kappa$ and $H_R$ be as in Section~\ref{sec:rkhs}, let $\theta_*\in H_R$, and let $\xi$ be a measurable function of the observation with $|\xi|\le A$. For every $\rho>0$, consider the suprema over $\mathcal V_\rho=\{f\in H_R-\theta_*:\|f\|_2\le\rho\}$ of the empirical and population processes indexed by $f^2$ and $\xi f$, and of the corresponding Rademacher averages. Each of them equals the supremum over a countable subset of $\mathcal V_\rho$, and is therefore measurable.

**Lean.** `Papers.CateLrNov22.Results.measurability` — `lean/Papers/CateLrNov22/Helpers/Complexity/Measurability.lean:88`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $H$, $\kappa$ and $H_R$ be as in Section~\ref{sec:rkhs}, let $\theta_*\in H_R$, | `H : Type*`<br>`hk : Assumptions.rkhsSetup H`<br>`R A rho : ℝ`<br>`center : H`<br>`hcenter : Assumptions.measurabilityTarget R center` |
| and let $\xi$ be a measurable function of the observation with $\|\xi\|\le A$. | `R A rho : ℝ`<br>`xi : Cube d × ℝ → ℝ`<br>`hnoise : Assumptions.measurabilityNoise P xi A` |
| For every $\rho>0$, consider the suprema over $\mathcal V_\rho=\{f\in H_R-\theta_*:\\|f\\|_2\le\rho\}$ of the empirical and population processes indexed by $f^2$ and $\xi f$, | `R A rho : ℝ`<br>`hrho : 0 < rho`<br>`let V := Prior.ballRademacherLocalization (cubeMeasure d) R (measurableClassCenter R center hcenter) rho hrho`<br>`∀ j : Fin 2`<br>`let F := {g : Cube d × ℝ → ℝ | ∃ f ∈ V, g = fun z => if j = 0 then (f z.1)^2 else xi z*f z.1}` |
| and of the corresponding Rademacher averages. | `∀ eps : Fin N → Bool` |
| Each of them equals the supremum over a countable subset of $\mathcal V_\rho$, | then `∃ D : Set (Cube d → ℝ),`<br>then `D.Countable`<br>then `D ⊆ V`<br>`let Fd := {g : Cube d × ℝ → ℝ | ∃ f ∈ D, g = fun z => if j = 0 then (f z.1)^2 else xi z*f z.1}`<br>`∀ s : Fin N → Cube d × ℝ`<br>then `Prior.processSup P F s = Prior.processSup P Fd s`<br>`∀ s : Fin N → Cube d × ℝ`<br>then `Prior.signedSupremum F s eps = Prior.signedSupremum Fd s eps` |
| and is therefore measurable. | then `Measurable fun s : Fin N → Cube d × ℝ => Prior.processSup P F s`<br>then `Measurable (fun s : Fin N → Cube d × ℝ => Prior.signedSupremum F s eps)` |

Lean also declares what the paper leaves implicit (the objects and their types): `d : ℕ`, `NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`, `RKHS ℝ H (Cube d) ℝ`, `P : Measure (Cube d × ℝ)`, `IsProbabilityMeasure P`, `∀ N : ℕ`.

Lean assumes conditions that the paper's text does not state: `hmarg : P.map Prod.fst = cubeMeasure d`, `hR : 0 < R`.

**Conditions and readings, and the Lean definitions that carry them.**

- condition of the paper: Let $H$ be a separable RKHS on $[0,1]^d$ with continuous kernel $K$ that is not identically zero. → `Assumptions.rkhsSetup` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:72`)
- condition of the paper: let $\theta_*\in H_R$, → `Assumptions.measurabilityTarget` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:287`)
- condition of the paper: let $\xi$ be a measurable function of the observation with $|\xi|\le A$. → `Assumptions.measurabilityNoise` (`lean/Papers/CateLrNov22/Helpers/Concentration/Definitions.lean:39`)
- definition of the paper: \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} → `rkhsBall` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:27`)
- definition of the paper: Since $K$ is continuous on the compact cube, $\kappa:=\sup_x\sqrt{K(x,x)}$ is finite. We take \begin{equation}\label{eq:def-constained-rkhs} \gH=H_R:=\{f\in H:\|f\|_H\le R\},\qquad R>0, \end{equation} so that $\sup_{f\in H_R}\|f\|_\infty\le\kappa R$. Let $(\lambda_j,\phi_j)$ denote the positive eigenvalues, in nonincreasing order, and the corresponding $L_2(P_X)$-orthonormal eigenfunctions of the integral operator $T_Kf=\int K(\cdot,x')f(x')\,\mathrm dP_X(x')$. By Mercer's theorem, every $f\in H$ has the expansion $f=\sum_j\beta_j\phi_j$, with $\|f\|_2^2=\sum_j\beta_j^2$ and $\|f\|_H^2=\sum_j\beta_j^2/\lambda_j$. → `rkhsSpectralNotation` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:119`)
- definition of the paper: and for $\rho>0$ put $\mathcal V_\rho=\{\theta-\theta_*:\theta\in H_R,\ \|\theta-\theta_*\|_2\le\rho\}$. → `localizedRkhsClass` (`lean/Papers/CateLrNov22/Helpers/Kernel.lean:297`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Lemma D.4

**Statement.** \label{lem:hypercube-prob} Let $J\ge1$ and $\gamma\in(0,1/2)$, and put \[ \tau_\gamma=\frac{1-2\gamma}4,\qquad a_\gamma=\frac{1-2\gamma}8,\qquad p_\gamma=\frac{(1-\tau_\gamma)/2-a_\gamma}{1-a_\gamma}. \] Let $P_\omega$, $\omega\in\{-1,1\}^J$, be laws of the sample, with targets $t_\omega$ in a metric space with metric $\mathsf d$. Suppose that $\mathsf d(t_\omega,t_{\omega'})\ge b\sqrt{\operatorname{Ham}(\omega,\omega')}$ for all $\omega,\omega'$ and some $b>0$, and that $\operatorname{TV}(P_\omega,P_{\omega'})\le\tau_\gamma$ whenever $\operatorname{Ham}(\omega,\omega')=1$. Then $p_\gamma>\gamma$, and every estimator $\hat t$ satisfies \[ \sup_\omega P_\omega\Bigl\{\mathsf d(\hat t,t_\omega) \ge\frac b2\sqrt{a_\gamma J}\Bigr\}\ge p_\gamma . \]

**Lean.** `Papers.CateLrNov22.Results.hypercubeProb` — `lean/Papers/CateLrNov22/Helpers/Testing/Hypercube.lean:24`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $J\ge1$ | `J : ℕ`<br>`hneighbor : Assumptions.hypercubeTv P gamma` |
| and $\gamma\in(0,1/2)$, | `b gamma : ℝ`<br>`hneighbor : Assumptions.hypercubeTv P gamma` |
| and put \[ \tau_\gamma=\frac{1-2\gamma}4,\qquad | `let epsilonGamma := (1-2*gamma)/4` |
| a_\gamma=\frac{1-2\gamma}8,\qquad | `let aGamma := (1-2*gamma)/8` |
| p_\gamma=\frac{(1-\tau_\gamma)/2-a_\gamma}{1-a_\gamma}. \] | `let pGamma := ((1-epsilonGamma)/2-aGamma)/(1-aGamma)` |
| Let $P_\omega$, $\omega\in\{-1,1\}^J$, be laws of the sample, | `Z T : Type*`<br>`P : (Fin J → Bool) → Measure Z`<br>`hlaws : Assumptions.hypercubeLaws P` |
| with targets $t_\omega$ in a metric space with metric $\mathsf d$. | `Z T : Type*`<br>`target : (Fin J → Bool) → T` |
| Suppose that $\mathsf d(t_\omega,t_{\omega'})\ge b\sqrt{\operatorname{Ham}(\omega,\omega')}$ for all $\omega,\omega'$ and some $b>0$, | `b gamma : ℝ`<br>`hsep : Assumptions.hypercubeSeparation target b` |
| and that $\operatorname{TV}(P_\omega,P_{\omega'})\le\tau_\gamma$ whenever $\operatorname{Ham}(\omega,\omega')=1$. | `hneighbor : Assumptions.hypercubeTv P gamma` |
| Then $p_\gamma>\gamma$, | then `gamma < pGamma` |
| and every estimator $\hat t$ satisfies | `∀ T_hat : Z → T` |
| \[ \sup_\omega P_\omega\Bigl\{\mathsf d(\hat t,t_\omega) \ge\frac b2\sqrt{a_\gamma J}\Bigr\}\ge p_\gamma . \] | then `ENNReal.ofReal pGamma ≤ ⨆ omega, P omega {s | b/2*Real.sqrt (aGamma*J) ≤ dist (T_hat s) (target omega)}` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace Z`, `MeasurableSpace T`, `MetricSpace T`, `BorelSpace T`.

Lean assumes conditions that the paper's text does not state: `Measurable T_hat`.

**Conditions and readings, and the Lean definitions that carry them.**

- condition of the paper: Let $P_\omega$, $\omega\in\{-1,1\}^J$, be laws of the sample, with targets $t_\omega$ in a metric space with metric $\mathsf d$. → `Assumptions.hypercubeLaws` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:91`)
- condition of the paper: Suppose that $\mathsf d(t_\omega,t_{\omega'})\ge b\sqrt{\operatorname{Ham}(\omega,\omega')}$ for all $\omega,\omega'$ and some $b>0$, → `Assumptions.hypercubeSeparation` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:50`)
- condition of the paper: and that $\operatorname{TV}(P_\omega,P_{\omega'})\le\tau_\gamma$ whenever $\operatorname{Ham}(\omega,\omega')=1$. → `Assumptions.hypercubeTv` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:55`)
- definition of the paper: Let $J\ge1$ and $\gamma\in(0,1/2)$, and put \[ \tau_\gamma=\frac{1-2\gamma}4,\qquad a_\gamma=\frac{1-2\gamma}8,\qquad p_\gamma=\frac{(1-\tau_\gamma)/2-a_\gamma}{1-a_\gamma}. \] → `hypercubeConstants` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:96`)
- definition of the paper: For $\omega,\omega'\in\{-1,1\}^J$, let $\operatorname{Ham}(\omega,\omega')$ denote the Hamming distance, that is, the number of coordinates in which $\omega$ and $\omega'$ differ. → `hammingDistance` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:111`)
- definition of the paper: $\operatorname{TV}(P,Q)=\sup_A|P(A)-Q(A)|$ denotes the total variation distance. → `totalVariation` (`lean/Papers/CateLrNov22/Helpers/Testing.lean:60`)
- definition of the paper: For $v\in\R^k$, $\|v\|$ and $\|v\|_2$ denote the Euclidean norm. For a measurable $f:\R^{k_1}\to\R^{k_2}$ and a distribution $P$ on $\R^{k_1}$, $\|f\|_{P,r}=(\int\|f\|^r\,\mathrm dP)^{1/r}$ for $r\in(0,\infty)$ and $\|f\|_{P,\infty}=\operatorname*{ess\,sup}_{P}\|f\|$. We write $\|f\|_r$ when $P=P_X$ is clear from context. → `lpNorms` (`lean/Papers/CateLrNov22/Basic.lean:41`)

## Identifiers

| Result | run id | paper label | source | Lean declaration |
| --- | --- | --- | --- | --- |
| Lemma 2.4 | `lem:mixed-bias` | `lem:mixed-bias` | `sections_jmlr/setup.tex:117-128` | `Papers.CateLrNov22.Results.mixedBias` |
| Theorem 3.4 | `thm:lr-minimax` | `thm:lr-minimax` | `sections_jmlr/rkhs_balls.tex:134-161` | `Papers.CateLrNov22.Results.lrMinimax` |
| Theorem 3.5 | `thm:lr-rkhs-upper` | `thm:lr-rkhs-upper` | `sections_jmlr/rkhs_balls.tex:171-190` | `Papers.CateLrNov22.Results.lrRkhsUpper` |
| Theorem 3.6 | `thm:lr-rkhs-lower` | `thm:lr-rkhs-lower` | `sections_jmlr/rkhs_balls.tex:202-215` | `Papers.CateLrNov22.Results.lrRkhsLower` |
| Proposition 3.8 | `prop:rkhs-sampling-lb` | `prop:rkhs-sampling-lb` | `sections_jmlr/rkhs_balls.tex:234-253` | `Papers.CateLrNov22.Results.rkhsSamplingLb` |
| Proposition 3.9 | `prop:rkhs-confidence-lb` | `prop:rkhs-confidence-lb` | `sections_jmlr/rkhs_balls.tex:272-283` | `Papers.CateLrNov22.Results.rkhsConfidenceLb` |
| Theorem 3.10 | `thm:lr-rkhs-matching-lower` | `thm:lr-rkhs-matching-lower` | `sections_jmlr/rkhs_balls.tex:299-318` | `Papers.CateLrNov22.Results.lrRkhsMatchingLower` |
| Theorem 4.2 | `thm:lr-blp-minimax` | `thm:lr-blp-minimax` | `sections_jmlr/linear_classes.tex:85-104` | `Papers.CateLrNov22.Results.lrBlpMinimax` |
| Proposition 4.3 | `prop:lr-blp-upper` | `prop:lr-blp-upper` | `sections_jmlr/linear_classes.tex:115-130` | `Papers.CateLrNov22.Results.lrBlpUpper` |
| Proposition 4.4 | `prop:lr-blp-nuisance-lb` | `prop:lr-blp-nuisance-lb` | `sections_jmlr/linear_classes.tex:140-152` | `Papers.CateLrNov22.Results.lrBlpNuisanceLb` |
| Proposition 4.5 | `prop:lr-blp-sampling-lb` | `prop:lr-blp-sampling-lb` | `sections_jmlr/linear_classes.tex:163-172` | `Papers.CateLrNov22.Results.lrBlpSamplingLb` |
| Proposition 4.6 | `prop:lr-blp-comparison` | `prop:lr-blp-comparison` | `sections_jmlr/linear_classes.tex:190-199` | `Papers.CateLrNov22.Results.lrBlpComparison` |
| Corollary 4.7 | `thm:lr-blp-product` | `cor:lr-blp-product` | `sections_jmlr/linear_classes.tex:208-218` | `Papers.CateLrNov22.Results.lrBlpProduct` |
| Corollary 5.1 | `thm:l2-nuisance-lb` | `cor:l2-nuisance-lb` | `sections_jmlr/lower_bounds.tex:20-33` | `Papers.CateLrNov22.Results.l2NuisanceLb` |
| Corollary 5.2 | `thm:matching-rates-rkhs` | `cor:matching-rates-rkhs` | `sections_jmlr/lower_bounds.tex:74-87` | `Papers.CateLrNov22.Results.matchingRatesRkhs` |
| Corollary 5.3 | `thm:l4-rates` | `cor:l4-rates` | `sections_jmlr/lower_bounds.tex:111-119` | `Papers.CateLrNov22.Results.l4Rates` |
| Corollary 5.4 | `thm:l4-weakest` | `cor:l4-weakest` | `sections_jmlr/lower_bounds.tex:144-154` | `Papers.CateLrNov22.Results.l4Weakest` |
| Lemma 6.1 | `lem:crit-spectral` | `lem:crit-spectral` | `sections_jmlr/dr_learner.tex:193-199` | `Papers.CateLrNov22.Results.critSpectral` |
| Lemma 6.2 | `lem:critical-radii` | `lem:critical-radii` | `sections_jmlr/dr_learner.tex:240-254` | `Papers.CateLrNov22.Results.criticalRadii` |
| Lemma 6.3 | `lem:master` | `lem:master` | `sections_jmlr/dr_learner.tex:338-348` | `Papers.CateLrNov22.Results.master` |
| Lemma A.1 | `lem:fano-method` | `fano-method` | `sections_jmlr/app_lower.tex:28-42` | `Papers.CateLrNov22.Results.fanoMethod` |
| Lemma A.2 | `lem:nuisance-radius-1` | `lemma:nuisance-radius-1` | `sections_jmlr/app_lower.tex:98-102` | `Papers.CateLrNov22.Results.nuisanceRadius1` |
| Lemma A.3 | `lem:lambda-avg-1` | `prop:lambda-avg-1` | `sections_jmlr/app_lower.tex:121-126` | `Papers.CateLrNov22.Results.lambdaAvg1` |
| Lemma A.4 | `lem:ate-case1-hellinger-bound` | `lemma:ate-case1-hellinger-bound` | `sections_jmlr/app_lower.tex:145-150` | `Papers.CateLrNov22.Results.ateCase1HellingerBound` |
| Lemma A.5 | `lem:generic-product-lower` | `lem:generic-product-lower` | `sections_jmlr/app_lower.tex:169-177` | `Papers.CateLrNov22.Results.genericProductLower` |
| Lemma A.6 | `lem:bernoulli-kl` | `lem:bernoulli-kl` | `sections_jmlr/app_lower.tex:404-414` | `Papers.CateLrNov22.Results.bernoulliKl` |
| Lemma A.7 | `lem:localized-rkhs-packing` | `lem:localized-rkhs-packing` | `sections_jmlr/app_lower.tex:432-459` | `Papers.CateLrNov22.Results.localizedRkhsPacking` |
| Lemma A.8 | `lem:sampling-families` | `lem:sampling-families` | `sections_jmlr/app_lower.tex:501-519` | `Papers.CateLrNov22.Results.samplingFamilies` |
| Lemma A.9 | `lem:confidence-two-point` | `lem:confidence-two-point` | `sections_jmlr/app_lower.tex:810-820` | `Papers.CateLrNov22.Results.confidenceTwoPoint` |
| Lemma B.3 | `lem:bounded-eigen-interp` | `lem:bounded-eigen-interp` | `sections_jmlr/app_poly_rkhs.tex:58-63` | `Papers.CateLrNov22.Results.boundedEigenInterp` |
| Lemma B.4 | `lem:ti-rkhs-norm` | `lem:ti-rkhs-norm` | `sections_jmlr/app_poly_rkhs.tex:113-127` | `Papers.CateLrNov22.Results.tiRkhsNorm` |
| Proposition B.5 | `prop:ti-packet` | `prop:TI-packet` | `sections_jmlr/app_poly_rkhs.tex:165-187` | `Papers.CateLrNov22.Results.tiPacket` |
| Proposition B.7 | `prop:sobolev-as-propti` | `prop:sobolev-as-propTI` | `sections_jmlr/app_poly_rkhs.tex:284-297` | `Papers.CateLrNov22.Results.sobolevAsPropti` |
| Lemma B.8 | `lem:lattice-count` | `lem:lattice-count` | `sections_jmlr/app_poly_rkhs.tex:333-337` | `Papers.CateLrNov22.Results.latticeCount` |
| Proposition B.9 | `prop:sobolev-cube` | `prop:sobolev-cube` | `sections_jmlr/app_poly_rkhs.tex:349-356` | `Papers.CateLrNov22.Results.sobolevCube` |
| Proposition B.10 | `prop:periodic-sobolev` | `prop:periodic-sobolev` | `sections_jmlr/app_poly_rkhs.tex:479-484` | `Papers.CateLrNov22.Results.periodicSobolev` |
| Proposition B.11 | `prop:tiled-packet` | `prop:tiled-packet` | `sections_jmlr/app_poly_rkhs.tex:550-562` | `Papers.CateLrNov22.Results.tiledPacket` |
| Lemma C.1 | `lem:ell-properties` | `lem:ell-properties` | `sections_jmlr/app_gauss_rkhs.tex:18-26` | `Papers.CateLrNov22.Results.ellProperties` |
| Lemma C.2 | `lem:gauss-feature-tail` | `lem:gauss-feature-tail` | `sections_jmlr/app_gauss_rkhs.tex:86-95` | `Papers.CateLrNov22.Results.gaussFeatureTail` |
| Proposition C.3 | `prop:gauss-spectrum` | `prop:gauss-spectrum` | `sections_jmlr/app_gauss_rkhs.tex:121-128` | `Papers.CateLrNov22.Results.gaussSpectrum` |
| Lemma C.4 | `lem:weighted-poly` | `lem:weighted-poly` | `sections_jmlr/app_gauss_rkhs.tex:210-213` | `Papers.CateLrNov22.Results.weightedPoly` |
| Proposition C.5 | `prop:gauss-interpolation` | `prop:gauss-interpolation` | `sections_jmlr/app_gauss_rkhs.tex:233-236` | `Papers.CateLrNov22.Results.gaussInterpolation` |
| Lemma C.6 | `lem:fejer-kernel` | `lem:fejer-kernel` | `sections_jmlr/app_gauss_rkhs.tex:270-288` | `Papers.CateLrNov22.Results.fejerKernel` |
| Proposition C.7 | `prop:gaussian-packet` | `prop:gaussian-packet` | `sections_jmlr/app_gauss_rkhs.tex:314-324` | `Papers.CateLrNov22.Results.gaussianPacket` |
| Proposition C.8 | `prop:gauss-flat-family` | `prop:gauss-flat-family` | `sections_jmlr/app_gauss_rkhs.tex:375-390` | `Papers.CateLrNov22.Results.gaussFlatFamily` |
| Lemma D.1 | `lem:vector-bernstein-iid` | `cor:vector-bernstein-iid` | `sections_jmlr/app_preliminaries.tex:10-20` | `Papers.CateLrNov22.Results.vectorBernsteinIid` |
| Lemma D.2 | `lem:local-loss-process` | `lem:local-loss-process` | `sections_jmlr/app_preliminaries.tex:43-63` | `Papers.CateLrNov22.Results.localLossProcess` |
| Lemma D.3 | `lem:measurability` | `lem:measurability` | `sections_jmlr/app_preliminaries.tex:112-120` | `Papers.CateLrNov22.Results.measurability` |
| Lemma D.4 | `lem:hypercube-prob` | `lem:hypercube-prob` | `sections_jmlr/app_preliminaries.tex:142-159` | `Papers.CateLrNov22.Results.hypercubeProb` |
