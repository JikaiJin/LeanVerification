> Superseded Section 7 quotations (2026-12-06): all earlier entries for `thm:ate`, `thm:att`, `thm:wad`, `thm:ape`, `thm:plm-numerator`, `thm:ds`, `thm:lod`, and `thm:eqd` are historical. The dated **Exact revised Section 7 lower-bound statements** addendum at the end supplies the current headlines. Earlier check results, Section 3 entries, and other results are preserved.

# The corrected paper and its Lean formalization — general_functional

For each result of the corrected paper: its statement, the Lean declaration that states it, whether that declaration is proved, and how the two statements correspond phrase by phrase. A result stated differently from the original paper is marked "corrected"; the report says what changed and why.

## Theorem (Informal minimax structure-agnostic rates)

**Statement.** Under certain assumptions that we verify for a broad class of functionals, the optimal worst-case error for estimating $\theta$ in \eqref{eq:parameter-of-interest} is either $\Omega(\eps_{n,\gamma}\eps_{n,\alpha}+n^{-1/2})$ or $\Omega(\eps_{n,\gamma}\eps_{n,\alpha}+\eps_{n,\gamma}^2+n^{-1/2})$. Both rates are attainable by DML. This is an informal consequence of Theorems~\ref{thm:main-mixed-bias} and \ref{thm:main}; see Section~\ref{sec:proof-main-thms}.

**Lean.** `Papers.GeneralFunctional.PopulationOverview.PhysicalAttainability.SourceTheorem1PopulationLaw` — `lean/Papers/GeneralFunctional/Helpers/SourceOverviewAttainability.lean:199`

**Status.** proved in Lean, under 22 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under certain assumptions that we verify for a broad class of functionals, the optimal worst-case error for estimating $\theta$ in \eqref{eq:parameter-of-interest} is either $\Omega(\eps_{n,\gamma}\eps_{n,\alpha}+n^{-1/2})$ or $\Omega(\eps_{n,\gamma}\eps_{n,\alpha}+\eps_{n,\gamma}^2+n^{-1/2})$. | then `SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)` |
| Both rates are attainable by DML. | then `SourcePin108ConditionalOverview (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)` |
| This is an informal consequence of Theorems~\ref{thm:main-mixed-bias} and \ref{thm:main}; | — (no Lean counterpart recorded) |
| see Section~\ref{sec:proof-main-thms}. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`, `ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ`, `νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `domain : Set (Z₁ × Z₂ → ℝ)`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W`, `γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $N\ge1$. → `Bk17` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:123`)
- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: The function $\gamma(\cdot;P)\in L^2(\mu_Z)$ is the specified minimizer of $\E_P[\ell(O,\gamma)]$, and $\gamma(z;P)$ is its value at $z$; its positive and negative loss parts have finite expectations, while competing expected losses may be infinite but must be defined. Losses may be signed, and no independent existence or uniqueness assertion is imposed. → `GeneralizedRegressionSignedPin82` (`lean/Papers/GeneralFunctional/SignedRiskSource.lean:145`)
- reading: The first lower rate is asserted under the conditions of Theorem~\ref{thm:main-mixed-bias}, and the second under the conditions of Theorem~\ref{thm:main}; in each case, attainability means a matching upper bound for the fixed $\xi$-quantile under the hypotheses of Theorem~\ref{thm:upper-bound-general}, uniformly over the same candidate class, with $C_{\rho,2}=0$ in the affine-score case. → `SourcePin108ConditionalOverview` (`lean/Papers/GeneralFunctional/Helpers/SourceOverviewAttainability.lean:162`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: For $P_{0,Z}$-almost every $z$, the displayed inequality holds for every pair $a,a'$ in an interval containing both $\gamma(z;P_0)$ and $\hat\gamma(z)$, with the same constant $C_{\rho,1}$. → `FixedKernelPin11` (`lean/Papers/GeneralFunctional/Helpers/SourceKernelPin.lean:14`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \begin{equation} \label{eq:parameter-of-interest} \chi(P_0,Q_0) = \E_{Q_0}\big[ m_1(Z,\gamma(\cdot;P_0)) \big], \end{equation} → `TargetFunctional` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:64`)
- definition of the paper: \begin{equation} \label{eq:dml-estimator} \hat{\chi} = \frac{1}{N}\sum_{i=1}^N m_1\big(Z_i,\hat{\gamma}\big) + \frac{1}{N}\sum_{t=1}^N \hat{\alpha}(Z_t)\,\rho\big(O_t,\hat{\gamma}(Z_t)\big). \end{equation} → `DmlEstimator` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:127`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainMixedBiasModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:125`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainMixedBiasToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:81`)
- condition of the paper: In addition, assume that the mapping $\gamma\mapsto\rho(o,\gamma)$ is affine in $\gamma$. → `MixedBiasAffineScore` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:334`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:131`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:88`)
- condition of the paper: Assume further that \begin{equation} \label{eq:nonaffine-extra-asmp} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} → `NonaffineExtraCurvature` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:137`)

## Theorem 3.1

**Statement.** \label{thm:ate-upper-bound} Suppose that the nuisance fits use an independent training sample, that $\hat g$ is clipped to $[-G,G]$, and that there exists a constant $c\in(0,1/2)$ such that $c\leq \hat{m}(x)\leq 1-c, \forall x\in\mathrm{supp}(X)$ and $|Y|\leq G$ \emph{a.s.}, for some constant $G$. Then for any $\delta>0$, there exists a constant $C_{\delta}$ such that the doubly robust estimator of the \ate~ (defined in \eqref{eq:ate-debias-estimator}) achieves estimation error \begin{equation} \notag |\hat{\theta}^{\ate}-\theta^{\ate}| \leq C_{\delta}\left( \eps_{n,m}\eps_{n,g} + n^{-1/2} \right). \end{equation} with probability $\geq 1-\delta$.

**Lean.** `Papers.GeneralFunctional.LateF4CausalRepair.AteUpperBoundObservedIndependentTraining` — `lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:334`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose that the nuisance fits use an independent training sample, | `Measure.map (splitObservation Xobs D Y) law = (Measure.pi (fun _ : Fin m => Measure.map (observation Xobs D Y) system.μ)).prod (Measure.pi (fun _ : Fin n => Measure.map (observation Xobs D Y) system.μ))`<br>`∀ g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ`<br>`∀ f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ` |
| that $\hat g$ is clipped to $[-G,G]$, | `∀ g : Bool → ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ`<br>`∀ d`<br>`∀ x ∈ ((system.μ).map Xobs).support`<br>`|g d (observed tr,x)| ≤ G` |
| and that there exists a constant $c\in(0,1/2)$ such that $c\leq \hat{m}(x)\leq 1-c, \forall x\in\mathrm{supp}(X)$ | `G c δ : ℝ`<br>`∀ f : ((Fin m → (((Fin K → ℝ) × Bool) × ℝ)) × (Fin K → ℝ)) → ℝ`<br>`0 < c`<br>`c < 1/2`<br>`∀ x ∈ ((system.μ).map Xobs).support`<br>`c ≤ f (observed tr,x)`<br>`f (observed tr,x) ≤ 1-c` |
| and $\|Y\|\leq G$ \emph{a.s.}, for some constant $G$. | `G c δ : ℝ`<br>`hb : Assumptions.AteUpperResponseBounded system.μ Y G` |
| Then for any $\delta>0$, there exists a constant $C_{\delta}$ such that the doubly robust estimator of the \ate~ (defined in \eqref{eq:ate-debias-estimator}) achieves estimation error | `G c δ : ℝ`<br>`hδ : 0 < δ`<br>then `∃ C : ℝ,`<br>then `law.real {v | |Definitions.AteDebiasEstimator n hn (fun d x => g d (observed v.1,x)) (fun x => f (observed v.1,x)) (fun i => ((Xobs (v.2 i),D (v.2 i)),Y (v.2 i))) - (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} ≥ 1-δ` |
| \begin{equation} \notag \|\hat{\theta}^{\ate}-\theta^{\ate}\| \leq C_{\delta}\left( \eps_{n,m}\eps_{n,g} + n^{-1/2} \right). \end{equation} | `∀ εm εg : ℝ≥0`<br>then `law.real {v | |Definitions.AteDebiasEstimator n hn (fun d x => g d (observed v.1,x)) (fun x => f (observed v.1,x)) (fun i => ((Xobs (v.2 i),D (v.2 i)),Y (v.2 i))) - (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} ≥ 1-δ` |
| with probability $\geq 1-\delta$. | then `law.real {v | |Definitions.AteDebiasEstimator n hn (fun d x => g d (observed v.1,x)) (fun x => f (observed v.1,x)) (fun i => ((Xobs (v.2 i),D (v.2 i)),Y (v.2 i))) - (∫ o, Y₁ o-Y₀ o ∂system.μ)| ≤ C * ((εm : ℝ)*(εg : ℝ)+(Real.sqrt n)⁻¹)} ≥ 1-δ` |

Lean also declares what the paper leaves implicit (the objects and their types): `system : Causalean.PO.POSystem`, `K : ℕ`, `Xobs : system.Ω → Fin K → ℝ`, `D : system.Ω → Bool`, `Y Y₁ Y₀ : system.Ω → ℝ`, `∀ m n : ℕ`, `∀ law : Measure ((Fin m → system.Ω) × (Fin n → system.Ω))`, `let observed : (Fin m → system.Ω) → (Fin m → (((Fin K → ℝ) × Bool) × ℝ)) := fun tr j => ((Xobs (tr j),D (tr j)),Y (tr j))`, `∀ d`, `∀ᵐ tr ∂Measure.pi (fun _ : Fin m => system.μ),`, `∀ d`.

Lean assumes conditions that the paper's text does not state: `hX : Measurable Xobs`, `hD : Measurable D`, `hY : Measurable Y`, `h₁ : Measurable Y₁`, `h₀ : Measurable Y₀`, `hc : Assumptions.AteStandingCausalIdentification system.μ Xobs D Y Y₁ Y₀`, `∀ hn : 0 < n`, `Measurable (g d)`, `Measurable f`, `l2Error system.μ (fun o => g d (observed tr,Xobs o)) (sourceArmMean system.μ Xobs D Y d) ≤ εg`, `l2Error system.μ (fun o => f (observed tr,Xobs o)) (sourcePropensity system.μ Xobs D) ≤ εm`.

Lean concludes what the paper's text does not state: `0 < C`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The causal conditions are $(Y(1),Y(0))\ci D\mid X$ and $Y=Y(D)$ almost surely. → `Pin80` (`lean/Papers/GeneralFunctional/Helpers/ATECausal.lean:78`)
- condition of the paper: Suppose that the nuisance fits use an independent training sample → `AteIndependentObservedTrainingLaw` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:294`)
- condition of the paper: that $\hat g$ is clipped to $[-G,G]$ → `AteRegressionRangeOnSupport` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:23`)
- condition of the paper: there exists a constant $c\in(0,1/2)$ such that $c\leq \hat{m}(x)\leq 1-c, \forall x\in\mathrm{supp}(X)$ → `AteFittedOverlapOnSupport` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:30`)
- condition of the paper: $|Y|\leq G$ \emph{a.s.}, for some constant $G$. → `AteUpperResponseBounded` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:116`)
- definition of the paper: \begin{align} \label{eq:ate-debias-estimator} \hat{\theta}^{\ate} = \frac{1}{n}\sum_{i=1}^n \left[ \hat{g}(1,X_i) - \hat{g}(0,X_i) + \frac{D_i - \hat{m}(X_i)}{\hat{m}(X_i)\,(1-\hat{m}(X_i))}\left( Y_i - \hat{g}(D_i,X_i)\right) \right], \end{align} → `AteDebiasEstimator` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:155`)
- condition of the paper: \begin{equation} \label{eq:nuisance-estimation-error} \|\hat{g}(d, X) - g_0(d, X)\|_{P_X, 2} \leq \eps_{n,g}, d\in\{0,1\} \quad\text{and}\quad \|\hat{m}(X) - m_0(X)\|_{P_X, 2} \leq \eps_{n,m}. \end{equation} → `AteNuisanceEstimationError` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:104`)
- condition of the paper: Under conditional ignorability, consistency and the \emph{overlap assumption} that both treatment values are probable conditional on $X$, i.e., $m_0(X)\in [c, 1-c]$ almost surely, for some $c>0$ → `AteStandingCausalIdentification` (`lean/Papers/GeneralFunctional/Helpers/ATECausal.lean:60`)

## Theorem 3.2

**Statement.** \label{thm:ate-only} For any constant $\xi\in\left(\frac{1}{2},1\right)$ and estimators $\hat{m}(x)$ and $\hat{g}(d,x)$ that satisfy Assumption \ref{asmp:estimator-bounded}, the minimax risk of estimating the \ate~ is \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\ate}\left(\gM_1(\hat{P};\eps_{n,m},\eps_{n,g})\right) = \Omega\left( \eps_{n,m}\eps_{n,g} + \min\{\eps_{n,g},n^{-1/2}\} \right) \end{equation}

**Lean.** `Papers.GeneralFunctional.OverlapLowerClassRepair.AteOnlyOverlap` — `lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3016`

**Status.** proved in Lean, under 11 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For any constant $\xi\in\left(\frac{1}{2},1\right)$ and estimators $\hat{m}(x)$ and $\hat{g}(d,x)$ that satisfy Assumption \ref{asmp:estimator-bounded}, the minimax risk of estimating the \ate~ is | `mhat : AteCube K → ℝ`<br>`ghat : Bool → AteCube K → ℝ`<br>`ξ : ℝ`<br>`hbounded : Assumptions.EstimatorBounded mhat ghat`<br>`hξ : Assumptions.AteOnlyQuantile ξ` |
| \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\ate}\left(\gM_1(\hat{P};\eps_{n,m},\eps_{n,g})\right) = \Omega\left( \eps_{n,m}\eps_{n,g} + \min\{\eps_{n,g},n^{-1/2}\} \right) \end{equation} | then `∃ C : ℝ,`<br>then `0 < C`<br>`∀ εm εg : ℕ → ℝ≥0`<br>then `∃ n₀ : ℕ,`<br>`∀ n ≥ n₀`<br>then `ENNReal.ofReal (C*((εm n : ℝ)*(εg n : ℝ)+min (εg n : ℝ) (1/Real.sqrt n))) ≤ OverlapAteMinimaxRisk K n hn PX hU ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ mhat ghat (εm n) (εg n)` |

Lean also declares what the paper leaves implicit (the objects and their types): `K : ℕ`, `PX : ProbabilityMeasure (AteCube K)`.

Lean assumes conditions that the paper's text does not state: `hK : 0 < K`, `hU : (PX : Measure (AteCube K)) = ateCubeReference K`, `hm : Measurable mhat`, `hg : ∀ d,Measurable (ghat d)`, `Assumptions.AteRadiiVanish εm εg`, `∀ hn : 0 < n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $\max\{\eps_{n,m},\eps_{n,g}\}\le c$. → `Pin7` (`lean/Papers/GeneralFunctional/Helpers/ATEReadings.lean:22`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: Every $(m,g)\in\gM_1(\hat P;\eps_{n,m},\eps_{n,g})$ satisfies $\kappa\le m(X)\le1-\kappa$ $P_X$-almost surely for some candidate-specific constant $\kappa>0$. → `SourcePin110` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3306`)
- reading: For an overlap-admissible constructed law $P_\lambda$, $\theta_\lambda=\E_{P_X}[g_\lambda(1,X)-g_\lambda(0,X)]$ is its identified ATE under the stated causal assumptions. → `SourcePin111` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3361`)
- reading: For each overlap-admissible $(m^*,g^*)\in\gF$, the loss uses $\theta^{\ate}=\E_{P_X}[g^*(1,X)-g^*(0,X)]$ and its quantile is taken under $P_{m^*,g^*}^{\otimes n}$, with the infimum over all measurable full-sample estimators. → `SourcePin112` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3320`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The causal conditions are $(Y(1),Y(0))\ci D\mid X$ and $Y=Y(D)$ almost surely. → `Pin80` (`lean/Papers/GeneralFunctional/Helpers/ATECausal.lean:78`)
- reading: In this partition construction, $\mu$ is Lebesgue measure on $\gX=[0,1]^K$, so $\mu=P_X=\mathrm{Uniform}([0,1]^K)$. → `SourcePin92CovariateReference` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3283`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: \label{asmp:estimator-bounded} There exists a constant $c\in(0,1/2)$ such that $c \leq \hat{m}(x), \hat{g}(d,x) \leq 1-c$ for all $d\in\{0,1\}$ and $x\in[0,1]^K$. → `EstimatorBounded` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:96`)
- condition of the paper: For any constant $\xi\in\left(\frac{1}{2},1\right)$ → `AteOnlyQuantile` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:122`)
- condition of the paper: \label{asmp:outcome-binary} The outcome variable $Y$ is binary, \emph{i.e.}, $Y\in\{0,1\}$. → `OutcomeBinary` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:309`)
- definition of the paper: \begin{equation} \label{local-set} \begin{aligned} \gM_1(\hat{P};\eps_{n,m},\eps_{n,g}) = \Bigl\{ & (m,g) \mid \mathrm{supp}(X)=[0,1]^K, P_X=\mathrm{Uniform}\bigl([0,1]^K\bigr), \\ & \Vert g(d,X)-\hat{g}(d,X)\Vert_{P_X,2} \leq \eps_{n,g},\ d\in\{0,1\}, \Vert m(X)-\hat{m}(X)\Vert _{P_X,2} \leq \eps_{n,m}, \\ & 0\leq m(x),g(d,x)\leq 1,\forall x\in[0,1]^K\Bigr\} \end{aligned} \end{equation} → `AteOverlapLocalSet` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3195`)
- condition of the paper: where $\eps_{n,m},\eps_{n,g} = o(1)\quad (n\to +\infty).$ → `AteRadiiVanish` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:114`)
- definition of the paper: \begin{equation} \label{eq:hypothesis-construction} \begin{aligned} g_{\lambda}(0,x) &= \hat{g}(0,x) + \eps_{n,g}\Delta(\lambda,x) (1-\hat{m}(x)+\eps_{n,m}\Delta(\lambda,x)) \\ m_{\lambda}(x) &= \hat{m}(x) + \eps_{n,m}\Delta(\lambda,x) \\ g_{\lambda}(1,x) &= \hat{g}(1,x) + \eps_{n,g}\Delta(\lambda,x) (\hat{m}(x)-\eps_{n,m}\Delta(\lambda,x)). \end{aligned} \end{equation} → `AteAlternatives` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:178`)
- definition of the paper: We then define the minimax $\xi$-quantile risk of estimating $\theta^{\ate}$ over a function space $\gF$ as $$\mathfrak{M}_{n,\xi}^{\ate}\left(\gF\right) = \inf_{\hat{\theta}:\left(\gX\times\gD\times\gY\right)^n\mapsto\R} \sup_{(m^*,g^*)\in\gF} \gQ_{P_{m^*,g^*},\xi}\left( |\hat{\theta}-\theta^{\ate}| \right),$$ where $\gQ_{P,\gamma}(X)=\inf\left\{x\in\R: P[X\leq x]\geq\gamma\right\}$ denotes the quantile function of a random variable $X$ with distribution $P$, and $P_{m^*,g^*}$ is the joint distribution of $(X,D,Y)$ which is uniquely determined by the functions $m^*$ and $g^*$. Specifically, let $\mu$ be Lebesgue measure on $[0,1]^K$ times counting measure on each binary coordinate, then the density $p_{m^*,g^*}=\dd P_{m^*,g^*}/{\dd\mu}$ can be expressed as $p_{m^*,g^*}(x,d,y) = m^*(x)^d(1-m^*(x))^{1-d}g^*(d,x)^y(1-g^*(d,x))^{1-y}.$ → `IntrinsicAteMinimaxRisk` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:2953`)
- condition of the paper: Under conditional ignorability, consistency and the \emph{overlap assumption} that both treatment values are probable conditional on $X$, i.e., $m_0(X)\in [c, 1-c]$ almost surely, for some $c>0$ → `AteStandingCausalIdentification` (`lean/Papers/GeneralFunctional/Helpers/ATECausal.lean:60`)
- condition of the paper: In the standalone ATE lower-bound class $gM_1(\hat P;\eps_{n,m},\eps_{n,g})$, every candidate additionally satisfies overlap: there exists $\kappa>0$ such that $\kappa\le m(X)\le1-\kappa$ almost surely under $P_X$. The margin may depend on the candidate but not on $X$. The covariate law, nuisance-error constraints and outcome-probability ranges are as displayed. → `SourcePinOwner13` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3292`)
- condition of the paper: For the standalone ATE lower bound, the function class $\gF$ consists of overlap-admissible pairs. Each candidate's ATE is identified from its observed-data law under the stated causal assumptions and equals $\E_{P_X}[g(1,X)-g(0,X)]$. The minimax risk takes the infimum over all measurable full-sample estimators and the supremum over these candidates, using the displayed IID experiment, quantile convention and confidence range. → `SourcePinOwner14` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3338`)

## Theorem 4.1

**Statement.** \label{thm:upper-bound-general} Suppose that $|\hat{\alpha}(z)|\leq A$, $|\alpha(z;P_0,Q_0)|\leq A$ and $|m_1(z,\hat{\gamma})|\leq C_m$ are uniformly bounded for $z\in\gZ$. Assume that the fitted score has a bounded second moment, $\|\rho(O,\hat\gamma(Z))\|_{P_0,2}\le C_{\rho,0}$. Writing $\bar\rho(z,a)=\E_{P_0}[\rho(O,a)\mid Z=z]$, assume \[ |\bar\rho(z,a)-\bar\rho(z,a')|\le C_{\rho,1}|a-a'| \] on an interval containing the true and fitted nuisance values, for almost every $z$. These conditions allow discontinuous individual scores, including quantile scores. Finally, assume there exist constants $C_{\rho,2}\ge0$ and $r_{\rho,2}>0$ such that for any admissible $\tilde{\gamma}\in L^2(P_{0,Z})$ satisfying $\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\|_{P_{0,Z},2} \leq r_{\rho,2}$, \opt{opt-arxiv}{ \begin{equation} \label{eq:def-2nd-order-effect-rho-equiv} \begin{aligned} \E_{P_0}\Bigg[ \Bigg| \E_{P_0}\Big[ &\rho\big(O,\tilde{\gamma}(Z)\big)-\rho\big(O,\gamma(Z;P_0)\big)\\ &\quad-\nu_{\rho}(Z;P_0)\big(\tilde{\gamma}(Z)-\gamma(Z;P_0)\big) \,\Big|\, Z \Big] \Bigg| \Bigg] &\leq C_{\rho,2} \big\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\big\|_{P_{0,Z},2}^2. \end{aligned} \end{equation} } \opt{opt-or}{ \begin{equation} \label{eq:def-2nd-order-effect-rho-equiv} \begin{aligned} \E_{P_0}\Bigg[ \Bigg| \E_{P_0}\Big[ \rho\big(O,\tilde{\gamma}(Z)\big)-\rho\big(O,\gamma(Z;P_0)\big) -\nu_{\rho}(Z;P_0)\big(\tilde{\gamma}(Z)-\gamma(Z;P_0)\big) \,\Big|\, Z \Big] \Bigg| \Bigg] \leq C_{\rho,2} \big\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\big\|_{P_{0,Z},2}^2. \end{aligned} \end{equation} } Suppose $\eps_{N,\gamma}\le r_{\rho,2}$ and the nuisance estimators satisfy \[ \begin{aligned} \|\hat{\gamma}(Z)-\gamma(Z;P_0)\|_{P_{0,Z},2}&\leq \eps_{N,\gamma},\\ \|\hat{\alpha}(Z)-\alpha(Z;P_0,Q_0)\|_{P_{0,Z},2}&\leq \eps_{N,\alpha}. \end{aligned} \] If they are constructed in a way such that the evaluation samples used in \eqref{eq:dml-estimator} are independent of $(\hat{\gamma},\hat{\alpha})$ (by sample splitting), then for any $\delta>0$ there exists $C_{\delta}>0$ such that \opt{opt-arxiv}{ \begin{equation} \label{eq:upper-bound-general} |\hat{\chi}-\chi(P_0,Q_0)| \leq C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + A\,C_{\rho,2}\eps_{N,\gamma}^2 + (C_m + A\,C_{\rho,0})N^{-1/2} \Big) \end{equation} } \opt{opt-or}{ \begin{equation} \label{eq:upper-bound-general} \begin{aligned} |\hat{\chi}-\chi(P_0,Q_0)| \leq\; C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + A\,C_{\rho,2}\eps_{N,\gamma}^2 + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{aligned} \end{equation} } with probability at least $1-\delta$. In particular, if $\rho(o,\gamma)$ is affine in $\gamma$, then the conditional remainder in \eqref{eq:def-2nd-order-effect-rho-equiv} vanishes (so one may take $C_{\rho,2}=0$) and \eqref{eq:upper-bound-general} reduces to \opt{opt-arxiv}{ \begin{equation} \label{upper-bound-affine} |\hat{\chi}-\chi(P_0,Q_0)| \leq C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{equation} } \opt{opt-or}{ \begin{equation} \label{upper-bound-affine} \begin{aligned} |\hat{\chi}-\chi(P_0,Q_0)| \leq\; C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{aligned} \end{equation} }

**Lean.** `Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft.upper_from_fixed_kernel_source_remainder` — `lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:567`

**Status.** proved in Lean, under 5 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose that $\|\hat{\alpha}(z)\|\leq A$, | `A C C2 Cm Cρ : ℝ`<br>`hHatB : ∀ z, |ahat z| ≤ A`<br>`hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm` |
| $\|\alpha(z;P_0,Q_0)\|\leq A$ | `hwB : ∀ z, |w z| ≤ A`<br>`hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm` |
| and $\|m_1(z,\hat{\gamma})\|\leq C_m$ are uniformly bounded for $z\in\gZ$. | `A C C2 Cm Cρ : ℝ`<br>`hHatB : ∀ z, |ahat z| ≤ A`<br>`hwB : ∀ z, |w z| ≤ A`<br>`hU : Assumptions.UpperUniformBounds m₁ γhat ahat w A Cm` |
| Assume that the fitted score has a bounded second moment, $\\|\rho(O,\hat\gamma(Z))\\|_{P_0,2}\le C_{\rho,0}$. | `A C C2 Cm Cρ : ℝ`<br>`hM : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ` |
| Writing $\bar\rho(z,a)=\E_{P_0}[\rho(O,a)\mid Z=z]$, assume | `mean : Z → ℝ → ℝ`<br>`hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C` |
| \[ \|\bar\rho(z,a)-\bar\rho(z,a')\|\le C_{\rho,1}\|a-a'\| \] | `A C C2 Cm Cρ : ℝ`<br>`hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C` |
| on an interval containing the true and fitted nuisance values, for almost every $z$. | `hLip : SharedKernelUpperLipschitz P κ ρ γ γhat mean C` |
| These conditions allow discontinuous individual scores, including quantile scores. | — (no Lean counterpart recorded) |
| Finally, assume there exist constants $C_{\rho,2}\ge0$ | `A C C2 Cm Cρ : ℝ`<br>`hC2 : 0 ≤ C2`<br>`hR : KernelScoreSecondOrderRemainder P κ ρ γ a domain C2 r2` |
| and $r_{\rho,2}>0$ such that for any admissible $\tilde{\gamma}\in L^2(P_{0,Z})$ satisfying $\\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\\|_{P_{0,Z},2} \leq r_{\rho,2}$, \opt{opt-arxiv}{ | `r2 : ℝ`<br>`hR : KernelScoreSecondOrderRemainder P κ ρ γ a domain C2 r2` |
| \begin{equation} \begin{aligned} \E_{P_0}\Bigg[ \Bigg\| \E_{P_0}\Big[ &\rho\big(O,\tilde{\gamma}(Z)\big)-\rho\big(O,\gamma(Z;P_0)\big)\\ &\quad-\nu_{\rho}(Z;P_0)\big(\tilde{\gamma}(Z)-\gamma(Z;P_0)\big) \,\Big\|\, Z \Big] \Bigg\| \Bigg] &\leq C_{\rho,2} \big\\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\big\\|_{P_{0,Z},2}^2. \end{aligned} \end{equation} | `hR : KernelScoreSecondOrderRemainder P κ ρ γ a domain C2 r2` |
| } \opt{opt-or}{ | — (no Lean counterpart recorded) |
| \begin{equation} \begin{aligned} \E_{P_0}\Bigg[ \Bigg\| \E_{P_0}\Big[ \rho\big(O,\tilde{\gamma}(Z)\big)-\rho\big(O,\gamma(Z;P_0)\big) -\nu_{\rho}(Z;P_0)\big(\tilde{\gamma}(Z)-\gamma(Z;P_0)\big) \,\Big\|\, Z \Big] \Bigg\| \Bigg] \leq C_{\rho,2} \big\\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\big\\|_{P_{0,Z},2}^2. \end{aligned} \end{equation} | `hR : KernelScoreSecondOrderRemainder P κ ρ γ a domain C2 r2` |
| } Suppose $\eps_{N,\gamma}\le r_{\rho,2}$ and the nuisance estimators satisfy | `hRadius : (εd : ℝ) ≤ r2` |
| \[ \begin{aligned} \\|\hat{\gamma}(Z)-\gamma(Z;P_0)\\|_{P_{0,Z},2}&\leq \eps_{N,\gamma},\\ \\|\hat{\alpha}(Z)-\alpha(Z;P_0,Q_0)\\|_{P_{0,Z},2}&\leq \eps_{N,\alpha}. \end{aligned} \] | `hD : MemLp (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z)`<br>`hErr : MemLp (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z)`<br>`εd εa : ℝ≥0`<br>`hDB : eLpNorm (fun z => γhat z-γ z) 2 (trainingMarginal P : Measure Z) ≤ (εd : ℝ≥0∞)`<br>`hErrB : eLpNorm (fun z => ahat z-w z) 2 (trainingMarginal P : Measure Z) ≤ (εa : ℝ≥0∞)` |
| If they are constructed in a way such that the evaluation samples used in \eqref{eq:dml-estimator} are independent of $(\hat{\gamma},\hat{\alpha})$ (by sample splitting), | — (no Lean counterpart recorded) |
| then for any $\delta>0$ there exists $C_{\delta}>0$ such that \opt{opt-arxiv}{ | `δ : ℝ`<br>`hδ : 0 < δ`<br>then `0 < Cδ` |
| \begin{equation} \|\hat{\chi}-\chi(P_0,Q_0)\| \leq C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + A\,C_{\rho,2}\eps_{N,\gamma}^2 + (C_m + A\,C_{\rho,0})N^{-1/2} \Big) \end{equation} | then `(jointSampleLaw P Q n).real {sample | |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 - (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤ Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 + (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ` |
| } \opt{opt-or}{ | — (no Lean counterpart recorded) |
| \begin{equation} \begin{aligned} \|\hat{\chi}-\chi(P_0,Q_0)\| \leq\; C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + A\,C_{\rho,2}\eps_{N,\gamma}^2 + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{aligned} \end{equation} | then `(jointSampleLaw P Q n).real {sample | |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 - (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤ Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 + (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ` |
| } with probability at least $1-\delta$. | then `(jointSampleLaw P Q n).real {sample | |Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2 - (∫ z, m₁ z γ ∂(Q : Measure Z))| ≤ Cδ * (C*(εa : ℝ)*(εd : ℝ) + A*C2*(εd : ℝ)^2 + (Cm+A*Cρ)*(Real.sqrt n)⁻¹)} ≥ 1-δ` |
| In particular, if $\rho(o,\gamma)$ is affine in $\gamma$, | — (no Lean counterpart recorded) |
| then the conditional remainder in \eqref{eq:def-2nd-order-effect-rho-equiv} vanishes (so one may take $C_{\rho,2}=0$) and \eqref{eq:upper-bound-general} reduces to \opt{opt-arxiv}{ | — (no Lean counterpart recorded) |
| \begin{equation} \|\hat{\chi}-\chi(P_0,Q_0)\| \leq C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{equation} | — (no Lean counterpart recorded) |
| } \opt{opt-or}{ | — (no Lean counterpart recorded) |
| \begin{equation} \begin{aligned} \|\hat{\chi}-\chi(P_0,Q_0)\| \leq\; C_{\delta}\Big( C_{\rho,1}\eps_{N,\gamma}\eps_{N,\alpha} + (C_m + A\,C_{\rho,0})N^{-1/2} \Big). \end{aligned} \end{equation} } | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `Z W : Type*`, `MeasurableSpace Z`, `MeasurableSpace W`, `μZ : Measure Z`, `μW : Measure W`, `SigmaFinite μZ`, `SigmaFinite μW`, `P : ProbabilityMeasure (Z × W)`, `Q : ProbabilityMeasure Z`, `m₁ : Z → (Z → ℝ) → ℝ`, `extension : StrongDual ℝ (PopulationL2 P)`, `domain : Set (Z → ℝ)`, `p : Z × W → ℝ`, `κ : Kernel Z W`, `ρ : Z × W → ℝ → ℝ`, `γ γhat a ahat w : Z → ℝ`, `n : ℕ`, `let Cδ := Real.sqrt (2/δ)`.

Lean assumes conditions that the paper's text does not state: `hA : 0 ≤ A`, `hp : RepresentsDensity (μZ.prod μW) P p`, `hMoment : KernelScoreMoment P κ ρ γ`, `hHat : Measurable ahat`, `hw : Measurable w`, `hDerivative : SharedKernelDerivativeDomain P κ ρ γ a`, `hWeight : ∀ᵐ z ∂(trainingMarginal P : Measure Z), w z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z / a z`, `hTrueDomain : γ ∈ domain`, `hFitDomain : γhat ∈ domain`, `hExt : ∀ f ∈ domain, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), extension (hf.toLp f) = ∫ z, m₁ z f ∂(Q : Measure Z)`, `Measurable (fun o => ρ o (γhat o.1))`, `Measurable ahat`, `Measurable (fun z => m₁ z γhat)`, `hn : 0 < n`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $N\ge1$. → `Bk17` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:123`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: The function $\gamma(\cdot;P)\in L^2(\mu_Z)$ is the specified minimizer of $\E_P[\ell(O,\gamma)]$, and $\gamma(z;P)$ is its value at $z$; its positive and negative loss parts have finite expectations, while competing expected losses may be infinite but must be defined. Losses may be signed, and no independent existence or uniqueness assertion is imposed. → `GeneralizedRegressionSignedPin82` (`lean/Papers/GeneralFunctional/SignedRiskSource.lean:145`)
- reading: For $P_{0,Z}$-almost every $z$, the displayed inequality holds for every pair $a,a'$ in an interval containing both $\gamma(z;P_0)$ and $\hat\gamma(z)$, with the same constant $C_{\rho,1}$. → `FixedKernelPin11` (`lean/Papers/GeneralFunctional/Helpers/SourceKernelPin.lean:14`)
- condition of the paper: \label{thm:upper-bound-general} Suppose that $|\hat{\alpha}(z)|\leq A$, $|\alpha(z;P_0,Q_0)|\leq A$ and $|m_1(z,\hat{\gamma})|\leq C_m$ are uniformly bounded for $z\in\gZ$. → `UpperUniformBounds` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:26`)
- condition of the paper: Assume that the fitted score has a bounded second moment, $\|\rho(O,\hat\gamma(Z))\|_{P_0,2}\le C_{\rho,0}$. → `UpperScoreSecondMoment` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:36`)
- condition of the paper: Writing $\bar\rho(z,a)=\E_{P_0}[\rho(O,a)\mid Z=z]$, assume \[ |\bar\rho(z,a)-\bar\rho(z,a')|\le C_{\rho,1}|a-a'| \] on an interval containing the true and fitted nuisance values, for almost every $z$. → `FixedKernelUpperLipschitz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:629`)
- condition of the paper: Finally, assume there exist constants $C_{\rho,2}\ge0$ and $r_{\rho,2}>0$ such that for any admissible $\tilde{\gamma}\in L^2(P_{0,Z})$ satisfying $\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\|_{P_{0,Z},2} \leq r_{\rho,2}$, \opt{opt-arxiv}{ \begin{equation} \label{eq:def-2nd-order-effect-rho-equiv} \begin{aligned} \E_{P_0}\Bigg[ \Bigg| \E_{P_0}\Big[ &\rho\big(O,\tilde{\gamma}(Z)\big)-\rho\big(O,\gamma(Z;P_0)\big)\\ &\quad-\nu_{\rho}(Z;P_0)\big(\tilde{\gamma}(Z)-\gamma(Z;P_0)\big) \,\Big|\, Z \Big] \Bigg| \Bigg] &\leq C_{\rho,2} \big\|\tilde{\gamma}(Z)-\gamma(Z;P_0)\big\|_{P_{0,Z},2}^2. \end{aligned} \end{equation} } → `ScoreRemainderExists` (`lean/Papers/GeneralFunctional/Helpers/SourceUpperRemainder.lean:23`)
- condition of the paper: Suppose $\eps_{N,\gamma}\le r_{\rho,2}$ → `UpperErrorRadius` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:77`)
- condition of the paper: the nuisance estimators satisfy \[ \begin{aligned} \|\hat{\gamma}(Z)-\gamma(Z;P_0)\|_{P_{0,Z},2}&\leq \eps_{N,\gamma},\\ \|\hat{\alpha}(Z)-\alpha(Z;P_0,Q_0)\|_{P_{0,Z},2}&\leq \eps_{N,\alpha}. \end{aligned} \] → `UpperNuisanceAccuracy` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:81`)
- condition of the paper: If they are constructed in a way such that the evaluation samples used in \eqref{eq:dml-estimator} are independent of $(\hat{\gamma},\hat{\alpha})$ (by sample splitting) → `UpperSampleSplitting` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:88`)
- condition of the paper: if $\rho(o,\gamma)$ is affine in $\gamma$ → `UpperAffineSubcase` (`lean/Papers/GeneralFunctional/Helpers/UpperModel.lean:95`)
- definition of the paper: \begin{equation} \label{eq:parameter-of-interest} \chi(P_0,Q_0) = \E_{Q_0}\big[ m_1(Z,\gamma(\cdot;P_0)) \big], \end{equation} → `TargetFunctional` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:64`)
- definition of the paper: \begin{equation} \label{eq:generalized-regression-formula} \gamma(z;P) = \argmin_{\gamma\in L^2(\mu_Z)} \E_{P}\big[ \ell(O,\gamma) \big], \end{equation} → `GeneralizedRegressionSigned` (`lean/Papers/GeneralFunctional/SignedRiskSource.lean:164`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: \begin{equation} \label{eq:first-order-optimality-cond} \E_P\big[\rho\big(O,\gamma(Z;P)\big)\mid Z \big] = 0, \end{equation} → `FixedKernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:617`)
- definition of the paper: \begin{equation} \label{eq:dml-estimator} \hat{\chi} = \frac{1}{N}\sum_{i=1}^N m_1\big(Z_i,\hat{\gamma}\big) + \frac{1}{N}\sum_{t=1}^N \hat{\alpha}(Z_t)\,\rho\big(O_t,\hat{\gamma}(Z_t)\big). \end{equation} → `DmlEstimator` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:127`)
- definition of the paper: Let $\mathcal H\subseteq L^2(P_Z)$ be a dense linear domain on which $m_1$ is defined; for derivative targets it consists of functions with the required weak derivatives. → `l2Domain` (`lean/Papers/GeneralFunctional/CertifiedLinearDomainComponents.lean:63`)
- condition of the paper: We require the integrated functional to have a bounded linear extension to $L^2(P_Z)$ → `LinearFunctionalExtension` (`lean/Papers/GeneralFunctional/Helpers/Regression.lean:81`)
- condition of the paper: and require the true and fitted nuisances to belong to $\mathcal H$. → `NuisancesInDomain` (`lean/Papers/GeneralFunctional/Helpers/Regression.lean:94`)
- condition of the paper: Assume that the linear functional $\gamma\mapsto \E_{Q}[m_1(Z,\gamma)]$ is continuous on $L^2(P_Z)$. → `TargetMomentContinuity` (`lean/Papers/GeneralFunctional/IntegratedMomentContinuityComponents.lean:15`)
- condition of the paper: Assuming the derivative $\nu_\rho(z;P)$ defined below exists and is nonzero → `FixedKernelDerivativeNonzero` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:622`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner6` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:167`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner8` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:197`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner9` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:212`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner10` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:227`)
- condition of the paper: The nuisance $\gamma(\cdot;P)$ is the specified minimizing function over the original full space $L^2(\mu_Z)$, and $\gamma(z;P)$ denotes its value at $z$. As already adopted by the author, the selected minimizing expected loss is finite, while competing expected losses may be infinite. Signed losses are allowed: their expected losses are interpreted when defined, excluding an undefined difference of two infinite parts; the selected minimizer has finite positive and negative loss parts. This convention does not assert independent existence or uniqueness of a minimizer and does not restrict the loss to be nonnegative. → `Owner11` (`lean/Papers/GeneralFunctional/AcceptedFiniteRiskReadings.lean:26`)
- condition of the paper: The nuisance $\gamma(\cdot;P)$ is the specified minimizing function over the original full space $L^2(\mu_Z)$, and $\gamma(z;P)$ denotes its value at $z$. As already adopted by the author, the selected minimizing expected loss is finite, while competing expected losses may be infinite. Signed losses are allowed: their expected losses are interpreted when defined, excluding an undefined difference of two infinite parts; the selected minimizer has finite positive and negative loss parts. This convention does not assert independent existence or uniqueness of a minimizer and does not restrict the loss to be nonnegative. → `Owner12` (`lean/Papers/GeneralFunctional/AcceptedFiniteRiskReadings.lean:39`)

## Lemma 5.1

**Statement.** \label{lemma:anchoring} Let $\gP_1\subseteq\gP_0$ and suppose that $\dd P_Z/\dd\hat P_Z\le B$ for every $(P,Q)\in\gP_1$, for a fixed $B\ge1$. Suppose there exists $(\hat P,\hat Q)\in\gP_0$ such that \[ \|\hat\gamma-\gamma(\cdot;\hat P)\|_{\hat P_Z,2}\le\frac{\eps_{N,\gamma}}{2\sqrt B}, \qquad \|\hat\alpha-\alpha(\cdot;\hat P,\hat Q)\|_{\hat P_Z,2}\le\frac{\eps_{N,\alpha}}{2\sqrt B}. \] Then \[ \mathfrak M^\chi_{N,\xi}\!\left(\gP_1\cap\gP(\hat\gamma,\hat\alpha;\eps_{N,\gamma},\eps_{N,\alpha})\right) \ge \mathfrak M^\chi_{N,\xi}\!\left(\gP_1\cap \gP(\gamma(\cdot;\hat P),\alpha(\cdot;\hat P,\hat Q);\eps_{N,\gamma}/2,\eps_{N,\alpha}/2)\right). \]

**Lean.** `Papers.GeneralFunctional.CurrentAlignmentAuthorContext.anchoring_every_eligible_anchor` — `lean/Papers/GeneralFunctional/AlignmentV2AuthorContext.lean:12`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $\gP_1\subseteq\gP_0$ and suppose that $\dd P_Z/\dd\hat P_Z\le B$ for every $(P,Q)\in\gP_1$, for a fixed $B\ge1$. | `model subclass : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)`<br>`B : ℝ`<br>`Assumptions.AnchoringDensityRatio model subclass Phat B` |
| Suppose there exists $(\hat P,\hat Q)\in\gP_0$ such that | `Phat : ProbabilityMeasure (Z × W)`<br>`Qhat : ProbabilityMeasure Z`<br>`Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B` |
| \[ \\|\hat\gamma-\gamma(\cdot;\hat P)\\|_{\hat P_Z,2}\le\frac{\eps_{N,\gamma}}{2\sqrt B}, \qquad | `εγ εα : ℝ≥0`<br>`Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B` |
| \\|\hat\alpha-\alpha(\cdot;\hat P,\hat Q)\\|_{\hat P_Z,2}\le\frac{\eps_{N,\alpha}}{2\sqrt B}. \] | `εγ εα : ℝ≥0`<br>`Assumptions.AnchoringAccuracy model γ α Phat Qhat γhat αhat εγ εα B` |
| Then \[ \mathfrak M^\chi_{N,\xi}\!\left(\gP_1\cap\gP(\hat\gamma,\hat\alpha;\eps_{N,\gamma},\eps_{N,\alpha})\right) \ge \mathfrak M^\chi_{N,\xi}\!\left(\gP_1\cap \gP(\gamma(\cdot;\hat P),\alpha(\cdot;\hat P,\hat Q);\eps_{N,\gamma}/2,\eps_{N,\alpha}/2)\right). \] | then `AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ) N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα) ≥ AllSampleRiskComponents.CsMinimaxRiskAllSamples (Definitions.CsTargetFunctional m₁ γ) N ξ hξ (subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z W : Type*`, `MeasurableSpace Z`, `MeasurableSpace W`, `γ : ProbabilityMeasure (Z × W) → Z → ℝ`, `α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ`, `m₁ : Z → (Z → ℝ) → ℝ`, `γhat αhat : Z → ℝ`, `N : ℕ`, `ξ : ℝ`.

Lean assumes conditions that the paper's text does not state: `hγhat : Measurable γhat`, `hαhat : Measurable αhat`, `hξ : 0 < ξ ∧ ξ < 1`.

Lean concludes what the paper's text does not state: `(subclass ∩ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ / 2) (εα / 2)) ⊆ (subclass ∩ fittedUncertaintyClass model γ α γhat αhat εγ εα)`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- condition of the paper: \label{lemma:anchoring} Let $\gP_1\subseteq\gP_0$ and suppose that $\dd P_Z/\dd\hat P_Z\le B$ for every $(P,Q)\in\gP_1$, for a fixed $B\ge1$. → `AnchoringDensityRatio` (`lean/Papers/GeneralFunctional/Helpers/Anchoring.lean:31`)
- condition of the paper: Suppose there exists $(\hat P,\hat Q)\in\gP_0$ such that \[ \|\hat\gamma-\gamma(\cdot;\hat P)\|_{\hat P_Z,2}\le\frac{\eps_{N,\gamma}}{2\sqrt B}, \qquad \|\hat\alpha-\alpha(\cdot;\hat P,\hat Q)\|_{\hat P_Z,2}\le\frac{\eps_{N,\alpha}}{2\sqrt B}. \] → `AccurateAnchorExists` (`lean/Papers/GeneralFunctional/AnchoringWitnessComponents.lean:13`)
- definition of the paper: \begin{equation} \label{eq:cs-uncertainty-set-data} \gP\left(\hat\gamma,\hat\alpha;\,\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ (P,Q)\in\gP_0: \left\|\hat\gamma(Z)-\gamma(Z;P)\right\|_{P_Z,2}\le \eps_{N,\gamma},~ \left\|\hat\alpha(Z)-\alpha(Z;P,Q)\right\|_{P_Z,2}\le \eps_{N,\alpha} \right\}, \end{equation} → `FittedUncertaintySet` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:285`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)

## Proposition 5.1

**Statement.** \label{prop:main-asmp-suff-cond} Consider the no-shift model of all $\gM$-feasible laws with $Q=P_Z$, without further model restrictions, and assume that $\alpha(z;P)=\E_P[F_0(O)\mid Z=z]/\E_P[F_1(O)\mid Z=z]$ is uniformly bounded, where $F_i\in L^2(\gO)$ are bounded functions and the conditional expectations are well-defined with denominators bounded away from zero. Normalize $\mu_W$ to a probability measure, and assume the anchor marginal density $p_Z$ is bounded. Suppose further that for all $z\in\gZ$, \begin{equation} \label{eq:non-affine} \min_{a,b\in\R}\E_{\mu} \big[ (F_0(Z, W)-aF_1(Z, W)-b)^2 \mid Z = z \big] > c, \end{equation} for some constant $c>0$ (i.e., $F_0$ is not nearly affine in $F_1$ conditional on $Z$). If $(\gW,\mu_{\gW})$ is $3$-nondegenerate (cf.~Definition~\ref{def:nondegenerate}) and $\hat{P}$ is in the interior of $\gM$ under the distance $d_{\mathsf{c},\infty}(\hat{P},P):=\sup_{o=(z,w)\in\gO}|\hat{p}(w\mid z)-p(w\mid z)|$, then there exists a $\gM$-feasible perturbation $H_0$ (with $L_0 = H_{0,Z}$) that satisfies Assumption~\ref{asmp:main}(1) for $\alpha$. The same invariance conclusion holds for $\gamma$ when it has the stated ratio representation. The nonzero target-curvature and parametric-direction conditions in Assumption~\ref{asmp:main} must be verified separately.

**Lean.** `Papers.GeneralFunctional.WeakerAnchorAndReferenceRepairs.MainAsmpSuffCondBoundedMarginal` — `lean/Papers/GeneralFunctional/WeakerAnchorInvariantComponents.lean:14`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Consider the no-shift model of all $\gM$-feasible laws with $Q=P_Z$, without further model restrictions, | `hanchor : (Phat,trainingMarginal Phat) ∈ fullNoShiftModel μ₁ μ₂ μW C`<br>`hratio : FullRatioRepresentation μ₁ μ₂ μW C (fullNoShiftModel μ₁ μ₂ μW C) α F₀ F₁`<br>`let model := fullNoShiftModel μ₁ μ₂ μW C` |
| and assume that $\alpha(z;P)=\E_P[F_0(O)\mid Z=z]/\E_P[F_1(O)\mid Z=z]$ is uniformly bounded, | `hratio : FullRatioRepresentation μ₁ μ₂ μW C (fullNoShiftModel μ₁ μ₂ μW C) α F₀ F₁` |
| where $F_i\in L^2(\gO)$ are bounded functions and the conditional expectations are well-defined with denominators bounded away from zero. | `F₀ F₁ : (Z₁ × Z₂) × W → ℝ`<br>`hratio : FullRatioRepresentation μ₁ μ₂ μW C (fullNoShiftModel μ₁ μ₂ μW C) α F₀ F₁` |
| Normalize $\mu_W$ to a probability measure, | `μW : Measure W`<br>`hMarginal : NormalizedBoundedMarginal (μ₁.prod μ₂) μW Phat` |
| and assume the anchor marginal density $p_Z$ is bounded. | `hMarginal : NormalizedBoundedMarginal (μ₁.prod μ₂) μW Phat` |
| Suppose further that for all $z\in\gZ$, | `hnonaffine : NonAffineRatioExists μW F₀ F₁` |
| \begin{equation} \min_{a,b\in\R}\E_{\mu} \big[ (F_0(Z, W)-aF_1(Z, W)-b)^2 \mid Z = z \big] > c, \end{equation} | `hnonaffine : NonAffineRatioExists μW F₀ F₁` |
| for some constant $c>0$ (i.e., $F_0$ is not nearly affine in $F_1$ conditional on $Z$). | `hnonaffine : NonAffineRatioExists μW F₀ F₁` |
| If $(\gW,\mu_{\gW})$ is $3$-nondegenerate (cf.~Definition~\ref{def:nondegenerate}) and $\hat{P}$ is in the interior of $\gM$ under the distance $d_{\mathsf{c},\infty}(\hat{P},P):=\sup_{o=(z,w)\in\gO}\|\hat{p}(w\mid z)-p(w\mid z)\|$, | `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`<br>`hanchor : (Phat,trainingMarginal Phat) ∈ fullNoShiftModel μ₁ μ₂ μW C`<br>`hinterior : InteriorNondegeneracyExists (μ₁.prod μ₂) μW (fullNoShiftModel μ₁ μ₂ μW C) Phat phat` |
| then there exists a $\gM$-feasible perturbation $H_0$ (with $L_0 = H_{0,Z}$) that satisfies Assumption~\ref{asmp:main}(1) for $\alpha$. | then `∃ H₀ : SignedMeasure ((Z₁ × Z₂) × W),`<br>then `LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model Phat (trainingMarginal Phat) H₀ (H₀.map Prod.fst)`<br>then `∃ a : ℝ,`<br>then `0 < a`<br>`∀ t : ℝ`<br>`|t| ≤ a`<br>then `α (signedPathLaw Phat H₀ t) (signedPathLaw (trainingMarginal Phat) (H₀.map Prod.fst) t) =ᵐ[(trainingMarginal Phat : Measure (Z₁ × Z₂))] α Phat (trainingMarginal Phat)` |
| The same invariance conclusion holds for $\gamma$ when it has the stated ratio representation. | `FullRatioRepresentation μ₁ μ₂ μW C model γ F₀ F₁`<br>then `∃ G₀ : SignedMeasure ((Z₁ × Z₂) × W),`<br>then `LawJointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model Phat (trainingMarginal Phat) G₀ (G₀.map Prod.fst)`<br>then `∃ a : ℝ,`<br>then `0 < a`<br>`∀ t : ℝ`<br>`|t| ≤ a`<br>then `γ (signedPathLaw Phat G₀ t) (signedPathLaw (trainingMarginal Phat) (G₀.map Prod.fst) t) =ᵐ[(trainingMarginal Phat : Measure (Z₁ × Z₂))] γ Phat (trainingMarginal Phat)` |
| The nonzero target-curvature and parametric-direction conditions in Assumption~\ref{asmp:main} must be verified separately. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `C : Set (Lp ℝ 1 (μ₂.prod μW))`, `phat : (Z₁ × Z₂) × W → ℝ`, `α γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`.

Lean assumes conditions that the paper's text does not state: `hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat phat`.

Lean concludes what the paper's text does not state: `H₀ ≠ 0`, `G₀ ≠ 0`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For some $c_t>0$, every jointly measurable family $h_z$ satisfying $\int h_z\,\dd\mu_W=0$ and $\sup_z\|h_z\|_\infty\le1$ makes $\hat p(w\mid z)+t h_z(w)$ the conditional density of a $\gM$-feasible law with marginal $\hat P_Z$ whenever $|t|\le c_t$. → `ConditionalInteriorExists` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:276`)
- condition of the paper: there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `NondegenerateFunctionFamily` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:36`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- condition of the paper: \label{prop:main-asmp-suff-cond} Consider the no-shift model of all $\gM$-feasible laws with $Q=P_Z$, without further model restrictions, and assume that $\alpha(z;P)=\E_P[F_0(O)\mid Z=z]/\E_P[F_1(O)\mid Z=z]$ is uniformly bounded, where $F_i\in L^2(\gO)$ are bounded functions and the conditional expectations are well-defined with denominators bounded away from zero. → `FullRatioRepresentation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:235`)
- condition of the paper: Normalize $\mu_W$ to a probability measure, and assume the anchor marginal density $p_Z$ is bounded. → `NormalizedBoundedMarginal` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:316`)
- condition of the paper: Suppose further that for all $z\in\gZ$, \begin{equation} \label{eq:non-affine} \min_{a,b\in\R}\E_{\mu} \big[ (F_0(Z, W)-aF_1(Z, W)-b)^2 \mid Z = z \big] > c, \end{equation} for some constant $c>0$ (i.e., $F_0$ is not nearly affine in $F_1$ conditional on $Z$). → `NonAffineRatioExists` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:309`)
- condition of the paper: If $(\gW,\mu_{\gW})$ is $3$-nondegenerate (cf.~Definition~\ref{def:nondegenerate}) and $\hat{P}$ is in the interior of $\gM$ under the distance $d_{\mathsf{c},\infty}(\hat{P},P):=\sup_{o=(z,w)\in\gO}|\hat{p}(w\mid z)-p(w\mid z)|$, → `InteriorNondegeneracyExists` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:285`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)

## Theorem 6.1

**Statement.** \label{thm:main-mixed-bias} Assume \ref{asmp:density-bounded}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, and \ref{asmp:main} hold for some joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$, and $(G_{\mathrm{LC}},K_{\mathrm{LC}})$. Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. In addition, assume that the mapping $\gamma\mapsto\rho(o,\gamma)$ is affine in $\gamma$. Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] Then for any $\xi\in(1/2,1)$, there exists a constant $\delta>0$ (depending only on the constants in the assumptions) such that, for all sufficiently large $N$, \[ \mathfrak{M}^{\chi}_{N,\xi}\left(\gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\left(\eps_{N,\gamma}\,\eps_{N,\alpha}+N^{-1/2}\right). \]

**Lean.** `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationLawMain.lean:533`

**Status.** proved in Lean, under 18 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Assume \ref{asmp:density-bounded}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, | `h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat)`<br>`h_nontrivial : Assumptions.CondSpaceNontrivial μ₁`<br>`h_convex : Assumptions.SliceClassConvex μ₂ μW M`<br>`h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`<br>`h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`<br>`h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`<br>`h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`<br>`h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`<br>`h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`<br>`h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`<br>`h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`<br>`h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`<br>`hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain`<br>`hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _)`<br>`hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ`<br>`hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions model κ γRaw αRaw νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ)))` |
| and \ref{asmp:main} hold for some joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$, | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true false` |
| and $(G_{\mathrm{LC}},K_{\mathrm{LC}})$. | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true false` |
| Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true false` |
| In addition, assume that the mapping $\gamma\mapsto\rho(o,\gamma)$ is affine in $\gamma$. | `hAffine : Assumptions.MixedBiasAffineScore ρ` |
| Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, | `h_floorConstant : 0 < cmin`<br>`Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad | `Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] | `Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| Then for any $\xi\in(1/2,1)$, there exists a constant $\delta>0$ (depending only on the constants in the assumptions) such that, for all sufficiently large $N$, | `h_quantile : 1 / 2 < ξ ∧ ξ < 1`<br>then `∃ δ : ℝ,`<br>then `0 < δ`<br>then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀` |
| \[ \mathfrak{M}^{\chi}_{N,\xi}\left(\gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\left(\eps_{N,\gamma}\,\eps_{N,\alpha}+N^{-1/2}\right). \] | then `∃ C : ℝ,`<br>then `0 < C`<br>then `ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩ (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`, `ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ`, `νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `domain : Set (Z₁ × Z₂ → ℝ)`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W`, `γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `∀ εγ εα : ℕ → ℝ≥0`.

Lean assumes conditions that the paper's text does not state: `h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw`, `h_anchor : (Phat,Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `hKernelMoment : ∀ PQ ∈ model, ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γRaw PQ.1)`, `Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`, `∀ hN : 0 < N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainMixedBiasModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:125`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainMixedBiasToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:81`)
- condition of the paper: In addition, assume that the mapping $\gamma\mapsto\rho(o,\gamma)$ is affine in $\gamma$. → `MixedBiasAffineScore` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:334`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: \begin{equation} \label{eq:first-order-optimality-cond} \E_P\big[\rho\big(O,\gamma(Z;P)\big)\mid Z \big] = 0, \end{equation} → `FixedKernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:617`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner6` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:167`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Theorem 6.2

**Statement.** \label{thm:main} Assume \ref{asmp:density-bounded}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, and \ref{asmp:main} hold for some joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$, and $(G_{\mathrm{LC}},K_{\mathrm{LC}})$. Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] Assume further that \begin{equation} \label{eq:nonaffine-extra-asmp} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} Then for any $\xi\in(1/2,1)$, there exists a constant $\delta>0$ such that, for all sufficiently large $N$, \[ \mathfrak{M}^{\chi}_{N,\xi}\left(\gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\left(\eps_{N,\gamma}\,\eps_{N,\alpha}+\eps_{N,\gamma}^2+N^{-1/2}\right). \]

**Lean.** `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_general_main_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationLawMain.lean:427`

**Status.** proved in Lean, under 17 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Assume \ref{asmp:density-bounded}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, | `h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat)`<br>`h_nontrivial : Assumptions.CondSpaceNontrivial μ₁`<br>`h_convex : Assumptions.SliceClassConvex μ₂ μW M`<br>`h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`<br>`h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`<br>`h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`<br>`h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`<br>`h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`<br>`h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`<br>`h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`<br>`h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`<br>`h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`<br>`hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain`<br>`hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _)`<br>`hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ` |
| and \ref{asmp:main} hold for some joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$, | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true true` |
| and $(G_{\mathrm{LC}},K_{\mathrm{LC}})$. | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true true` |
| Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true true` |
| Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, | `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`<br>`h_floorConstant : 0 < cmin`<br>`Assumptions.MainToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad | `Assumptions.MainToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] | `Assumptions.MainToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| Assume further that | — (no Lean counterpart recorded) |
| \begin{equation} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} | `h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ γRaw αRaw true true` |
| Then for any $\xi\in(1/2,1)$, there exists a constant $\delta>0$ such that, for all sufficiently large $N$, | `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`<br>`h_quantile : 1 / 2 < ξ ∧ ξ < 1`<br>then `∃ δ : ℝ,`<br>then `0 < δ`<br>then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀` |
| \[ \mathfrak{M}^{\chi}_{N,\xi}\left(\gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\left(\eps_{N,\gamma}\,\eps_{N,\alpha}+\eps_{N,\gamma}^2+N^{-1/2}\right). \] | then `∃ C : ℝ,`<br>then `0 < C`<br>then `ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩ (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`, `ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ`, `νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `domain : Set (Z₁ × Z₂ → ℝ)`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W`, `γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `∀ εγ εα : ℕ → ℝ≥0`.

Lean assumes conditions that the paper's text does not state: `h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw`, `h_anchor : (Phat,Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`, `∀ hN : 0 < N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:131`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:88`)
- condition of the paper: Assume further that \begin{equation} \label{eq:nonaffine-extra-asmp} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} → `NonaffineExtraCurvature` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:137`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Theorem 7.1

**Statement.** \label{thm:ate} Let $c\in(0,\frac{1}{2})$ be some constant. Suppose that $\hat{P}$ satisfies: \begin{enumerate}[(1).] \item $c \leq \pi(x;\hat{P}), g(d,x;\hat{P}) \leq 1-c, \forall x\in\gX$, and \item The marginal density of $\hat{P}$ on $\gX$, which we denote by $\hat{p}_{\gX}(\cdot)$, satisfies $l_{\hat{P}}\leq \hat{p}_{\gX} (x)\leq u_{\hat{P}}, \forall x\in\gX$ for some constants $l_{\hat{P}},u_{\hat{P}}>0$, \end{enumerate} and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX}$ being the uniform distribution on $\gX$. Let $Z_1=X$, $Z_2=D\in\{0,1\}$ and $W=Y\in\{0,1\}$. Take $\gM$ to be the convex class of positive density slices on $\{0,1\}^2$ with the local bounds above, and set \[ \begin{aligned} \gamma(x,d;P)&=g(d,x;P),& \alpha(x,d;P)&=\frac{2d-1}{\pi(x;P)^d(1-\pi(x;P))^{1-d}},\\ m_1(o,h)&=h(x,1)-h(x,0),& \rho(o,\gamma)&=y-\gamma(x,d). \end{aligned} \] Then Assumptions~\ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold. The perturbations constructed in the appendix satisfy Assumption~\ref{asmp:main}, with both required mixed second derivatives nonzero. Since $\rho$ is affine in $\gamma$, we can deduce from Theorem \ref{thm:main-mixed-bias} that \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\big( \eps_{n,\gamma}\eps_{n,\alpha}+{1}/{\sqrt{n}}\big), \end{equation} where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \big\{ P\ll\mu : \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{n,\alpha} \big\}.$

**Lean.** `Papers.GeneralFunctional.SourceLocalModelDraft.SourceAtePinned` — `lean/Papers/GeneralFunctional/SourceLocalModelDraft.lean:121`

**Status.** proved in Lean, under 21 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $c\in(0,\frac{1}{2})$ be some constant. | `c lX uX ξ cmin : ℝ`<br>`hc : Assumptions.AteConstant c` |
| Suppose that $\hat{P}$ satisfies: | `Phat : ProbabilityMeasure ((S × Bool) × Bool)` |
| \begin{enumerate}[(1).] \item $c \leq \pi(x;\hat{P}), g(d,x;\hat{P}) \leq 1-c, \forall x\in\gX$, | `hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c` |
| and \item The marginal density of $\hat{P}$ on $\gX$, which we denote by $\hat{p}_{\gX}(\cdot)$, satisfies $l_{\hat{P}}\leq \hat{p}_{\gX} (x)\leq u_{\hat{P}}, \forall x\in\gX$ for some constants $l_{\hat{P}},u_{\hat{P}}>0$, \end{enumerate} | `c lX uX ξ cmin : ℝ`<br>`hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX` |
| and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX}$ being the uniform distribution on $\gX$. | `μX : Measure S`<br>`hnondeg : CompactUniformReferenceComponents.SourceAteSlicingNondegeneracy S μX` |
| Let $Z_1=X$, | `Phat : ProbabilityMeasure ((S × Bool) × Bool)` |
| $Z_2=D\in\{0,1\}$ | `Phat : ProbabilityMeasure ((S × Bool) × Bool)` |
| and $W=Y\in\{0,1\}$. | `Phat : ProbabilityMeasure ((S × Bool) × Bool)` |
| Take $\gM$ to be the convex class of positive density slices on $\{0,1\}^2$ with the local bounds above, | then `ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false` |
| and set \[ \begin{aligned} \gamma(x,d;P)&=g(d,x;P),& \alpha(x,d;P)&=\frac{2d-1}{\pi(x;P)^d(1-\pi(x;P))^{1-d}},\\ m_1(o,h)&=h(x,1)-h(x,0),& \rho(o,\gamma)&=y-\gamma(x,d). \end{aligned} \] | `let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)`<br>`let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)` |
| Then Assumptions~\ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold. | then `ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false` |
| The perturbations constructed in the appendix satisfy Assumption~\ref{asmp:main}, | then `ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false` |
| with both required mixed second derivatives nonzero. | then `ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false` |
| Since $\rho$ is affine in $\gamma$, we can deduce from Theorem \ref{thm:main-mixed-bias} that | — (no Lean counterpart recorded) |
| \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\big( \eps_{n,\gamma}\eps_{n,\alpha}+{1}/{\sqrt{n}}\big), \end{equation} | then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \big\{ P\ll\mu : \\|\gamma(Z;\hat{P})-\gamma(Z;P)\\|_{P,2} \leq \eps_{n,\gamma}, \\|\alpha(Z;\hat{P})-\alpha(Z;P)\\|_{P,2} \leq \eps_{n,\alpha} \big\}.$ | then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |

Lean also declares what the paper leaves implicit (the objects and their types): `K : ℕ`, `S : Set (Fin K → ℝ)`, `IsProbabilityMeasure μX`, `phat : (S × Bool) × Bool → ℝ`, `let l := lX * c ^ 2`, `let u := uX`, `let r := l / 2`, `let p := binaryPresentation μX Phat phat`, `let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)`, `let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)`, `let χ := Definitions.CsTargetFunctional armContrastMap γ`.

Lean assumes conditions that the paper's text does not state: `hp : RepresentsDensity (binaryReference μX) Phat phat`, `hξ : Assumptions.ExamplesQuantileLevel ξ`, `hfloor : 0 < cmin`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every feasible $P$ with $d_{\mu,\infty}(P,\hat P)\le r=l_{\hat p}/2$, use $0<l_{\hat p}/2\le p\le u_{\hat p}+r<\infty$, $\mu$-almost everywhere. → `Bk11` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:196`)
- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $(x,d)\in\gX\times\{0,1\}$, $c\leq\pi(x;\hat P)\leq1-c$ and $c\leq g(d,x;\hat P)\leq1-c$. → `Pin36` (`lean/Papers/GeneralFunctional/Helpers/ATEReadings.lean:41`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: \label{thm:ate} Let $c\in(0,\frac{1}{2})$ be some constant. → `AteConstant` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:131`)
- condition of the paper: $c \leq \pi(x;\hat{P}), g(d,x;\hat{P}) \leq 1-c, \forall x\in\gX$ → `AteAnchorOverlap` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:137`)
- condition of the paper: The marginal density of $\hat{P}$ on $\gX$, which we denote by $\hat{p}_{\gX}(\cdot)$, satisfies $l_{\hat{P}}\leq \hat{p}_{\gX} (x)\leq u_{\hat{P}}, \forall x\in\gX$ for some constants $l_{\hat{P}},u_{\hat{P}}>0$ → `AteAnchorMarginalBounds` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:145`)
- condition of the paper: and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX}$ being the uniform distribution on $\gX$. → `SourceAteSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/CompactUniformReferenceComponents.lean:46`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: Let $\mathcal H\subseteq L^2(P_Z)$ be a dense linear domain on which $m_1$ is defined; for derivative targets it consists of functions with the required weak derivatives. → `l2Domain` (`lean/Papers/GeneralFunctional/CertifiedLinearDomainComponents.lean:63`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.2

**Statement.** \label{thm:att} Let $c\in(0,\frac{1}{2})$ be a constant. Take the coupled model $Q=P(X\in\cdot\mid D=1)$ and an anchor satisfying $\hat Q=\hat P(X\in\cdot\mid D=1)$, with: \begin{enumerate}[(1).] \item $c\le \pi(x;\hat P)\le 1-c$ and $c\le g(d,x;\hat P)\le 1-c$ for all $x\in\gX$ and $d\in\{0,1\}$, where $\pi(x;P)=\E_P[D\mid X=x]$ and $g(d,x;P)=\E_P[Y\mid X=x,D=d]$; \item the $X$-marginal densities of $\hat P$ and $\hat Q$ satisfy $0<l\le \hat p_{\gX}(x)\le u<\infty$ and $0<l\le \hat q_{\gX}(x)\le u<\infty$ for all $x\in\gX$ for some constants $l,u$; and \item $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, where $\mu_{\gX}$ is the uniform distribution on $\gX$. \end{enumerate} Let $Z=X$, $W=(D,Y)$, define $m_1(z,h)=h(z)$ and $\rho(o,\gamma)=(1-d)(y-\gamma(x))$ for $o=(x,d,y)$. Let $\gamma(x;P)=\E_P[Y\mid X=x,D=0]$ and let \[ \alpha(x;P,Q):=\frac{\dd Q}{\dd P_X}(x)\cdot\frac{1}{1-\pi(x;P)}, \] where $P_X$ is the $X$-marginal of $P$. Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, and \ref{asmp:regularity} hold for the functional $\chi_{\att}$ in \eqref{eq:att-cs-functional}, and one can construct feasible perturbation pairs satisfying the invariance and non-degeneracy requirements of Assumption~\ref{asmp:main}. Moreover, $\rho$ is affine in $\gamma$ and $\chi_{\att}$ satisfies the mixed-bias property. Consequently, Theorem~\ref{thm:main-mixed-bias} implies that for any $\xi\in(1/2,1)$, \[ \mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right). \] In particular, the same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}, up to addition of the parametric term $N^{-1/2}$ coming from $\E_P[Y\mid D=1]$.

**Lean.** `Papers.GeneralFunctional.LateF4CausalRepair.SourceAttConditionalComplete` — `lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:4337`

**Status.** proved in Lean, under 19 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $c\in(0,\frac{1}{2})$ be a constant. | `c l u ξ cmin : ℝ`<br>`hc : Assumptions.AttConstant c` |
| Take the coupled model $Q=P(X\in\cdot\mid D=1)$ and an anchor satisfying $\hat Q=\hat P(X\in\cdot\mid D=1)$, | `Phat : ProbabilityMeasure (S × (Bool × Bool))`<br>`_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness`<br>`let model := coupledApplicationClass laws attTargetLaw`<br>`let model := coupledApplicationClass laws attTargetLaw` |
| with: \begin{enumerate}[(1).] \item $c\le \pi(x;\hat P)\le 1-c$ | `hoverlap : AttActualConditionalVersions Phat c` |
| and $c\le g(d,x;\hat P)\le 1-c$ for all $x\in\gX$ | `hoverlap : AttActualConditionalVersions Phat c` |
| and $d\in\{0,1\}$, | `hoverlap : AttActualConditionalVersions Phat c` |
| where $\pi(x;P)=\E_P[D\mid X=x]$ | `hoverlap : AttActualConditionalVersions Phat c` |
| and $g(d,x;P)=\E_P[Y\mid X=x,D=d]$; | `hoverlap : AttActualConditionalVersions Phat c` |
| \item the $X$-marginal densities of $\hat P$ and $\hat Q$ satisfy $0<l\le \hat p_{\gX}(x)\le u<\infty$ | `hb : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1, (o.1.2, o.2))) qWitness l u` |
| and $0<l\le \hat q_{\gX}(x)\le u<\infty$ for all $x\in\gX$ for some constants $l,u$; | `c l u ξ cmin : ℝ`<br>`qWitness : S → ℝ`<br>`_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness`<br>`hb : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1, (o.1.2, o.2))) qWitness l u` |
| and \item $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, | `hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX` |
| where $\mu_{\gX}$ is the uniform distribution on $\gX$. \end{enumerate} | `μX : Measure S`<br>`hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX` |
| Let $Z=X$, $W=(D,Y)$, define $m_1(z,h)=h(z)$ | then `ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false` |
| and $\rho(o,\gamma)=(1-d)(y-\gamma(x))$ for $o=(x,d,y)$. | then `ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false` |
| Let $\gamma(x;P)=\E_P[Y\mid X=x,D=0]$ and let | `let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))`<br>`let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))` |
| \[ \alpha(x;P,Q):=\frac{\dd Q}{\dd P_X}(x)\cdot\frac{1}{1-\pi(x;P)}, \] | `let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))`<br>`let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))` |
| where $P_X$ is the $X$-marginal of $P$. | `let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))`<br>`let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))` |
| Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, | then `ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false` |
| and \ref{asmp:regularity} hold for the functional $\chi_{\att}$ in \eqref{eq:att-cs-functional}, | then `ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false` |
| and one can construct feasible perturbation pairs satisfying the invariance and non-degeneracy requirements of Assumption~\ref{asmp:main}. | then `ApplicationFramework μX absentReference (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l * c ^ 2 / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (attTargetLaw Phat)) plift qlift attGammaSlice attAlphaSlice (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1) * ((if o.2.2 then 1 else 0) - a)) χlift false` |
| Moreover, $\rho$ is affine in $\gamma$ and $\chi_{\att}$ satisfies the mixed-bias property. | — (no Lean counterpart recorded) |
| Consequently, Theorem~\ref{thm:main-mixed-bias} implies that for any $\xi\in(1/2,1)$, | `c l u ξ cmin : ℝ`<br>`hξ : Assumptions.ExamplesQuantileLevel ξ` |
| \[ \mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right) ~=~ \Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right). \] | then `ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false`<br>then `ConcreteLowerRate χ γ α model Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| In particular, the same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}, up to addition of the parametric term $N^{-1/2}$ coming from $\E_P[Y\mid D=1]$. | then `ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false`<br>then `ConcreteLowerRate θ γ α model Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |

Lean also declares what the paper leaves implicit (the objects and their types): `K : ℕ`, `S : Set (Fin K → ℝ)`, `IsProbabilityMeasure μX`, `phat : S × (Bool × Bool) → ℝ`, `r : ℝ`, `∀ r' lo hi : ℝ`, `let μ := μX.prod (Measure.count : Measure (Bool × Bool))`, `let p := anchoredApplicationDensity μ (fun _ => True) Phat pNice`, `let q := applicationDensity μX (fun _ => True)`, `let laws := applicationLawClass μ (fun _ => True) pNice r (l * c ^ 2 / 2) (2 * u)`, `let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)`, `let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) => (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂ (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ • (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) - χ P (attTargetLaw P)`, `let plift := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat pNice`, `let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)`, `let mlift := absentModel laws attTargetLaw`, `let χlift := fun P Q => Definitions.CsTargetFunctional (fun z h => h z) (fun R => Definitions.selectedGamma attGammaSlice (plift R)) P Q`, `let μ := μX.prod (Measure.count : Measure (Bool × Bool))`, `let p := anchoredApplicationDensity μ (fun _ => True) Phat phat`, `let q := applicationDensity μX (fun _ => True)`, `let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)`, `let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)`, `let θ := fun (P : ProbabilityMeasure (S × (Bool × Bool))) (_Q : ProbabilityMeasure S) => (∫ o, (if o.2.2 then (1 : ℝ) else 0) ∂ (((P : Measure (S × (Bool × Bool))) {o | o.2.1 = true})⁻¹ • (P : Measure (S × (Bool × Bool))).restrict {o | o.2.1 = true})) - χ P (attTargetLaw P)`.

Lean assumes conditions that the paper's text does not state: `hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat`, `hfloor : 0 < cmin`, `hr : 0 < r`.

Lean concludes what the paper's text does not state: `∃ pNice : S × (Bool × Bool) → ℝ,`, `RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat pNice`, `pNice =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] phat`, `applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) pNice r' lo hi = applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat r' lo hi`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: \label{thm:att} Let $c\in(0,\frac{1}{2})$ be a constant. → `AttConstant` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:28`)
- definition of the paper: Take the coupled model $Q=P(X\in\cdot\mid D=1)$ and an anchor satisfying $\hat Q=\hat P(X\in\cdot\mid D=1)$ → `Definitions.AttCoupledModel` (`lean/Papers/GeneralFunctional/Helpers/ExampleTargets.lean:86`)
- condition of the paper: $c\le \pi(x;\hat P)\le 1-c$ and $c\le g(d,x;\hat P)\le 1-c$ for all $x\in\gX$ and $d\in\{0,1\}$ → `AttActualConditionalVersions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:4182`)
- condition of the paper: the $X$-marginal densities of $\hat P$ and $\hat Q$ satisfy $0<l\le \hat p_{\gX}(x)\le u<\infty$ and $0<l\le \hat q_{\gX}(x)\le u<\infty$ for all $x\in\gX$ for some constants $l,u$ → `AttAnchorMarginalBounds` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:38`)
- condition of the paper: \item $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, where $\mu_{\gX}$ is the uniform distribution on $\gX$. → `SourceAttSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/CompactUniformReferenceComponents.lean:52`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: \begin{equation} \label{eq:att-id} \theta_{\att}(P_0) ~=~ \E_{P_0}[Y\mid D=1]-\E_{P_0}\!\left[g_0(X)\mid D=1\right], \qquad g_0(x):=\E_{P_0}[Y\mid X=x,D=0]. \end{equation} → `sourceAttTargetOnCandidate` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:1014`)
- definition of the paper: \begin{equation} \label{eq:att-cs-functional} \chi_{\att}(P,Q):=\E_{X\sim Q}\!\left[\gamma(X;P)\right], \end{equation} → `sourceAttFunctionalOnSupportedPair` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:1267`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.3

**Statement.** \label{thm:wad} Fix $C_d>0$ and suppose that the density $\hat{p}=\dd\hat{P}/\dd\mu$ satisfies: \begin{enumerate}[(1).] \item For all $x\in\gX, y\in\gY$, $\hat{p}(x,d,y)$ is continuously differentiable in $d$ on $[0,1]$ with derivative uniformly bounded by $C_d$, and \item There exists constants $l_{\hat{p}}, u_{\hat{p}}>0$ such that $l_{\hat{p}} \leq \hat{p}(x,d,y) \leq u_{\hat{p}}$ holds for all $(x,d,y)\in\gX\times\gD\times\gY$ except from a $\mu$-null subset, \end{enumerate} and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}. Let $Z_1=X\in\gX, Z_2=D\in\gD=[0,1], W=Y\in\gY=\{0,1\}$, $\gM$ be the set of all functions $h:\gD\times\gY\mapsto\R_{\geq 0}$ such that $h(d,y)$ is continuously differentiable in $d$ satisfying $|{\partial h}/{\partial d}|\leq 2C_d$. For all $\gM$-feasible distribution, we define $\gamma(z;P)=g(x,d;P)$ for $z=(x,d)$, \[ m_1(o,h)=\int_0^1 s(u)h(x,u)\omega(u)\dd u,\quad \rho(o,\gamma)=y-\gamma(x,d), \] and \[ \alpha(z;P)=-\frac{\omega'(d)}{p(d\mid x)}=\frac{s(d)\omega(d)}{p(d\mid x)}. \] Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exists perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and that $\chi''_{\wad}(\hat{P})[G_0,G_1], \chi''_{\wad}[H_0,H_1]\neq 0$. Hence we can deduce from Theorem \ref{thm:main-mixed-bias} that \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\big( \eps_{n,\gamma}\eps_{n,\alpha}+{1}/{\sqrt{n}}\big), \end{equation} where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})= \Big\{ P\ll\mu : \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{n,\alpha}$, and $\sup_{o=(x,d,y)\in\gO}\big|{\partial p(x,d,y)}/{\partial d}\Big| \leq 2C_d \big\}.$

**Lean.** `Papers.GeneralFunctional.SourceApplicationBindingsDraft.WadPinnedWithLocalAndGlobalRates` — `lean/Papers/GeneralFunctional/SourceApplicationBindingsDraft.lean:63`

**Status.** proved in Lean, under 22 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $C_d>0$ and suppose that the density $\hat{p}=\dd\hat{P}/\dd\mu$ satisfies: | `Phat : ProbabilityMeasure ((X × ℝ) × Bool)`<br>`phat : (X × ℝ) × Bool → ℝ`<br>`hp : RepresentsDensity (continuousReference μX) Phat phat`<br>`l u Cd ξ cmin : ℝ`<br>`hd : Assumptions.WadAnchorDensityDerivative phat Cd` |
| \begin{enumerate}[(1).] \item For all $x\in\gX, y\in\gY$, $\hat{p}(x,d,y)$ is continuously differentiable in $d$ on $[0,1]$ with derivative uniformly bounded by $C_d$, | `hd : Assumptions.WadAnchorDensityDerivative phat Cd` |
| and \item There exists constants $l_{\hat{p}}, u_{\hat{p}}>0$ such that $l_{\hat{p}} \leq \hat{p}(x,d,y) \leq u_{\hat{p}}$ holds for all $(x,d,y)\in\gX\times\gD\times\gY$ except from a $\mu$-null subset, \end{enumerate} | `l u Cd ξ cmin : ℝ`<br>`hb : Assumptions.WadAnchorDensityBounds μX phat l u` |
| and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}. | `μX : Measure X`<br>`hnondeg : Assumptions.WadSlicingNondegeneracy μX` |
| Let $Z_1=X\in\gX, Z_2=D\in\gD=[0,1], W=Y\in\gY=\{0,1\}$, $\gM$ be the set of all functions $h:\gD\times\gY\mapsto\R_{\geq 0}$ such that $h(d,y)$ is continuously differentiable in $d$ satisfying $\|{\partial h}/{\partial d}\|\leq 2C_d$. | `X : Type*`<br>then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false` |
| For all $\gM$-feasible distribution, we define $\gamma(z;P)=g(x,d;P)$ for $z=(x,d)$, | `let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)` |
| \[ m_1(o,h)=\int_0^1 s(u)h(x,u)\omega(u)\dd u,\quad | `ω : ℝ → ℝ`<br>then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false` |
| \rho(o,\gamma)=y-\gamma(x,d), \] | then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false` |
| and \[ \alpha(z;P)=-\frac{\omega'(d)}{p(d\mid x)}=\frac{s(d)\omega(d)}{p(d\mid x)}. \] | `let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)` |
| Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exists perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and that $\chi''_{\wad}(\hat{P})[G_0,G_1], \chi''_{\wad}[H_0,H_1]\neq 0$. | then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false` |
| Hence we can deduce from Theorem \ref{thm:main-mixed-bias} that | — (no Lean counterpart recorded) |
| \begin{equation} \notag \mathfrak{M}_{n,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\big( \eps_{n,\gamma}\eps_{n,\alpha}+{1}/{\sqrt{n}}\big), \end{equation} | `l u Cd ξ cmin : ℝ`<br>then `ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})= \Big\{ P\ll\mu : \\|\gamma(Z;\hat{P})-\gamma(Z;P)\\|_{P,2} \leq \eps_{n,\gamma}, \\|\alpha(Z;\hat{P})-\alpha(Z;P)\\|_{P,2} \leq \eps_{n,\alpha}$, | then `ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| and $\sup_{o=(x,d,y)\in\gO}\big\|{\partial p(x,d,y)}/{\partial d}\Big\| \leq 2C_d \big\}.$ | then `ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace X`, `IsProbabilityMeasure μX`, `let r := l / 2`, `let pFramework := WadPresentationProposal.presentation μX l u Cd Phat phat`, `let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat`, `let q := applicationDensity (μX.prod intervalReference) (fun _ => True)`, `let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u)`, `let smooth := {P ∈ laws | ∀ᵐ x ∂μX, (fun dy => pFramework P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}`, `let model := noShiftLocalModel smooth`, `let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω`.

Lean assumes conditions that the paper's text does not state: `hω : WadWeight ω`, `hξ : Assumptions.ExamplesQuantileLevel ξ`, `hfloor : 0 < cmin`.

Lean concludes what the paper's text does not state: `0 < r`, `r ≤ l / 2`, `ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.compatibleC1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false`, `ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false`, `ConcreteLowerRate χ γ α (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ WadC1RateComponents.compatibleC1Laws μX Cd}) Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: Choose the existential regularity constant $L_1$ sufficiently large that $L_1\ge l_{\hat p}^{-1}+\|\omega'\|_\infty\big\{2l_{\hat p}^{-1}+4(u_{\hat p}+r)l_{\hat p}^{-2}\big\}$, where $r=l_{\hat p}/2$. → `Bk12` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:204`)
- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The fixed positive derivative budgets have uniform strict slack: $\sup_{(x,d,y)\in\gX\times[0,1]\times\{0,1\}}|\partial_d\hat p(x,d,y)|<C_d$ in WAD, and $\max\{\|\partial_{x_1}\hat p\|_\infty/C_{X,1},\|\partial_y\hat p\|_\infty/C_{Y,1},\|\partial_y^2\hat p\|_\infty/C_{Y,2}\}<1$ in EQD, with the latter norms taken with respect to $\mu$. → `SourcePin43` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:43`)
- reading: $\chi_{\wad}(P)=\E_P[\int_0^1\omega(u)\partial_u g(X,u;P)\,\dd u]$, where the inner integral is with respect to Lebesgue measure and the outer expectation uses the $X$-marginal of $P$. → `Pin46` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:49`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: For all $x\in\gX, y\in\gY$, $\hat{p}(x,d,y)$ is continuously differentiable in $d$ on $[0,1]$ with derivative uniformly bounded by $C_d$ → `WadAnchorDensityDerivative` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:48`)
- condition of the paper: There exists constants $l_{\hat{p}}, u_{\hat{p}}>0$ such that $l_{\hat{p}} \leq \hat{p}(x,d,y) \leq u_{\hat{p}}$ holds for all $(x,d,y)\in\gX\times\gD\times\gY$ except from a $\mu$-null subset → `WadAnchorDensityBounds` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:54`)
- condition of the paper: and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}. → `WadSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:60`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: Suppose that $g$ is $\gC^1$ in $d$, then we are interested in estimating \begin{equation} \chi_{\wad}(P) = \E_P\bigg[ \int \omega(u)\frac{\partial g(X,u;P)}{\partial u} \dd u \bigg], \end{equation} where $\omega\in C^1([0,1])$ is a known probability density function with $\omega(0)=\omega(1)=0$. → `Definitions.WadTarget` (`lean/Papers/GeneralFunctional/Helpers/ExampleTargets.lean:174`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- condition of the paper: Derivative budgets are fixed positive upper bounds, chosen with strict slack at the anchor. → `SourceExamplesDerivativeSlack` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:24`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.4

**Statement.** \label{thm:ape} Let $Z_1=X$, $Z_2=D$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the convex class of positive density slices on $\gD\times\gY$ with the local bounds above. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$), define \[ \begin{aligned} \gamma(z;P) &= g(x,d;P),\\ \alpha(z;P) &= \frac{p_{\tau}(d\mid x)}{p(d\mid x)}-1,\\ m_1(o,h) &= h\{x,\tau(d)\}-h(x,d),\\ \rho(o,\gamma) &= y-\gamma(x,d), \end{aligned} \] where $p(d\mid x)=p(x,d,\cdot)/p(x,\cdot,\cdot)$ is the conditional density of $D$ given $X=x$ and $p_{\tau}(\cdot\mid x)$ is the conditional density of $\tau(D)$ given $X=x$ (equivalently, $p_{\tau}(d\mid x)=p\{x,\tau^{-1}(d),\cdot\}/\{|\tau'|\{\tau^{-1}(d)\}p(x,\cdot,\cdot)\}$). Assume $\hat p$ is bounded above and away from zero, $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, $\tau$ is not the identity, and $\|\alpha(\cdot;\hat P)\|_{\hat P_Z,2}>0$. Then Theorem \ref{thm:main-mixed-bias} implies that \[ \mathfrak M_{n,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha}))\gtrsim \eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}, \] where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \{ P\ll\mu : \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{n,\alpha}\}.$

**Lean.** `Papers.GeneralFunctional.SourceApplicationBindingsDraft.ApePinnedFromExistentialBounds` — `lean/Papers/GeneralFunctional/SourceApplicationBindingsDraft.lean:27`

**Status.** proved in Lean, under 22 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $Z_1=X$, | `X : Type*`<br>then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model Phat (trainingMarginal Phat) (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false` |
| $Z_2=D$, | then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model Phat (trainingMarginal Phat) (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false` |
| $W=Y\in\gY=\{0,1\}$, | then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model Phat (trainingMarginal Phat) (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false` |
| and let $\gM$ be the convex class of positive density slices on $\gD\times\gY$ with the local bounds above. | `let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)`<br>then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model Phat (trainingMarginal Phat) (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false` |
| For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$), define | `μX : Measure X`<br>`hp : RepresentsDensity (continuousReference μX) Phat phat` |
| \[ \begin{aligned} \gamma(z;P) &= g(x,d;P),\\ \alpha(z;P) &= \frac{p_{\tau}(d\mid x)}{p(d\mid x)}-1,\\ m_1(o,h) &= h\{x,\tau(d)\}-h(x,d),\\ \rho(o,\gamma) &= y-\gamma(x,d), \end{aligned} \] | `let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)`<br>`let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)`<br>then `ApplicationFramework μX intervalReference (Measure.count : Measure Bool) (continuousSliceClass l u) model Phat (trainingMarginal Phat) (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false` |
| where $p(d\mid x)=p(x,d,\cdot)/p(x,\cdot,\cdot)$ is the conditional density of $D$ given $X=x$ and $p_{\tau}(\cdot\mid x)$ is the conditional density of $\tau(D)$ given $X=x$ (equivalently, $p_{\tau}(d\mid x)=p\{x,\tau^{-1}(d),\cdot\}/\{\|\tau'\|\{\tau^{-1}(d)\}p(x,\cdot,\cdot)\}$). | `let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)` |
| Assume $\hat p$ is bounded above and away from zero, $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, $\tau$ is not the identity, | `Phat : ProbabilityMeasure ((X × ℝ) × Bool)`<br>`phat : (X × ℝ) × Bool → ℝ`<br>`τ : ℝ → ℝ`<br>`hbound : ExampleWitnessComponents.ApeAnchorBoundsExist μX phat`<br>`hnondeg : Assumptions.ApeSlicingNondegeneracy μX`<br>`hnotid : Assumptions.ApePolicyNonidentity τ`<br>then `∃ l u : ℝ,`<br>then `Assumptions.ApeAnchorBounded μX phat l u` |
| and $\\|\alpha(\cdot;\hat P)\\|_{\hat P_Z,2}>0$. | `hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ)` |
| Then Theorem \ref{thm:main-mixed-bias} implies that | — (no Lean counterpart recorded) |
| \[ \mathfrak M_{n,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha}))\gtrsim \eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}, \] | `τlower τupper ξ cmin : ℝ`<br>then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \{ P\ll\mu : \\|\gamma(Z;\hat{P})-\gamma(Z;P)\\|_{P,2} \leq \eps_{n,\gamma}, \\|\alpha(Z;\hat{P})-\alpha(Z;P)\\|_{P,2} \leq \eps_{n,\alpha}\}.$ | then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace X`, `IsProbabilityMeasure μX`, `let r := l / 2`, `let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat`, `let q := applicationDensity (μX.prod intervalReference) (fun _ => True)`, `let model := noShiftLocalModel laws`, `let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ`, `∀ d ∈ Set.Icc (0 : ℝ) 1`.

Lean assumes conditions that the paper's text does not state: `hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper`, `hξ : Assumptions.ExamplesQuantileLevel ξ`, `hfloor : 0 < cmin`.

Lean concludes what the paper's text does not state: `0 < r`, `r ≤ l / 2`, `τ (policyInverse τ d) = d`, `policyInverse τ (τ d) = d`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every feasible $P$ with $d_{\mu,\infty}(P,\hat P)\le r=l_{\hat P}/2$, use $0<l_{\hat P}/2\le p\le u_{\hat P}+r<\infty$, $\mu$-almost everywhere. → `Bk13` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:213`)
- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: There exist constants $0<b_0\le b_1<\infty$ such that $b_0\le\hat p(o)\le b_1$ for $\mu$-almost every $o\in\gO$. → `ApeAnchorBoundsExist` (`lean/Papers/GeneralFunctional/ExampleWitnessComponents.lean:79`)
- reading: For each candidate law $P$, $\chi_{\ape}(P)=\E_P\big[g\{X,\tau(D);P\}-g(X,D;P)\big]$, with $\tau$ fixed. → `Pin47` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:54`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: Assume $\hat p$ is bounded above and away from zero → `ApeAnchorBounded` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:65`)
- condition of the paper: $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial} → `ApeSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:71`)
- condition of the paper: $\tau$ is not the identity → `ApePolicyNonidentity` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:76`)
- condition of the paper: $\|\alpha(\cdot;\hat P)\|_{\hat P_Z,2}>0$ → `ApeAlphaNonzero` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:81`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: We consider the average policy effect as in \citet{stock1989nonparametric}: \[ \chi_{\ape}(P)=\E\big[g\{X,\tau(D);P\}-g(X,D;P)\big], \] where $\tau:[0,1]\to[0,1]$ is a known counterfactual transformation. → `Definitions.ApeTarget` (`lean/Papers/GeneralFunctional/Helpers/ExampleTargets.lean:186`)
- condition of the paper: Throughout this example we assume that $\tau$ is a $C^1$-bijection of $[0,1]$ onto itself and that there exist constants $0<\underline\tau\le \overline\tau<\infty$ such that \[ \underline\tau\le |\tau'(d)|\le \overline\tau,\qquad \forall d\in[0,1], \] → `ApePolicyRegularity` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:89`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: Let $\mathcal H\subseteq L^2(P_Z)$ be a dense linear domain on which $m_1$ is defined; for derivative targets it consists of functions with the required weak derivatives. → `l2Domain` (`lean/Papers/GeneralFunctional/CertifiedLinearDomainComponents.lean:63`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.5

**Statement.** \label{thm:plm-numerator} Let $K\ge1$ and $\xi\in(1/2,1)$. Assume that $\hat P\in\mathcal P_{\mathrm{PLM}}$ satisfies: \begin{enumerate}[(1).] \item (\emph{Overlap}) there exists $c\in(0,1/2)$ such that $c\le g(x;\hat P),q(x;\hat P)\le 1-c$ for all $x\in\gX$; \item (\emph{Bounded density}) $\hat P$ satisfies Assumption~\ref{asmp:density-bounded}. \end{enumerate} Then \begin{equation}\label{eq:plm-num-lb} \mathfrak{M}_{n,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{n,g},\eps_{n,q})\Big) = \Omega\Big(\eps_{n,g}\eps_{n,q}+\frac{1}{\sqrt n}\Big), \end{equation} for all sufficiently large $n$ and all $0<\eps_{n,g},\eps_{n,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; no parametric lower floor is needed for these radii.

**Lean.** `Papers.GeneralFunctional.PlmNumerator` — `lean/Papers/GeneralFunctional/T12.lean:51`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $K\ge1$ | `K : ℕ`<br>`hpar : Assumptions.PlmDimensionQuantile K ξ` |
| and $\xi\in(1/2,1)$. | `c l u ξ : ℝ`<br>`hpar : Assumptions.PlmDimensionQuantile K ξ` |
| Assume that $\hat P\in\mathcal P_{\mathrm{PLM}}$ satisfies: | `hU : (PX : Measure _) = ateCubeReference K`<br>`Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)`<br>`hplm : PlmLawCondition PX Phat` |
| \begin{enumerate}[(1).] \item (\emph{Overlap}) there exists $c\in(0,1/2)$ such that $c\le g(x;\hat P),q(x;\hat P)\le 1-c$ for all $x\in\gX$; | `c l u ξ : ℝ`<br>`g q : AteCube K → ℝ`<br>`0 < c`<br>`c < 1/2`<br>`∀ x`<br>`c ≤ g x`<br>`g x ≤ 1-c`<br>`c ≤ q x`<br>`q x ≤ 1-c` |
| \item (\emph{Bounded density}) $\hat P$ satisfies Assumption~\ref{asmp:density-bounded}. \end{enumerate} | `phat : (AteCube K × Bool) × Bool → ℝ`<br>`hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat`<br>`c l u ξ : ℝ`<br>`0 < l`<br>`l ≤ u`<br>`∀ᵐ o ∂binaryReference (PX : Measure _),`<br>`l ≤ phat o`<br>`phat o ≤ u` |
| Then \begin{equation} \mathfrak{M}_{n,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{n,g},\eps_{n,q})\Big) = \Omega\Big(\eps_{n,g}\eps_{n,q}+\frac{1}{\sqrt n}\Big), \end{equation} | then `∃ r ε₀ C : ℝ,`<br>then `0 < C`<br>then `ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt n)⁻¹)) ≤ singleSampleQuantileRisk (Definitions.PlmEccTarget PX) n ξ (plmNeighborhoodClass PX Phat εg εq ∩ applicationLawClass (binaryReference (PX : Measure _)) (fun _ => True) phat r (l / 2) (2 * u))` |
| for all sufficiently large $n$ and all $0<\eps_{n,g},\eps_{n,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; | then `∃ r ε₀ C : ℝ,`<br>then `0 < ε₀`<br>then `∃ n₀ : ℕ,`<br>`∀ n ≥ n₀`<br>`∀ εg εq : ℝ≥0`<br>`0 < εg`<br>`0 < εq`<br>`(εg : ℝ) ≤ ε₀`<br>`(εq : ℝ) ≤ ε₀` |
| no parametric lower floor is needed for these radii. | `∀ εg εq : ℝ≥0` |

Lean also declares what the paper leaves implicit (the objects and their types): `PX : ProbabilityMeasure (AteCube K)`.

Lean assumes conditions that the paper's text does not state: `hg : g =ᵐ[(PX : Measure (AteCube K))] plmG PX Phat`, `hq : q =ᵐ[(PX : Measure (AteCube K))] plmQ PX Phat`, `0 < n`.

Lean concludes what the paper's text does not state: `0 < r`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: Equation~\eqref{eq:plm-model} is imposed separately under each candidate law $P$: there exist a real constant $\theta_0$ and a function $f_0$ satisfying the displayed equations $P$-almost surely, and these objects may vary with $P$. → `NewPin68` (`lean/Papers/GeneralFunctional/Helpers/PLMModel.lean:98`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: \label{thm:plm-numerator} Let $K\ge1$ and $\xi\in(1/2,1)$. → `PlmDimensionQuantile` (`lean/Papers/GeneralFunctional/Helpers/PLMModel.lean:104`)
- condition of the paper: there exists $c\in(0,1/2)$ such that $c\le g(x;\hat P),q(x;\hat P)\le 1-c$ for all $x\in\gX$ → `PlmBoundedMeanVersions` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:37`)
- definition of the paper: \begin{equation}\label{eq:plm-model} Y=\theta_0 T+f_0(X)+\varepsilon, \qquad \mathbb E[\varepsilon\mid X,T]=0, \qquad X\in\gX=[0,1]^K,\ T\in\{0,1\},\ Y\in\{0,1\}. \end{equation} → `PlmModel` (`lean/Papers/GeneralFunctional/Helpers/PLMModel.lean:58`)
- definition of the paper: \begin{equation}\label{eq:ecc-plm-num} \chi_{\ecc}(P)=\mathbb E_P\Big[\mathrm{Cov}(T,Y\mid X)\Big] =\mathbb E_P\Big[(T-g(X;P))(Y-q(X;P))\Big]. \end{equation} → `PlmEccTargetOnSourceDomain` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:81`)
- definition of the paper: For radii $\eps_{n,g},\eps_{n,q}>0$, define the PLM-restricted anchored neighborhood \[ \gM_{\mathrm{PLM}}(\hat P;\eps_{n,g},\eps_{n,q}) := \Big\{P\in\mathcal P_{\mathrm{PLM}}:\ \|g(X;P)-g(X;\hat P)\|_{P,2}\le \eps_{n,g},\ \|q(X;P)-q(X;\hat P)\|_{P,2}\le \eps_{n,q}\Big\}, \] where $\mathcal P_{\mathrm{PLM}}$ denotes the set of all distributions satisfying \eqref{eq:plm-model} with $X\sim\mathrm{Unif}([0,1]^K)$. → `PlmNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PLMModel.lean:85`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Every displayed $\Omega$ lower bound in this examples section is asserted for all sufficiently large positive integers $n$. This convention applies also to the expected conditional covariance result under the partial linear restriction; no parametric lower floor on its nuisance-error radii is assumed. → `SourcePinOwner2` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:48`)

## Theorem 7.6

**Statement.** \label{thm:ds} Let $Z_1=X$, $Z_2=\varnothing$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the set of all functions from $\gY$ to $\R_+$. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu_{\gX}\otimes\mu_{\{0,1\}}$), define \[ \gamma(x;P)=\frac{p(x,1)}{p(x,\cdot)},\qquad \alpha(x;P)=\frac{f_2(x)-f_1(x)}{f(x)} \] and \[ m_1(o,h)=\int_{\gX}h(x)\{f_2(x)-f_1(x)\}\,\dd\mu_{\gX}(x),\qquad \rho(o,\gamma)=y-\gamma(x), \] where $p(x,\cdot)=p(x,0)+p(x,1)$ and $f(x)=p(x,\cdot)$ is the marginal density of $X$ under $P$. Assume that $|f_1(x)|,|f_2(x)|\le C_F$ for all $x$ and let $\hat P$ satisfy Assumption \ref{asmp:density-bounded}. Assume $F_1\ne F_2$ and $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}. Then Theorem \ref{thm:main-mixed-bias} implies that \[ \mathfrak M_{n,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha}))\gtrsim \eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}, \] where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \Big\{ P\ll\mu : \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{n,\alpha} \Big\}.$

**Lean.** `Papers.GeneralFunctional.Ds` — `lean/Papers/GeneralFunctional/T13.lean:29`

**Status.** proved in Lean, under 20 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $Z_1=X$, | `X : Type*` |
| $Z_2=\varnothing$, | `let plift := absentPresentation μX (Measure.count : Measure Bool) (fun _ => True) Phat phat`<br>`let mlift := absentModel laws trainingMarginal` |
| $W=Y\in\gY=\{0,1\}$, | `Phat : ProbabilityMeasure (X × Bool)` |
| and let $\gM$ be the set of all functions from $\gY$ to $\R_+$. | — (no Lean counterpart recorded) |
| For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu_{\gX}\otimes\mu_{\{0,1\}}$), define | `μX : Measure X`<br>`let μ := μX.prod (Measure.count : Measure Bool)` |
| \[ \gamma(x;P)=\frac{p(x,1)}{p(x,\cdot)},\qquad | `let γ := fun P => binaryMean (p P)` |
| \alpha(x;P)=\frac{f_2(x)-f_1(x)}{f(x)} \] | `let α := fun P (_Q : ProbabilityMeasure X) x => (f₂ x - f₁ x) / (p P (x, false) + p P (x, true))` |
| and \[ m_1(o,h)=\int_{\gX}h(x)\{f_2(x)-f_1(x)\}\,\dd\mu_{\gX}(x),\qquad | then `ApplicationFramework μX absentReference (Measure.count : Measure Bool) {h | ∀ o, l / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (trainingMarginal Phat)) plift qlift dsGammaSlice (dsAlphaSlice f₁ f₂) (fun _ h => ∫ x, h (x, PUnit.unit) * (f₂ x - f₁ x) ∂μX) (fun o a => (if o.2 then 1 else 0) - a) χlift false (l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3)` |
| \rho(o,\gamma)=y-\gamma(x), \] | then `ApplicationFramework μX absentReference (Measure.count : Measure Bool) {h | ∀ o, l / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (trainingMarginal Phat)) plift qlift dsGammaSlice (dsAlphaSlice f₁ f₂) (fun _ h => ∫ x, h (x, PUnit.unit) * (f₂ x - f₁ x) ∂μX) (fun o a => (if o.2 then 1 else 0) - a) χlift false (l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3)` |
| where $p(x,\cdot)=p(x,0)+p(x,1)$ | `let γ := fun P => binaryMean (p P)`<br>`let α := fun P (_Q : ProbabilityMeasure X) x => (f₂ x - f₁ x) / (p P (x, false) + p P (x, true))` |
| and $f(x)=p(x,\cdot)$ is the marginal density of $X$ under $P$. | `let α := fun P (_Q : ProbabilityMeasure X) x => (f₂ x - f₁ x) / (p P (x, false) + p P (x, true))` |
| Assume that $\|f_1(x)\|,\|f_2(x)\|\le C_F$ for all $x$ and let $\hat P$ satisfy Assumption \ref{asmp:density-bounded}. | `Phat : ProbabilityMeasure (X × Bool)`<br>`phat : X × Bool → ℝ`<br>`hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat`<br>`f₁ f₂ : X → ℝ`<br>`0 < l`<br>`l ≤ u`<br>`∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),`<br>`l ≤ phat o`<br>`phat o ≤ u`<br>`hknown : Assumptions.DsKnownDensitiesBounded f₁ f₂ CF` |
| Assume $F_1\ne F_2$ and $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}. | `hdistinct : Assumptions.DsDistributionsDistinct F₁ F₂`<br>`hnondeg : Assumptions.DsSlicingNondegeneracy μX` |
| Then Theorem \ref{thm:main-mixed-bias} implies that | then `ApplicationFramework μX absentReference (Measure.count : Measure Bool) {h | ∀ o, l / 2 ≤ h o ∧ h o ≤ 2 * u} mlift (liftAbsentLaw Phat) (liftAbsentTarget (trainingMarginal Phat)) plift qlift dsGammaSlice (dsAlphaSlice f₁ f₂) (fun _ h => ∫ x, h (x, PUnit.unit) * (f₂ x - f₁ x) ∂μX) (fun o a => (if o.2 then 1 else 0) - a) χlift false (l⁻¹ + 4 * l⁻¹ ^ 2 + 2 * CF * l⁻¹ ^ 2 + 8 * CF * l⁻¹ ^ 3)` |
| \[ \mathfrak M_{n,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha}))\gtrsim \eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}, \] | then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |
| where by definition, we have $\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \Big\{ P\ll\mu : \\|\gamma(Z;\hat{P})-\gamma(Z;P)\\|_{P,2} \leq \eps_{n,\gamma}, \\|\alpha(Z;\hat{P})-\alpha(Z;P)\\|_{P,2} \leq \eps_{n,\alpha} \Big\}.$ | then `ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace X`, `IsProbabilityMeasure μX`, `F₁ F₂ : ProbabilityMeasure X`, `l u CF ξ cmin : ℝ`, `let p := anchoredApplicationDensity μ (fun _ => True) Phat phat`, `let laws := applicationLawClass μ (fun _ => True) phat r (l / 2) (2 * u)`, `let model := noShiftLocalModel laws`, `let χ := fun P (_Q : ProbabilityMeasure X) => Definitions.DsTarget μX P F₁ F₂`, `let qlift := applicationDensity (μX.prod absentReference) (fun _ => True)`, `let χlift := fun P (_Q : ProbabilityMeasure (X × PUnit)) => Definitions.DsTarget μX (dropAbsentLaw P) F₁ F₂`.

Lean assumes conditions that the paper's text does not state: `hf₁ : RepresentsDensity μX F₁ f₁`, `hf₂ : RepresentsDensity μX F₂ f₂`, `hξ : Assumptions.ExamplesQuantileLevel ξ`, `hfloor : 0 < cmin`.

Lean concludes what the paper's text does not state: `∃ r : ℝ,`, `0 < r`, `r ≤ l / 4`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the verification of Assumption~\ref{asmp:regularity}, choose $0<r\le l_{\hat P}/4$. → `SourceBk16` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:251`)
- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: The moment equation means $\E_P[\rho(O,\gamma(Z;P))\mid Z]=0$ $P$-almost surely, equivalently that the corresponding fixed-kernel integral is zero for $P_Z$-almost every $z$. → `KernelScoreMoment` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:57`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: Assume that $|f_1(x)|,|f_2(x)|\le C_F$ for all $x$ → `DsKnownDensitiesBounded` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:99`)
- condition of the paper: Assume $F_1\ne F_2$ → `DsDistributionsDistinct` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:104`)
- condition of the paper: $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}. → `DsSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:109`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- definition of the paper: Let $F_1,F_2$ be two known distributions on $\gX$ with densities $f_1,f_2$ w.r.t.~$\mu_{\gX}$. Consider the distribution-shift estimand \[ \chi_{\dis}(P)=\int_{\gX}\gamma(x;P)\,\dd(F_2-F_1)(x),\qquad \gamma(x;P)=\E_P[Y\mid X=x]. \] → `SourceDsTarget` (`lean/Papers/GeneralFunctional/AteFamilyDsDomainComponents.lean:97`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.7

**Statement.** \label{thm:lod} Fix $K\geq 1$ and let $\mu=\mu_X\otimes\mu_D\otimes\mu_Y$, where $\mu_X$ is Lebesgue measure on $\gX=[0,1]^K$ and $\mu_D,\mu_Y$ are counting measures on $\{0,1\}$. Let $\hat P\ll\mu$ with density $\hat p$ satisfying $0<p_{\mathrm{lb}}\leq \hat p\leq p_{\mathrm{ub}}<\infty$. Assume overlap: there exists $\eta\in(0,1/2)$ such that for $\hat P$-a.e. $x\in\gX$, \[ \eta \leq \pi(x;\hat P)\leq 1-\eta,\qquad \eta \leq g(d,x;\hat P)\leq 1-\eta,\quad d\in\{0,1\}. \] Assume also that $\hat P_X\{x:g(1,x;\hat P)\neq 1/2\}>0$ and that $(X,\mu_X)$ is $(K+1)$-nondegenerate. Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:regularity}, and \ref{asmp:main} hold for the log-odds-difference estimand $\chi_{\mathrm{LOD}}$ defined above and, in addition, there exists an $\gM$-feasible perturbation direction $H_0$ such that $\chi_{\mathrm{LOD}}''(\hat P)[H_0,H_0]\neq 0$. Consequently, \[ \inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha})}\E_P\big[|\hat\chi-\chi_{\mathrm{LOD}}(P)|\big] =\Omega\left(\eps_{n,\gamma}^2+\eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}\right), \] where the infimum ranges over all estimators $\hat\chi$ based on $n$ i.i.d. observations from $P$.

**Lean.** `Papers.GeneralFunctional.ExampleWitnessComponents.LodFromExistentialOverlap` — `lean/Papers/GeneralFunctional/ExampleWitnessComponents.lean:125`

**Status.** proved in Lean, under 20 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix $K\geq 1$ and let $\mu=\mu_X\otimes\mu_D\otimes\mu_Y$, | `K : ℕ`<br>`hK : 1 ≤ K`<br>`hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u` |
| where $\mu_X$ is Lebesgue measure on $\gX=[0,1]^K$ and $\mu_D,\mu_Y$ are counting measures on $\{0,1\}$. | `hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u` |
| Let $\hat P\ll\mu$ with density $\hat p$ satisfying $0<p_{\mathrm{lb}}\leq \hat p\leq p_{\mathrm{ub}}<\infty$. | `Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool)`<br>`phat : (AteCube K × Bool) × Bool → ℝ`<br>`l u cmin : ℝ`<br>`hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u` |
| Assume overlap: there exists $\eta\in(0,1/2)$ such that for $\hat P$-a.e. $x\in\gX$, | `hoverlap : LodOverlapExists Phat phat` |
| \[ \eta \leq \pi(x;\hat P)\leq 1-\eta,\qquad | `hoverlap : LodOverlapExists Phat phat` |
| \eta \leq g(d,x;\hat P)\leq 1-\eta,\quad | `hoverlap : LodOverlapExists Phat phat` |
| d\in\{0,1\}. \] | `hoverlap : LodOverlapExists Phat phat` |
| Assume also that $\hat P_X\{x:g(1,x;\hat P)\neq 1/2\}>0$ and that $(X,\mu_X)$ is $(K+1)$-nondegenerate. | `hnonzero : Assumptions.LodNondegeneracy Phat phat`<br>`hnondeg : Assumptions.LodCovariateNondegeneracy K` |
| Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:regularity}, | then `ApplicationFramework (ateCubeReference K) (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true` |
| and \ref{asmp:main} hold for the log-odds-difference estimand $\chi_{\mathrm{LOD}}$ defined above and, in addition, there exists an $\gM$-feasible perturbation direction $H_0$ such that $\chi_{\mathrm{LOD}}''(\hat P)[H_0,H_0]\neq 0$. | `let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) => Definitions.LodTarget (ateCubeReference K) P`<br>then `ApplicationFramework (ateCubeReference K) (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat) p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true` |
| Consequently, \[ \inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha})}\E_P\big[\|\hat\chi-\chi_{\mathrm{LOD}}(P)\|\big] =\Omega\left(\eps_{n,\gamma}^2+\eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}\right), \] | then `∃ C : ℝ,`<br>then `0 < C`<br>`∀ εγ εα : ℕ → ℝ≥0`<br>then `∃ n₀ : ℕ,`<br>`∀ n ≥ n₀`<br>then `ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤ ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f}, ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) | (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)}, ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference K) P.val| ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))` |
| where the infimum ranges over all estimators $\hat\chi$ based on $n$ i.i.d. observations from $P$. | then `ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤ ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f}, ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) | (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)}, ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference K) P.val| ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))` |

Lean also declares what the paper leaves implicit (the objects and their types): `let p := binaryPresentation (ateCubeReference K) Phat phat`, `let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool)) (fun _ => True)`, `let laws := binaryLocalLaws (ateCubeReference K) phat r l u`, `let model := noShiftLocalModel laws`, `let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)`, `let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)`.

Lean assumes conditions that the paper's text does not state: `hfloor : 0 < cmin`, `Assumptions.ExampleRadiusRegime cmin εγ εα`, `0 < n`.

Lean concludes what the paper's text does not state: `∃ r : ℝ,`, `0 < r`, `r ≤ l / 2`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: There exists $\eta\in(0,1/2)$ such that, for $\hat P_X$-a.e. $x\in\gX$, $\eta\leq\pi(x;\hat P)\leq1-\eta$ and $\eta\leq g(d,x;\hat P)\leq1-\eta$ for every $d\in\{0,1\}$. → `LodOverlapExistsPin38` (`lean/Papers/GeneralFunctional/SourceReadingComponents.lean:805`)
- reading: The measure space $(\gX,\mu_X)$, with $\gX=[0,1]^K$, is $(K+1)$-nondegenerate in the sense of Definition~\ref{def:nondegenerate}. → `Pin44` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:35`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{thm:lod} Fix $K\geq 1$ and let $\mu=\mu_X\otimes\mu_D\otimes\mu_Y$, where $\mu_X$ is Lebesgue measure on $\gX=[0,1]^K$ and $\mu_D,\mu_Y$ are counting measures on $\{0,1\}$. → `LodReferenceMeasure` (`lean/Papers/GeneralFunctional/DomainScopeComponents.lean:86`)
- condition of the paper: Let $\hat P\ll\mu$ with density $\hat p$ satisfying $0<p_{\mathrm{lb}}\leq \hat p\leq p_{\mathrm{ub}}<\infty$. → `LodAnchorDensity` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:116`)
- condition of the paper: Assume overlap: there exists $\eta\in(0,1/2)$ such that for $\hat P$-a.e. $x\in\gX$, \[ \eta \leq \pi(x;\hat P)\leq 1-\eta,\qquad \eta \leq g(d,x;\hat P)\leq 1-\eta,\quad d\in\{0,1\}. \] → `LodOverlapExists` (`lean/Papers/GeneralFunctional/ExampleWitnessComponents.lean:118`)
- condition of the paper: Assume also that $\hat P_X\{x:g(1,x;\hat P)\neq 1/2\}>0$ → `LodNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:132`)
- condition of the paper: and that $(X,\mu_X)$ is $(K+1)$-nondegenerate. → `LodCovariateNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:139`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: and define the log-odds regression function \[ \gamma(d,x;P):=\log\left(\frac{g(d,x;P)}{1-g(d,x;P)}\right),\qquad (d,x)\in\{0,1\}\times\gX. \] The log-odds-difference estimand is \[ \chi_{\mathrm{LOD}}(P):=\E_P\big[\gamma(1,X;P)-\gamma(0,X;P)\big]. \] → `Definitions.LodTarget` (`lean/Papers/GeneralFunctional/Helpers/ExampleTargets.lean:122`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)

## Theorem 7.8

**Statement.** \label{thm:eqd} Suppose that $K\geq 2$, Assumptions \ref{asmp:eqd-weight} and \ref{asmp:eqd-density} are satisfied, and $(\gX_{-1}, \mu_{\gX_{-1}})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX_{-1}}$ be the uniform distribution on $\gX_{-1}$. Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and continuous first $x_1$ and first two y-derivatives, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$. For all $\gM$-feasible distributions, we define $\gamma(x;P)$ as above, $\alpha(x;P)=p(x,\gamma(x;P))^{-1}{\partial(w(x)p(x,\cdot))}/{\partial x_1}$, where $p$ is the density of $P$ and $p(x,\cdot)$ is the marginal density of $X$ under $P$, \[ m_1(o,h)= w(x)\frac{\partial h(x)}{\partial x_1},\qquad \rho(o,\gamma)=\mathbbm{1}\{y<\gamma(x)\}-q, \] \[ \nu_m(x;P)=-p(x,\cdot)^{-1}\frac{\partial (w(x)p(x,\cdot))}{\partial x_1},\quad \nu_{\rho}(x;P)=\frac{p(x,\gamma(x;P))}{p(x,\cdot)},\quad \upsilon_{\rho}(x;P)=\frac{p_y'(x,\gamma(x;P))}{p(x,\cdot)}, \] for all $o=(x,y)$. Suppose that $\alpha(x;\hat{P})$ is not zero $\mu_X$-a.s. and $\mu_X\big(\big\{x:\alpha(x;\hat{P})\upsilon_{\rho}(x;\hat{P})\neq 0\big\}\big)>0$, then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exists perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and $\chi_{\eqd}''(\hat{P})[G_0,G_1], \chi_{\eqd}''(\hat{P})[H_0,H_0]\neq 0$. Hence we can deduce from Theorem \ref{thm:main} that \[ \mathfrak{M}_{n,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\Big( \eps_{n,\gamma}^2+\eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}\Big), \] where \[ \gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \Big\{ P\ll\mu : \begin{aligned}[t] &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma},\\ &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{n,\alpha},\\ &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\ &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2 \end{aligned}\Big\}. \]

**Lean.** `Papers.GeneralFunctional.SourceEqdScopeRepair.SourceEqdQuarterWeakApplication` — `lean/Papers/GeneralFunctional/Helpers/SourceEqdScope.lean:265`

**Status.** proved in Lean, under 29 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose that $K\geq 2$, Assumptions \ref{asmp:eqd-weight} and \ref{asmp:eqd-density} are satisfied, | `K : ℕ`<br>`hK : Assumptions.EqdDimensionSlicing K`<br>`Phat : ProbabilityMeasure ((S × ℝ) × ℝ)`<br>`phat : (S × ℝ) × ℝ → ℝ`<br>`hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat`<br>`w : S × ℝ → ℝ`<br>`hw : Assumptions.EqdWeightSmoothBounded w W CW`<br>`hboundary : Assumptions.EqdWeightBoundary w`<br>`hc : Assumptions.EqdDensityDifferentiability phat`<br>`hb : Assumptions.EqdDensityBounds μX phat l u`<br>`hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂`<br>`hmixed : Assumptions.EqdDensityMixedDerivatives phat` |
| and $(\gX_{-1}, \mu_{\gX_{-1}})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX_{-1}}$ be the uniform distribution on $\gX_{-1}$. | `S : Set (Fin (K - 1) → ℝ)`<br>`μX : Measure S`<br>`hnondeg : SourceEqdSlicingNondegeneracy S μX` |
| Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and continuous first $x_1$ and first two y-derivatives, such that $\|{\partial h}/{\partial x_1}\|\leq 2C_{X,1}$ | — (no Lean counterpart recorded) |
| and $\|{\partial^k h}/{\partial y^k}\|\leq 2C_{Y,k}, k\in\{1,2\}$. | — (no Lean counterpart recorded) |
| For all $\gM$-feasible distributions, we define $\gamma(x;P)$ as above, $\alpha(x;P)=p(x,\gamma(x;P))^{-1}{\partial(w(x)p(x,\cdot))}/{\partial x_1}$, | `∀ P : {P : ProbabilityMeasure ((S × ℝ) × ℝ) // ∃ p, RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p ∧ EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂ p}`<br>`let γ := eqdQuantileRaw ps q`<br>`let γhat := eqdQuantileRaw pa q`<br>`let αhat := eqdWeakAlphaRaw pa q w` |
| where $p$ is the density of $P$ and $p(x,\cdot)$ is the marginal density of $X$ under $P$, | `let ps := applicationDensity ((μX.prod intervalReference).prod intervalReference) EqdContinuousSections P.val` |
| \[ m_1(o,h)= w(x)\frac{\partial h(x)}{\partial x_1},\qquad | — (no Lean counterpart recorded) |
| \rho(o,\gamma)=\mathbbm{1}\{y<\gamma(x)\}-q, \] | — (no Lean counterpart recorded) |
| \[ \nu_m(x;P)=-p(x,\cdot)^{-1}\frac{\partial (w(x)p(x,\cdot))}{\partial x_1},\quad | — (no Lean counterpart recorded) |
| \nu_{\rho}(x;P)=\frac{p(x,\gamma(x;P))}{p(x,\cdot)},\quad | — (no Lean counterpart recorded) |
| \upsilon_{\rho}(x;P)=\frac{p_y'(x,\gamma(x;P))}{p(x,\cdot)}, \] | — (no Lean counterpart recorded) |
| for all $o=(x,y)$. | — (no Lean counterpart recorded) |
| Suppose that $\alpha(x;\hat{P})$ is not zero $\mu_X$-a.s. and $\mu_X\big(\big\{x:\alpha(x;\hat{P})\upsilon_{\rho}(x;\hat{P})\neq 0\big\}\big)>0$, | `hnonzero : Assumptions.SourceEqdAlphaNonzeroAE μX phat q w`<br>`hcurvature : Assumptions.EqdCurvatureMass μX phat q w` |
| then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exists perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and $\chi_{\eqd}''(\hat{P})[G_0,G_1], \chi_{\eqd}''(\hat{P})[H_0,H_0]\neq 0$. | then `ApplicationFramework μX intervalReference intervalReference (sourceJointSliceClass l u CX CY₁ CY₂) model Phat (trainingMarginal Phat) p qdens (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w) (fun o a => (if o.2 < a then 1 else 0) - q) χ true` |
| Hence we can deduce from Theorem \ref{thm:main} that | — (no Lean counterpart recorded) |
| \[ \mathfrak{M}_{n,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha})\right) = \Omega\Big( \eps_{n,\gamma}^2+\eps_{n,\gamma}\eps_{n,\alpha}+\frac{1}{\sqrt{n}}\Big), \] | then `∃ C : ℝ,`<br>then `0 < C`<br>`∀ εγ εα : ℕ → ℝ≥0`<br>then `∃ n₀ : ℕ,`<br>`∀ n ≥ n₀`<br>then `ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤ csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n)))` |
| where \[ \gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \Big\{ P\ll\mu : \begin{aligned}[t] &\\|\gamma(Z;\hat{P})-\gamma(Z;P)\\|_{P,2} \leq \eps_{n,\gamma},\\ &\\|\alpha(Z;\hat{P})-\alpha(Z;P)\\|_{P,2}\leq \eps_{n,\alpha},\\ &\big\|{\partial p(x,y)}/{\partial x_1}\big\| \leq 2C_{X,1},\\ &\big\|{\partial^k p(x,y)}/{\partial y^k}\big\| \leq 2C_{Y,k},\qquad k=1,2 \end{aligned}\Big\}. \] | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `IsProbabilityMeasure μX`, `W CW l u CX CY₁ CY₂ q ξ cmin : ℝ`, `let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂`, `let r := l / 4`, `let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference) (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa`, `let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)`, `let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference) (sourceJointDensityDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)`, `let model := noShiftLocalModel smooth`, `let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w`, `∀ P ∈ smooth`, `let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂`, `∀ H : Set (S × ℝ → ℝ)`, `∀ h ∈ H`, `∀ᵐ x ∂μX, ∃ dh,`, `∀ h ∈ H`, `∀ g : S × ℝ → ℝ`, `∀ N : ℕ`, `∀ ζ : ℝ`.

Lean assumes conditions that the paper's text does not state: `hq : 0 < q ∧ q < 1`, `hwmeas : Assumptions.EqdWeightJointMeasurable w`, `eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2)) (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CX`, `eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁`, `eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v)) (Set.Icc 0 1) y) (Set.Icc 0 1) o.2) ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂`, `hξ : Assumptions.ExamplesQuantileLevel ξ`, `hfloor : 0 < cmin`, `Assumptions.ExampleRadiusRegime cmin εγ εα`, `0 < n`, `Assumptions.IsDenseFunctionDomain P.val H`, `γ ∈ H`, `γhat ∈ H`, `HasWeakIntervalDerivative (fun t => h (x,t)) dh`, `Integrable (fun z => eqdWeakLinearMap w z h) (trainingMarginal P.val : Measure (S × ℝ))`, `g=ᵐ[(trainingMarginal P.val : Measure (S × ℝ))](fun z => eqdWeakLinearMap w z γhat)`, `∀ hN : 0 < N`.

Lean concludes what the paper's text does not state: `0 < r`, `r ≤ l / 2`, `P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference) (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)`, `Nonempty (CertifiedIntegratedFunctionDomain P.val (trainingMarginal P.val) (eqdWeakLinearMap w) H γ γhat)`, `Definitions.EqdTarget μX P.val q w= (∫ z,eqdWeakLinearMap w z γ ∂(trainingMarginal P.val : Measure (S × ℝ)))`, `absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N) (fun sample => Definitions.DmlEstimator N hN (eqdWeakLinearMap w) (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q) γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ = absoluteErrorQuantile (jointSampleLaw P.val (trainingMarginal P.val) N) (fun sample => Definitions.DmlEstimator N hN (evalMomentVersion (eqdWeakLinearMap w) γhat g) (fun (o : (S × ℝ) × ℝ) a => (if o.2<a then (1 : ℝ) else 0)-q) γhat αhat sample.1 sample.2) (Definitions.EqdTarget μX P.val q w) ζ`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk8` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:59`)
- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk9` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:67`)
- side condition: The map $w:\gX_{-1}\times[0,1]\to\R$ is jointly measurable with respect to the product sigma-algebra underlying $\mu_X$. → `EqdWeightJointMeasurable` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:113`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: Unless explicitly stated otherwise, $\eps_{n,\gamma},\eps_{n,\alpha}\to0$, the floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ hold for all sufficiently large positive integers $n$, and the section's displayed $\Omega$ lower bounds are asserted for all sufficiently large positive integers $n$. → `SourcePin102` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:354`)
- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For every $h\in\gM$, the local density bounds are $l_{\hat P}/2\leq h(x_1,y)\leq2u_{\hat P}$ on $[0,1]^2$. → `SourcePin106` (`lean/Papers/GeneralFunctional/AlignmentV2PredicateBindings.lean:63`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The fixed positive derivative budgets have uniform strict slack: $\sup_{(x,d,y)\in\gX\times[0,1]\times\{0,1\}}|\partial_d\hat p(x,d,y)|<C_d$ in WAD, and $\max\{\|\partial_{x_1}\hat p\|_\infty/C_{X,1},\|\partial_y\hat p\|_\infty/C_{Y,1},\|\partial_y^2\hat p\|_\infty/C_{Y,2}\}<1$ in EQD, with the latter norms taken with respect to $\mu$. → `SourcePin43` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:43`)
- reading: $\gamma(x;P)=\inf\{y\in\R:P(Y\leq y\mid X=x)\geq q\}$. → `Pin48` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:43`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: For fixed $x_{-1}$, differentiation in $x_1$ is taken within $[0,1]$: the derivative is ordinary on $(0,1)$, right-sided at $0$, and left-sided at $1$. → `NewPin62` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:83`)
- reading: For $h=\dd H/\dd\mu$ and $k=\dd K/\dd\mu_Z$, all derivatives in the direction norms are weak derivatives, and every $\|\cdot\|_\infty$ is an essential supremum relative to $\mu$ for terms involving $h$ and to $\mu_Z$ for terms involving $k$. → `Pin89OnWeakDensityDomain` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:308`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: $\alpha(x;\hat P)\neq0$ for $\mu_X$-almost every $x\in\gX$. → `SourceEqdAlphaNonzeroPin98` (`lean/Papers/GeneralFunctional/AcceptedSourceRegistrationComponents.lean:186`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- reading: In the displayed uncertainty set $\gM(\hat P;\eps_{n,\gamma},\eps_{n,\alpha})$, the candidate derivatives $\partial_{x_1}p$, $\partial_y p$ and $\partial_y^2p$ are distributional derivatives represented by essentially bounded measurable functions, and their displayed bounds hold $\mu$-almost everywhere. → `EqdCandidateWeakDerivatives` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:95`)
- reading: For each fixed $x_{-1}\in\gX_{-1}$, the maps $(x_1,y)\mapsto\partial_{x_1}^a\partial_y^b\hat p(x_{-1},x_1,y)$ are continuous on $[0,1]^2$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdMixedSectionContinuity` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:168`)
- condition of the paper: \label{asmp:eqd-weight} The weight is continuously differentiable in $x_1$, with $|w(x)|\leq W$ and $|{\partial w(x)}/{\partial x_1}|\leq C_{W,1}$. → `EqdWeightSmoothBounded` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:107`)
- condition of the paper: It satisfies $w(x_{-1},0)=w(x_{-1},1)=0$. → `EqdWeightBoundary` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:118`)
- condition of the paper: \label{asmp:eqd-density} The density function $\hat{p}(x,y)$ of $\hat{P}$ with respect to $\mu$ is differentiable in $y$ and twice differentiable in $x_1$. → `EqdDensityDifferentiability` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:121`)
- condition of the paper: There exists constants $l_{\hat{P}},u_{\hat{P}}>0$ such that $l_{\hat{P}}\leq \hat{p}(x,y) \leq u_{\hat{P}}$ holds for all $(x,y)\in\gX\times\gY$ except from a $\mu$-null set. → `EqdDensityBounds` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:131`)
- condition of the paper: Choose fixed positive budgets $C_{X,1},C_{Y,1},C_{Y,2}$ bounding the corresponding derivatives of $\hat p$; these need not equal the actual derivative suprema. → `EqdDensityDerivativeBudgets` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:138`)
- condition of the paper: In addition, $\hat p$ has continuous bounded mixed derivatives $\partial_{x_1}^a\partial_y^b\hat p$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdDensityMixedDerivatives` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:147`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: Suppose that $K\geq 2$ → `EqdDimensionSlicing` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:177`)
- condition of the paper: Suppose that $\alpha(x;\hat{P})$ is not zero $\mu_X$-a.s. → `SourceEqdAlphaNonzeroAE` (`lean/Papers/GeneralFunctional/AcceptedSourceRegistrationComponents.lean:180`)
- condition of the paper: $\mu_X\big(\big\{x:\alpha(x;\hat{P})\upsilon_{\rho}(x;\hat{P})\neq 0\big\}\big)>0$ → `EqdCurvatureMass` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:183`)
- condition of the paper: and $(\gX_{-1}, \mu_{\gX_{-1}})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX_{-1}}$ be the uniform distribution on $\gX_{-1}$. → `SourceEqdSlicingNondegeneracy` (`lean/Papers/GeneralFunctional/Helpers/SourceEqdScope.lean:22`)
- definition of the paper: \label{def:feasible-pair} In the setup of Assumption~\ref{asmp:cond-prob-functional}, we call a training distribution $P$ on $\gO$ \emph{$\gM$-feasible} if $P\ll\mu$ and $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1\in\gZ_1$. We call a pair $(P,Q)$ \emph{$\gM$-feasible} if $P$ is $\gM$-feasible and $Q\ll\mu_Z$. → `SourceFeasibleLawPair` (`lean/Papers/GeneralFunctional/Helpers/SourceLawPairDomain.lean:20`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: For some fixed $q\in(0,1)$, let $\gamma(x;P)=\gQ_{q}(P(Y\mid X=x))$ be the $q$-th quantile of the conditional distribution of $Y$ given $X=x$, we are interested in estimating a weighted average of the partial derivative of $\gamma(x;P)$ in the direction of $x_1$ \begin{equation} \notag \chi_{\eqd} = \E_P\bigg[ w(X)\frac{\partial \gamma(X;P)}{\partial x_1} \bigg] \end{equation} where $w(x)$ is a known weight function. → `Definitions.EqdTarget` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:94`)
- condition of the paper: All quantile lower bounds in this section use $\xi\in(1/2,1)$. → `ExamplesQuantileLevel` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:144`)
- condition of the paper: Every candidate class is intersected with a fixed sufficiently small density-supremum neighborhood of its anchor, with densities bounded above and away from zero; the slice classes below include these same positive density bounds. → `SourceExamplesLocalModel` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:3356`)
- definition of the paper: Continuous reference measures are uniform probability measures on the stated compact domains, and binary coordinates use counting measure. → `SourceAllExamplesReferenceMeasures` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:170`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero and are at least $c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$. → `ExamplesRadiiRegime` (`lean/Papers/GeneralFunctional/Helpers/ExamplesModel.lean:149`)
- definition of the paper: For no-shift examples take $Q=P_Z$ and $K=G_Z$; a lower bound with an additional independent sample from $P_Z$ also bounds the original one-sample experiment, which has less information. → `SourceExamplesNoShiftConvention` (`lean/Papers/GeneralFunctional/AlignmentV2ExperimentReferences.lean:159`)
- condition of the paper: Derivative budgets are fixed positive upper bounds, chosen with strict slack at the anchor. → `SourceExamplesDerivativeSlack` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:24`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- definition of the paper: Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and continuous first $x_1$ and first two y-derivatives, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$. → `SourceEqdSliceClass` (`lean/Papers/GeneralFunctional/AcceptedSourceRegistrationComponents.lean:120`)
- definition of the paper: For all $\gM$-feasible distributions, we define $\gamma(x;P)$ as above, $\alpha(x;P)=p(x,\gamma(x;P))^{-1}{\partial(w(x)p(x,\cdot))}/{\partial x_1}$, where $p$ is the density of $P$ and $p(x,\cdot)$ is the marginal density of $X$ under $P$, \[ m_1(o,h)= w(x)\frac{\partial h(x)}{\partial x_1},\qquad \rho(o,\gamma)=\mathbbm{1}\{y<\gamma(x)\}-q, \] \[ \nu_m(x;P)=-p(x,\cdot)^{-1}\frac{\partial (w(x)p(x,\cdot))}{\partial x_1},\quad \nu_{\rho}(x;P)=\frac{p(x,\gamma(x;P))}{p(x,\cdot)},\quad \upsilon_{\rho}(x;P)=\frac{p_y'(x,\gamma(x;P))}{p(x,\cdot)}, \] for all $o=(x,y)$. → `SourceEqdWeakScoreObjects` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:1465`)
- definition of the paper: \[ \gM(\hat{P}; \eps_{n,\gamma},\eps_{n,\alpha}) = \Big\{ P\ll\mu : \begin{aligned}[t] &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{n,\gamma},\\ &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{n,\alpha},\\ &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\ &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2 \end{aligned}\Big\}. \] → `EqdCandidateClass` (`lean/Papers/GeneralFunctional/Helpers/EQDPlanObjects.lean:71`)
- definition of the paper: Here the essential infimum and $\|\cdot\|_\infty$ are taken with respect to $\mu$, and derivatives are understood in the weak sense. → `EqdWeakDerivativeConvention` (`lean/Papers/GeneralFunctional/Helpers/EQDPlanObjects.lean:80`)
- definition of the paper: Use the direction norms \[ \|H\|_{\mathcal T}=\|h\|_\infty+\|\partial_{x_1}h\|_\infty+ \|\partial_yh\|_\infty+\|\partial_y^2h\|_\infty,\qquad \|K\|_{\mathcal T}=\|k\|_\infty+\|\partial_{x_1}k\|_\infty. \] → `EqdDirectionNorms` (`lean/Papers/GeneralFunctional/Helpers/EQDPlanObjects.lean:89`)
- definition of the paper: Let $\mathcal H\subseteq L^2(P_Z)$ be a dense linear domain on which $m_1$ is defined; for derivative targets it consists of functions with the required weak derivatives. → `l2Domain` (`lean/Papers/GeneralFunctional/CertifiedLinearDomainComponents.lean:63`)
- condition of the paper: We require the integrated functional to have a bounded linear extension to $L^2(P_Z)$ → `LinearFunctionalExtension` (`lean/Papers/GeneralFunctional/Helpers/Regression.lean:81`)
- condition of the paper: and require the true and fitted nuisances to belong to $\mathcal H$. → `NuisancesInDomain` (`lean/Papers/GeneralFunctional/Helpers/Regression.lean:94`)
- condition of the paper: Unless explicitly stated otherwise, the nuisance-error radii tend to zero, their lower floors $\eps_{n,\gamma},\eps_{n,\alpha}\ge c_{\min}n^{-1/2}$ for a fixed $c_{\min}>0$ hold for all sufficiently large positive integers $n$, and every displayed $\Omega$ lower bound in this section is asserted only for all sufficiently large positive integers $n$. → `SourcePinOwner1` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:41`)
- condition of the paper: Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and first $x_1$ and first two $y$-derivatives whose maps $(x_1,y)\mapsto\partial_{x_1}h(x_1,y)$, $(x_1,y)\mapsto\partial_yh(x_1,y)$ and $(x_1,y)\mapsto\partial_y^2h(x_1,y)$ are jointly continuous on $[0,1]^2$, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$. → `SourcePinOwner3` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:93`)

## Theorem A.1

**Statement.** \label{semi-param-thm} \label{thm:semi-param-thm} Fix an integer $S\ge 1$ (the number of samples) and sample sizes $n_1,\ldots,n_S\in\mathbb{N}$. For each $s\in\{1,\ldots,S\}$, let $(\mathcal{X}^{(s)},\mathcal{A}^{(s)})$ be a measurable space with a $\sigma$-finite dominating measure $\mu_s$, and let $P^{(s)}$ be a probability measure on $\mathcal{X}^{(s)}$ with density $p^{(s)}:=\dd P^{(s)}/\dd\mu_s$. Let $m\in\mathbb{N}$ and let $\Lambda=\Lambda_1\times\cdots\times \Lambda_m$ be a product parameter space, equipped with a product probability measure $\pi=\pi_1\otimes\cdots\otimes \pi_m$. For each $\lambda=(\lambda_1,\ldots,\lambda_m)\in\Lambda$ and each $s\in\{1,\ldots,S\}$, let $Q^{(s)}_\lambda$ be a probability measure on $\mathcal{X}^{(s)}$ with density $q^{(s)}_\lambda:=\dd Q^{(s)}_\lambda/\dd\mu_s$. Assume the following. \begin{enumerate}[label=(A.\arabic*)] \item \textbf{Hypercube/partition structure.} For each $s\in\{1,\ldots,S\}$, there exists a measurable partition $\{\mathcal{X}^{(s)}_1,\ldots,\mathcal{X}^{(s)}_m\}$ of $\mathcal{X}^{(s)}$ such that: \begin{enumerate}[label=(\roman*)] \item \emph{Cell probabilities are fixed:} for every $j\in\{1,\ldots,m\}$, \[ p_{s,j}:=P^{(s)}(\mathcal{X}^{(s)}_j)=Q^{(s)}_\lambda(\mathcal{X}^{(s)}_j)\in(0,1) \qquad\text{for all }\lambda\in\Lambda; \] \item \emph{Only the $j$-th coordinate matters on the $j$-th cell:} if $x\in \mathcal{X}^{(s)}_j$, then $q^{(s)}_\lambda(x)$ depends on $\lambda$ only through $\lambda_j$. \end{enumerate} \item \textbf{Mixture equals baseline (centering).} For each $s\in\{1,\ldots,S\}$, \begin{equation} \label{eq:centering-single-sample} p^{(s)}(x) = \int q^{(s)}_\lambda(x)\,\pi(\dd\lambda)\qquad\text{for $\mu_s$-a.e. }x\in\mathcal{X}^{(s)}. \end{equation} \end{enumerate} Define \begin{equation} \label{eq:def-b} b \;:=\; \max_{1\le s\le S}\max_{1\le j\le m}\; p_{s,j}^{-1}\,\sup_{\lambda\in\Lambda}\int_{\mathcal{X}^{(s)}_j}\frac{\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2}{p^{(s)}}\,\dd\mu_s, \qquad p_{\max}:=\max_{1\le s\le S}\max_{1\le j\le m}p_{s,j}, \qquad n_{\mathrm{tot}}:=\sum_{s=1}^S n_s. \end{equation} Assume that for some constant $A>0$, \begin{equation} \label{eq:hellinger-assumption-A} n_{\mathrm{tot}}\cdot p_{\max}\cdot \max\{1,b\}\le A. \end{equation} Let $\mathbb{P}:=\bigotimes_{s=1}^S (P^{(s)})^{\otimes n_s}$ be the joint law of $S$ independent samples $(X^{(s)}_1,\ldots,X^{(s)}_{n_s})$ with $X^{(s)}_i\overset{\mathrm{i.i.d.}}{\sim}P^{(s)}$, and let $\mathbb{Q}_\lambda:=\bigotimes_{s=1}^S (Q^{(s)}_\lambda)^{\otimes n_s}$. Define the mixture $\overline{\mathbb{Q}}:=\int \mathbb{Q}_\lambda\,\pi(\dd\lambda)$. Then the squared Hellinger distance between $\mathbb{P}$ and $\overline{\mathbb{Q}}$ satisfies \begin{equation} \label{eq:hellinger-bound-multisample} H^2\bigl(\mathbb{P},\overline{\mathbb{Q}}\bigr)\;\le\; C(A)\, n_{\mathrm{tot}}^2\,p_{\max}\, b^2, \end{equation} where one may take $C(A)=\exp(A)/2$.

**Lean.** `Papers.GeneralFunctional.SemiParamThm` — `lean/Papers/GeneralFunctional/T16.lean:30`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Fix an integer $S\ge 1$ (the number of samples) and sample sizes $n_1,\ldots,n_S\in\mathbb{N}$. | `S m : ℕ`<br>`n : Fin S → ℕ`<br>`hS : 0 < S` |
| For each $s\in\{1,\ldots,S\}$, let $(\mathcal{X}^{(s)},\mathcal{A}^{(s)})$ be a measurable space with a $\sigma$-finite dominating measure $\mu_s$, | `Ω : Fin S → Type*`<br>`μ : ∀ s, Measure (Ω s)` |
| and let $P^{(s)}$ be a probability measure on $\mathcal{X}^{(s)}$ with density $p^{(s)}:=\dd P^{(s)}/\dd\mu_s$. | `P : ∀ s, ProbabilityMeasure (Ω s)`<br>`p : ∀ s, Ω s → ℝ`<br>`hP : ∀ s, DensityRepresentative (μ s) (P s) (p s)` |
| Let $m\in\mathbb{N}$ and let $\Lambda=\Lambda_1\times\cdots\times \Lambda_m$ be a product parameter space, equipped with a product probability measure $\pi=\pi_1\otimes\cdots\otimes \pi_m$. | `S m : ℕ`<br>`Λ : Fin m → Type*`<br>`π : ∀ j, ProbabilityMeasure (Λ j)` |
| For each $\lambda=(\lambda_1,\ldots,\lambda_m)\in\Lambda$ and each $s\in\{1,\ldots,S\}$, let $Q^{(s)}_\lambda$ be a probability measure on $\mathcal{X}^{(s)}$ with density $q^{(s)}_\lambda:=\dd Q^{(s)}_\lambda/\dd\mu_s$. | `Q : (∀ j, Λ j) → ∀ s,`<br>`ProbabilityMeasure (Ω s)`<br>`q : (∀ j, Λ j) → ∀ s, Ω s → ℝ`<br>`hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)` |
| Assume the following. | — (no Lean counterpart recorded) |
| \begin{enumerate}[label=(A.\arabic*)] \item \textbf{Hypercube/partition structure.} For each $s\in\{1,\ldots,S\}$, there exists a measurable partition $\{\mathcal{X}^{(s)}_1,\ldots,\mathcal{X}^{(s)}_m\}$ of $\mathcal{X}^{(s)}$ such that: | `B : ∀ s, Fin m → Set (Ω s)`<br>`hpartition : Assumptions.HypercubePartition B` |
| \begin{enumerate}[label=(\roman*)] \item \emph{Cell probabilities are fixed:} for every $j\in\{1,\ldots,m\}$, | `hcell : Assumptions.HypercubeCellProbabilities P Q B` |
| \[ p_{s,j}:=P^{(s)}(\mathcal{X}^{(s)}_j)=Q^{(s)}_\lambda(\mathcal{X}^{(s)}_j)\in(0,1) \qquad | `hcell : Assumptions.HypercubeCellProbabilities P Q B` |
| \text{for all }\lambda\in\Lambda; \] | `hcell : Assumptions.HypercubeCellProbabilities P Q B` |
| \item \emph{Only the $j$-th coordinate matters on the $j$-th cell:} if $x\in \mathcal{X}^{(s)}_j$, | `hlocal : Assumptions.HypercubeCoordinateLocality q B` |
| then $q^{(s)}_\lambda(x)$ depends on $\lambda$ only through $\lambda_j$. \end{enumerate} | `hlocal : Assumptions.HypercubeCoordinateLocality q B` |
| \item \textbf{Mixture equals baseline (centering).} For each $s\in\{1,\ldots,S\}$, | `hcenter : Assumptions.HypercubeCentering μ p q π` |
| \begin{equation} p^{(s)}(x) = \int q^{(s)}_\lambda(x)\,\pi(\dd\lambda)\qquad | `hcenter : Assumptions.HypercubeCentering μ p q π` |
| \text{for $\mu_s$-a.e. }x\in\mathcal{X}^{(s)}. \end{equation} \end{enumerate} | `hcenter : Assumptions.HypercubeCentering μ p q π` |
| Define \begin{equation} b \;:=\; \max_{1\le s\le S}\max_{1\le j\le m}\; p_{s,j}^{-1}\,\sup_{\lambda\in\Lambda}\int_{\mathcal{X}^{(s)}_j}\frac{\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2}{p^{(s)}}\,\dd\mu_s, \qquad | — (no Lean counterpart recorded) |
| p_{\max}:=\max_{1\le s\le S}\max_{1\le j\le m}p_{s,j}, \qquad | — (no Lean counterpart recorded) |
| n_{\mathrm{tot}}:=\sum_{s=1}^S n_s. \end{equation} | — (no Lean counterpart recorded) |
| Assume that for some constant $A>0$, | `A : ℝ`<br>`hoccupancy : Assumptions.HypercubeOccupancy (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 A` |
| \begin{equation} n_{\mathrm{tot}}\cdot p_{\max}\cdot \max\{1,b\}\le A. \end{equation} | `hoccupancy : Assumptions.HypercubeOccupancy (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 A` |
| Let $\mathbb{P}:=\bigotimes_{s=1}^S (P^{(s)})^{\otimes n_s}$ be the joint law of $S$ independent samples $(X^{(s)}_1,\ldots,X^{(s)}_{n_s})$ with $X^{(s)}_i\overset{\mathrm{i.i.d.}}{\sim}P^{(s)}$, | — (no Lean counterpart recorded) |
| and let $\mathbb{Q}_\lambda:=\bigotimes_{s=1}^S (Q^{(s)}_\lambda)^{\otimes n_s}$. | — (no Lean counterpart recorded) |
| Define the mixture $\overline{\mathbb{Q}}:=\int \mathbb{Q}_\lambda\,\pi(\dd\lambda)$. | — (no Lean counterpart recorded) |
| Then the squared Hellinger distance between $\mathbb{P}$ and $\overline{\mathbb{Q}}$ satisfies | then `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (Definitions.HypercubeJointLaws P Q π n).1 (Definitions.HypercubeJointLaws P Q π n).2.2) ≤ ENNReal.ofReal (Real.exp A / 2) * ((Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ^ 2` |
| \begin{equation} H^2\bigl(\mathbb{P},\overline{\mathbb{Q}}\bigr)\;\le\; C(A)\, n_{\mathrm{tot}}^2\,p_{\max}\, b^2, \end{equation} | then `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (Definitions.HypercubeJointLaws P Q π n).1 (Definitions.HypercubeJointLaws P Q π n).2.2) ≤ ENNReal.ofReal (Real.exp A / 2) * ((Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ^ 2` |
| where one may take $C(A)=\exp(A)/2$. | then `ENNReal.ofReal (Causalean.Stat.Minimax.hellingerSqMeasure (Definitions.HypercubeJointLaws P Q π n).1 (Definitions.HypercubeJointLaws P Q π n).2.2) ≤ ENNReal.ofReal (Real.exp A / 2) * ((Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.2 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).2.1 * (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ^ 2` |

Lean also declares what the paper leaves implicit (the objects and their types): `∀ s, MeasurableSpace (Ω s)`, `∀ j, MeasurableSpace (Λ j)`, `∀ s, SigmaFinite (μ s)`.

Lean assumes conditions that the paper's text does not state: `hm : 0 < m`, `hjoint : Assumptions.Bk6 q`, `hreading19 : Assumptions.Pin19`, `hreading25 : Assumptions.Pin25`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- definition of the paper: \label{semi-param-thm} \label{thm:semi-param-thm} Fix an integer $S\ge 1$ (the number of samples) and sample sizes $n_1,\ldots,n_S\in\mathbb{N}$. For each $s\in\{1,\ldots,S\}$, let $(\mathcal{X}^{(s)},\mathcal{A}^{(s)})$ be a measurable space with a $\sigma$-finite dominating measure $\mu_s$, and let $P^{(s)}$ be a probability measure on $\mathcal{X}^{(s)}$ with density $p^{(s)}:=\dd P^{(s)}/\dd\mu_s$. Let $m\in\mathbb{N}$ and let $\Lambda=\Lambda_1\times\cdots\times \Lambda_m$ be a product parameter space, equipped with a product probability measure $\pi=\pi_1\otimes\cdots\otimes \pi_m$. For each $\lambda=(\lambda_1,\ldots,\lambda_m)\in\Lambda$ and each $s\in\{1,\ldots,S\}$, let $Q^{(s)}_\lambda$ be a probability measure on $\mathcal{X}^{(s)}$ with density $q^{(s)}_\lambda:=\dd Q^{(s)}_\lambda/\dd\mu_s$. → `JointlyMeasurableExperiment` (`lean/Papers/GeneralFunctional/HypercubeExperimentComponents.lean:12`)
- condition of the paper: \item \textbf{Hypercube/partition structure.} For each $s\in\{1,\ldots,S\}$, there exists a measurable partition $\{\mathcal{X}^{(s)}_1,\ldots,\mathcal{X}^{(s)}_m\}$ of $\mathcal{X}^{(s)}$ such that: → `HypercubePartition` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:178`)
- condition of the paper: \item \emph{Cell probabilities are fixed:} for every $j\in\{1,\ldots,m\}$, \[ p_{s,j}:=P^{(s)}(\mathcal{X}^{(s)}_j)=Q^{(s)}_\lambda(\mathcal{X}^{(s)}_j)\in(0,1) \qquad\text{for all }\lambda\in\Lambda; \] → `HypercubeCellProbabilities` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:187`)
- condition of the paper: \item \emph{Only the $j$-th coordinate matters on the $j$-th cell:} if $x\in \mathcal{X}^{(s)}_j$, then $q^{(s)}_\lambda(x)$ depends on $\lambda$ only through $\lambda_j$. → `HypercubeCoordinateLocality` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:197`)
- condition of the paper: \item \textbf{Mixture equals baseline (centering).} For each $s\in\{1,\ldots,S\}$, \begin{equation} \label{eq:centering-single-sample} p^{(s)}(x) = \int q^{(s)}_\lambda(x)\,\pi(\dd\lambda)\qquad\text{for $\mu_s$-a.e. }x\in\mathcal{X}^{(s)}. \end{equation} → `HypercubeCentering` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:204`)
- definition of the paper: Define \begin{equation} \label{eq:def-b} b \;:=\; \max_{1\le s\le S}\max_{1\le j\le m}\; p_{s,j}^{-1}\,\sup_{\lambda\in\Lambda}\int_{\mathcal{X}^{(s)}_j}\frac{\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2}{p^{(s)}}\,\dd\mu_s, \qquad p_{\max}:=\max_{1\le s\le S}\max_{1\le j\le m}p_{s,j}, \qquad n_{\mathrm{tot}}:=\sum_{s=1}^S n_s. \end{equation} → `HypercubeSizeParameters` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:141`)
- condition of the paper: Assume that for some constant $A>0$, \begin{equation} \label{eq:hellinger-assumption-A} n_{\mathrm{tot}}\cdot p_{\max}\cdot \max\{1,b\}\le A. \end{equation} → `HypercubeOccupancy` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:222`)
- definition of the paper: Let $\mathbb{P}:=\bigotimes_{s=1}^S (P^{(s)})^{\otimes n_s}$ be the joint law of $S$ independent samples $(X^{(s)}_1,\ldots,X^{(s)}_{n_s})$ with $X^{(s)}_i\overset{\mathrm{i.i.d.}}{\sim}P^{(s)}$, and let $\mathbb{Q}_\lambda:=\bigotimes_{s=1}^S (Q^{(s)}_\lambda)^{\otimes n_s}$. Define the mixture $\overline{\mathbb{Q}}:=\int \mathbb{Q}_\lambda\,\pi(\dd\lambda)$. → `HypercubeJointLaws` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:161`)
- definition of the paper: \begin{equation} \label{eq:hellinger-distance} H^2(P,Q):=\int \left(\sqrt{p}-\sqrt{q}\right)^2\dd\mu =2-2\int \sqrt{p q}\dd\mu \in [0,2]. \end{equation} → `HellingerDistance` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:31`)
- definition of the paper: \begin{equation} \label{eq:hellinger-affinity} \rho(P,Q):=\int \sqrt{p q}\,\dd\mu = 1 - \frac{1}{2}H^2(P,Q)\in[0,1]. \end{equation} → `HellingerAffinity` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:52`)

## Theorem A.2

**Statement.** \label{fuzzy-thm} \label{fano-method} \label{thm:fano-method} (\cite{tsybakov2008introduction}, Theorem 2.15) Let $\pi$ be a probability distribution on a set (measure space) of distributions $\mathcal{P}$ with common support $\gX$, which induces the mixture distribution $$ Q_1(A)=\int Q^{\otimes n}(A)\,\pi(\dd Q), \quad \forall A \subset \gX^n. $$ Suppose that there exist $P\in\mathcal{P}$ and a functional $T: \mathcal{P}\mapsto\mathbb{R}$ satisfying \begin{equation} \label{fano:separation-condition} T(P)\leq c, \quad \pi(\{Q: T(Q) \geq c+2s\})=1 \end{equation} for some $s>0$. If $H^2\left(P^{\otimes n}, Q_1\right) \leq \delta<2$, then \[ \inf_{\hat{T}:\,\gX^n\mapsto\mathbb{R}} \sup_{P' \in \mathcal{P}} P'\left[\left|\hat{T}(X_1,\ldots,X_n)-T(P')\right|\geq s\right] \geq \frac{1-\sqrt{\delta(1-\delta / 4)}}{2}. \]

**Lean.** `Papers.GeneralFunctional.FuzzyThm` — `lean/Papers/GeneralFunctional/T17.lean:25`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| (\cite{tsybakov2008introduction}, Theorem 2.15) Let $\pi$ be a probability distribution on a set (measure space) of distributions $\mathcal{P}$ with common support $\gX$, which induces the mixture distribution | `Θ X : Type*`<br>`P : Θ → ProbabilityMeasure X`<br>`π : ProbabilityMeasure Θ` |
| $$ Q_1(A)=\int Q^{\otimes n}(A)\,\pi(\dd Q), \quad | `n : ℕ` |
| \forall A \subset \gX^n. $$ | — (no Lean counterpart recorded) |
| Suppose that there exist $P\in\mathcal{P}$ and a functional $T: \mathcal{P}\mapsto\mathbb{R}$ satisfying | `T : Measure X → ℝ`<br>`θ₀ : Θ` |
| \begin{equation} T(P)\leq c, \quad | `c s δ : ℝ`<br>`hseparation : Assumptions.FuzzySeparation P π T θ₀ c s` |
| \pi(\{Q: T(Q) \geq c+2s\})=1 \end{equation} | `hseparation : Assumptions.FuzzySeparation P π T θ₀ c s` |
| for some $s>0$. | `c s δ : ℝ`<br>`hseparation : Assumptions.FuzzySeparation P π T θ₀ c s` |
| If $H^2\left(P^{\otimes n}, Q_1\right) \leq \delta<2$, | `c s δ : ℝ`<br>`hhellinger : Assumptions.FuzzyHellinger P π θ₀ n δ` |
| then \[ \inf_{\hat{T}:\,\gX^n\mapsto\mathbb{R}} \sup_{P' \in \mathcal{P}} P'\left[\left\|\hat{T}(X_1,\ldots,X_n)-T(P')\right\|\geq s\right] \geq \frac{1-\sqrt{\delta(1-\delta / 4)}}{2}. \] | then `(1 - Real.sqrt (δ * (1 - δ / 4))) / 2 ≤ testingMinimaxErrorProbability P T n s` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace Θ`, `MeasurableSpace X`.

Lean assumes conditions that the paper's text does not state: `hreading20 : Assumptions.Pin20 P n`, `_hreading26 : Assumptions.Pin26 P T n`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- definition of the paper: \label{fuzzy-thm} \label{fano-method} \label{thm:fano-method} (\cite{tsybakov2008introduction}, Theorem 2.15) Let $\pi$ be a probability distribution on a set (measure space) of distributions $\mathcal{P}$ with common support $\gX$, which induces the mixture distribution $$ Q_1(A)=\int Q^{\otimes n}(A)\,\pi(\dd Q), \quad \forall A \subset \gX^n. $$ → `FuzzyMixture` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:60`)
- condition of the paper: Suppose that there exist $P\in\mathcal{P}$ and a functional $T: \mathcal{P}\mapsto\mathbb{R}$ satisfying \begin{equation} \label{fano:separation-condition} T(P)\leq c, \quad \pi(\{Q: T(Q) \geq c+2s\})=1 \end{equation} for some $s>0$. → `FuzzySeparation` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:80`)
- condition of the paper: If $H^2\left(P^{\otimes n}, Q_1\right) \leq \delta<2$ → `FuzzyHellinger` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:88`)
- definition of the paper: \begin{equation} \label{eq:hellinger-distance} H^2(P,Q):=\int \left(\sqrt{p}-\sqrt{q}\right)^2\dd\mu =2-2\int \sqrt{p q}\dd\mu \in [0,2]. \end{equation} → `HellingerDistance` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:31`)

## Theorem B.1

**Statement.** \label{thm:ham-sandwich} Let $(\gZ,\mu)$ be a measure space. Assume there are bounded $\mu$-measurable functions $f_0,f_1,\dots,f_q:\gZ\to\R$ that are linearly independent modulo $\mu$-null sets, i.e., for any $(\lambda_0,\dots,\lambda_q)\neq 0$, \[ \mu\left(\Big\{z\in\gZ:\ \sum_{i=0}^q \lambda_i f_i(z)=0\Big\}\right)=0. \] Let $w_1,\dots,w_q\in L^1(\mu)$ be $\mu$-integrable (not necessarily nonnegative). Then there exists a vector $\alpha=(\alpha_0,\alpha_1,\dots,\alpha_q)\in\R^{q+1}\setminus\{0\}$ such that with \[ \gZ^{(1)}(\alpha):=\Big\{z\in\gZ: \ \alpha_0 f_0(z)+\sum_{i=1}^q \alpha_i f_i(z)\ge 0\Big\} \] we have, for each $j=1,\dots,q$, \[ \int_{\gZ^{(1)}(\alpha)} w_j\,d\mu \;=\; \frac12\int_{\gZ} w_j\,d\mu. \] Equivalently, the two parts $\gZ^{(1)}(\alpha)$ and $\gZ\setminus \gZ^{(1)}(\alpha)$ give equal $w_j$-mass for all $j=1,\dots,q$.

**Lean.** `Papers.GeneralFunctional.HamSandwich` — `lean/Papers/GeneralFunctional/T18.lean:22`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $(\gZ,\mu)$ be a measure space. | `Z : Type*`<br>`μ : Measure Z` |
| Assume there are bounded $\mu$-measurable functions $f_0,f_1,\dots,f_q:\gZ\to\R$ that are linearly independent modulo $\mu$-null sets, i.e., for any $(\lambda_0,\dots,\lambda_q)\neq 0$, | `q : ℕ`<br>`f : Fin (q + 1) → Z → ℝ`<br>`hfamily : Assumptions.HamSandwichFunctionFamily μ q f` |
| \[ \mu\left(\Big\{z\in\gZ:\ \sum_{i=0}^q \lambda_i f_i(z)=0\Big\}\right)=0. \] | `hfamily : Assumptions.HamSandwichFunctionFamily μ q f` |
| Let $w_1,\dots,w_q\in L^1(\mu)$ be $\mu$-integrable (not necessarily nonnegative). | `w : Fin q → Z → ℝ`<br>`hweights : Assumptions.HamSandwichIntegrableWeights μ q w` |
| Then there exists a vector $\alpha=(\alpha_0,\alpha_1,\dots,\alpha_q)\in\R^{q+1}\setminus\{0\}$ such that with | then `∃ a : Fin (q + 1) → ℝ,`<br>then `a ≠ 0` |
| \[ \gZ^{(1)}(\alpha):=\Big\{z\in\gZ: \ \alpha_0 f_0(z)+\sum_{i=1}^q \alpha_i f_i(z)\ge 0\Big\} \] | — (no Lean counterpart recorded) |
| we have, for each $j=1,\dots,q$, | `∀ j` |
| \[ \int_{\gZ^{(1)}(\alpha)} w_j\,d\mu \;=\; \frac12\int_{\gZ} w_j\,d\mu. \] | then `(∫ z in {z | 0 ≤ coefficientFunction f a z}, w j z ∂μ) = (1 / 2 : ℝ) * ∫ z, w j z ∂μ` |
| Equivalently, the two parts $\gZ^{(1)}(\alpha)$ and $\gZ\setminus \gZ^{(1)}(\alpha)$ give equal $w_j$-mass for all $j=1,\dots,q$. | `∀ j`<br>then `(∫ z in {z | 0 ≤ coefficientFunction f a z}, w j z ∂μ) = (1 / 2 : ℝ) * ∫ z, w j z ∂μ` |

Lean also declares what the paper leaves implicit (the objects and their types): `MeasurableSpace Z`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: Assume there are bounded $\mu$-measurable functions $f_0,f_1,\dots,f_q:\gZ\to\R$ that are linearly independent modulo $\mu$-null sets, i.e., for any $(\lambda_0,\dots,\lambda_q)\neq 0$, \[ \mu\left(\Big\{z\in\gZ:\ \sum_{i=0}^q \lambda_i f_i(z)=0\Big\}\right)=0. \] → `HamSandwichFunctionFamily` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:67`)
- condition of the paper: Let $w_1,\dots,w_q\in L^1(\mu)$ be $\mu$-integrable (not necessarily nonnegative). → `HamSandwichIntegrableWeights` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:82`)

## Corollary B.1

**Statement.** \label{cor:ham-sandwich-implication} Under the assumptions in Theorem \ref{thm:ham-sandwich}, for any positive integer $m$ there exists a partition $\{B_j\}_{j=1}^M$ of $\gZ$ with $M=2^m$ such that \begin{equation} \int_{B_j}w_i(z)\,d\mu = \frac{1}{M}\int_{\gZ}w_i(z)\,d\mu,\quad \forall 1\leq i\leq q, 1\leq j\leq M. \end{equation}

**Lean.** `Papers.GeneralFunctional.CorHamSandwichImplication` — `lean/Papers/GeneralFunctional/T19.lean:20`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under the assumptions in Theorem \ref{thm:ham-sandwich}, for any positive integer $m$ there exists a partition $\{B_j\}_{j=1}^M$ of $\gZ$ with $M=2^m$ such that | `hfamily : Assumptions.HamSandwichFunctionFamily μ q f`<br>`hweights : Assumptions.HamSandwichIntegrableWeights μ q w`<br>`m : ℕ`<br>`_hm : Assumptions.IteratedPartitionInteger m`<br>then `∃ B : Fin (2 ^ m) → Set Z,`<br>`∀ i j`<br>`i ≠ j`<br>then `Disjoint (B i) (B j)`<br>then `(⋃ j, B j) = Set.univ` |
| \begin{equation} \int_{B_j}w_i(z)\,d\mu = \frac{1}{M}\int_{\gZ}w_i(z)\,d\mu,\quad | then `(∫ z in B j, w i z ∂μ) = (1 / (2 ^ m : ℕ) : ℝ) * ∫ z, w i z ∂μ` |
| \forall 1\leq i\leq q, | `∀ j i` |
| 1\leq j\leq M. \end{equation} | `∀ j i` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z : Type*`, `MeasurableSpace Z`, `μ : Measure Z`, `q : ℕ`, `f : Fin (q + 1) → Z → ℝ`, `w : Fin q → Z → ℝ`, `∀ j`.

Lean concludes what the paper's text does not state: `MeasurableSet (B j)`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: for any positive integer $m$ → `IteratedPartitionInteger` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:87`)
- condition of the paper: Assume there are bounded $\mu$-measurable functions $f_0,f_1,\dots,f_q:\gZ\to\R$ that are linearly independent modulo $\mu$-null sets, i.e., for any $(\lambda_0,\dots,\lambda_q)\neq 0$, \[ \mu\left(\Big\{z\in\gZ:\ \sum_{i=0}^q \lambda_i f_i(z)=0\Big\}\right)=0. \] → `HamSandwichFunctionFamily` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:67`)
- condition of the paper: Let $w_1,\dots,w_q\in L^1(\mu)$ be $\mu$-integrable (not necessarily nonnegative). → `HamSandwichIntegrableWeights` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:82`)

## Lemma B.1

**Statement (corrected).** Let $(G,K)$ be a feasible joint perturbation at $(\hat{P},\hat{Q})$ in the sense of Definition~\ref{def:joint-perturbation}, and suppose that $(G,K)$ is $Z_1$-modulation closed at $(\hat{P},\hat{Q})$ with modulation radius $r_{G,K}^{\mathrm{mod}}>0$ (Definition~\ref{def:z1-modulation-closure}). For any function $\psi:\gZ_1\to\R$ uniformly bounded by $C_{\psi}>0$, define the $Z_1$-modulated signed measures $(G_{\psi},K_{\psi})$ by \[ \frac{\dd G_{\psi}}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K_{\psi}}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] Then under the assumptions in Section~\ref{subsec:main-asmp}, $(G_{\psi},K_{\psi})$ is a feasible joint perturbation at $(\hat{P},\hat{Q})$ with feasible radius $C_{\psi}^{-1}r_{G,K}^{\mathrm{mod}}$ as long as the centering conditions $G_{\psi}(\gO)=0$ and $K_{\psi}(\gZ)=0$ hold. In this case, for all $z=(z_1,z_2)\in\gZ$ and all $|s|\leq C_{\psi}^{-1}r_{G,K}^{\mathrm{mod}}$, we have \begin{equation*} \gamma\big(z;\hat{P}+sG_{\psi}\big) = \gamma\big(z;\hat{P}+(s\psi(z_1))G\big),\quad \alpha\big(z;\hat{P}+sG_{\psi},\hat{Q}+sK_{\psi}\big) = \alpha\big(z;\hat{P}+(s\psi(z_1))G,\hat{Q}+(s\psi(z_1))K\big), \end{equation*} where, on the right-hand side, $\eta(z;\hat{P}+(s\psi(z_1))G,\hat{Q}+(s\psi(z_1))K)$ is a shorthand for evaluating $\eta$ along the original path $(\hat{P}+tG,\hat{Q}+tK)$ at $t=s\psi(z_1)$ (and for $\gamma$ the $Q$-argument is ignored).

The correction states this result with 1 corollary, set out after it.

**Lean.** `Papers.GeneralFunctional.PopulationLawBump.population_unified_bump_complete_law` — `lean/Papers/GeneralFunctional/Helpers/PopulationLawBump.lean:20`

**Status.** proved in Lean (the corrected statement), under 5 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $(G,K)$ be a feasible joint perturbation at $(\hat{P},\hat{Q})$ in the sense of Definition~\ref{def:joint-perturbation}, | `P : ProbabilityMeasure ((Z₁ × Z₂) × W)`<br>`Q : ProbabilityMeasure (Z₁ × Z₂)`<br>`hAnchor : (P,Q) ∈ FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling`<br>`d : RawDirection (Z₁ × Z₂) W`<br>`Measurable d.1`<br>`Integrable d.1 ((μ₁.prod μ₂).prod μW)`<br>`Measurable d.2`<br>`Integrable d.2 (μ₁.prod μ₂)`<br>`hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q d rmod` |
| and suppose that $(G,K)$ is $Z_1$-modulation closed at $(\hat{P},\hat{Q})$ with modulation radius $r_{G,K}^{\mathrm{mod}}>0$ (Definition~\ref{def:z1-modulation-closure}). | `rmod : ℝ`<br>`hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q d rmod` |
| For any function $\psi:\gZ_1\to\R$ uniformly bounded by $C_{\psi}>0$, define the $Z_1$-modulated signed measures $(G_{\psi},K_{\psi})$ by | `ψ : Z₁ → ℝ`<br>`C : ℝ`<br>`hψ : Assumptions.BumpFunctionBounded ψ C` |
| \[ \frac{\dd G_{\psi}}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad | — (no Lean counterpart recorded) |
| \frac{\dd K_{\psi}}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] | — (no Lean counterpart recorded) |
| Then under the assumptions in Section~\ref{subsec:main-asmp}, $(G_{\psi},K_{\psi})$ is a feasible joint perturbation at $(\hat{P},\hat{Q})$ with feasible radius $C_{\psi}^{-1}r_{G,K}^{\mathrm{mod}}$ as long as the centering conditions $G_{\psi}(\gO)=0$ | ≈ `hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`<br>≈ `hNormK : IsDirectionNorm (μ₁.prod μ₂) normK`<br>≈ `hModG : BumpPresentationComponents.Family.NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG`<br>≈ `hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK`<br>≈ `hOwner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) γClass αClass Γγ Γα valueγ valueα`<br>≈ `hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) b₀ b₁`<br>≈ `hr : 0 < r`<br>≈ `hct : 0 < ct`<br>≈ `hL₁ : 0 ≤ L₁`<br>≈ `hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα`<br>≈ `hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα L₁ L₂`<br>≈ `hConvex : Convex ℝ M`<br>`hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)`<br>≈ then `Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2)`<br>≈ `∀ s : ℝ`<br>≈ `|s| ≤ C⁻¹*rmod`<br>≈ then `∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ B : ProbabilityMeasure (Z₁ × Z₂),`<br>≈ then `(A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure + s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)`<br>≈ then `(B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure + s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2)`<br>≈ then `(A,B) ∈ FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling`<br>≈ then `densityDistance ((μ₁.prod μ₂).prod μW) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) A) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) < ⊤`<br>≈ then `densityDistance (μ₁.prod μ₂) ((AdmissibleDensityChoices.target μ₁ μ₂) B) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) < ⊤` |
| and $K_{\psi}(\gZ)=0$ hold. | `hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)` |
| In this case, for all $z=(z_1,z_2)\in\gZ$ and all $\|s\|\leq C_{\psi}^{-1}r_{G,K}^{\mathrm{mod}}$, we have | then `PopulationBumpPresentation.CompatibleNuisanceVersions μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod γClass αClass valueγ valueα` |
| \begin{equation*} \gamma\big(z;\hat{P}+sG_{\psi}\big) = \gamma\big(z;\hat{P}+(s\psi(z_1))G\big),\quad | then `PopulationBumpPresentation.CompatibleNuisanceVersions μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod γClass αClass valueγ valueα` |
| \alpha\big(z;\hat{P}+sG_{\psi},\hat{Q}+sK_{\psi}\big) = \alpha\big(z;\hat{P}+(s\psi(z_1))G,\hat{Q}+(s\psi(z_1))K\big), \end{equation*} | then `PopulationBumpPresentation.CompatibleNuisanceVersions μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod γClass αClass valueγ valueα` |
| where, on the right-hand side, $\eta(z;\hat{P}+(s\psi(z_1))G,\hat{Q}+(s\psi(z_1))K)$ is a shorthand for evaluating $\eta$ along the original path $(\hat{P}+tG,\hat{Q}+tK)$ at $t=s\psi(z_1)$ (and for $\gamma$ the $Q$-argument is ignored). | — (no Lean counterpart recorded) |

A row marked ≈ was given these phrases with many rows of its result at once, not on its own.

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `b₀ b₁ : ℝ`, `r ct L₁ L₂ : ℝ`, `let αRef := referenceAlphaShadow μ₁ μ₂ valueα (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)`, `∀ A B f g`.

Lean assumes conditions that the paper's text does not state: `RegularBase μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) η A B f g`, `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`.

Lean concludes what the paper's text does not state: `RepresentsDensity ((μ₁.prod μ₂).prod μW) A (Definitions.affineDensity ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) (modulateRaw ψ d).1 s)`, `RepresentsDensity (μ₁.prod μ₂) B (Definitions.affineDensity ((AdmissibleDensityChoices.target μ₁ μ₂) Q) (modulateRaw ψ d).2 s)`, `BumpPresentationComponents.Full.CompatibleBumpPresentations μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) d rmod`, `∃ η : ℝ,`, `0 < η`, `η ≤ r`, `η ≤ b₀ / 2`, `Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αRef A B) (rawAlpha valueα f g)`, `∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),`, `HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0`, `HasDerivAt (fun t => αRef (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0`, `HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0`, `HasDerivAt (fun t => αRef (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0`, `(vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z)`, `(vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The function $\psi:\gZ_1\to\R$ is measurable and satisfies $|\psi(z_1)|\le C_{\psi}$ for every $z_1\in\gZ_1$, where $C_{\psi}>0$. → `Pin40` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:159`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- condition of the paper: $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and → `JointDirectionMassAndDensity` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:76`)
- condition of the paper: there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] → `JointDirectionLocalPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:86`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{lemma:bump-derivative} Let $(G,K)$ be a feasible joint perturbation at $(\hat{P},\hat{Q})$ in the sense of Definition~\ref{def:joint-perturbation}, and suppose that $(G,K)$ is $Z_1$-modulation closed at $(\hat{P},\hat{Q})$ with modulation radius $r_{G,K}^{\mathrm{mod}}>0$ (Definition~\ref{def:z1-modulation-closure}). → `BumpModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/ModulationAssumptions.lean:43`)
- condition of the paper: For any function $\psi:\gZ_1\to\R$ uniformly bounded by $C_{\psi}>0$ → `BumpFunctionBounded` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:191`)
- condition of the paper: as long as the centering conditions $G_{\psi}(\gO)=0$ and $K_{\psi}(\gZ)=0$ hold. → `BumpCentering` (`lean/Papers/GeneralFunctional/Helpers/ModulationAssumptions.lean:57`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- condition of the paper: Accordingly, all directional derivatives in the lower bound will be taken along feasible \emph{joint} perturbations $(G,K)$. → `MainAsmpFeasibleJointDirections` (`lean/Papers/GeneralFunctional/Helpers/ModulationAssumptions.lean:111`)
- definition of the paper: \label{subsec:main-asmp} Our goal is to understand the best possible (minimax) accuracy for estimating a semiparametric functional \eqref{eq:parameter-of-interest} when the underlying data-generating mechanisms are only partially identified through first-stage nuisance estimates. As in the ATE analysis, we work in a deliberately \emph{structure-agnostic} fashion: we treat the first-stage learners as black boxes, and we quantify their quality only through $L^2$-type error tolerances. In this section we formalize the general lower bound framework by specifying (i) the risk criterion and the data-generating experiment, (ii) the uncertainty set of distribution pairs compatible with given nuisance-error tolerances, and (iii) the regularity and curvature conditions under which our lower-bound constructions operate. → `MainAssumptionsSectionContext` (`lean/Papers/GeneralFunctional/Basic.lean:27`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Corollary B.1.1

**Statement (a corollary the correction of Lemma B.1 splits off; the original paper does not state it).** Suppose the conditions of Lemma~\ref{lemma:bump-derivative} hold, including the centering conditions $G_{\psi}(\gO)=0$ and $K_{\psi}(\gZ)=0$. Suppose in addition that $(G,K)$ has finite $\mathcal T$-norm. Then the $L^2$ derivatives of $\gamma$ and $\alpha$ along their law paths supplied by Assumption~\ref{asmp:regularity}(1) satisfy \[ \begin{aligned} \gamma_P'(z;\hat{P})[G_{\psi}] &=\psi(z_1)\gamma_P'(z;\hat{P})[G],\\ \alpha_{(P,Q)}'(z;\hat{P},\hat{Q})[G_{\psi},K_{\psi}] &=\psi(z_1)\alpha_{(P,Q)}'(z;\hat{P},\hat{Q})[G,K], \qquad\forall z=(z_1,z_2)\in\gZ. \end{aligned} \] These derivative equalities hold in the statistical $L^2$ classes; their pointwise displays use compatible representatives.

**Lean.** `Papers.GeneralFunctional.PopulationBumpDerivatives.population_bump_reference_derivatives_law` — `lean/Papers/GeneralFunctional/Helpers/PopulationLawBumpDerivatives.lean:34`

**Status.** proved in Lean, under 5 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose the conditions of Lemma~\ref{lemma:bump-derivative} hold, including the centering conditions $G_{\psi}(\gO)=0$ | `hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`<br>`hNormK : IsDirectionNorm (μ₁.prod μ₂) normK`<br>`hModG : BumpPresentationComponents.Family.NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG`<br>`hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK`<br>`hOwner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) γClass αClass Γγ Γα valueγ valueα`<br>`hAnchor : (P,Q) ∈ FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling`<br>`hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) b₀ b₁`<br>`hr : 0 < r`<br>`hct : 0 < ct`<br>`hL₁ : 0 ≤ L₁`<br>`hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα`<br>`hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) normG normK r valueγ valueα L₁ L₂`<br>`hConvex : Convex ℝ M`<br>`hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂) (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) P Q d rmod`<br>`hψ : Assumptions.BumpFunctionBounded ψ C`<br>`hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)` |
| and $K_{\psi}(\gZ)=0$. | `hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)` |
| Suppose in addition that $(G,K)$ has finite $\mathcal T$-norm. | `FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d` |
| Then the $L^2$ derivatives of $\gamma$ and $\alpha$ along their law paths supplied by Assumption~\ref{asmp:regularity}(1) satisfy | then `∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),`<br>then `HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0`<br>then `HasDerivAt (fun t => αRef (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0`<br>then `HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0`<br>then `HasDerivAt (fun t => αRef (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0` |
| \[ \begin{aligned} \gamma_P'(z;\hat{P})[G_{\psi}] &=\psi(z_1)\gamma_P'(z;\hat{P})[G],\\ \alpha_{(P,Q)}'(z;\hat{P},\hat{Q})[G_{\psi},K_{\psi}] &=\psi(z_1)\alpha_{(P,Q)}'(z;\hat{P},\hat{Q})[G,K], \qquad\forall z=(z_1,z_2)\in\gZ. \end{aligned} \] | then `(vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z)`<br>then `(vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)` |
| These derivative equalities hold in the statistical $L^2$ classes; | then `(vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z)`<br>then `(vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z)` |
| their pointwise displays use compatible representatives. | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop`, `P : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Q : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `b₀ b₁ : ℝ`, `r ct L₁ L₂ : ℝ`, `d : RawDirection (Z₁ × Z₂) W`, `rmod : ℝ`, `ψ : Z₁ → ℝ`, `C : ℝ`, `let αRef := referenceAlphaShadow μ₁ μ₂ valueα (AdmissibleDensityChoices.training μ₁ μ₂ μW M) (AdmissibleDensityChoices.target μ₁ μ₂)`, `∀ A B f g`.

Lean assumes conditions that the paper's text does not state: `RegularBase μ₁ μ₂ μW M (FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling) ((AdmissibleDensityChoices.training μ₁ μ₂ μW M) P) ((AdmissibleDensityChoices.target μ₁ μ₂) Q) η A B f g`.

Lean concludes what the paper's text does not state: `∃ η : ℝ,`, `0 < η`, `η ≤ r`, `η ≤ b₀ / 2`, `Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αRef A B) (rawAlpha valueα f g)`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The function $\psi:\gZ_1\to\R$ is measurable and satisfies $|\psi(z_1)|\le C_{\psi}$ for every $z_1\in\gZ_1$, where $C_{\psi}>0$. → `Pin40` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:159`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)

## Corollary B.3

**Statement (corrected).** Assume \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, and \ref{asmp:main}. Let $(G_0,K_0)$ be the $\gamma$-invariant direction pair in Assumption~\ref{asmp:main}, and suppose it is $Z_1$-modulation closed with radius $r_{G_0,K_0}^{\mathrm{mod}}>0$. There is a constant $\bar c_t\in(0,c_t]$, fixed with the anchor and the direction pairs before the sample size, nuisance-error tolerances, and modulation function are chosen, for which all conditions of Assumptions~\ref{asmp:regularity} and~\ref{asmp:main} remain valid with the same direction pairs and constants after replacing $c_t$ by $\bar c_t$. For every bounded measurable $\psi:\gZ_1\to\R$, define $(G_{0\psi},K_{0\psi})$ as in Lemma~\ref{lemma:bump-derivative}. If $\psi\equiv0$, then $\gamma(\cdot;\hat P+sG_{0\psi})=\gamma(\cdot;\hat P)$ for every real $s$. Otherwise, whenever $G_{0\psi}(\gO)=K_{0\psi}(\gZ)=0$, \[ \gamma(\cdot;\hat P+sG_{0\psi})=\gamma(\cdot;\hat P), \qquad |s|\le \|\psi\|_\infty^{-1} \min\{\bar c_t,r_{G_0,K_0}^{\mathrm{mod}}\}. \]

**Lean.** `Papers.GeneralFunctional.PopulationLawRadius.Physical.SourceCorBumpInvarianceSelectedRadiusLaw` — `lean/Papers/GeneralFunctional/Helpers/PopulationLawRadius.lean:210`

**Status.** proved in Lean (the corrected statement), under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Assume \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, | `hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV) P Q (pChosen P) (qChosen Q) b₀ b₁`<br>`hConvex : Assumptions.SliceClassConvex μV μW M`<br>`hr : 0 < r`<br>`hL₁ : 0 ≤ L₁`<br>`hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μX μV μW M model (pChosen P) (qChosen Q) normG normK r valueγ valueα`<br>`hBounds : Assumptions.NuisanceDerivativesBounded μX μV μW M model P (pChosen P) (qChosen Q) normG normK r valueγ valueα L₁ L₂`<br>`hNeighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`<br>`hTaylor : Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q) normG normK r ct valueγ valueα L₂`<br>`hChange : Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q) normG normK r ct valueγ valueα L₁`<br>`hHessian : Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q) normG normK χ r ct Lχ₂ Lχ₃` |
| and \ref{asmp:main}. | `hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct`<br>`hInv : StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct`<br>`hRect : RawCommonVersionsProposal.LawTwoStepFeasibility μX μV μW model P Q d₀ d₁ e₀ e₁ ct`<br>`hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁`<br>`hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q pChosen qChosen normG normK χ dc` |
| Let $(G_0,K_0)$ be the $\gamma$-invariant direction pair in Assumption~\ref{asmp:main}, | `d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W`<br>`hInv : StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct` |
| and suppose it is $Z_1$-modulation closed with radius $r_{G_0,K_0}^{\mathrm{mod}}>0$. | `r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ`<br>`hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod` |
| There is a constant $\bar c_t\in(0,c_t]$, fixed with the anchor and the direction pairs before the sample size, nuisance-error tolerances, | then `∃ b : ℝ,`<br>then `0 < b`<br>then `b ≤ ct` |
| and modulation function are chosen, for which all conditions of Assumptions~\ref{asmp:regularity} and~\ref{asmp:main} remain valid with the same direction pairs and constants after replacing $c_t$ by $\bar c_t$. | then `Assumptions.MainDirectionsAt μX μV μW model P Q pChosen qChosen normG normK d₀ d₁ e₀ e₁ b`<br>then `StatisticalAnchorInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b`<br>then `RawCommonVersionsProposal.LawTwoStepFeasibility μX μV μW model P Q d₀ d₁ e₀ e₁ b`<br>then `Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃`<br>then `Assumptions.NuisanceTaylorRemainders μX μV μW M model P (pChosen P) (qChosen Q) normG normK r b valueγ valueα L₂`<br>then `Assumptions.FirstDerivativeChanges μX μV μW M model P (pChosen P) (qChosen Q) normG normK r b valueγ valueα L₁`<br>then `Assumptions.TargetHessianBounds μX μV μW M model (pChosen P) (qChosen Q) normG normK χ r b Lχ₂ Lχ₃`<br>then `PopulationMainDirectionsWithLaw μX μV μW model P Q pChosen qChosen normG normK χ γClass αClass false false` |
| For every bounded measurable $\psi:\gZ_1\to\R$, define $(G_{0\psi},K_{0\psi})$ as in Lemma~\ref{lemma:bump-derivative}. | `∀ ψ : X → ℝ`<br>`Assumptions.BumpInvariantFunction ψ` |
| If $\psi\equiv0$, | `∀ x`<br>`ψ x = 0` |
| then $\gamma(\cdot;\hat P+sG_{0\psi})=\gamma(\cdot;\hat P)$ for every real $s$. | `∀ s : ℝ`<br>then `γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P` |
| Otherwise, whenever $G_{0\psi}(\gO)=K_{0\psi}(\gZ)=0$, | `(∃ x, ψ x ≠ 0)`<br>`RawCentered μX μV μW (modulateRaw ψ d₀)` |
| \[ \gamma(\cdot;\hat P+sG_{0\psi})=\gamma(\cdot;\hat P), \qquad | then `γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P` |
| \|s\|\le \\|\psi\\|_\infty^{-1} \min\{\bar c_t,r_{G_0,K_0}^{\mathrm{mod}}\}. \] | `∀ s : ℝ`<br>`|s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod` |

Lean also declares what the paper leaves implicit (the objects and their types): `X V W : Type*`, `MeasurableSpace X`, `MeasurableSpace V`, `MeasurableSpace W`, `μX : Measure X`, `μV : Measure V`, `μW : Measure W`, `SigmaFinite μX`, `SigmaFinite μV`, `SigmaFinite μW`, `M : Set (V × W → ℝ)`, `P : ProbabilityMeasure ((X × V) × W)`, `Q : ProbabilityMeasure (X × V)`, `normG : SignedMeasure ((X × V) × W) → ℝ≥0∞`, `normK : SignedMeasure (X × V) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((X × V) × W) → Lp ℝ 2 (μX.prod μV)`, `αClass : (A : ProbabilityMeasure ((X × V) × W)) → ProbabilityMeasure (X × V) → PopulationL2 A`, `Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV`, `Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV`, `valueγ : X → (V × W → ℝ) → V → ℝ`, `valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ`, `χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ`.

Lean assumes conditions that the paper's text does not state: `hAnchor : (P, Q) ∈ model`, `hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG`, `hNormK : IsDirectionNorm (μX.prod μV) normK`, `hModG : BumpPresentationComponents.Family.NormModulation ((μX.prod μV).prod μW) (fun o => o.1.1) normG`, `hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK`, `hOwner : PopulationNuisanceVersions.CompatibleOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen P Q`.

Lean concludes what the paper's text does not state: `b ≤ rmod`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The function $\psi:\gZ_1\to\R$ is measurable and satisfies $|\psi(z_1)|\le C_{\psi}$ for every $z_1\in\gZ_1$, where $C_{\psi}>0$. → `Pin40` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:159`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The equalities are equalities of the statistical $L^2$ classes. → `SourcePinFixE6546983` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:242`)
- definition of the paper: For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] → `Z1ModulatedMeasures` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:131`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)

## Lemma D.1

**Statement.** \label{lemma:mixture-dist-equal} Let $\pi$ be the uniform distribution over $\{-1,+1\}^{M/2}$. Then, for every $o\in\gX\times\{0,1\}^2$, we have \[ \hat{p}(o)=\int p_{\lambda}(o)\dd\pi(\lambda). \]

**Lean.** `Papers.GeneralFunctional.MixtureDistEqual` — `lean/Papers/GeneralFunctional/Helpers/ATEAlgebra.lean:34`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $\pi$ be the uniform distribution over $\{-1,+1\}^{M/2}$. | then `ateBinaryDensity mhat ghat o = ∫ signs, ateBinaryDensity (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 o ∂Definitions.AteMixingMeasure r hr` |
| Then, for every $o\in\gX\times\{0,1\}^2$, we have | `o : (AteCube K × Bool) × Bool` |
| \[ \hat{p}(o)=\int p_{\lambda}(o)\dd\pi(\lambda). \] | then `ateBinaryDensity mhat ghat o = ∫ signs, ateBinaryDensity (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 o ∂Definitions.AteMixingMeasure r hr` |

Lean also declares what the paper leaves implicit (the objects and their types): `K r : ℕ`, `PX : ProbabilityMeasure (AteCube K)`, `mhat : AteCube K → ℝ`, `ghat : Bool → AteCube K → ℝ`, `c : ℝ`, `B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K)`, `εm εg : ℝ≥0`.

Lean assumes conditions that the paper's text does not state: `hU : (PX : Measure (AteCube K)) = ateCubeReference K`, `hmg : Measurable mhat`, `hgg : ∀ d, Measurable (ghat d)`, `hb : Assumptions.EstimatorMargin mhat ghat c`, `hr : 0 < r`, `hB : Definitions.IsPairedPartition B`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: Every $(m,g)\in\gM_1(\hat P;\eps_{n,m},\eps_{n,g})$ satisfies $\kappa\le m(X)\le1-\kappa$ $P_X$-almost surely for some candidate-specific constant $\kappa>0$. → `SourcePin110` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3306`)
- reading: In this partition construction, $\mu$ is Lebesgue measure on $\gX=[0,1]^K$, so $\mu=P_X=\mathrm{Uniform}([0,1]^K)$. → `SourcePin92CovariateReference` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3283`)
- definition of the paper: \label{lemma:mixture-dist-equal} Let $\pi$ be the uniform distribution over $\{-1,+1\}^{M/2}$. → `AteMixingMeasure` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:196`)
- definition of the paper: \begin{equation} \label{eq:hypothesis-construction} \begin{aligned} g_{\lambda}(0,x) &= \hat{g}(0,x) + \eps_{n,g}\Delta(\lambda,x) (1-\hat{m}(x)+\eps_{n,m}\Delta(\lambda,x)) \\ m_{\lambda}(x) &= \hat{m}(x) + \eps_{n,m}\Delta(\lambda,x) \\ g_{\lambda}(1,x) &= \hat{g}(1,x) + \eps_{n,g}\Delta(\lambda,x) (\hat{m}(x)-\eps_{n,m}\Delta(\lambda,x)). \end{aligned} \end{equation} → `AteAlternatives` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:178`)
- definition of the paper: For \(\lambda=(\lambda_1,\dots,\lambda_{M/2})\in\{-1,+1\}^{M/2}\), define the “bump” \[ \Delta(\lambda,x)=\sum_{i=1}^{M/2}\lambda_i\big(\mathbbm{1}\{x\in B_{2i-1}\}-\mathbbm{1}\{x\in B_{2i}\}\big). \] → `AtePairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:228`)
- definition of the paper: \begin{equation} \label{local-set} \begin{aligned} \gM_1(\hat{P};\eps_{n,m},\eps_{n,g}) = \Bigl\{ & (m,g) \mid \mathrm{supp}(X)=[0,1]^K, P_X=\mathrm{Uniform}\bigl([0,1]^K\bigr), \\ & \Vert g(d,X)-\hat{g}(d,X)\Vert_{P_X,2} \leq \eps_{n,g},\ d\in\{0,1\}, \Vert m(X)-\hat{m}(X)\Vert _{P_X,2} \leq \eps_{n,m}, \\ & 0\leq m(x),g(d,x)\leq 1,\forall x\in[0,1]^K\Bigr\} \end{aligned} \end{equation} → `AteOverlapLocalSet` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3195`)
- condition of the paper: \label{asmp:estimator-bounded} There exists a constant $c\in(0,1/2)$ such that $c \leq \hat{m}(x), \hat{g}(d,x) \leq 1-c$ for all $d\in\{0,1\}$ and $x\in[0,1]^K$. → `EstimatorBounded` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:96`)
- condition of the paper: Choose an integer \(r\ge 1\) and set \(M:=2^r\). Apply Corollary \ref{cor:ham-sandwich-implication} on \((\gX,\mu)\) with the two weight functions \(w_1(x)\equiv 1\) and \(w_2(x):=2\hat m(x)-1\) (with the corollary parameter set to \(r\), so the number of blocks is \(2^r=M\)) to obtain a partition \(B_1,B_2,\dots,B_M\) of \(\gX=[0,1]^K\) such that, for every \(j=1,\dots,M\), \[ \mu(B_j)=\frac{1}{M} \quad\text{and}\quad \int_{B_j}w_2(x)\,d\mu(x)=\frac{1}{M}\int_{\gX}w_2(x)\,d\mu(x). \] Pair the blocks as \((B_1,B_2),(B_3,B_4),\dots,(B_{M-1},B_M)\). The choice \(w_1\equiv 1\) enforces uniform block measure (used in Lemma \ref{lemma:hellinger-bound-ate} to get \(p_j=2/M\)), while balancing \(w_2\) ensures \(\E[\Delta(\lambda,X)\,(2\hat m(X)-1)]=0\), which cancels the linear term in Lemma \ref{lemma:ate-separation}. → `UniformAteSelectedPartition` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:220`)
- condition of the paper: In the standalone ATE lower-bound class $gM_1(\hat P;\eps_{n,m},\eps_{n,g})$, every candidate additionally satisfies overlap: there exists $\kappa>0$ such that $\kappa\le m(X)\le1-\kappa$ almost surely under $P_X$. The margin may depend on the candidate but not on $X$. The covariate law, nuisance-error constraints and outcome-probability ranges are as displayed. → `SourcePinOwner13` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3292`)

## Lemma D.2

**Statement.** \label{lemma:inside-uncertainty-set} If $\eps_{n,m},\eps_{n,g}\leq c$, then for all $x\in\gX$ and $d\in\{0,1\}$ we have $0\leq m_{\lambda}(x)\leq 1$ and $0\leq g_{\lambda}(d,x)\leq 1$, and \[ \|g_{\lambda}(d,X)-\hat{g}(d,X)\|_{P_X,2}\leq\eps_{n,g}, \qquad \|m_{\lambda}(X)-\hat{m}(X)\|_{P_X,2}\leq\eps_{n,m}. \]

**Lean.** `Papers.GeneralFunctional.OverlapLowerClassRepair.paired_closed_bounds_and_overlap_if_strict` — `lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3039`

**Status.** proved in Lean, under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| If $\eps_{n,m},\eps_{n,g}\leq c$, | `hs : Assumptions.AteAlternativeRadiiSmall εm εg c` |
| then for all $x\in\gX$ | then `IsAteNuisancePair mg.1 mg.2` |
| and $d\in\{0,1\}$ we have $0\leq m_{\lambda}(x)\leq 1$ | then `IsAteNuisancePair mg.1 mg.2`<br>then `Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg` |
| and $0\leq g_{\lambda}(d,x)\leq 1$, | then `IsAteNuisancePair mg.1 mg.2` |
| and \[ \\|g_{\lambda}(d,X)-\hat{g}(d,X)\\|_{P_X,2}\leq\eps_{n,g}, \qquad | then `Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg` |
| \\|m_{\lambda}(X)-\hat{m}(X)\\|_{P_X,2}\leq\eps_{n,m}. \] | then `Assumptions.AteNuisanceEstimationError PX mg.1 mhat mg.2 ghat εm εg` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `PX : ProbabilityMeasure X`, `mhat : X → ℝ`, `ghat : Bool → X → ℝ`, `c : ℝ`, `εm εg : ℝ≥0`, `r : ℕ`, `B : Fin (2^(r-1)) × Bool → Set X`, `signs : Fin (2^(r-1)) → Bool`, `let mg := Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)`.

Lean assumes conditions that the paper's text does not state: `hmg : Measurable mhat`, `hgg : ∀ d,Measurable (ghat d)`, `hb : Assumptions.EstimatorMargin mhat ghat c`, `hr : 0 < r`, `hB : Definitions.IsPairedPartition B`, `(εm : ℝ) < c`.

Lean concludes what the paper's text does not state: `HasUniformOverlap PX mg.1`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: Every $(m,g)\in\gM_1(\hat P;\eps_{n,m},\eps_{n,g})$ satisfies $\kappa\le m(X)\le1-\kappa$ $P_X$-almost surely for some candidate-specific constant $\kappa>0$. → `SourcePin110` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3306`)
- reading: In this partition construction, $\mu$ is Lebesgue measure on $\gX=[0,1]^K$, so $\mu=P_X=\mathrm{Uniform}([0,1]^K)$. → `SourcePin92CovariateReference` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3283`)
- condition of the paper: If $\eps_{n,m},\eps_{n,g}\leq c$ → `AteAlternativeRadiiSmall` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:126`)
- definition of the paper: \begin{equation} \label{eq:hypothesis-construction} \begin{aligned} g_{\lambda}(0,x) &= \hat{g}(0,x) + \eps_{n,g}\Delta(\lambda,x) (1-\hat{m}(x)+\eps_{n,m}\Delta(\lambda,x)) \\ m_{\lambda}(x) &= \hat{m}(x) + \eps_{n,m}\Delta(\lambda,x) \\ g_{\lambda}(1,x) &= \hat{g}(1,x) + \eps_{n,g}\Delta(\lambda,x) (\hat{m}(x)-\eps_{n,m}\Delta(\lambda,x)). \end{aligned} \end{equation} → `AteAlternatives` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:178`)
- definition of the paper: For \(\lambda=(\lambda_1,\dots,\lambda_{M/2})\in\{-1,+1\}^{M/2}\), define the “bump” \[ \Delta(\lambda,x)=\sum_{i=1}^{M/2}\lambda_i\big(\mathbbm{1}\{x\in B_{2i-1}\}-\mathbbm{1}\{x\in B_{2i}\}\big). \] → `AtePairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:228`)
- definition of the paper: \begin{equation} \label{local-set} \begin{aligned} \gM_1(\hat{P};\eps_{n,m},\eps_{n,g}) = \Bigl\{ & (m,g) \mid \mathrm{supp}(X)=[0,1]^K, P_X=\mathrm{Uniform}\bigl([0,1]^K\bigr), \\ & \Vert g(d,X)-\hat{g}(d,X)\Vert_{P_X,2} \leq \eps_{n,g},\ d\in\{0,1\}, \Vert m(X)-\hat{m}(X)\Vert _{P_X,2} \leq \eps_{n,m}, \\ & 0\leq m(x),g(d,x)\leq 1,\forall x\in[0,1]^K\Bigr\} \end{aligned} \end{equation} → `AteOverlapLocalSet` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3195`)
- condition of the paper: \label{asmp:estimator-bounded} There exists a constant $c\in(0,1/2)$ such that $c \leq \hat{m}(x), \hat{g}(d,x) \leq 1-c$ for all $d\in\{0,1\}$ and $x\in[0,1]^K$. → `EstimatorBounded` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:96`)
- condition of the paper: Choose an integer \(r\ge 1\) and set \(M:=2^r\). Apply Corollary \ref{cor:ham-sandwich-implication} on \((\gX,\mu)\) with the two weight functions \(w_1(x)\equiv 1\) and \(w_2(x):=2\hat m(x)-1\) (with the corollary parameter set to \(r\), so the number of blocks is \(2^r=M\)) to obtain a partition \(B_1,B_2,\dots,B_M\) of \(\gX=[0,1]^K\) such that, for every \(j=1,\dots,M\), \[ \mu(B_j)=\frac{1}{M} \quad\text{and}\quad \int_{B_j}w_2(x)\,d\mu(x)=\frac{1}{M}\int_{\gX}w_2(x)\,d\mu(x). \] Pair the blocks as \((B_1,B_2),(B_3,B_4),\dots,(B_{M-1},B_M)\). The choice \(w_1\equiv 1\) enforces uniform block measure (used in Lemma \ref{lemma:hellinger-bound-ate} to get \(p_j=2/M\)), while balancing \(w_2\) ensures \(\E[\Delta(\lambda,X)\,(2\hat m(X)-1)]=0\), which cancels the linear term in Lemma \ref{lemma:ate-separation}. → `UniformAteSelectedPartition` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:220`)
- condition of the paper: In the standalone ATE lower-bound class $gM_1(\hat P;\eps_{n,m},\eps_{n,g})$, every candidate additionally satisfies overlap: there exists $\kappa>0$ such that $\kappa\le m(X)\le1-\kappa$ almost surely under $P_X$. The margin may depend on the candidate but not on $X$. The covariate law, nuisance-error constraints and outcome-probability ranges are as displayed. → `SourcePinOwner13` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3292`)
- condition of the paper: The displayed probability-range and nuisance-error bounds hold under $\eps_{n,m},\eps_{n,g}\le c$. Membership in the ATE lower-bound class additionally requires the constructed propensity to satisfy overlap. The sufficient condition $\eps_{n,m}<c$ supplies this property, and vanishing radii guarantee that condition in the asymptotic argument. → `SourcePinOwner16` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3406`)

## Lemma D.3

**Statement.** \label{lemma:hellinger-bound-ate} For any $\delta>0$, if $M\geq\max\{n, (2Cn^2)/(c^4\delta)\}$ where $C$ is the constant in Theorem \ref{semi-param-thm} with $A=2c^{-2}$, then we have \begin{equation} H^2(\hat{P}^{\otimes n}, \int P_{\lambda}^{\otimes n}\dd\pi(\lambda))\leq\delta. \end{equation}

**Lean.** `Papers.GeneralFunctional.HellingerBoundAte` — `lean/Papers/GeneralFunctional/Helpers/ATEHellinger.lean:29`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For any $\delta>0$, | `c δ : ℝ`<br>`hsize : Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ` |
| if $M\geq\max\{n, (2Cn^2)/(c^4\delta)\}$ where $C$ is the constant in Theorem \ref{semi-param-thm} with $A=2c^{-2}$, | `hsize : Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ` |
| then we have | — (no Lean counterpart recorded) |
| \begin{equation} H^2(\hat{P}^{\otimes n}, \int P_{\lambda}^{\otimes n}\dd\pi(\lambda))\leq\delta. \end{equation} | `let p := fun sample : Fin n → ((AteCube K × Bool) × Bool) => ∏ i, ateBinaryDensity mhat ghat (sample i)`<br>`let q := fun sample : Fin n → ((AteCube K × Bool) × Bool) => ∫ signs, (∏ i, ateBinaryDensity (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 (sample i)) ∂Definitions.AteMixingMeasure r hr`<br>then `Causalean.Stat.hellingerSqDensity (Measure.pi (fun _ : Fin n => μ)) p q ≤ δ` |

Lean also declares what the paper leaves implicit (the objects and their types): `K n r : ℕ`, `PX : ProbabilityMeasure (AteCube K)`, `mhat : AteCube K → ℝ`, `ghat : Bool → AteCube K → ℝ`, `εm εg : ℝ≥0`, `B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K)`, `let μ := (((PX : Measure _).prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`.

Lean assumes conditions that the paper's text does not state: `hn : 0 < n`, `hr : 0 < r`, `hU : (PX : Measure _) = ateCubeReference K`, `hm : Measurable mhat`, `hg : ∀ d, Measurable (ghat d)`, `hb : Assumptions.EstimatorMargin mhat ghat c`, `hs : Assumptions.Pin7 εm εg c`, `hB : Definitions.IsPairedPartition B`, `hpartition : Assumptions.AteSelectedPartition (PX : Measure _) mhat r B`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $\max\{\eps_{n,m},\eps_{n,g}\}\le c$. → `Pin7` (`lean/Papers/GeneralFunctional/Helpers/ATEReadings.lean:22`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: Every $(m,g)\in\gM_1(\hat P;\eps_{n,m},\eps_{n,g})$ satisfies $\kappa\le m(X)\le1-\kappa$ $P_X$-almost surely for some candidate-specific constant $\kappa>0$. → `SourcePin110` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3306`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: In this partition construction, $\mu$ is Lebesgue measure on $\gX=[0,1]^K$, so $\mu=P_X=\mathrm{Uniform}([0,1]^K)$. → `SourcePin92CovariateReference` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3283`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- condition of the paper: For any $\delta>0$, if $M\geq\max\{n, (2Cn^2)/(c^4\delta)\}$ where $C$ is the constant in Theorem \ref{semi-param-thm} with $A=2c^{-2}$ → `AteHellingerPartitionSize` (`lean/Papers/GeneralFunctional/Helpers/ATEPartitions.lean:37`)
- definition of the paper: \begin{equation} \label{eq:hypothesis-construction} \begin{aligned} g_{\lambda}(0,x) &= \hat{g}(0,x) + \eps_{n,g}\Delta(\lambda,x) (1-\hat{m}(x)+\eps_{n,m}\Delta(\lambda,x)) \\ m_{\lambda}(x) &= \hat{m}(x) + \eps_{n,m}\Delta(\lambda,x) \\ g_{\lambda}(1,x) &= \hat{g}(1,x) + \eps_{n,g}\Delta(\lambda,x) (\hat{m}(x)-\eps_{n,m}\Delta(\lambda,x)). \end{aligned} \end{equation} → `AteAlternatives` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:178`)
- definition of the paper: For \(\lambda=(\lambda_1,\dots,\lambda_{M/2})\in\{-1,+1\}^{M/2}\), define the “bump” \[ \Delta(\lambda,x)=\sum_{i=1}^{M/2}\lambda_i\big(\mathbbm{1}\{x\in B_{2i-1}\}-\mathbbm{1}\{x\in B_{2i}\}\big). \] → `AtePairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:228`)
- definition of the paper: \begin{equation} \label{local-set} \begin{aligned} \gM_1(\hat{P};\eps_{n,m},\eps_{n,g}) = \Bigl\{ & (m,g) \mid \mathrm{supp}(X)=[0,1]^K, P_X=\mathrm{Uniform}\bigl([0,1]^K\bigr), \\ & \Vert g(d,X)-\hat{g}(d,X)\Vert_{P_X,2} \leq \eps_{n,g},\ d\in\{0,1\}, \Vert m(X)-\hat{m}(X)\Vert _{P_X,2} \leq \eps_{n,m}, \\ & 0\leq m(x),g(d,x)\leq 1,\forall x\in[0,1]^K\Bigr\} \end{aligned} \end{equation} → `AteOverlapLocalSet` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3195`)
- condition of the paper: \label{asmp:estimator-bounded} There exists a constant $c\in(0,1/2)$ such that $c \leq \hat{m}(x), \hat{g}(d,x) \leq 1-c$ for all $d\in\{0,1\}$ and $x\in[0,1]^K$. → `EstimatorBounded` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:96`)
- condition of the paper: where $\eps_{n,m},\eps_{n,g} = o(1)\quad (n\to +\infty).$ → `AteRadiiVanish` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:114`)
- condition of the paper: Choose an integer \(r\ge 1\) and set \(M:=2^r\). Apply Corollary \ref{cor:ham-sandwich-implication} on \((\gX,\mu)\) with the two weight functions \(w_1(x)\equiv 1\) and \(w_2(x):=2\hat m(x)-1\) (with the corollary parameter set to \(r\), so the number of blocks is \(2^r=M\)) to obtain a partition \(B_1,B_2,\dots,B_M\) of \(\gX=[0,1]^K\) such that, for every \(j=1,\dots,M\), \[ \mu(B_j)=\frac{1}{M} \quad\text{and}\quad \int_{B_j}w_2(x)\,d\mu(x)=\frac{1}{M}\int_{\gX}w_2(x)\,d\mu(x). \] Pair the blocks as \((B_1,B_2),(B_3,B_4),\dots,(B_{M-1},B_M)\). The choice \(w_1\equiv 1\) enforces uniform block measure (used in Lemma \ref{lemma:hellinger-bound-ate} to get \(p_j=2/M\)), while balancing \(w_2\) ensures \(\E[\Delta(\lambda,X)\,(2\hat m(X)-1)]=0\), which cancels the linear term in Lemma \ref{lemma:ate-separation}. → `UniformAteSelectedPartition` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:220`)
- condition of the paper: In the standalone ATE lower-bound class $gM_1(\hat P;\eps_{n,m},\eps_{n,g})$, every candidate additionally satisfies overlap: there exists $\kappa>0$ such that $\kappa\le m(X)\le1-\kappa$ almost surely under $P_X$. The margin may depend on the candidate but not on $X$. The covariate law, nuisance-error constraints and outcome-probability ranges are as displayed. → `SourcePinOwner13` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3292`)

## Lemma D.4

**Statement.** \label{lemma:ate-separation} Let \(\theta_{\lambda}\) be the ATE of \(P_{\lambda}\). Then \(\theta_{\lambda}= \hat{\theta}-2\eps_{n,m}\eps_{n,g}\).

**Lean.** `Papers.GeneralFunctional.OverlapLowerClassRepair.pairedIntrinsicSeparationOfOverlap` — `lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3155`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let \(\theta_{\lambda}\) be the ATE of \(P_{\lambda}\). | — (no Lean counterpart recorded) |
| Then \(\theta_{\lambda}= \hat{\theta}-2\eps_{n,m}\eps_{n,g}\). | `εm εg : ℝ≥0`<br>then `pairedIntrinsicTargetOfOverlap K PX hU mhat ghat εm εg r hr B hB signs hValid hOverlap = Definitions.AteAlternativeTarget PX ghat - 2*(εm : ℝ)*(εg : ℝ)` |

Lean also declares what the paper leaves implicit (the objects and their types): `K : ℕ`, `PX : ProbabilityMeasure (AteCube K)`, `mhat : AteCube K → ℝ`, `ghat : Bool → AteCube K → ℝ`, `c : ℝ`, `r : ℕ`, `B : Fin (2^(r-1)) × Bool → Set (AteCube K)`, `signs : Fin (2^(r-1)) → Bool`.

Lean assumes conditions that the paper's text does not state: `hU : (PX : Measure (AteCube K)) = ateCubeReference K`, `hgg : ∀ d,Measurable (ghat d)`, `hb : Assumptions.EstimatorMargin mhat ghat c`, `hr : 0 < r`, `hB : Definitions.IsPairedPartition B`, `hpartition : Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B`, `hValid : IsAteNuisancePair (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2`, `hOverlap : HasUniformOverlap PX (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: Every $(m,g)\in\gM_1(\hat P;\eps_{n,m},\eps_{n,g})$ satisfies $\kappa\le m(X)\le1-\kappa$ $P_X$-almost surely for some candidate-specific constant $\kappa>0$. → `SourcePin110` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3306`)
- reading: For an overlap-admissible constructed law $P_\lambda$, $\theta_\lambda=\E_{P_X}[g_\lambda(1,X)-g_\lambda(0,X)]$ is its identified ATE under the stated causal assumptions. → `SourcePin111` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3361`)
- reading: In this partition construction, $\mu$ is Lebesgue measure on $\gX=[0,1]^K$, so $\mu=P_X=\mathrm{Uniform}([0,1]^K)$. → `SourcePin92CovariateReference` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3283`)
- definition of the paper: \label{lemma:ate-separation} Let \(\theta_{\lambda}\) be the ATE of \(P_{\lambda}\). → `pairedIntrinsicTargetOfOverlap` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3119`)
- definition of the paper: \begin{equation} \label{eq:hypothesis-construction} \begin{aligned} g_{\lambda}(0,x) &= \hat{g}(0,x) + \eps_{n,g}\Delta(\lambda,x) (1-\hat{m}(x)+\eps_{n,m}\Delta(\lambda,x)) \\ m_{\lambda}(x) &= \hat{m}(x) + \eps_{n,m}\Delta(\lambda,x) \\ g_{\lambda}(1,x) &= \hat{g}(1,x) + \eps_{n,g}\Delta(\lambda,x) (\hat{m}(x)-\eps_{n,m}\Delta(\lambda,x)). \end{aligned} \end{equation} → `AteAlternatives` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:178`)
- definition of the paper: For \(\lambda=(\lambda_1,\dots,\lambda_{M/2})\in\{-1,+1\}^{M/2}\), define the “bump” \[ \Delta(\lambda,x)=\sum_{i=1}^{M/2}\lambda_i\big(\mathbbm{1}\{x\in B_{2i-1}\}-\mathbbm{1}\{x\in B_{2i}\}\big). \] → `AtePairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:228`)
- definition of the paper: \begin{equation} \label{local-set} \begin{aligned} \gM_1(\hat{P};\eps_{n,m},\eps_{n,g}) = \Bigl\{ & (m,g) \mid \mathrm{supp}(X)=[0,1]^K, P_X=\mathrm{Uniform}\bigl([0,1]^K\bigr), \\ & \Vert g(d,X)-\hat{g}(d,X)\Vert_{P_X,2} \leq \eps_{n,g},\ d\in\{0,1\}, \Vert m(X)-\hat{m}(X)\Vert _{P_X,2} \leq \eps_{n,m}, \\ & 0\leq m(x),g(d,x)\leq 1,\forall x\in[0,1]^K\Bigr\} \end{aligned} \end{equation} → `AteOverlapLocalSet` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3195`)
- condition of the paper: \label{asmp:estimator-bounded} There exists a constant $c\in(0,1/2)$ such that $c \leq \hat{m}(x), \hat{g}(d,x) \leq 1-c$ for all $d\in\{0,1\}$ and $x\in[0,1]^K$. → `EstimatorBounded` (`lean/Papers/GeneralFunctional/Helpers/ATEModel.lean:96`)
- condition of the paper: Choose an integer \(r\ge 1\) and set \(M:=2^r\). Apply Corollary \ref{cor:ham-sandwich-implication} on \((\gX,\mu)\) with the two weight functions \(w_1(x)\equiv 1\) and \(w_2(x):=2\hat m(x)-1\) (with the corollary parameter set to \(r\), so the number of blocks is \(2^r=M\)) to obtain a partition \(B_1,B_2,\dots,B_M\) of \(\gX=[0,1]^K\) such that, for every \(j=1,\dots,M\), \[ \mu(B_j)=\frac{1}{M} \quad\text{and}\quad \int_{B_j}w_2(x)\,d\mu(x)=\frac{1}{M}\int_{\gX}w_2(x)\,d\mu(x). \] Pair the blocks as \((B_1,B_2),(B_3,B_4),\dots,(B_{M-1},B_M)\). The choice \(w_1\equiv 1\) enforces uniform block measure (used in Lemma \ref{lemma:hellinger-bound-ate} to get \(p_j=2/M\)), while balancing \(w_2\) ensures \(\E[\Delta(\lambda,X)\,(2\hat m(X)-1)]=0\), which cancels the linear term in Lemma \ref{lemma:ate-separation}. → `UniformAteSelectedPartition` (`lean/Papers/GeneralFunctional/TargetDomainSourceComponents.lean:220`)
- condition of the paper: In the standalone ATE lower-bound class $gM_1(\hat P;\eps_{n,m},\eps_{n,g})$, every candidate additionally satisfies overlap: there exists $\kappa>0$ such that $\kappa\le m(X)\le1-\kappa$ almost surely under $P_X$. The margin may depend on the candidate but not on $X$. The covariate law, nuisance-error constraints and outcome-probability ranges are as displayed. → `SourcePinOwner13` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3292`)
- condition of the paper: The parameter $\theta_\lambda$ is the identified ATE of an overlap-admissible constructed alternative. For fitted propensity between $c$ and $1-c$, the sufficient condition $\eps_{n,m}<c$ guarantees that overlap. Vanishing radii allow the lower-bound proof to use such alternatives for all sufficiently large sample sizes. The separation formula applies whenever the constructed alternative satisfies overlap. → `SourcePinOwner15` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:3387`)

## Proposition E.1

**Statement.** \label{prop:compute-2nd-order-differential} Suppose Assumptions~\ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, and \ref{asmp:main} hold. Fix an anchor pair $(\hat P,\hat Q)$ and recall the covariate shift functional \[ \chi(P,Q)=\E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \] where for each fixed $z$ the map $h\mapsto m_1(z,h)$ is linear on its function domain $\mathcal H$. Integrated expressions use its continuous extension when necessary. Write $\hat\gamma(\cdot):=\gamma(\cdot;\hat P)$. All appearances of $\gamma_P'(\cdot;\hat P)$ and $\gamma_P''(\cdot;\hat P)$ below are understood on the set $\{z:\hat p_Z(z)>0\}$; in particular, the expectations in \eqref{eq:chi-first-derivative-pair}--\eqref{eq:chi-second-derivative-square-pair} are well-defined whenever $\hat Q(\hat p_Z(Z)>0)=1$ and all target perturbations $K$ considered are supported on $\{z:\hat p_Z(z)>0\}$ (e.g.\ under an overlap/density-boundedness assumption on the anchor pair and perturbations). We use the shorthand $\E_{K}[f(Z)]:=\int f(z)\,\dd K(z)$ for finite signed measures $K$ on $\gZ$. For a \emph{joint perturbation pair} $(H,K)$ consisting of a training perturbation $H$ on $\gO$ and a target perturbation $K$ on $\gZ$, define the first and mixed second directional (G\^ateaux) derivatives at $(\hat P,\hat Q)$ by \[ \chi_{(P,Q)}'(\hat P,\hat Q)[H,K] := \left.\frac{\partial}{\partial t}\right|_{t=0}\chi(\hat P+tH,\hat Q+tK) \] and \[ \begin{aligned} \chi''(\hat P,\hat Q)[(H_0,K_0),(H_1,K_1)] &:= \left.\frac{\partial^2}{\partial t\,\partial s}\right|_{t=s=0} \chi(\hat P+tH_0+sH_1,\\ &\qquad \hat Q+tK_0+sK_1),\\ \chi''(\hat P,\hat Q)[(H,K)] &:= \chi''(\hat P,\hat Q)[(H,K),(H,K)]. \end{aligned} \] Then: \begin{enumerate} \item For any joint perturbation pair $(H,K)$, \begin{equation} \label{eq:chi-first-derivative-pair} \chi_{(P,Q)}'(\hat P,\hat Q)[H,K] = \E_{\hat Q}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H]\right)\right] \;+ \E_{K}\left[m_1\left(Z,\hat\gamma(Z)\right)\right]. \end{equation} \item For any joint perturbation pairs $(H_0,K_0)$ and $(H_1,K_1)$ whose two-parameter path is feasible near the anchor, \begin{equation} \label{eq:chi-second-derivative-pair} \begin{aligned} \chi''(\hat P,\hat Q)[(H_0,K_0),(H_1,K_1)] &= \E_{\hat Q}\left[m_1\left(Z,\gamma_P''(Z;\hat P)[H_0,H_1]\right)\right]\\ &\quad+ \E_{K_0}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H_1]\right)\right]\\ &\quad+ \E_{K_1}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H_0]\right)\right]. \end{aligned} \end{equation} In particular, \begin{equation} \label{eq:chi-second-derivative-square-pair} \chi''(\hat P,\hat Q)[(H,K)] = \E_{\hat Q}\left[m_1\left(Z,\gamma_P''(Z;\hat P)[H,H]\right)\right] \;+ 2\,\E_{K}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H]\right)\right]. \end{equation} \item If $\gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P)$ for all $|t|\le c_t$, then \begin{equation} \label{eq:chi-second-derivative-invariant-direction} \chi''(\hat P,\hat Q)[(G_0,K_0)]=0\qquad\text{for every target perturbation $K_0$.} \end{equation} \end{enumerate}

**Lean.** `Papers.GeneralFunctional.SourcePopulationLawDifferential.Physical.SourceCompute2ndOrderDifferentialAnchorLawGammaVersions` — `lean/Papers/GeneralFunctional/Helpers/SourcePopulationLawDifferential.lean:180`

**Status.** proved in Lean, under 5 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose Assumptions~\ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:regularity}, | `hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (pChosen P) (qChosen Q)`<br>`hC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen P) (qChosen Q) normG normK r valueγ valueα`<br>`hWeak : WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ H`<br>`hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _)`<br>`hr : 0 < r`<br>`hConvex : Convex ℝ M`<br>`hct : 0 < ct` |
| and \ref{asmp:main} hold. | `hct : 0 < ct`<br>`_hInv : PhysicalSource.SourceAnchorInvariantDirections μ₁ μ₂ μW P Q γRaw αRaw d₀ e₀ ct` |
| Fix an anchor pair $(\hat P,\hat Q)$ and recall the covariate shift functional | `P : ProbabilityMeasure ((Z₁ × Z₂) × W)`<br>`Q : ProbabilityMeasure (Z₁ × Z₂)`<br>`hAnchor : (P,Q) ∈ model` |
| \[ \chi(P,Q)=\E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \] | `Γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`<br>`χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`<br>`γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`<br>`hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ H hWeak hMom χ` |
| where for each fixed $z$ the map $h\mapsto m_1(z,h)$ is linear on its function domain $\mathcal H$. | `m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`<br>`H : Set (Z₁ × Z₂ → ℝ)` |
| Integrated expressions use its continuous extension when necessary. | `hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ H hWeak hMom χ` |
| Write $\hat\gamma(\cdot):=\gamma(\cdot;\hat P)$. | — (no Lean counterpart recorded) |
| All appearances of $\gamma_P'(\cdot;\hat P)$ and $\gamma_P''(\cdot;\hat P)$ below are understood on the set $\{z:\hat p_Z(z)>0\}$; | — (no Lean counterpart recorded) |
| in particular, the expectations in \eqref{eq:chi-first-derivative-pair}--\eqref{eq:chi-second-derivative-square-pair} are well-defined whenever $\hat Q(\hat p_Z(Z)>0)=1$ and all target perturbations $K$ considered are supported on $\{z:\hat p_Z(z)>0\}$ (e.g.\ under an overlap/density-boundedness assumption on the anchor pair and perturbations). | `Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d}`<br>`Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d,e}`<br>`Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (pChosen P)) {d}` |
| We use the shorthand $\E_{K}[f(Z)]:=\int f(z)\,\dd K(z)$ for finite signed measures $K$ on $\gZ$. | — (no Lean counterpart recorded) |
| For a \emph{joint perturbation pair} $(H,K)$ consisting of a training perturbation $H$ on $\gO$ and a target perturbation $K$ on $\gZ$, define the first and mixed second directional (G\^ateaux) derivatives at $(\hat P,\hat Q)$ by | — (no Lean counterpart recorded) |
| \[ \chi_{(P,Q)}'(\hat P,\hat Q)[H,K] := \left.\frac{\partial}{\partial t}\right\|_{t=0}\chi(\hat P+tH,\hat Q+tK) \] | — (no Lean counterpart recorded) |
| and \[ \begin{aligned} \chi''(\hat P,\hat Q)[(H_0,K_0),(H_1,K_1)] &:= \left.\frac{\partial^2}{\partial t\,\partial s}\right\|_{t=s=0} \chi(\hat P+tH_0+sH_1,\\ &\qquad \hat Q+tK_0+sK_1),\\ \chi''(\hat P,\hat Q)[(H,K)] &:= \chi''(\hat P,\hat Q)[(H,K),(H,K)]. \end{aligned} \] | — (no Lean counterpart recorded) |
| Then: \begin{enumerate} \item For any joint perturbation pair $(H,K)$, | `∀ d ∈ S` |
| \begin{equation} \chi_{(P,Q)}'(\hat P,\hat Q)[H,K] = \E_{\hat Q}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H]\right)\right] \;+ \E_{K}\left[m_1\left(Z,\hat\gamma(Z)\right)\right]. \end{equation} | then `NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d` |
| \item For any joint perturbation pairs $(H_0,K_0)$ and $(H_1,K_1)$ whose two-parameter path is feasible near the anchor, | `∀ d ∈ S`<br>`∀ e ∈ S`<br>`FeasibleLawPair μ₁ μ₂ μW model P Q d e` |
| \begin{equation} \begin{aligned} \chi''(\hat P,\hat Q)[(H_0,K_0),(H_1,K_1)] &= \E_{\hat Q}\left[m_1\left(Z,\gamma_P''(Z;\hat P)[H_0,H_1]\right)\right]\\ &\quad+ \E_{K_0}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H_1]\right)\right]\\ &\quad+ \E_{K_1}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H_0]\right)\right]. \end{aligned} \end{equation} | then `NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e` |
| In particular, \begin{equation} \chi''(\hat P,\hat Q)[(H,K)] = \E_{\hat Q}\left[m_1\left(Z,\gamma_P''(Z;\hat P)[H,H]\right)\right] \;+ 2\,\E_{K}\left[m_1\left(Z,\gamma_P'(Z;\hat P)[H]\right)\right]. \end{equation} | `∀ d ∈ S`<br>then `NaturalDiagonalFormula μ₁ μ₂ μW P Q χ Γ m₁ H d` |
| \item If $\gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P)$ for all $\|t\|\le c_t$, | `ct : ℝ`<br>`∀ d ∈ S`<br>`DirectAnchorInvariance.CurveInvariant (trainingMarginal P : Measure (Z₁ × Z₂)) (γRaw P) (fun t => γRaw (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) ct` |
| then \begin{equation} \chi''(\hat P,\hat Q)[(G_0,K_0)]=0\qquad\text{for every target perturbation $K_0$.} \end{equation} | `∀ d ∈ S`<br>then `targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0` |
| \end{enumerate} | — (no Lean counterpart recorded) |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W`, `ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ`, `νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `r : ℝ`, `αPop : (A : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 A`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `d₀ e₀ : RawDirection (Z₁ × Z₂) W`, `let S := {d | FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d}`.

Lean assumes conditions that the paper's text does not state: `h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model Γ αPop γRaw αRaw`, `hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `hK : IsDirectionNorm (μ₁.prod μ₂) normK`, `hOwner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model Γ αPop Γγ Γα valueγ valueα pChosen qChosen P Q`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: In equation \eqref{eq:riesz-representer}, $\gamma$ is an arbitrary test function: the identity holds on $\mathcal H$ and, with the integrated functional interpreted through its bounded linear extension, on all of $L^2(P_Z)$. → `full_L2_pairing` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:224`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- definition of the paper: We use the shorthand $\E_{K}[f(Z)]:=\int f(z)\,\dd K(z)$ for finite signed measures $K$ on $\gZ$. For a \emph{joint perturbation pair} $(H,K)$ consisting of a training perturbation $H$ on $\gO$ and a target perturbation $K$ on $\gZ$, define the first and mixed second directional (G\^ateaux) derivatives at $(\hat P,\hat Q)$ by \[ \chi_{(P,Q)}'(\hat P,\hat Q)[H,K] := \left.\frac{\partial}{\partial t}\right|_{t=0}\chi(\hat P+tH,\hat Q+tK) \] and \[ \begin{aligned} \chi''(\hat P,\hat Q)[(H_0,K_0),(H_1,K_1)] &:= \left.\frac{\partial^2}{\partial t\,\partial s}\right|_{t=s=0} \chi(\hat P+tH_0+sH_1,\\ &\qquad \hat Q+tK_0+sK_1),\\ \chi''(\hat P,\hat Q)[(H,K)] &:= \chi''(\hat P,\hat Q)[(H,K),(H,K)]. \end{aligned} \] → `TargetDerivativeDefinitions` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:62`)
- condition of the paper: whenever $\hat Q(\hat p_Z(Z)>0)=1$ and all target perturbations $K$ considered are supported on $\{z:\hat p_Z(z)>0\}$ → `TargetDerivativeSupport` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:99`)
- condition of the paper: If $\gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P)$ for all $|t|\le c_t$ → `SourceTargetInvariantSubcase` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:155`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- definition of the paper: \begin{equation} \label{eq:riesz-representer} \E_{Q}\big[ m_1\big(Z,\gamma\big) \big] = \E_P \big[ \gamma(Z)\,\nu_m(Z;P,Q) \big]. \end{equation} → `momentRiesz` (`lean/Papers/GeneralFunctional/RieszMomentComponents.lean:165`)
- definition of the paper: \begin{equation} \label{eq:weighted-riesz} \nu_{\rho}(z;P) := \frac{\dd}{\dd a} \E_P\big[\rho\big(O,\gamma(Z;P)+a\big)\mid Z=z \big]\Big|_{a=0}\quad \text{and}\quad \alpha(z;P,Q) = -\frac{\nu_m(z;P,Q)}{\nu_{\rho}(z;P)}. \end{equation} → `sourceMomentKernelWeightedRiesz` (`lean/Papers/GeneralFunctional/FixedKernelSourceComponents.lean:303`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Lemma F.1

**Statement.** \label{lemma:bumped-slice} Suppose $\eta$ satisfies the slice dependence in Assumption~\ref{asmp:cond-prob-functional}(1), i.e.\ there exists a map $\Gamma_\eta$ such that \[ \eta(z_1,z_2;P,Q)=\Gamma_\eta(z_1,p_{z_1},q_{z_1})(z_2), \] with the understanding that $\Gamma_\eta$ may ignore its second argument for objects (like $\gamma$) that only depend on $P$. Let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ with densities $g=\dd G/\dd\mu$ and $k=\dd K/\dd\mu_Z$, and define $(G_\lambda,K_\lambda)$ as above. Then for all $t$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)$ is well-defined, \[ (\hat p+t g_\lambda)_{z_1} ~=~ \hat p_{z_1}+t\,\Delta(\lambda,z_1)\,g_{z_1}, \qquad (\hat q+t k_\lambda)_{z_1} ~=~ \hat q_{z_1}+t\,\Delta(\lambda,z_1)\,k_{z_1}. \] In particular: \begin{enumerate} \item If $\eta(\cdot;\hat P+tG,\hat Q+tK)=\eta(\cdot;\hat P,\hat Q)$ for all $|t|\le c_t$, then also $\eta(\cdot;\hat P+tG_\lambda,\hat Q+tK_\lambda)=\eta(\cdot;\hat P,\hat Q)$ for all $|t|\le c_t$. \item If $\eta$ is directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, with derivative denoted by $\eta_{(P,Q)}'$, then \[ \eta_{(P,Q)}'(\cdot;\hat P,\hat Q)[G_\lambda,K_\lambda] ~=~ \Delta(\lambda,\cdot)\,\eta_{(P,Q)}'(\cdot;\hat P,\hat Q)[G,K], \] where $\Delta(\lambda,\cdot)$ is understood as a function of $z=(z_1,z_2)$ via its dependence on $z_1$. For objects depending only on $P$ (such as $\gamma$), the identity specializes to $\gamma_P'(\cdot;\hat P)[G_\lambda]=\Delta(\lambda,\cdot)\,\gamma_P'(\cdot;\hat P)[G]$. \item If $\eta$ is twice directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, with second derivative $\eta_{(P,Q)}''(\cdot;\hat P,\hat Q)$, then for any two feasible perturbations $(G_0,K_0)$ and $(G_1,K_1)$ whose two-parameter path is feasible near the anchor, \[ \eta_{(P,Q)}''(\cdot;\hat P,\hat Q)[G_{0,\lambda},K_{0,\lambda};\,G_{1,\lambda},K_{1,\lambda}] = \Delta(\lambda,\cdot)^2\,\eta_{(P,Q)}''(\cdot;\hat P,\hat Q)[G_0,K_0;\,G_1,K_1]. \] For objects depending only on $P$ (such as $\gamma$), this specializes to \[ \gamma_P''(\cdot;\hat P)[G_{0,\lambda},G_{1,\lambda}] =\Delta(\lambda,\cdot)^2\,\gamma_P''(\cdot;\hat P)[G_0,G_1]. \] \end{enumerate}

**Lean.** `Papers.GeneralFunctional.PopulationBumpedSlicePorts.source_bump_with_linked_arities` — `lean/Papers/GeneralFunctional/Helpers/LinkedSliceSource.lean:239`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose $\eta$ satisfies the slice dependence in Assumption~\ref{asmp:cond-prob-functional}(1), i.e.\ there exists a map $\Gamma_\eta$ such that | `η : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R`<br>`w : LinkedSliceSource.Witness (Z₁ := Z₁) (W := W) μ₂ arity`<br>`hAgreement : LinkedSliceSource.SliceAgreement μ₁ μ₂ μW M model (fun R => (trainingMarginal R : Measure (Z₁ × Z₂))) η arity w` |
| \[ \eta(z_1,z_2;P,Q)=\Gamma_\eta(z_1,p_{z_1},q_{z_1})(z_2), \] | `hAgreement : LinkedSliceSource.SliceAgreement μ₁ μ₂ μW M model (fun R => (trainingMarginal R : Measure (Z₁ × Z₂))) η arity w` |
| with the understanding that $\Gamma_\eta$ may ignore its second argument for objects (like $\gamma$) that only depend on $P$. | `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`<br>`Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`<br>`SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w)`<br>`SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w)`<br>`∀ x f g`<br>then `(LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0) =ᵐ[μ₂] (LinkedSliceSource.value μ₂ arity w) x f g`<br>`SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w)`<br>`∀ x f g`<br>then `(LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0) =ᵐ[μ₂] (LinkedSliceSource.value μ₂ arity w) x f g`<br>`arity = .training`<br>then `PopulationBumpedSliceReadings.SourcePin113 μ₂ M (LinkedSliceSource.value μ₂ arity w)` |
| Let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ with densities $g=\dd G/\dd\mu$ | `P : ProbabilityMeasure ((Z₁ × Z₂) × W)`<br>`Q : ProbabilityMeasure (Z₁ × Z₂)`<br>`d : RawDirection (Z₁ × Z₂) W`<br>`LawSegment μ₁ μ₂ μW model P Q d a` |
| and $k=\dd K/\dd\mu_Z$, | `d : RawDirection (Z₁ × Z₂) W` |
| and define $(G_\lambda,K_\lambda)$ as above. | — (no Lean counterpart recorded) |
| Then for all $t$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)$ is well-defined, | `∀ t z₁`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct` |
| \[ (\hat p+t g_\lambda)_{z_1} ~=~ \hat p_{z_1}+t\,\Delta(\lambda,z_1)\,g_{z_1}, \qquad | `p : (Z₁ × Z₂) × W → ℝ`<br>then `Definitions.ConditionalDensitySlices (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t) z₁ = Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 (t * ψ z₁)) (Definitions.affineDensity q d.2 (t * ψ z₁)) z₁`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct` |
| (\hat q+t k_\lambda)_{z_1} ~=~ \hat q_{z_1}+t\,\Delta(\lambda,z_1)\,k_{z_1}. \] | `q : Z₁ × Z₂ → ℝ`<br>then `Definitions.ConditionalDensitySlices (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t) z₁ = Definitions.ConditionalDensitySlices (Definitions.affineDensity p d.1 (t * ψ z₁)) (Definitions.affineDensity q d.2 (t * ψ z₁)) z₁`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct` |
| In particular: \begin{enumerate} \item If $\eta(\cdot;\hat P+tG,\hat Q+tK)=\eta(\cdot;\hat P,\hat Q)$ for all $\|t\|\le c_t$, | `ct : ℝ`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>`StatisticalInvariantOnClosedIntervalPopulation μ₁ μ₂ μW model P Q η d ct`<br>`LawCoveredPeanoSourceRepair.StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct` |
| then also $\eta(\cdot;\hat P+tG_\lambda,\hat Q+tK_\lambda)=\eta(\cdot;\hat P,\hat Q)$ for all $\|t\|\le c_t$. | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>`∀ signs : Fin m → Bool`<br>then `AdmittedPopulationBumpInvariance μ₁ μ₂ μW model P Q η d ct (Definitions.GeneralPairedBump m hm cells hcells signs)`<br>`∀ signs : Fin m → Bool`<br>then `AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)` |
| \item If $\eta$ is directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>`BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η`<br>`BumpScopeRepair.FullActualLawFirstDifferentiabilityReference μ₁ μ₂ μW model P Q (fun R _S => γClass R)`<br>`BumpScopeRepair.FullActualLawFirstDifferentiabilityPopulation μ₁ μ₂ μW model P Q η` |
| with derivative denoted by $\eta_{(P,Q)}'$, | — (no Lean counterpart recorded) |
| then \[ \eta_{(P,Q)}'(\cdot;\hat P,\hat Q)[G_\lambda,K_\lambda] ~=~ \Delta(\lambda,\cdot)\,\eta_{(P,Q)}'(\cdot;\hat P,\hat Q)[G,K], \] | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| where $\Delta(\lambda,\cdot)$ is understood as a function of $z=(z_1,z_2)$ via its dependence on $z_1$. | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>then `FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells`<br>then `FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells`<br>then `DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| For objects depending only on $P$ (such as $\gamma$), the identity specializes to $\gamma_P'(\cdot;\hat P)[G_\lambda]=\Delta(\lambda,\cdot)\,\gamma_P'(\cdot;\hat P)[G]$. | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>then `FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `FirstPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| \item If $\eta$ is twice directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>`BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η`<br>`Nonempty (DirectLawL2Transport.ActualLawSecondOrderData μ₁ μ₂ μW model P Q (fun R _S => γClass R))`<br>`BumpScopeRepair.StatisticalSecondDifferentiability μ₁ μ₂ μW model P Q η` |
| with second derivative $\eta_{(P,Q)}''(\cdot;\hat P,\hat Q)$, | — (no Lean counterpart recorded) |
| then for any two feasible perturbations $(G_0,K_0)$ and $(G_1,K_1)$ whose two-parameter path is feasible near the anchor, | `∀ request : LawPairRequest μ₁ μ₂ μW model P Q`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells`<br>then `DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| \[ \eta_{(P,Q)}''(\cdot;\hat P,\hat Q)[G_{0,\lambda},K_{0,\lambda};\,G_{1,\lambda},K_{1,\lambda}] = \Delta(\lambda,\cdot)^2\,\eta_{(P,Q)}''(\cdot;\hat P,\hat Q)[G_0,K_0;\,G_1,K_1]. \] | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (LinkedSliceSource.value μ₂ arity w) F.u F.v m hm cells hcells ct`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| For objects depending only on $P$ (such as $\gamma$), this specializes to | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>then `DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |
| \[ \gamma_P''(\cdot;\hat P)[G_{0,\lambda},G_{1,\lambda}] =\Delta(\lambda,\cdot)^2\,\gamma_P''(\cdot;\hat P)[G_0,G_1]. \] \end{enumerate} | then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct`<br>then `FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 (fun x f (_g : Z₂ → ℝ) => (LinkedSliceSource.value μ₂ arity w) x f (fun _ => 0)) F.u F.v m hm cells hcells ct`<br>then `DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells`<br>then `DirectSecondPopulationBumpTransport μ₁ μ₂ μW model P Q η m hm cells hcells` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `M : Set (Z₂ × W → ℝ)`, `model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂))`, `ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ`, `qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `arity : LinkedSliceSource.InputArity`, `m : ℕ`, `cells : Fin m × Bool → Set Z₁`, `∀ signs : Fin m → Bool`, `let ψ := Definitions.GeneralPairedBump m hm cells hcells signs`, `∀ a : ℝ`, `∀ rmod : ℝ`, `∀ ψ : Z₁ → ℝ`, `∀ ψ : Z₁ → ℝ`.

Lean assumes conditions that the paper's text does not state: `hExt : LinkedSliceSource.TargetCongruence μ₂ M (LinkedSliceSource.gamma μ₂ arity w)`, `h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass η Γγ (LinkedSliceSource.gamma μ₂ arity w) valueγ (LinkedSliceSource.value μ₂ arity w) (fun _ => p) (fun _ => q) P Q`, `hMember : (P, Q) ∈ model`, `hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p`, `hq : RepresentsDensity (μ₁.prod μ₂) Q q`, `hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d`, `hm : 0 < m`, `hcells : Definitions.IsPairedPartition cells`, `0 < a`, `Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d rmod`, `f ∈ M`, `Integrable g μ₂`, `f ∈ M`, `Integrable g μ₂`.

Lean concludes what the paper's text does not state: `PopulationBumpedSliceOwner.OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d a γClass η valueγ (LinkedSliceSource.value μ₂ arity w)`, `RawCommonVersionsProposal.JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d a rmod`, `RawCommonVersionsProposal.OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d rmod`, `∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q request.d request.e,`, `SourceBk4Natural μ₁ μ₂ μW model P Q request.d none ψ ↔ SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ`, `SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ ↔ SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: \label{lemma:bumped-slice} Suppose $\eta$ satisfies the slice dependence in Assumption~\ref{asmp:cond-prob-functional}(1), i.e.\ there exists a map $\Gamma_\eta$ such that \[ \eta(z_1,z_2;P,Q)=\Gamma_\eta(z_1,p_{z_1},q_{z_1})(z_2), \] with the understanding that $\Gamma_\eta$ may ignore its second argument for objects (like $\gamma$) that only depend on $P$. → `SliceDependence` (`lean/Papers/GeneralFunctional/Helpers/LinkedSliceSource.lean:97`)
- condition of the paper: Let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ with densities $g=\dd G/\dd\mu$ and $k=\dd K/\dd\mu_Z$, and define $(G_\lambda,K_\lambda)$ as above. → `BumpedSlicePerturbation` (`lean/Papers/GeneralFunctional/Helpers/BumpedSlices.lean:44`)
- condition of the paper: If $\eta(\cdot;\hat P+tG,\hat Q+tK)=\eta(\cdot;\hat P,\hat Q)$ for all $|t|\le c_t$ → `StatisticalInvariantOnClosedIntervalPopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:94`)
- condition of the paper: If $\eta$ is directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, with derivative denoted by $\eta_{(P,Q)}'$ → `FullActualLawFirstDifferentiabilityPopulation` (`lean/Papers/GeneralFunctional/Helpers/SourceBumpScope.lean:66`)
- condition of the paper: If $\eta$ is twice directionally (G\^ateaux) differentiable at $(\hat P,\hat Q)$ along feasible joint perturbations, with second derivative $\eta_{(P,Q)}''(\cdot;\hat P,\hat Q)$, then for any two feasible perturbations $(G_0,K_0)$ and $(G_1,K_1)$ whose two-parameter path is feasible near the anchor, → `StatisticalSecondDifferentiability` (`lean/Papers/GeneralFunctional/Helpers/SourceBumpScope.lean:106`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)

## Corollary F.1

**Statement.** \label{cor:ham-sandwich} Let $M=2^r$. Given $L$ integrable training weights, $K$ integrable target weights, and $J$ integrable weights on $\gZ_1$, with $L+K+J\le9$, there is a partition into $M$ cells equalizing all their integrals. In particular, \begin{align} \int\psi_\ell(o)\mathbf1_{\mathcal X_j}(z_1)\,\dd\mu(o)&=M^{-1}\int\psi_\ell\,\dd\mu,\label{eq:hs-training}\\ \int\varphi_k(z)\mathbf1_{\mathcal X_j}(z_1)\,\dd\mu_Z(z)&=M^{-1}\int\varphi_k\,\dd\mu_Z.\label{eq:hs-target} \end{align}

**Lean.** `Papers.GeneralFunctional.ProductReferenceBalanceRepair.CorHamSandwichProductReference` — `lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:804`

**Status.** proved in Lean, under 1 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $M=2^r$. | `L K J r : ℕ`<br>then `∃ B : Fin (2 ^ r) → Set Z₁,` |
| Given $L$ integrable training weights, $K$ integrable target weights, | `L K J r : ℕ`<br>`training : Fin L → ((Z₁ × Z₂) × W) → ℝ`<br>`target : Fin K → (Z₁ × Z₂) → ℝ`<br>`hweights : Assumptions.HamSandwichWeightCount μ₁ ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) L K J training target slicing` |
| and $J$ integrable weights on $\gZ_1$, | `L K J r : ℕ`<br>`slicing : Fin J → Z₁ → ℝ`<br>`hweights : Assumptions.HamSandwichWeightCount μ₁ ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) L K J training target slicing` |
| with $L+K+J\le9$, there is a partition into $M$ cells equalizing all their integrals. | `hweights : Assumptions.HamSandwichWeightCount μ₁ ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) L K J training target slicing`<br>then `∃ B : Fin (2 ^ r) → Set Z₁,`<br>`∀ j`<br>then `MeasurableSet (B j)`<br>`∀ i j`<br>`i ≠ j`<br>then `Disjoint (B i) (B j)`<br>then `(⋃ j, B j) = Set.univ`<br>then `(∫ o in {o | o.1.1 ∈ B j}, training i o ∂(μ₁.prod μ₂).prod μW) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ o, training i o ∂(μ₁.prod μ₂).prod μW`<br>then `(∫ z in {z | z.1 ∈ B j}, target i z ∂μ₁.prod μ₂) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ z, target i z ∂μ₁.prod μ₂`<br>`∀ j i`<br>then `(∫ x in B j, slicing i x ∂μ₁) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, slicing i x ∂μ₁` |
| In particular, \begin{align} \int\psi_\ell(o)\mathbf1_{\mathcal X_j}(z_1)\,\dd\mu(o)&=M^{-1}\int\psi_\ell\,\dd\mu,\\ | `∀ j i`<br>then `(∫ o in {o | o.1.1 ∈ B j}, training i o ∂(μ₁.prod μ₂).prod μW) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ o, training i o ∂(μ₁.prod μ₂).prod μW` |
| \int\varphi_k(z)\mathbf1_{\mathcal X_j}(z_1)\,\dd\mu_Z(z)&=M^{-1}\int\varphi_k\,\dd\mu_Z. \end{align} | `∀ j i`<br>then `(∫ z in {z | z.1 ∈ B j}, target i z ∂μ₁.prod μ₂) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ z, target i z ∂μ₁.prod μ₂` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite (μ₁.prod μ₂)`, `SigmaFinite μW`.

Lean assumes conditions that the paper's text does not state: `hnondeg : Assumptions.CondSpaceNontrivial μ₁`, `hr : Assumptions.Pin50 r`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: Given $L$ integrable training weights, $K$ integrable target weights, and $J$ integrable weights on $\gZ_1$, with $L+K+J\le9$ → `HamSandwichWeightCount` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:91`)
- definition of the paper: \label{cor:ham-sandwich} Let $M=2^r$. → `HamSandwichCellCount` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:109`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: for any positive integer $m$ → `IteratedPartitionInteger` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:87`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)

## Lemma F.2

**Statement.** \label{lemma:case1-bump-perturbations-feasible} For all sufficiently large $N$, these alternatives belong to the anchored candidate class, and their training and target density distances from the anchor are at most $r/2$.

**Lean.** `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_feasible_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:269`

**Status.** proved in Lean, under 9 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For all sufficiently large $N$, these alternatives belong to the anchored candidate class, | then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀`<br>`∀ signs : Fin (m N) → Bool`<br>then `PQ ∈ PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)` |
| and their training and target density distances from the anchor are at most $r/2$. | then `densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).1 (pChosen Phat) ≤ ENNReal.ofReal (r / 2)`<br>then `densityDistance (μ₁.prod μ₂) (Definitions.Case1Alternatives (pChosen Phat) (qChosen Qhat) dd.1 dd.2 ψ ab.1 ab.2).2 (qChosen Qhat) ≤ ENNReal.ofReal (r / 2)` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W`, `r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `a₀ : ℝ`, `εγ εα : ℕ → ℝ≥0`, `m : ℕ → ℕ`, `B : (N : ℕ) → Fin (m N) × Bool → Set Z₁`, `hpartition : let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1) Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N)`, `hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 a₀ ≤ I / (16 * (Lχ₃ + 1))`, `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁`, `let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2`, `let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs`, `let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀`, `let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2`.

Lean assumes conditions that the paper's text does not state: `h_anchor : (Phat, Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁`, `h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`, `h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`, `h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`, `h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`, `h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`, `h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`, `h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_slice : PopulationSourceContracts.SourceConditionalSliceDependencePopulation μ₁ μ₂ μW M model γClass αClass`, `h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct`, `h_invariant : PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat (pChosen Phat) (qChosen Qhat) γClass αClass valueγ valueα d₀ e₀ ct`, `h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct`, `h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `ha₀ : 0 < a₀`, `hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`, `hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`, `hm : ∀ N, 0 < m N`, `hB : ∀ N, Definitions.IsPairedPartition (B N)`, `SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \label{asmp:main} We write \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)] \] for the mixed second derivative of the bivariate map $(P,Q)\mapsto \chi(P,Q)$ at $(\hat P,\hat Q)$ in directions $(G_0,K_0)$ and $(G_1,K_1)$. → `MixedSecondDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:52`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- definition of the paper: \begin{equation}\label{eq:def-tilde-eps-case1} a=\tilde\eps_{N,\alpha}=\min\{\eps_{N,\alpha}/C_\eta,a_0\},\qquad b=\tilde\eps_{N,\gamma}=\min\{\eps_{N,\gamma}/C_\eta,\eta a\}, \end{equation} where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1Scales` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:82`)
- definition of the paper: \begin{equation}\label{eq:case1-alternatives} (\hat P_\lambda,\hat Q_\lambda) =(\hat P,\hat Q)+aD_0^{\Delta_\lambda}+bD_1^{\Delta_\lambda}. \end{equation} → `Case1Alternatives` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:92`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: \subsubsection{Case 1: $\eps_{N,\gamma}\le\eps_{N,\alpha}$} → `Case1RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/Helpers/RadiusOrderReadings.lean:13`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- condition of the paper: Use Corollary~\ref{cor:ham-sandwich} with training weights $\hat p,g_0,g_1$, target weights $\hat q,k_0,k_1$, and slice weights $v_{D_0},v_{D_1}$. There are eight weights. The paired bump $\Delta_\lambda$ then centers each modulated direction and both first derivatives. → `DyadicCase1SelectedPartition` (`lean/Papers/GeneralFunctional/DomainScopeComponents.lean:14`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1BalancingRadius` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:128`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)

## Lemma F.3

**Statement.** \label{lemma:case1-hellinger-bound} For the uniform mixing measure $\hat\Pi$ on $\{-1,1\}^m$, \[ H^2\left(\hat P^{\otimes N}\otimes\hat Q^{\otimes N}, \E_{\hat\Pi}[\hat P_\lambda^{\otimes N}\otimes\hat Q_\lambda^{\otimes N}]\right) \le\delta_\xi. \]

**Lean.** `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_hellinger_law` — `lean/Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:44`

**Status.** proved in Lean, under 5 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| For the uniform mixing measure $\hat\Pi$ on $\{-1,1\}^m$, | `let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure` |
| \[ H^2\left(\hat P^{\otimes N}\otimes\hat Q^{\otimes N}, \E_{\hat\Pi}[\hat P_\lambda^{\otimes N}\otimes\hat Q_\lambda^{\otimes N}]\right) \le\delta_\xi. \] | `let μ := jointSampleLaw Phat Qhat N`<br>`let mix := Measure.bind prior (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)`<br>then `Causalean.Stat.hellingerSqDensity (μ + mix) (fun x => (μ.rnDeriv (μ + mix) x).toReal) (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W`, `r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `a₀ : ℝ`, `εγ εα : ℕ → ℝ≥0`, `m : ℕ → ℕ`, `B : (N : ℕ) → Fin (m N) × Bool → Set Z₁`, `hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 a₀ ≤ I / (16 * (Lχ₃ + 1))`, `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁`, `let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2`, `∀ N : ℕ`, `let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀`, `let alternatives := fun signs => let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2`.

Lean assumes conditions that the paper's text does not state: `_h_anchor : (Phat,Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁`, `hL₁ : 0 < L₁`, `hL₂ : 0 < L₂`, `hLχ₂ : 0 < Lχ₂`, `hLχ₃ : 0 < Lχ₃`, `h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct`, `h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct`, `h_quantile : 1 / 2 < ξ ∧ ξ < 1`, `ha₀ : 0 < a₀`, `hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`, `_hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`, `hm : ∀ N, 0 < m N`, `hB : ∀ N, Definitions.IsPairedPartition (B N)`, `hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ Assumptions.Case1SelectedPartition μ₁ μ₂ μW (pChosen Phat) (qChosen Qhat) Φ dd.1 dd.2 (B N)`, `hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1`, `0 < N`, `SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \begin{equation}\label{eq:def-tilde-eps-case1} a=\tilde\eps_{N,\alpha}=\min\{\eps_{N,\alpha}/C_\eta,a_0\},\qquad b=\tilde\eps_{N,\gamma}=\min\{\eps_{N,\gamma}/C_\eta,\eta a\}, \end{equation} where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1Scales` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:82`)
- definition of the paper: \begin{equation}\label{eq:case1-alternatives} (\hat P_\lambda,\hat Q_\lambda) =(\hat P,\hat Q)+aD_0^{\Delta_\lambda}+bD_1^{\Delta_\lambda}. \end{equation} → `Case1Alternatives` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:92`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- condition of the paper: \subsubsection{Case 1: $\eps_{N,\gamma}\le\eps_{N,\alpha}$} → `Case1RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/Helpers/RadiusOrderReadings.lean:13`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: Use Corollary~\ref{cor:ham-sandwich} with training weights $\hat p,g_0,g_1$, target weights $\hat q,k_0,k_1$, and slice weights $v_{D_0},v_{D_1}$. There are eight weights. The paired bump $\Delta_\lambda$ then centers each modulated direction and both first derivatives. → `DyadicCase1SelectedPartition` (`lean/Papers/GeneralFunctional/DomainScopeComponents.lean:14`)
- condition of the paper: where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1BalancingRadius` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:128`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)

## Lemma F.4

**Statement.** \label{lemma:case1-functional-value-gap} Uniformly in $\lambda$, for all sufficiently large $N$, \[ \chi(\hat P_\lambda,\hat Q_\lambda)-\chi(\hat P,\hat Q)\ge I_1ab/4. \]

**Lean.** `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_gap_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationCase1Ports.lean:617`

**Status.** proved in Lean, under 9 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Uniformly in $\lambda$, for all sufficiently large $N$, | then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀`<br>`∀ signs : Fin (m N) → Bool` |
| \[ \chi(\hat P_\lambda,\hat Q_\lambda)-\chi(\hat P,\hat Q)\ge I_1ab/4. \] | then `χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W`, `r ct L₁ L₂ Lχ₂ Lχ₃ b₀ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `moment : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`, `H : Set (Z₁ × Z₂ → ℝ)`, `outside : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `let χ := case1Target μ₁ μ₂ μW M coupling γClass moment H extensions outside`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `a₀ : ℝ`, `εγ εα : ℕ → ℝ≥0`, `m : ℕ → ℕ`, `B : (N : ℕ) → Fin (m N) × Bool → Set Z₁`, `hpartition : let C := LawClassFrames.lawCommonMainLawPresentation μ₁ μ₂ μW M coupling Phat Qhat normG normK d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor h_directions h_rectangle; ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ (C.e 0) (C.e 1); Assumptions.Case1SelectedPartition μ₁ μ₂ μW C.p0 C.q0 Φ dd.1 dd.2 (B N)`, `hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁; let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2; a₀ ≤ I / (16 * (Lχ₃ + 1))`, `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁`, `let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2`, `let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs`, `let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀`, `let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2`.

Lean assumes conditions that the paper's text does not state: `extensions : ∀ R S, (R, S) ∈ model →`, `∃ L : StrongDual ℝ (PopulationL2 R), RieszMomentComponents.IsTargetMomentExtension R S moment H L`, `h_anchor : (Phat, Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`, `h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`, `h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`, `h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`, `h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`, `h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`, `h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_slice : PopulationSourceContracts.SourceConditionalSliceDependencePopulation μ₁ μ₂ μW M model γClass αClass`, `h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`, `h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`, `h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK d₀ d₁ e₀ e₁ ct`, `h_invariant : PopulationModelRestriction.SourceAnchorInvariantDirections μ₁ μ₂ μW M model Phat Qhat (pChosen Phat) (qChosen Qhat) γClass αClass valueγ valueα d₀ e₀ ct`, `h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct`, `h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `ha₀ : 0 < a₀`, `hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`, `hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`, `hm : ∀ N, 0 < m N`, `hB : ∀ N, Definitions.IsPairedPartition (B N)`, `SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- definition of the paper: \begin{equation}\label{eq:def-tilde-eps-case1} a=\tilde\eps_{N,\alpha}=\min\{\eps_{N,\alpha}/C_\eta,a_0\},\qquad b=\tilde\eps_{N,\gamma}=\min\{\eps_{N,\gamma}/C_\eta,\eta a\}, \end{equation} where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1Scales` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:82`)
- definition of the paper: \begin{equation}\label{eq:case1-alternatives} (\hat P_\lambda,\hat Q_\lambda) =(\hat P,\hat Q)+aD_0^{\Delta_\lambda}+bD_1^{\Delta_\lambda}. \end{equation} → `Case1Alternatives` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:92`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- definition of the paper: \begin{equation}\label{eq:slice-chi-modulation} \chi'(\hat P,\hat Q)[D^\psi]=\int\psi v_D\,\dd\mu_{Z_1},\qquad \chi''(\hat P,\hat Q)[D_0^\psi,D_1^\psi] =\int\psi^2\Phi''[D_0,D_1]\,\dd\mu_{Z_1}. \end{equation} → `SliceChiModulation` (`lean/Papers/GeneralFunctional/Helpers/TargetSlices.lean:45`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \subsubsection{Case 1: $\eps_{N,\gamma}\le\eps_{N,\alpha}$} → `Case1RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/Helpers/RadiusOrderReadings.lean:13`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- condition of the paper: Use Corollary~\ref{cor:ham-sandwich} with training weights $\hat p,g_0,g_1$, target weights $\hat q,k_0,k_1$, and slice weights $v_{D_0},v_{D_1}$. There are eight weights. The paired bump $\Delta_\lambda$ then centers each modulated direction and both first derivatives. → `DyadicCase1SelectedPartition` (`lean/Papers/GeneralFunctional/DomainScopeComponents.lean:14`)
- condition of the paper: where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1BalancingRadius` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:128`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \begin{equation} \label{eq:cs-target-functional} \chi(P,Q) ~:=~ \E_{Z\sim Q}\left[m_1\left(Z,\gamma(Z;P)\right)\right], \end{equation} → `SourceExtendedCsTargetAtGamma` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:11989`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)

## Lemma F.5

**Statement.** \label{lemma:parametric-rootn} Under Assumptions~\ref{asmp:density-bounded}, \ref{asmp:regularity}, and \ref{asmp:main}(4), and the tolerance floor in the main theorems, \[ \mathfrak M^\chi_{N,\xi}(\gM((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha})) \gtrsim N^{-1/2}. \]

**Lean.** `Papers.GeneralFunctional.PopulationParametric.population_parametric_rootn_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationParametric.lean:73`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under Assumptions~\ref{asmp:density-bounded}, \ref{asmp:regularity}, | `h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat)`<br>`h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`<br>`h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`<br>`h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`<br>`h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`<br>`h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`<br>`h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`<br>`h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃` |
| and \ref{asmp:main}(4), | `h_parametric : Assumptions.ParametricDirectionNonzero μ₁ μ₂ μW model Phat Qhat pChosen qChosen normG normK χ` |
| and the tolerance floor in the main theorems, | `h_floorConstant : 0 < cmin`<br>`∀ εγ εα : ℕ → ℝ≥0`<br>`Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))` |
| \[ \mathfrak M^\chi_{N,\xi}(\gM((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha})) \gtrsim N^{-1/2}. \] | then `∃ C : ℝ,`<br>then `0 < C`<br>then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀`<br>then `ENNReal.ofReal (C / Real.sqrt N) ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩ (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`.

Lean assumes conditions that the paper's text does not state: `h_anchor : (Phat,Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_quantile : 1 / 2 < ξ ∧ ξ < 1`, `h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`, `∀ hN : 0 < N`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainMixedBiasToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:81`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: \begin{equation}\label{eq:testing-quantile-slack} b(\delta_\xi):=\frac{1-\sqrt{\delta_\xi(1-\delta_\xi/4)}}2>1-\xi. \end{equation} → `TestingQuantileSlack` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:88`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: The admissible-presentation and law-indexed nuisance-class convention alongside Assumption~\ref{asmp:cond-prob-functional} applies also to the parametric nuisance paths and uncertainty-set errors in this lemma. Use the same fixed slice maps and selected measurable output versions on admissible presentations. Where a pointwise path formula requires representatives, use one common compatible anchor-and-direction presentation constructed for the stated path, not independently chosen versions at each time. The represented nuisance classes and their actual probability-law paths remain the same; no assertion is made that every arbitrary almost-everywhere equivalent raw affine input belongs to the raw slice class. → `SourceOwner2Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:48`)

## Lemma F.6

**Statement.** \label{lemma:case1-asymptotic-separation} In Case 1, the minimax $\xi$-quantile risk is $\Omega(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2})$.

**Lean.** `Papers.GeneralFunctional.PopulationCaseRates.population_case1_rate_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationCaseRates.lean:55`

**Status.** proved in Lean, under 16 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| In Case 1, the minimax $\xi$-quantile risk is $\Omega(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2})$. | then `∃ C : ℝ,`<br>then `0 < C`<br>`∀ εγ εα : ℕ → ℝ≥0`<br>then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀`<br>`SourceLawReadings.Case1RadiusOrderAtIndex εγ εα N`<br>then `ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩ (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ`, `ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ`, `νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`, `νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ`, `domain : Set (Z₁ × Z₂ → ℝ)`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`.

Lean assumes conditions that the paper's text does not state: `h_anchor : (Phat, Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat)`, `h_nontrivial : Assumptions.CondSpaceNontrivial μ₁`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`, `h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`, `h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`, `h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`, `h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`, `h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`, `h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`, `h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`, `h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`, `h_directions : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat pChosen qChosen normG normK χ γClass αClass valueγ valueα true false`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `h_quantile : 1 / 2 < ξ ∧ ξ < 1`, `h_floorConstant : 0 < cmin`, `hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain`, `hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _)`, `hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ`, `Assumptions.ExampleRadiusRegime cmin εγ εα`, `∀ hN : 0 < N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: In the derivative assertions there exists $r>0$ such that $(\hat P+tG_\lambda,\hat Q+tK_\lambda)\in\gP_0$ for $|t|\le r$, and, in part (3), $(\hat P+sG_{0,\lambda}+tG_{1,\lambda},\hat Q+sK_{0,\lambda}+tK_{1,\lambda})\in\gP_0$ for $|s|,|t|\le r$. → `SourceBk4Natural` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalBk4Components.lean:104`)
- side condition: $N\ge1$. → `Bk5` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:114`)
- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For objects depending only on $P$, the density argument ignored by $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is $q_{z_1}$. → `CanonicalPin67AE` (`lean/Papers/GeneralFunctional/AEScopeSourceComponents.lean:159`)
- reading: At each fixed $z$, twice directional differentiability means the expansion $\eta(z;\hat P+tG,\hat Q+tK)=\eta(z;\hat P,\hat Q)+t\eta'_{(P,Q)}(z;\hat P,\hat Q)[G,K]+\tfrac12t^2\eta''_{(P,Q)}(z;\hat P,\hat Q)[G,K;G,K]+o(t^2)$ along feasible directions, with linear first derivative and symmetric bilinear second derivative. → `CompatibleScalarPeanoWithOperators` (`lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:5141`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: For objects depending only on $P$, $\Gamma_\eta(z_1,p_{z_1},q_{z_1})$ is independent of the target-density argument $q_{z_1}$ on admissible slices. → `SourcePin113` (`lean/Papers/GeneralFunctional/Helpers/PopulationBumpedSliceReadings.lean:19`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: \begin{equation}\label{eq:def-tilde-eps-case1} a=\tilde\eps_{N,\alpha}=\min\{\eps_{N,\alpha}/C_\eta,a_0\},\qquad b=\tilde\eps_{N,\gamma}=\min\{\eps_{N,\gamma}/C_\eta,\eta a\}, \end{equation} where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1Scales` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:82`)
- definition of the paper: \begin{equation}\label{eq:case1-alternatives} (\hat P_\lambda,\hat Q_\lambda) =(\hat P,\hat Q)+aD_0^{\Delta_\lambda}+bD_1^{\Delta_\lambda}. \end{equation} → `Case1Alternatives` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:92`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- definition of the paper: \begin{equation}\label{eq:testing-quantile-slack} b(\delta_\xi):=\frac{1-\sqrt{\delta_\xi(1-\delta_\xi/4)}}2>1-\xi. \end{equation} → `TestingQuantileSlack` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:88`)
- condition of the paper: \subsubsection{Case 1: $\eps_{N,\gamma}\le\eps_{N,\alpha}$} → `Case1RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/Helpers/RadiusOrderReadings.lean:13`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:131`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:88`)
- condition of the paper: $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and → `JointDirectionMassAndDensity` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:76`)
- condition of the paper: there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] → `JointDirectionLocalPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:86`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- condition of the paper: Use Corollary~\ref{cor:ham-sandwich} with training weights $\hat p,g_0,g_1$, target weights $\hat q,k_0,k_1$, and slice weights $v_{D_0},v_{D_1}$. There are eight weights. The paired bump $\Delta_\lambda$ then centers each modulated direction and both first derivatives. → `DyadicCase1SelectedPartition` (`lean/Papers/GeneralFunctional/DomainScopeComponents.lean:14`)
- condition of the paper: where $\eta=\min\{1,I_1/[8(L_{\chi,2}+1)]\}$ and $a_0\le I_1/[16(L_{\chi,3}+1)]$ is a fixed radius as above. → `Case1BalancingRadius` (`lean/Papers/GeneralFunctional/Helpers/Alternatives.lean:128`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Lemma F.7

**Statement.** \label{lemma:case2-quadratic-gap} Uniformly in $\lambda$, for sufficiently small fixed $t_0$, \[ \operatorname{sign}(I_3)\{\chi(P_\lambda,Q_\lambda)-\chi(\hat P,\hat Q)\} \ge |I_3|t_N^2/4. \]

**Lean.** `Papers.GeneralFunctional.PopulationQuadraticGap.population_quadratic_gap_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationQuadraticGap.lean:125`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Uniformly in $\lambda$, for sufficiently small fixed $t_0$, | then `0 < threshold`<br>`∀ t₀ : ℝ`<br>`t₀ ≤ threshold`<br>`∀ signs : Fin m → Bool` |
| \[ \operatorname{sign}(I_3)\{\chi(P_\lambda,Q_\lambda)-\chi(\hat P,\hat Q)\} \ge \|I_3\|t_N^2/4. \] | then `Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| * t ^ 2 / 4` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `e₀ : RawDirection (Z₁ × Z₂) W`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `let D := normalizedRawDirection μ₁ μ₂ μW normG normK e₀`, `let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ D D`, `∀ m : ℕ`, `∀ B : Fin m × Bool → Set Z₁`, `∀ f ∈ ({F.p0, F.u.1} : Set (((Z₁ × Z₂) × W) → ℝ))`, `∀ j`, `∀ f ∈ ({F.q0, F.u.2} : Set ((Z₁ × Z₂) → ℝ))`, `∀ j`, `∀ j`, `∀ εγ : ℝ≥0`, `let ψ := Definitions.GeneralPairedBump m hm B hB signs`, `let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀`, `let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat D D ψ t 0`.

Lean assumes conditions that the paper's text does not state: `h_anchor : (Phat, Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁`, `h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`, `h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`, `h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`, `h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`, `h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`, `h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`, `h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`, `h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`, `h_finite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e₀`, `h_joint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) pChosen qChosen model Phat Qhat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) ((μ₁.prod μ₂).withDensityᵥ e₀.2)`, `h_modulation : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat e₀.1 e₀.2`, `hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀`, `SourceCase2CommonCap.CommonCap μ₁ μ₂ μW model Phat Qhat D r b₀ ct t₀`, `∀ hm : 0 < m`, `∀ hB : Definitions.IsPairedPartition B`, `(∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) = ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW`, `(∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) = ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂`, `(∫ z₁ in B j, sliceTargetFirst Φ F.p0 F.q0 F.u z₁ ∂μ₁) = ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ F.p0 F.q0 F.u z₁ ∂μ₁`.

Lean concludes what the paper's text does not state: `∃ F : SupportScopeFollowup.NaturalCompatiblePairFrame μ₁ μ₂ μW M model Phat Qhat (pChosen Phat) (qChosen Qhat) D D, ∃ threshold : ℝ,`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- definition of the paper: For Theorem~\ref{thm:main}, let $D=(H_0,L_0)$ and $I_3=\chi''[D,D]\ne0$. Balance training weights $\hat p,h_0$, target weights $\hat q,l_0$, and the slice weight $v_D$. For a fixed sufficiently small $t_0>0$, put $t_N=\min\{\eps_{N,\gamma}/C_\eta,t_0\}$ and define $(P_\lambda,Q_\lambda)=(\hat P,\hat Q)+t_ND^{\Delta_\lambda}$. → `SourceCase2AlternativesCommonCap` (`lean/Papers/GeneralFunctional/Helpers/SourceCase2CommonCap.lean:81`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation}\label{eq:slice-chi-modulation} \chi'(\hat P,\hat Q)[D^\psi]=\int\psi v_D\,\dd\mu_{Z_1},\qquad \chi''(\hat P,\hat Q)[D_0^\psi,D_1^\psi] =\int\psi^2\Phi''[D_0,D_1]\,\dd\mu_{Z_1}. \end{equation} → `SliceChiModulation` (`lean/Papers/GeneralFunctional/Helpers/TargetSlices.lean:45`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Assume further that \begin{equation} \label{eq:nonaffine-extra-asmp} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} → `NonaffineExtraCurvature` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:137`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- condition of the paper: \subsubsection{Case 2: $\eps_{N,\alpha}<\eps_{N,\gamma}$} → `Case2RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:14`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:131`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)

## Lemma F.8

**Statement.** \label{lemma:case2-asymptotic-separation} In the non-affine Case 2 the minimax risk is $\Omega(\eps_{N,\gamma}^2+N^{-1/2})$.

**Lean.** `Papers.GeneralFunctional.PopulationCaseRates.population_case2_rate_law_forχ` — `lean/Papers/GeneralFunctional/Helpers/PopulationCaseRates.lean:149`

**Status.** proved in Lean, under 11 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| In the non-affine Case 2 the minimax risk is $\Omega(\eps_{N,\gamma}^2+N^{-1/2})$. | then `∃ C : ℝ,`<br>then `0 < C`<br>then `∃ N₀ : ℕ,`<br>`∀ N ≥ N₀`<br>then `ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩ (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N))` |

Lean also declares what the paper leaves implicit (the objects and their types): `Z₁ Z₂ W : Type*`, `MeasurableSpace Z₁`, `MeasurableSpace Z₂`, `MeasurableSpace W`, `μ₁ : Measure Z₁`, `μ₂ : Measure Z₂`, `μW : Measure W`, `SigmaFinite μ₁`, `SigmaFinite μ₂`, `SigmaFinite μW`, `M : Set (Z₂ × W → ℝ)`, `Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)`, `Qhat : ProbabilityMeasure (Z₁ × Z₂)`, `normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞`, `normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞`, `γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂)`, `αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P`, `Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂`, `Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂`, `valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`, `valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`, `Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ`, `r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ`, `χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ`, `h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →`, `h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →`, `∀ εγ εα : ℕ → ℝ≥0`.

Lean assumes conditions that the paper's text does not state: `h_anchor : (Phat, Qhat) ∈ model`, `h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`, `h_normK : IsDirectionNorm (μ₁.prod μ₂) normK`, `normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`, `normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`, `h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat)`, `h_nontrivial : Assumptions.CondSpaceNontrivial μ₁`, `h_convex : Assumptions.SliceClassConvex μ₂ μW M`, `h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ`, `h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ`, `h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`, `h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα`, `h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂`, `h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₂`, `h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r ct valueγ valueα L₁`, `h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r`, `h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK χ r ct Lχ₂ Lχ₃`, `h_directions : SourceMainDirectionsAnchorWithLaw μ₁ μ₂ μW M model Phat Qhat pChosen qChosen normG normK χ γClass αClass valueγ valueα true true`, `h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pChosen qChosen Phat Qhat`, `h_quantile : 1 / 2 < ξ ∧ ξ < 1`, `h_floorConstant : 0 < cmin`, `Assumptions.ExampleRadiusRegime cmin εγ εα`, `∀ hN : 0 < N`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: For every $s\in\{1,\ldots,S\}$, the map $(\lambda,x)\mapsto q^{(s)}_\lambda(x)$ is jointly measurable on $\Lambda\times\mathcal X^{(s)}$ for the product of the sigma-algebras carrying $\pi$ and $\mu_s$. → `Bk6` (`lean/Papers/GeneralFunctional/Helpers/TestingModel.lean:215`)
- reading: For $\xi\in(0,1)$, $Q_{R,\xi}(U)=\inf\{u\in\R:R(U\le u)\ge\xi\}$. → `RealQuantilePin83` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:141`)
- reading: The integrand $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ is interpreted as a nonnegative extended-real function, equal to $0$ where $p^{(s)}=q^{(s)}_\lambda=0$ and to $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin19` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:23`)
- reading: $\xi\in(1/2,1)$ is fixed and $\delta_\xi=(2\xi-1)^2/4$. → `Pin22` (`lean/Papers/GeneralFunctional/Helpers/GeneralReadings.lean:81`)
- reading: For $D_i=(G_i,K_i)$ on the prescribed feasible paths, $\max\big\{\|\gamma'_{P+tG_0}[G_1]-\gamma'_P[G_1]\|_\infty,\|\alpha'_{(P+tG_0,Q+tK_0)}[D_1]-\alpha'_{(P,Q)}[D_1]\|_\infty\big\}\le L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `Pin33` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:260`)
- reading: The target has first and mixed second directional derivatives along the prescribed feasible joint paths; for $D_i=(G_i,K_i)$ and a feasible local two-parameter path, $\chi''(P,Q)[D_0,D_1]=\left.\frac{\partial^2}{\partial s\,\partial t}\chi(P+sG_0+tG_1,Q+sK_0+tK_1)\right|_{s=t=0}$. → `SourcePin34WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:137`)
- reading: For every $P'\in\mathcal P$, the probability $P'[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$ means $(P')^{\otimes n}[|\hat T(X_1,\ldots,X_n)-T(P')|\ge s]$. → `Pin26` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:44`)
- reading: The quotient $\bigl(q^{(s)}_\lambda-p^{(s)}\bigr)^2/p^{(s)}$ defining $b$ is interpreted as $0$ where $p^{(s)}=q^{(s)}_\lambda=0$, and as $+\infty$ where $p^{(s)}=0<q^{(s)}_\lambda$. → `Pin25` (`lean/Papers/GeneralFunctional/Helpers/Readings.lean:31`)
- reading: The first and second directional derivatives of $\gamma$ and $\alpha$ along the stated feasible directions of finite $\mathcal T$-norm are taken in $L^2(\hat P_Z)$. → `SourcePin95WithOperators` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:105`)
- reading: For each $|t|\le c_t$, both displayed nuisance invariance equalities hold as equalities in $L^2(\hat P_Z)$. → `SourcePin96Population` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:127`)
- reading: The function-family condition means $\mu(\{z\in\gZ:\sum_{i=0}^q\lambda_i f_i(z)=0\})=0$ for every $(\lambda_0,\ldots,\lambda_q)\in\R^{q+1}\setminus\{0\}$. → `NewPin66` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:74`)
- definition of the paper: For Theorem~\ref{thm:main}, let $D=(H_0,L_0)$ and $I_3=\chi''[D,D]\ne0$. Balance training weights $\hat p,h_0$, target weights $\hat q,l_0$, and the slice weight $v_D$. For a fixed sufficiently small $t_0>0$, put $t_N=\min\{\eps_{N,\gamma}/C_\eta,t_0\}$ and define $(P_\lambda,Q_\lambda)=(\hat P,\hat Q)+t_ND^{\Delta_\lambda}$. → `SourceCase2AlternativesCommonCap` (`lean/Papers/GeneralFunctional/Helpers/SourceCase2CommonCap.lean:81`)
- definition of the paper: Fix $\xi\in(1/2,1)$ and set \[ \delta_\xi=(2\xi-1)^2/4,\qquad m=2^{\lceil\log_2\max\{2N,2eN^2/\delta_\xi\}\rceil},\qquad M=2m. \] → `TestingParameters` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:76`)
- definition of the paper: Given a partition $\{\mathcal{X}_j\}_{j=1}^M$ of $\gZ_1$ and a vector $\lambda\in\{-1,1\}^m$, define the paired bump \[ \Delta(\lambda,z_1) :=\sum_{i=1}^m \lambda_i\Big(\mathbf{1}\{z_1\in \mathcal{X}_{2i-1}\}-\mathbf{1}\{z_1\in \mathcal{X}_{2i}\}\Big), \qquad z_1\in\gZ_1. \] → `GeneralPairedBump` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:218`)
- definition of the paper: Given a training perturbation $G$ with density $g=\dd G/\dd\mu$, define its bumped version $G_\lambda$ by $\dd G_\lambda/\dd\mu := g_\lambda$, where $g_\lambda(o):=\Delta(\lambda,z_1)\,g(o)$. Given a target perturbation $K$ with density $k=\dd K/\dd\mu_Z$, define its bumped version $K_\lambda$ by $\dd K_\lambda/\dd\mu_Z := k_\lambda$, where $k_\lambda(z):=\Delta(\lambda,z_1)\,k(z)$. → `BumpedDirections` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:241`)
- definition of the paper: \begin{equation}\label{eq:slice-chi-modulation} \chi'(\hat P,\hat Q)[D^\psi]=\int\psi v_D\,\dd\mu_{Z_1},\qquad \chi''(\hat P,\hat Q)[D_0^\psi,D_1^\psi] =\int\psi^2\Phi''[D_0,D_1]\,\dd\mu_{Z_1}. \end{equation} → `SliceChiModulation` (`lean/Papers/GeneralFunctional/Helpers/TargetSlices.lean:45`)
- definition of the paper: \begin{equation} \label{eq:candidate-distribution} \gM\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right) := \left\{ \begin{aligned} (P,Q)\in\gP_0:\quad& \|\gamma(\cdot;P)-\hat\gamma\|_{P_Z,2}\le\eps_{N,\gamma},\\ &\|\alpha(\cdot;P,Q)-\hat\alpha\|_{P_Z,2}\le\eps_{N,\alpha} \end{aligned} \right\}. \end{equation} → `CandidateDistribution` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:296`)
- condition of the paper: Assume further that \begin{equation} \label{eq:nonaffine-extra-asmp} \chi''(\hat P,\hat Q)[(H_0,L_0),(H_0,L_0)]\neq 0. \end{equation} → `NonaffineExtraCurvature` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:137`)
- condition of the paper: \label{asmp:regularity} There exist positive finite constants $r,c_t,L_1,L_2,L_{\chi,2},L_{\chi,3}$ with the following properties on the feasible neighborhood \[ d_{\mu,\infty}(P,\hat P)\le r,\qquad d_{\mu_Z,\infty}(Q,\hat Q)\le r. \] → `RegularityNeighborhood` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:94`)
- definition of the paper: All nuisance norms below use $\hat P_Z$. → `RegularityNormConvention` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:38`)
- condition of the paper: The directional derivatives with respect to $(P,Q)$ and their bounds are taken along directions of finite $\mathcal T$-norm. → `RegularityFiniteNormDirections` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:104`)
- condition of the paper: Every displayed path is required to remain in this neighborhood and in $\gP_0$; bounds apply for $|t|\|(G,K)\|_{\mathcal T}\le c_t$. → `RegularityFeasiblePathDomain` (`lean/Papers/GeneralFunctional/Helpers/PathRegularity.lean:165`)
- condition of the paper: \item The maps $\gamma$ and $\alpha$ are twice directionally differentiable, with linear first derivatives and bilinear second derivatives. → `NuisanceTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:182`)
- condition of the paper: For $D_i=(G_i,K_i)$, \begin{equation}\label{eq:asmp-regularity-derivative-bounded} \begin{aligned} \|\gamma'_P[G_i]\|_\infty+\|\alpha'_{(P,Q)}[D_i]\|_\infty &\le L_1\|D_i\|_{\mathcal T},\\ \|\gamma''_P[G_0,G_1]\|_\infty+ \|\alpha''_{(P,Q)}[D_0,D_1]\|_\infty &\le L_2\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \end{aligned} \end{equation} → `NuisanceDerivativesBounded` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:203`)
- condition of the paper: \item The nuisance Taylor remainders are bounded by \[ \|\gamma(P+tG)-\gamma(P)-t\gamma'_P[G]\|_{\hat P_Z,2} +\|\alpha(P+tG,Q+tK)-\alpha(P,Q)-t\alpha'_{(P,Q)}[G,K]\|_{\hat P_Z,2} \le L_2t^2\|(G,K)\|_{\mathcal T}^2. \] → `NuisanceTaylorRemainders` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:224`)
- condition of the paper: \item The changes in either first derivative along a direction $D_0$ are bounded by $L_1|t|\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$. → `FirstDerivativeChanges` (`lean/Papers/GeneralFunctional/Helpers/NuisanceRegularity.lean:238`)
- condition of the paper: \item The target is twice differentiable. → `TargetTwiceDifferentiableWithOperators` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:56`)
- condition of the paper: Its second derivative is bounded by $L_{\chi,2}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}$, and along any feasible segment, \[ |\chi''(P+tG,Q+tK)[D_0,D_1]-\chi''(P,Q)[D_0,D_1]| \le L_{\chi,3}|t|\|(G,K)\|_{\mathcal T}\|D_0\|_{\mathcal T}\|D_1\|_{\mathcal T}. \] → `TargetHessianBounds` (`lean/Papers/GeneralFunctional/Helpers/TargetRegularity.lean:72`)
- definition of the paper: We use $\chi'_{(P,Q)}(P,Q)[G,K]$ for the first directional derivative. → `TargetFirstDerivativeNotation` (`lean/Papers/GeneralFunctional/Helpers/Regularity.lean:44`)
- condition of the paper: \item (Invariant directions.) For all $|t|\le c_t$, \[ \gamma(\cdot;\hat P+tG_0)=\gamma(\cdot;\hat P), \qquad \alpha(\cdot;\hat P+tH_0,\hat Q+tL_0)=\alpha(\cdot;\hat P,\hat Q). \] → `SourceAnchorInvariantDirections` (`lean/Papers/GeneralFunctional/Helpers/PopulationInvariance.lean:341`)
- condition of the paper: \subsubsection{Case 2: $\eps_{N,\alpha}<\eps_{N,\gamma}$} → `Case2RadiusOrderAtIndex` (`lean/Papers/GeneralFunctional/SourceRegistrationCarriers.lean:14`)
- definition of the paper: We rescale each of the fixed perturbation pairs to have $\mathcal T$-norm at most one. This preserves invariance and nonzero curvature, after reducing the common feasible radius. Set $C_\eta=8(L_1+L_2+1)$. All fixed radii below are reduced, if necessary, to lie below $1,r/4,b_0/4,c_t/4$ and the relevant modulation and two-step radii. → `PopulationGeometryNormalizationChoice` (`lean/Papers/GeneralFunctional/Helpers/PopulationNormalization.lean:111`)
- condition of the paper: \label{asmp:density-bounded} The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$ and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some constants $0<b_0\le b_1<\infty$, \[ b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$}, \qquad b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}. \] → `DensityBounded` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:327`)
- condition of the paper: The measure space $(\gZ_1,\mu_{Z_1})$ is $K^*$-nondegenerate (Definition~\ref{def:nondegenerate}). → `CondSpaceNontrivial` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:57`)
- definition of the paper: \label{asmp:cond-space-nontrivial} Let $K^*:=10$. → `NondegeneracyIndex` (`lean/Papers/GeneralFunctional/Basic.lean:21`)
- definition of the paper: \label{def:nondegenerate} We say that a measure space $(\mathcal{Z},\mu)$ is $K$-nondegenerate if there exist bounded $\mu$-measurable functions $f_1,\ldots,f_K$ on $\mathcal{Z}$ such that for any $(\lambda_1,\ldots,\lambda_K)\neq 0$, \[ \mu\Big(\Big\{ z\in \mathcal{Z} : \sum_{k=1}^K \lambda_k f_k(z)=0\Big\}\Big)=0. \] → `Nondegenerate` (`lean/Papers/GeneralFunctional/Helpers/PartitionModel.lean:48`)
- definition of the paper: \label{asmp:cond-prob-functional} Let $\gO=\gZ_1\times\gZ_2\times \gW$ and write $O=(Z_1,Z_2,W)$, $Z=(Z_1,Z_2)$. Let $\mu=\mu_{Z_1}\otimes\mu_{Z_2}\otimes\mu_W$ and $\mu_Z=\mu_{Z_1}\otimes\mu_{Z_2}$. → `ConditionalProductSpaces` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:151`)
- condition of the paper: Let $\gM$ be a convex set of $\mu_{Z_2}\otimes\mu_W$-integrable functions. → `SliceClassConvex` (`lean/Papers/GeneralFunctional/Helpers/Slices.lean:30`)
- definition of the paper: For each training law $P$ with density $p$ and each $z_1\in\gZ_1$, define the slice $p_{z_1}(z_2,w):=p(z_1,z_2,w)$. For each target law $Q$ with density $q$ and each $z_1\in\gZ_1$, define the slice $q_{z_1}(z_2):=q(z_1,z_2)$. → `ConditionalDensitySlices` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:164`)
- condition of the paper: There exist mappings \[ \Gamma_\gamma:\gZ_1\times\gM\to L^2(\mu_{Z_2}),\qquad \Gamma_\alpha:\gZ_1\times\gM\times L^1(\mu_{Z_2})\to L^2(\mu_{Z_2}) \] such that, for every admissible $(P,Q)\in\gP_0$ with $p_{z_1}\in\gM$ for $\mu_{Z_1}$-a.e.\ $z_1$ and $q_{z_1}\in L^1(\mu_{Z_2})$, \[ \gamma(z_1,z_2;P)=\Gamma_\gamma(z_1,p_{z_1})(z_2), \qquad \alpha(z_1,z_2;P,Q)=\Gamma_\alpha(z_1,p_{z_1},q_{z_1})(z_2). \] → `SourceConditionalSliceDependencePopulation` (`lean/Papers/GeneralFunctional/Helpers/PopulationSourceContracts.lean:22`)
- condition of the paper: There exists a mapping $m_1:\gZ\times\mathcal H\to \mathbb{R}$ which is linear in its second argument and a measurable function $\nu_\rho(\cdot;P)$ such that the (cross-population) Riesz identity \eqref{eq:riesz-representer} and weighted Riesz identity \eqref{eq:weighted-riesz} hold, with a representer $\nu_m(\cdot;P,Q)$ that may depend on both $P$ and $Q$, and with \[ \alpha(z;P,Q)=-\frac{\nu_m(z;P,Q)}{\nu_\rho(z;P)}. \] → `SourceWeakRieszObjectsExist` (`lean/Papers/GeneralFunctional/Helpers/SourceLawContracts.lean:29`)
- condition of the paper: All expectations in these identities and in the mixed-bias representation are absolutely integrable. → `SourceDisplayedMomentConditions` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:12451`)
- condition of the paper: \item The target has a slice-integral representation \begin{equation}\label{eq:target-slice-integral} \chi(P,Q)=\int_{\gZ_1}\Phi(z_1,p_{z_1},q_{z_1})\,\dd\mu_{Z_1}(z_1). \end{equation} → `TargetSliceIntegralForχ` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalOverviewComponents.lean:5981`)
- condition of the paper: The first two derivatives of $\Phi$ along the feasible directions below have integrable dominating functions, so that they may be passed under the integral. → `SliceDifferentiationUnderIntegral` (`lean/Papers/GeneralFunctional/Helpers/Representation.lean:83`)
- condition of the paper: There exist feasible joint perturbations $(G_0,K_0)$, $(G_1,K_1)$, $(H_0,L_0)$, $(H_1,L_1)$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ and a constant $c_t>0$ such that: → `SourceMainFourDirectionsExist` (`lean/Papers/GeneralFunctional/AlignmentV2NaturalCase1Aux.lean:1583`)
- condition of the paper: \item (Two-step feasibility along the lower-bound directions.) For every measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}\le 1$ such that the $Z_1$-modulated pairs $(G_k^\psi,K_k^\psi)$, $k\in\{0,1\}$, satisfy the centering conditions in Definition~\ref{def:z1-modulation-closure}, we have \[ (\hat P+sG_0^\psi+tG_1^\psi,\ \ \hat Q+sK_0^\psi+tK_1^\psi)\in\gP_0 \qquad\text{for all }|s|\le c_t,\ |t|\le c_t, \] where $(G_k^\psi,K_k^\psi)$ denotes the $Z_1$-modulation of $(G_k,K_k)$ by $\psi$. The same condition holds with $(H_k,L_k)$ in place of $(G_k,K_k)$. → `LawTwoStepFeasibility` (`lean/Papers/GeneralFunctional/AlignmentV2CommonMainComponents.lean:681`)
- condition of the paper: \item (Non-degenerate mixed curvature.) The mixed second derivatives satisfy \[ \chi''(\hat P,\hat Q)[(G_0,K_0),(G_1,K_1)]\neq 0, \qquad \chi''(\hat P,\hat Q)[(H_0,L_0),(H_1,L_1)]\neq 0. \] → `MixedCurvatureNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:111`)
- condition of the paper: \item (A feasible parametric direction for $\chi$.) There exists a feasible joint perturbation $(G_{\mathrm{LC}},K_{\mathrm{LC}})$ of finite $\mathcal T$-norm at $(\hat P,\hat Q)$ such that the first-order directional derivative of $(P,Q)\mapsto\chi(P,Q)$ along this direction is nonzero: \[ \chi_{(P,Q)}'(\hat P,\hat Q)[G_{\mathrm{LC}},K_{\mathrm{LC}}]\neq 0, \] where $\chi_{(P,Q)}'(\hat P,\hat Q)[\cdot,\cdot]$ is defined in Assumption~\ref{asmp:regularity}(4). → `ParametricDirectionNonzero` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:161`)
- condition of the paper: Assume in addition that each of these perturbation pairs is $Z_1$-modulation closed at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:z1-modulation-closure}. → `MainModulation` (`lean/Papers/GeneralFunctional/Helpers/MainDirections.lean:131`)
- condition of the paper: Assume further that the nuisance-error tolerances are not smaller than the parametric scale: there exists a constant $c_{\min}>0$ such that, for all sufficiently large $N$, \[ \eps_{N,\gamma}\ge c_{\min}N^{-1/2} \qquad\text{and}\qquad \eps_{N,\alpha}\ge c_{\min}N^{-1/2}. \] → `SourceMainToleranceFloor` (`lean/Papers/GeneralFunctional/Helpers/SourceWitnessContracts.lean:88`)
- condition of the paper: Throughout these theorems, $\eps_{N,\gamma},\eps_{N,\alpha}\to0$. → `TolerancesVanish` (`lean/Papers/GeneralFunctional/Helpers/Risk.lean:97`)
- definition of the paper: We use a norm $\|\cdot\|_{\mathcal T}$ on training and target directions that dominates the corresponding density supremum norms. It satisfies \[ \|G^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|G\|_{\mathcal T}, \qquad \|K^\psi\|_{\mathcal T}\le\|\psi\|_\infty\|K\|_{\mathcal T} \] for modulation by bounded functions of $Z_1$; it may include derivatives in the remaining coordinates. We write $\|(G,K)\|_{\mathcal T}:=\|G\|_{\mathcal T}+\|K\|_{\mathcal T}$. → `DirectionNorm` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:53`)
- definition of the paper: \label{def:joint-perturbation} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$. A pair $(G,K)$ of signed measures, with $G$ on $\gO$ and $K$ on $\gZ$, is called a \emph{feasible joint perturbation} (at $(\hat P,\hat Q)$, relative to $\gP_0$) if: \begin{enumerate} \item $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and \item there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] so that $(\hat P+tG,\hat Q+tK)$ remains absolutely continuous with respect to $(\mu,\mu_Z)$ and stays within the local neighborhood on which Assumption~\ref{asmp:regularity} applies. \end{enumerate} → `LawJointPerturbation` (`lean/Papers/GeneralFunctional/FullLawInvariantComponents.lean:176`)
- condition of the paper: $G(\gO)=0$, $K(\gZ)=0$, and $G\ll\mu$, $K\ll\mu_Z$ with essentially bounded densities; and → `JointDirectionMassAndDensity` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:76`)
- condition of the paper: there exists $r_{G,K}>0$ such that for all $t\in[-r_{G,K},r_{G,K}]$, \[ (\hat P+tG,\hat Q+tK)\in \gP_0, \qquad d_{\mu,\infty}(\hat P+tG,\hat P)<\infty, \qquad d_{\mu_Z,\infty}(\hat Q+tK,\hat Q)<\infty, \] → `JointDirectionLocalPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:86`)
- definition of the paper: \label{def:z1-modulation-closure} Fix an anchor pair $(\hat P,\hat Q)\in\gP_0$ and let $(G,K)$ be a feasible joint perturbation at $(\hat P,\hat Q)$ in the sense of Definition~\ref{def:joint-perturbation}. For any measurable $\psi:\gZ_1\to\R$ with $\|\psi\|_{\infty}<\infty$, define the \emph{$Z_1$-modulated} signed measures $(G^\psi,K^\psi)$ by \[ \frac{\dd G^\psi}{\dd\mu}(o):=\psi(z_1)\,\frac{\dd G}{\dd\mu}(o), \qquad \frac{\dd K^\psi}{\dd\mu_Z}(z):=\psi(z_1)\,\frac{\dd K}{\dd\mu_Z}(z). \] We say that $(G,K)$ is \emph{$Z_1$-modulation closed at $(\hat P,\hat Q)$} if there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationClosure` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:173`)
- condition of the paper: there exists $r_{G,K}^{\mathrm{mod}}>0$ such that for every $\psi$ with $\|\psi\|_{\infty}\le 1$ satisfying the centering conditions $G^\psi(\gO)=0$ and $K^\psi(\gZ)=0$, we have \[ (\hat P+tG^\psi,\hat Q+tK^\psi)\in \gP_0 \qquad\text{for all }t\in[-r_{G,K}^{\mathrm{mod}},r_{G,K}^{\mathrm{mod}}]. \] → `Z1ModulationPath` (`lean/Papers/GeneralFunctional/Helpers/Directions.lean:150`)
- definition of the paper: \begin{equation} \label{eq:cs-minimax-risk} \mathfrak{M}^{\chi}_{N,\xi}(\mathcal{P}) ~:=~ \inf_{\hat\chi:\,\gO^N\times\gZ^N\to\mathbb{R}} \sup_{(P,Q)\in\mathcal{P}} Q_{P^{\otimes N}\otimes Q^{\otimes N},\,\xi}\left(\left|\hat\chi-\chi(P,Q)\right|\right), \end{equation} → `CsMinimaxRiskAllSamples` (`lean/Papers/GeneralFunctional/AllSampleRiskComponents.lean:12`)
- definition of the paper: For notational simplicity we also set \[ \hat\gamma(\cdot):=\gamma(\cdot;\hat P), \qquad \hat\alpha(\cdot):=\alpha(\cdot;\hat P,\hat Q), \] so that the nuisance constraints are centered at the anchor. → `AnchoredNuisanceConvention` (`lean/Papers/GeneralFunctional/Helpers/MeasureModel.lean:116`)
- condition of the paper: Nuisances are law-indexed equivalence classes in their stated spaces: $\gamma(\cdot;P)\in L^2(\mu_Z)$ and $\alpha(\cdot;P,Q)\in L^2(P_Z)$. On local regularity and invariance domains, reference-measure or anchor $L^2$ versions are used only where the existing density bounds or regularity hypotheses establish them; no global $L^2(\mu_Z)$ condition is imposed on $\alpha$ outside those domains. The fixed slice maps are used on admissible density presentations and give the same nuisance classes for different admissible presentations of the same laws. A selected statistical density is not required to agree pointwise with every other density of that law. When a pointwise path formula requires a representative, use one common compatible anchor presentation $(p_0,q_0)$ and density direction $(g_0,k_0)$, equal almost everywhere to the specified anchor and signed-density representatives. This presentation is constructed and shown admissible on the entire stated original path interval and on every stated centered bounded modulation interval before the multiplier and time are varied; it is not chosen separately at each evaluation. Apply the same fixed slice maps and selected output representatives to $p_0+t g_0,q_0+t k_0$ and to $p_0+s\psi g_0,q_0+s\psi k_0$. Their outputs represent the actual law-indexed nuisance classes for each fixed path time; identical raw slice arguments give identical selected output values. Pointwise scalar derivative formulas, when such derivatives exist, refer to this same compatible version family. Statistical derivatives are derivatives of the actual law-indexed $L^2$ curves, and their representative identities hold almost everywhere. The original literal affine densities $\hat p+tg,\hat q+tk$ and $\hat p+s\psi g,\hat q+s\psi k$ remain density representations of those same actual laws on the full stated intervals; this does not assert that arbitrary such raw presentations belong to the raw slice class. Statistical targets, uncertainty sets, norms, risks, and all stated radii are unchanged. → `CompatibleOwner` (`lean/Papers/GeneralFunctional/Helpers/PopulationOwnerCompatible.lean:24`)
- condition of the paper: For each training law $P$, fix one conditional distribution $K_P(z,\mathrm{d}w)$ of $W$ given $Z=z$. We evaluate every parameterized conditional expectation using this same kernel, including after substituting a measurable argument $a=h(Z)$: \[ \E_P[\rho(O,a)\mid Z=z] =\int \rho((z,w),a)\,K_P(z,\mathrm{d}w), \qquad \E_P[\rho\{O,h(Z)\}\mid Z=z] =\int \rho\{(z,w),h(z)\}\,K_P(z,\mathrm{d}w). \] These conditional integrals are required to be finite and well-defined on the stated argument domains where they are used. → `SourcePinOwner7` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:182`)

## Proposition G.1

**Statement (corrected).** Suppose $P$ has a density function $p$ (with respect to $\mu$) such that \begin{equation}\label{eq:eqd-perturbation-slack} \Delta_P := \operatorname*{ess\,inf}_{(x,y)\in \gX\times[0,1]} \min\left\{ \begin{array}{l} p(x,y)-l_{\hat{P}}/2,\\ 2u_{\hat{P}}-p(x,y),\\ 2C_{X,1}-|\partial_{x_1}p(x,y)|,\\ 2C_{Y,1}-|\partial_{y}p(x,y)|,\\ 2C_{Y,2}-|\partial_{y}^2p(x,y)| \end{array} \right\} >0. \end{equation} Here the essential infimum and $\|\cdot\|_\infty$ are taken with respect to $\mu$, and derivatives are understood in the weak sense. Let $H$ be a signed measure with density $h=\dd H/\dd\mu$ such that $\int h\,\dd\mu=0$, $\|h\|_\infty<\infty$ and \[ L_H := \max\Bigl\{ \|\partial_{x_1}h\|_\infty,\ \|\partial_{y}h\|_\infty,\ \|\partial_{y}^2h\|_\infty \Bigr\} <\infty. \] For the forward implication, assume also that $p$ and $h$ admit measurable versions whose slices, for $\mu_{\gX_{-1}}$-almost every $x_{-1}$, are continuously differentiable in $x_1$ and twice continuously differentiable in $y$, and whose three partial derivative maps $\partial_{x_1}$, $\partial_y$, and $\partial_y^2$ are jointly continuous on $[0,1]^2$. The direction density $h$ may be signed and need not satisfy density bounds. Then $H$ is a $\gM$-feasible perturbation of $P$. In particular, defining $M_H:=\max\{1,\|h\|_\infty,L_H\}$ and $r_H:=\Delta_P/M_H$, we have $P+tH\in \gM$ for all $|t|\le r_H$. Conversely, if $H$ is a $\gM$-feasible perturbation of $P$ with feasible radius $r>0$ (i.e.\ $P+tH\in\gM$ for all $|t|\le r$), then \[ L_H \le 4r^{-1}\max\{C_{X,1},C_{Y,1},C_{Y,2}\}. \]

**Lean.** `Papers.GeneralFunctional.EqdForwardRegularityProposal.EqdFeasiblePerturbationJointBundle` — `lean/Papers/GeneralFunctional/EqdForwardRegularitySourceComponents.lean:338`

**Status.** proved in Lean (the corrected statement), under 2 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Suppose $P$ has a density function $p$ (with respect to $\mu$) such that | `P : ProbabilityMeasure ((X × ℝ) × ℝ)`<br>`p px py pyy : (X × ℝ) × ℝ → ℝ`<br>`hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p` |
| \begin{equation} \Delta_P := \operatorname*{ess\,inf}_{(x,y)\in \gX\times[0,1]} \min\left\{ \begin{array}{l} p(x,y)-l_{\hat{P}}/2,\\ 2u_{\hat{P}}-p(x,y),\\ 2C_{X,1}-\|\partial_{x_1}p(x,y)\|,\\ 2C_{Y,1}-\|\partial_{y}p(x,y)\|,\\ 2C_{Y,2}-\|\partial_{y}^2p(x,y)\| \end{array} \right\} >0. \end{equation} | `p px py pyy : (X × ℝ) × ℝ → ℝ`<br>`l u CX CY CYY Δ : ℝ`<br>`hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ` |
| Here the essential infimum and $\\|\cdot\\|_\infty$ are taken with respect to $\mu$, | `hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ`<br>`Assumptions.EqdDirectionDensity μX H h hx hy hyy LH` |
| and derivatives are understood in the weak sense. | `hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY CYY Δ`<br>`Assumptions.EqdDirectionDensity μX H h hx hy hyy LH`<br>then `EqdWeakDerivatives μX h hx hy hyy` |
| Let $H$ be a signed measure with density $h=\dd H/\dd\mu$ such that $\int h\,\dd\mu=0$, $\\|h\\|_\infty<\infty$ and | `H : SignedMeasure ((X × ℝ) × ℝ)`<br>`h : (X × ℝ) × ℝ → ℝ`<br>`Measurable h`<br>`Integrable h ((μX.prod intervalReference).prod intervalReference)`<br>`((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H`<br>`Assumptions.EqdDirectionDensity μX H h hx hy hyy LH` |
| \[ L_H := \max\Bigl\{ \\|\partial_{x_1}h\\|_\infty,\ \\|\partial_{y}h\\|_\infty, | `∀ hx hy hyy LH`<br>`Assumptions.EqdDirectionDensity μX H h hx hy hyy LH` |
| \ \\|\partial_{y}^2h\\|_\infty \Bigr\} <\infty. \] | `∀ hx hy hyy LH`<br>`Assumptions.EqdDirectionDensity μX H h hx hy hyy LH` |
| For the forward implication, assume also that $p$ and $h$ admit measurable versions whose slices, for $\mu_{\gX_{-1}}$-almost every $x_{-1}$, are continuously differentiable in $x_1$ and twice continuously differentiable in $y$, | `μX : Measure X`<br>`∃ p₀ h₀ : (X × ℝ) × ℝ → ℝ,`<br>`Measurable p₀`<br>`Measurable h₀`<br>`p =ᵐ[(μX.prod intervalReference).prod intervalReference] p₀`<br>`h =ᵐ[(μX.prod intervalReference).prod intervalReference] h₀`<br>`∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2))`<br>`∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => h₀ ((x,z.1),z.2))` |
| and whose three partial derivative maps $\partial_{x_1}$, $\partial_y$, | `∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2))`<br>`∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => h₀ ((x,z.1),z.2))` |
| and $\partial_y^2$ are jointly continuous on $[0,1]^2$. | `∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => p₀ ((x,z.1),z.2))`<br>`∀ᵐ x ∂μX, PhysicalJointRegularity (fun z : ℝ × ℝ => h₀ ((x,z.1),z.2))` |
| The direction density $h$ may be signed and need not satisfy density bounds. | — (no Lean counterpart recorded) |
| Then $H$ is a $\gM$-feasible perturbation of $P$. | then `0 < Δ/MH`<br>then `∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY (fun z : ℝ × ℝ => g ((x,z.1),z.2))` |
| In particular, defining $M_H:=\max\{1,\\|h\\|_\infty,L_H\}$ | `let MH := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH)` |
| and $r_H:=\Delta_P/M_H$, we have $P+tH\in \gM$ for all $\|t\|\le r_H$. | then `0 < Δ/MH`<br>`∀ t : ℝ`<br>`|t| ≤ Δ/MH`<br>then `∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),`<br>then `(R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H`<br>then `∃ g : (X × ℝ) × ℝ → ℝ,`<br>then `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R g`<br>then `∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY (fun z : ℝ × ℝ => g ((x,z.1),z.2))` |
| Conversely, if $H$ is a $\gM$-feasible perturbation of $P$ with feasible radius $r>0$ (i.e.\ $P+tH\in\gM$ for all $\|t\|\le r$), | `∀ r : ℝ`<br>`0 < r`<br>`∀ t : ℝ`<br>`|t| ≤ r`<br>`∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),`<br>`(R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure+t • H`<br>`∃ g : (X × ℝ) × ℝ → ℝ,`<br>`RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R g`<br>`∀ᵐ x ∂μX, EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY CYY (fun z : ℝ × ℝ => g ((x,z.1),z.2))` |
| then \[ L_H \le 4r^{-1}\max\{C_{X,1},C_{Y,1},C_{Y,2}\}. \] | then `∃ hx hy hyy,`<br>then `EqdWeakDerivatives μX h hx hy hyy`<br>then `max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference)) (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference)) (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤ ENNReal.ofReal (4*r⁻¹*max CX (max CY CYY))` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `IsProbabilityMeasure μX`.

Lean assumes conditions that the paper's text does not state: `0 < l`, `0 < u`, `0 < CX`, `0 < CY`, `0 < CYY`.

**Conditions and readings, and the Lean definitions that carry them.**

- reading: The fixed positive derivative budgets have uniform strict slack: $\sup_{(x,d,y)\in\gX\times[0,1]\times\{0,1\}}|\partial_d\hat p(x,d,y)|<C_d$ in WAD, and $\max\{\|\partial_{x_1}\hat p\|_\infty/C_{X,1},\|\partial_y\hat p\|_\infty/C_{Y,1},\|\partial_y^2\hat p\|_\infty/C_{Y,2}\}<1$ in EQD, with the latter norms taken with respect to $\mu$. → `SourcePin43` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:43`)
- reading: $\gamma(x;P)=\inf\{y\in\R:P(Y\leq y\mid X=x)\geq q\}$. → `Pin48` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:43`)
- condition of the paper: \label{prop:eqd-feasible-perturbation} Suppose $P$ has a density function $p$ (with respect to $\mu$) such that \begin{equation}\label{eq:eqd-perturbation-slack} \Delta_P := \operatorname*{ess\,inf}_{(x,y)\in \gX\times[0,1]} \min\left\{ \begin{array}{l} p(x,y)-l_{\hat{P}}/2,\\ 2u_{\hat{P}}-p(x,y),\\ 2C_{X,1}-|\partial_{x_1}p(x,y)|,\\ 2C_{Y,1}-|\partial_{y}p(x,y)|,\\ 2C_{Y,2}-|\partial_{y}^2p(x,y)| \end{array} \right\} >0. \end{equation} → `EqdFeasibilitySlack` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:192`)
- condition of the paper: Let $H$ be a signed measure with density $h=\dd H/\dd\mu$ such that $\int h\,\dd\mu=0$, $\|h\|_\infty<\infty$ and \[ L_H := \max\Bigl\{ \|\partial_{x_1}h\|_\infty,\ \|\partial_{y}h\|_\infty,\ \|\partial_{y}^2h\|_\infty \Bigr\} <\infty. \] → `EqdDirectionDensity` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:203`)
- definition of the paper: For some fixed $q\in(0,1)$, let $\gamma(x;P)=\gQ_{q}(P(Y\mid X=x))$ be the $q$-th quantile of the conditional distribution of $Y$ given $X=x$, we are interested in estimating a weighted average of the partial derivative of $\gamma(x;P)$ in the direction of $x_1$ \begin{equation} \notag \chi_{\eqd} = \E_P\bigg[ w(X)\frac{\partial \gamma(X;P)}{\partial x_1} \bigg] \end{equation} where $w(x)$ is a known weight function. → `Definitions.EqdTarget` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:94`)
- condition of the paper: Derivative budgets are fixed positive upper bounds, chosen with strict slack at the anchor. → `SourceExamplesDerivativeSlack` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:24`)
- condition of the paper: Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and first $x_1$ and first two $y$-derivatives whose maps $(x_1,y)\mapsto\partial_{x_1}h(x_1,y)$, $(x_1,y)\mapsto\partial_yh(x_1,y)$ and $(x_1,y)\mapsto\partial_y^2h(x_1,y)$ are jointly continuous on $[0,1]^2$, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$. → `SourcePinOwner4` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:101`)

## Lemma G.1

**Statement.** \label{lem:eqd-gamma-bound} Under Assumption~\ref{asmp:eqd-density}, for all $x\in\gX$, \[ \frac{l_{\hat P} q}{2u_{\hat P}} \le \gamma(x;\hat P) \le 1-\frac{l_{\hat P}(1-q)}{2u_{\hat P}}. \]

**Lean.** `Papers.GeneralFunctional.EqdGammaBound` — `lean/Papers/GeneralFunctional/Helpers/EQDQuantile.lean:260`

**Status.** proved in Lean, under 3 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under Assumption~\ref{asmp:eqd-density}, for all $x\in\gX$, | `hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`<br>`hc : Assumptions.EqdDensityDifferentiability p`<br>`hb : Assumptions.EqdDensityBounds μX p l u`<br>`hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`<br>`hmixed : Assumptions.EqdDensityMixedDerivatives p`<br>`∀ x t`<br>`t ∈ Set.Icc (0 : ℝ) 1` |
| \[ \frac{l_{\hat P} q}{2u_{\hat P}} \le \gamma(x;\hat P) \le 1-\frac{l_{\hat P}(1-q)}{2u_{\hat P}}. \] | then `l * q / (2 * u) ≤ eqdQuantileRaw p q (x, t)`<br>then `eqdQuantileRaw p q (x, t) ≤ 1 - l * (1 - q) / (2 * u)` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `μX : Measure X`, `IsProbabilityMeasure μX`, `P : ProbabilityMeasure ((X × ℝ) × ℝ)`, `p : (X × ℝ) × ℝ → ℝ`, `l u CX CY₁ CY₂ q : ℝ`.

Lean assumes conditions that the paper's text does not state: `hq : 0 < q ∧ q < 1`, `hPointwise : Assumptions.Bk8 p l u`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk8` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:59`)
- reading: $\gamma(x;P)=\inf\{y\in\R:P(Y\leq y\mid X=x)\geq q\}$. → `Pin48` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:43`)
- reading: For each fixed $x_{-1}\in\gX_{-1}$, the maps $(x_1,y)\mapsto\partial_{x_1}^a\partial_y^b\hat p(x_{-1},x_1,y)$ are continuous on $[0,1]^2$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdMixedSectionContinuity` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:168`)
- condition of the paper: \label{asmp:eqd-density} The density function $\hat{p}(x,y)$ of $\hat{P}$ with respect to $\mu$ is differentiable in $y$ and twice differentiable in $x_1$. → `EqdDensityDifferentiability` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:121`)
- condition of the paper: There exists constants $l_{\hat{P}},u_{\hat{P}}>0$ such that $l_{\hat{P}}\leq \hat{p}(x,y) \leq u_{\hat{P}}$ holds for all $(x,y)\in\gX\times\gY$ except from a $\mu$-null set. → `EqdDensityBounds` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:131`)
- condition of the paper: Choose fixed positive budgets $C_{X,1},C_{Y,1},C_{Y,2}$ bounding the corresponding derivatives of $\hat p$; these need not equal the actual derivative suprema. → `EqdDensityDerivativeBudgets` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:138`)
- condition of the paper: In addition, $\hat p$ has continuous bounded mixed derivatives $\partial_{x_1}^a\partial_y^b\hat p$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdDensityMixedDerivatives` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:147`)
- definition of the paper: For some fixed $q\in(0,1)$, let $\gamma(x;P)=\gQ_{q}(P(Y\mid X=x))$ be the $q$-th quantile of the conditional distribution of $Y$ given $X=x$, we are interested in estimating a weighted average of the partial derivative of $\gamma(x;P)$ in the direction of $x_1$ \begin{equation} \notag \chi_{\eqd} = \E_P\bigg[ w(X)\frac{\partial \gamma(X;P)}{\partial x_1} \bigg] \end{equation} where $w(x)$ is a known weight function. → `Definitions.EqdTarget` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:94`)

## Lemma G.2

**Statement.** \label{lem:eqd-gamma-x1-derivative} Under Assumption~\ref{asmp:eqd-density}, the map $x\mapsto \gamma(x;\hat P)$ is differentiable in $x_1$, with \[ \begin{aligned} \partial_{x_1}\gamma(x;\hat P) &= -\frac{1}{\hat p(x,\gamma(x;\hat P))} \Bigg\{\int_0^{\gamma(x;\hat P)} \partial_{x_1}\hat p(x,u)\dd u - q\int_0^1 \partial_{x_1}\hat p(x,u)\dd u\Bigg\}. \end{aligned} \] In particular, $\|\partial_{x_1}\gamma(\cdot;\hat P)\|_\infty\le 2C_{X,1}/l_{\hat P}$.

**Lean.** `Papers.GeneralFunctional.EqdGammaX1Derivative` — `lean/Papers/GeneralFunctional/Helpers/EQDQuantile.lean:272`

**Status.** proved in Lean, under 4 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under Assumption~\ref{asmp:eqd-density}, the map $x\mapsto \gamma(x;\hat P)$ is differentiable in $x_1$, | `hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`<br>`hc : Assumptions.EqdDensityDifferentiability p`<br>`hb : Assumptions.EqdDensityBounds μX p l u`<br>`hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`<br>`hmixed : Assumptions.EqdDensityMixedDerivatives p`<br>`∀ x t`<br>then `HasDerivWithinAt (fun s => eqdQuantileRaw p q (x, s)) dg (Set.Icc 0 1) t` |
| with \[ \begin{aligned} \partial_{x_1}\gamma(x;\hat P) &= -\frac{1}{\hat p(x,\gamma(x;\hat P))} \Bigg\{\int_0^{\gamma(x;\hat P)} \partial_{x_1}\hat p(x,u)\dd u - q\int_0^1 \partial_{x_1}\hat p(x,u)\dd u\Bigg\}. \end{aligned} \] | `let dg := -(∫ y in (0 : ℝ)..yq, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq) + q * (∫ y in (0 : ℝ)..1, derivWithin (fun s => p ((x, s), y)) (Set.Icc 0 1) t) / p ((x, t), yq)`<br>then `HasDerivWithinAt (fun s => eqdQuantileRaw p q (x, s)) dg (Set.Icc 0 1) t` |
| In particular, $\\|\partial_{x_1}\gamma(\cdot;\hat P)\\|_\infty\le 2C_{X,1}/l_{\hat P}$. | then `|dg| ≤ 2 * CX / l` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `μX : Measure X`, `IsProbabilityMeasure μX`, `P : ProbabilityMeasure ((X × ℝ) × ℝ)`, `p : (X × ℝ) × ℝ → ℝ`, `l u CX CY₁ CY₂ q : ℝ`, `let yq := eqdQuantileRaw p q (x, t)`.

Lean assumes conditions that the paper's text does not state: `hq : 0 < q ∧ q < 1`, `hPointwise : Assumptions.Bk8 p l u`, `hJet : EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p`, `t ∈ Set.Icc (0 : ℝ) 1`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk9` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:67`)
- reading: $\gamma(x;P)=\inf\{y\in\R:P(Y\leq y\mid X=x)\geq q\}$. → `Pin48` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:43`)
- reading: For fixed $x_{-1}$, differentiation in $x_1$ is taken within $[0,1]$: the derivative is ordinary on $(0,1)$, right-sided at $0$, and left-sided at $1$. → `NewPin62` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:83`)
- reading: For each fixed $x_{-1}\in\gX_{-1}$, the maps $(x_1,y)\mapsto\partial_{x_1}^a\partial_y^b\hat p(x_{-1},x_1,y)$ are continuous on $[0,1]^2$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdMixedSectionContinuity` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:168`)
- condition of the paper: \label{asmp:eqd-density} The density function $\hat{p}(x,y)$ of $\hat{P}$ with respect to $\mu$ is differentiable in $y$ and twice differentiable in $x_1$. → `EqdDensityDifferentiability` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:121`)
- condition of the paper: There exists constants $l_{\hat{P}},u_{\hat{P}}>0$ such that $l_{\hat{P}}\leq \hat{p}(x,y) \leq u_{\hat{P}}$ holds for all $(x,y)\in\gX\times\gY$ except from a $\mu$-null set. → `EqdDensityBounds` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:131`)
- condition of the paper: Choose fixed positive budgets $C_{X,1},C_{Y,1},C_{Y,2}$ bounding the corresponding derivatives of $\hat p$; these need not equal the actual derivative suprema. → `EqdDensityDerivativeBudgets` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:138`)
- condition of the paper: In addition, $\hat p$ has continuous bounded mixed derivatives $\partial_{x_1}^a\partial_y^b\hat p$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdDensityMixedDerivatives` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:147`)
- definition of the paper: For some fixed $q\in(0,1)$, let $\gamma(x;P)=\gQ_{q}(P(Y\mid X=x))$ be the $q$-th quantile of the conditional distribution of $Y$ given $X=x$, we are interested in estimating a weighted average of the partial derivative of $\gamma(x;P)$ in the direction of $x_1$ \begin{equation} \notag \chi_{\eqd} = \E_P\bigg[ w(X)\frac{\partial \gamma(X;P)}{\partial x_1} \bigg] \end{equation} where $w(x)$ is a known weight function. → `Definitions.EqdTarget` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:94`)

## Lemma G.3

**Statement.** \label{lem:alpha-invariant-perturbation} Let $p$ be a three times continuously differentiable density on $[0,1]$ with $p(y)\ge l_p>0$ for all $y$, and let $y_q$ be its (unique) $q$-quantile. Fix $0<r_\ell<y_q<r_u<1$ and define, for $y\in[r_\ell,r_u]\setminus\{y_q\}$, \[ \lambda(y) := \frac{p(y)-p(y_q)}{\int_{y_q}^{y}p(z)\dd z}, \qquad \lambda(y_q):=\frac{p'(y_q)}{p(y_q)}. \] Let $D(y):=\exp\bigl(\int_{y_q}^{y}\lambda(s)\dd s\bigr)$ and define $\delta(y):=D'(y)=\lambda(y)D(y)$ for $y\in[r_\ell,r_u]$. Let $\bar\delta$ be any twice continuously differentiable extension of $\delta$ to $[0,1]$ such that $\int_0^{r_\ell}\bar\delta(u)\dd u=D(r_\ell)$ and $\int_0^1 \bar\delta(u)\dd u=0$. Let $y_{\eta,q}$ be the $q$-quantile of the density $p+\eta\bar\delta$. If $y_{\eta,q}\in[r_\ell,r_u]$, then \[ p(y_{\eta,q})+\eta\bar\delta(y_{\eta,q}) = p(y_q). \]

**Lean.** `Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_perturbation_arbitrary_quantiles` — `lean/Papers/GeneralFunctional/PositiveQuantileDomainComponents.lean:139`

**Status.** proved in Lean. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Let $p$ be a three times continuously differentiable density on $[0,1]$ with $p(y)\ge l_p>0$ for all $y$, | `p deltaBar : ℝ → ℝ`<br>`eta q lp rl ru yq yEta : ℝ`<br>`hdensity : Assumptions.AlphaInvariantDensity p lp` |
| and let $y_q$ be its (unique) $q$-quantile. | `eta q lp rl ru yq yEta : ℝ`<br>`hyq : yq ∈ Set.Icc (0 : ℝ) 1`<br>`hBaseRoot : (∫ y in (0 : ℝ)..yq, p y) = q` |
| Fix $0<r_\ell<y_q<r_u<1$ and define, for $y\in[r_\ell,r_u]\setminus\{y_q\}$, | `eta q lp rl ru yq yEta : ℝ`<br>`hinterval : Assumptions.AlphaInvariantInterval rl yq ru` |
| \[ \lambda(y) := \frac{p(y)-p(y_q)}{\int_{y_q}^{y}p(z)\dd z}, \qquad | `hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru` |
| \lambda(y_q):=\frac{p'(y_q)}{p(y_q)}. \] | `hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru` |
| Let $D(y):=\exp\bigl(\int_{y_q}^{y}\lambda(s)\dd s\bigr)$ and define $\delta(y):=D'(y)=\lambda(y)D(y)$ for $y\in[r_\ell,r_u]$. | `hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru` |
| Let $\bar\delta$ be any twice continuously differentiable extension of $\delta$ to $[0,1]$ such that $\int_0^{r_\ell}\bar\delta(u)\dd u=D(r_\ell)$ | `p deltaBar : ℝ → ℝ`<br>`hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru` |
| and $\int_0^1 \bar\delta(u)\dd u=0$. | `hextension : Assumptions.AlphaInvariantExtension p deltaBar yq rl ru` |
| Let $y_{\eta,q}$ be the $q$-quantile of the density $p+\eta\bar\delta$. | `eta q lp rl ru yq yEta : ℝ`<br>`_hperturbed : unitIntervalDensity (fun y => p y + eta * deltaBar y)`<br>`hPertRoot : (∫ y in (0 : ℝ)..yEta, p y + eta * deltaBar y) = q` |
| If $y_{\eta,q}\in[r_\ell,r_u]$, | `hlocation : Assumptions.AlphaInvariantQuantileLocation yEta rl ru` |
| then \[ p(y_{\eta,q})+\eta\bar\delta(y_{\eta,q}) = p(y_q). \] | then `p yEta + eta * deltaBar yEta = p yq` |

Lean assumes conditions that the paper's text does not state: `hq : q ∈ Set.Ioo (0 : ℝ) 1`.

**Conditions and readings, and the Lean definitions that carry them.**

- condition of the paper: Let $p$ be a three times continuously differentiable density on $[0,1]$ with $p(y)\ge l_p>0$ for all $y$ → `AlphaInvariantDensity` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:77`)
- condition of the paper: Fix $0<r_\ell<y_q<r_u<1$ → `AlphaInvariantInterval` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:86`)
- definition of the paper: and define, for $y\in[r_\ell,r_u]\setminus\{y_q\}$, \[ \lambda(y) := \frac{p(y)-p(y_q)}{\int_{y_q}^{y}p(z)\dd z}, \qquad \lambda(y_q):=\frac{p'(y_q)}{p(y_q)}. \] → `AlphaInvariantLambda` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:48`)
- definition of the paper: Let $D(y):=\exp\bigl(\int_{y_q}^{y}\lambda(s)\dd s\bigr)$ and define $\delta(y):=D'(y)=\lambda(y)D(y)$ for $y\in[r_\ell,r_u]$. → `AlphaInvariantDelta` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:57`)
- condition of the paper: Let $\bar\delta$ be any twice continuously differentiable extension of $\delta$ to $[0,1]$ such that $\int_0^{r_\ell}\bar\delta(u)\dd u=D(r_\ell)$ and $\int_0^1 \bar\delta(u)\dd u=0$. → `AlphaInvariantExtension` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:93`)
- definition of the paper: Let $y_{\eta,q}$ be the $q$-quantile of the density $p+\eta\bar\delta$. → `sourceCanonicalPerturbedQuantile` (`lean/Papers/GeneralFunctional/PositiveQuantileDomainComponents.lean:176`)
- condition of the paper: If $y_{\eta,q}\in[r_\ell,r_u]$ → `AlphaInvariantQuantileLocation` (`lean/Papers/GeneralFunctional/Helpers/Univariate.lean:101`)
- definition of the paper: and let $y_q$ be its (unique) $q$-quantile. → `sourceQuantile` (`lean/Papers/GeneralFunctional/PositiveQuantileDomainComponents.lean:14`)

## Corollary G.1

**Statement.** \label{cor:eqd-alpha-invariant-perturbation} Under Assumption~\ref{asmp:eqd-density}, there exists a $\gM$-feasible perturbation $\hat H_0$ with density $\hat h_0=\dd\hat H_0/\dd\mu$ and a constant $c_t>0$ such that: \begin{enumerate} \item $\int_0^1 \hat h_0(x,u)\dd u=0$ for all $x$ (so $\hat H_0$ does not change the $X$-marginal);\label{it:eqd-h0-marginal} \item for all $|t|\le c_t$ and all $x$, writing $\gamma_t(x):=\gamma(x;\hat P+t\hat H_0)$, \[ \frac{\dd(\hat P+t\hat H_0)}{\dd\mu}\bigl(x,\gamma_t(x)\bigr)=\hat p\bigl(x,\gamma(x;\hat P)\bigr); \]\label{it:eqd-h0-density-at-quantile} \item and $\int_0^{\gamma(x;\hat P)}\hat h_0(x,u)\dd u=\hat p_X(x)>0$ for all $x$.\label{it:eqd-h0-positive-mass} \end{enumerate}

**Lean.** `Papers.GeneralFunctional.PhysicalAffinePathComponents.SourceCorEqdAlphaInvariantPerturbationJoint` — `lean/Papers/GeneralFunctional/AlignmentV2SupportComponents.lean:35`

**Status.** proved in Lean, under 6 condition(s) made explicit. **Axioms.** the standard ones only (propext, Classical.choice, Quot.sound).

**Statement correspondence.**

| The paper says | Lean states |
| --- | --- |
| Under Assumption~\ref{asmp:eqd-density}, there exists a $\gM$-feasible perturbation $\hat H_0$ with density $\hat h_0=\dd\hat H_0/\dd\mu$ and a constant $c_t>0$ such that: | `hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`<br>`hc : Assumptions.EqdDensityDifferentiability p`<br>`hb : Assumptions.EqdDensityBounds μX p l u`<br>`hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂`<br>`hmixed : Assumptions.EqdDensityMixedDerivatives p`<br>then `∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,`<br>then `Measurable h`<br>then `Integrable h ((μX.prod intervalReference).prod intervalReference)`<br>then `((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H`<br>then `eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤`<br>then `∃ ct : ℝ,`<br>then `0 < ct`<br>then `RepresentedPhysicalAffinePath μX P H pa h ct rawPath`<br>then `EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s)`<br>then `EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s)`<br>then `SourceAcceptedReadings.SourcePinOwner5 l u CX CY₁ CY₂ (fun z : ℝ × ℝ => rawPath s ((x,z.1),z.2))` |
| \begin{enumerate} \item $\int_0^1 \hat h_0(x,u)\dd u=0$ for all $x$ (so $\hat H_0$ does not change the $X$-marginal); | `∀ x t`<br>then `(∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0` |
| \item for all $\|t\|\le c_t$ and all $x$, writing $\gamma_t(x):=\gamma(x;\hat P+t\hat H_0)$, | `∀ s : ℝ`<br>`|s| ≤ ct`<br>`∀ x t`<br>`let γs := eqdQuantileRaw (rawPath s) q (x, t)` |
| \[ \frac{\dd(\hat P+t\hat H_0)}{\dd\mu}\bigl(x,\gamma_t(x)\bigr)=\hat p\bigl(x,\gamma(x;\hat P)\bigr); \] | then `∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,`<br>then `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) (signedPathLaw P H s) (rawPath s)`<br>then `rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))` |
| \item and $\int_0^{\gamma(x;\hat P)}\hat h_0(x,u)\dd u=\hat p_X(x)>0$ for all $x$. \end{enumerate} | `∀ x t`<br>then `(∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) = eqdMarginal pa (x, t)`<br>then `0 < eqdMarginal pa (x, t)` |

Lean also declares what the paper leaves implicit (the objects and their types): `X : Type*`, `MeasurableSpace X`, `μX : Measure X`, `IsProbabilityMeasure μX`, `P : ProbabilityMeasure ((X × ℝ) × ℝ)`, `p : (X × ℝ) × ℝ → ℝ`, `l u CX CY₁ CY₂ q : ℝ`, `let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂`, `∀ x`.

Lean assumes conditions that the paper's text does not state: `hq : 0 < q ∧ q < 1`, `t ∈ Set.Icc (0 : ℝ) 1`, `t ∈ Set.Icc (0 : ℝ) 1`, `t ∈ Set.Icc (0 : ℝ) 1`.

**Conditions and readings, and the Lean definitions that carry them.**

- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk8` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:59`)
- side condition: Choose a representative of $\hat p$ satisfying $l_{\hat P}\le\hat p(x,y)\le u_{\hat P}$ for every $(x,y)\in\gX\times[0,1]$, including exceptional control fibres. → `Bk9` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:67`)
- reading: The fixed positive derivative budgets have uniform strict slack: $\sup_{(x,d,y)\in\gX\times[0,1]\times\{0,1\}}|\partial_d\hat p(x,d,y)|<C_d$ in WAD, and $\max\{\|\partial_{x_1}\hat p\|_\infty/C_{X,1},\|\partial_y\hat p\|_\infty/C_{Y,1},\|\partial_y^2\hat p\|_\infty/C_{Y,2}\}<1$ in EQD, with the latter norms taken with respect to $\mu$. → `SourcePin43` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:43`)
- reading: $\gamma(x;P)=\inf\{y\in\R:P(Y\leq y\mid X=x)\geq q\}$. → `Pin48` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:43`)
- reading: For fixed $x_{-1}$, differentiation in $x_1$ is taken within $[0,1]$: the derivative is ordinary on $(0,1)$, right-sided at $0$, and left-sided at $1$. → `NewPin62` (`lean/Papers/GeneralFunctional/Helpers/ExampleReadings.lean:83`)
- reading: For each fixed $x_{-1}\in\gX_{-1}$, the maps $(x_1,y)\mapsto\partial_{x_1}^a\partial_y^b\hat p(x_{-1},x_1,y)$ are continuous on $[0,1]^2$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdMixedSectionContinuity` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:168`)
- condition of the paper: \label{asmp:eqd-density} The density function $\hat{p}(x,y)$ of $\hat{P}$ with respect to $\mu$ is differentiable in $y$ and twice differentiable in $x_1$. → `EqdDensityDifferentiability` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:121`)
- condition of the paper: There exists constants $l_{\hat{P}},u_{\hat{P}}>0$ such that $l_{\hat{P}}\leq \hat{p}(x,y) \leq u_{\hat{P}}$ holds for all $(x,y)\in\gX\times\gY$ except from a $\mu$-null set. → `EqdDensityBounds` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:131`)
- condition of the paper: Choose fixed positive budgets $C_{X,1},C_{Y,1},C_{Y,2}$ bounding the corresponding derivatives of $\hat p$; these need not equal the actual derivative suprema. → `EqdDensityDerivativeBudgets` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:138`)
- condition of the paper: In addition, $\hat p$ has continuous bounded mixed derivatives $\partial_{x_1}^a\partial_y^b\hat p$ for $a\in\{0,1\}$ and $0\le b\le3$. → `EqdDensityMixedDerivatives` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:147`)
- definition of the paper: For some fixed $q\in(0,1)$, let $\gamma(x;P)=\gQ_{q}(P(Y\mid X=x))$ be the $q$-th quantile of the conditional distribution of $Y$ given $X=x$, we are interested in estimating a weighted average of the partial derivative of $\gamma(x;P)$ in the direction of $x_1$ \begin{equation} \notag \chi_{\eqd} = \E_P\bigg[ w(X)\frac{\partial \gamma(X;P)}{\partial x_1} \bigg] \end{equation} where $w(x)$ is a known weight function. → `Definitions.EqdTarget` (`lean/Papers/GeneralFunctional/Helpers/EQDModel.lean:94`)
- condition of the paper: Derivative budgets are fixed positive upper bounds, chosen with strict slack at the anchor. → `SourceExamplesDerivativeSlack` (`lean/Papers/GeneralFunctional/AnchorDerivativeSlackDraft.lean:24`)
- condition of the paper: Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of positive integrable slices $h:\gX_1\times\gY\mapsto\R_+$ with the local density bounds above and first $x_1$ and first two $y$-derivatives whose maps $(x_1,y)\mapsto\partial_{x_1}h(x_1,y)$, $(x_1,y)\mapsto\partial_yh(x_1,y)$ and $(x_1,y)\mapsto\partial_y^2h(x_1,y)$ are jointly continuous on $[0,1]^2$, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$. → `SourcePinOwner5` (`lean/Papers/GeneralFunctional/AcceptedSourceReadings.lean:108`)

## Identifiers

| Result | run id | paper label | source | Lean declaration |
| --- | --- | --- | --- | --- |
| Theorem (Informal minimax structure-agnostic rates) | `thm:theorem-1` | — | `sections/main/introduction.tex:224-227` | `Papers.GeneralFunctional.PopulationOverview.PhysicalAttainability.SourceTheorem1PopulationLaw` |
| Theorem 3.1 | `thm:ate-upper-bound` | `thm:ate-upper-bound` | `sections/main/main_result.tex:76-85` | `Papers.GeneralFunctional.LateF4CausalRepair.AteUpperBoundObservedIndependentTraining` |
| Theorem 3.2 | `thm:ate-only` | `thm:ate-only` | `sections/main/main_result.tex:133-140` | `Papers.GeneralFunctional.OverlapLowerClassRepair.AteOnlyOverlap` |
| Theorem 4.1 | `thm:upper-bound-general` | `thm:upper-bound-general` | `sections/main/first-order-debiasing-general.tex:65-176` | `Papers.GeneralFunctional.FixedSourceKernelCompatibilityDraft.upper_from_fixed_kernel_source_remainder` |
| Lemma 5.1 | `lem:anchoring` | `lemma:anchoring` | `sections/main/structure-agnostic-general.tex:123-139` | `Papers.GeneralFunctional.CurrentAlignmentAuthorContext.anchoring_every_eligible_anchor` |
| Proposition 5.1 | `prop:main-asmp-suff-cond` | `prop:main-asmp-suff-cond` | `sections/main/structure-agnostic-general.tex:437-451` | `Papers.GeneralFunctional.WeakerAnchorAndReferenceRepairs.MainAsmpSuffCondBoundedMarginal` |
| Theorem 6.1 | `thm:main-mixed-bias` | `thm:main-mixed-bias` | `sections/main/main-result-general.tex:12-35` | `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ` |
| Theorem 6.2 | `thm:main` | `thm:main` | `sections/main/main-result-general.tex:37-62` | `Papers.GeneralFunctional.PopulationLawMain.Physical.source_population_general_main_law_forχ` |
| Theorem 7.1 | `thm:ate` | `thm:ate` | `sections/main/examples.tex:27-53` | `Papers.GeneralFunctional.SourceLocalModelDraft.SourceAtePinned` |
| Theorem 7.2 | `thm:att` | `thm:att` | `sections/main/examples.tex:104-133` | `Papers.GeneralFunctional.LateF4CausalRepair.SourceAttConditionalComplete` |
| Theorem 7.3 | `thm:wad` | `thm:wad` | `sections/main/examples.tex:160-182` | `Papers.GeneralFunctional.SourceApplicationBindingsDraft.WadPinnedWithLocalAndGlobalRates` |
| Theorem 7.4 | `thm:ape` | `thm:ape` | `sections/main/examples.tex:204-221` | `Papers.GeneralFunctional.SourceApplicationBindingsDraft.ApePinnedFromExistentialBounds` |
| Theorem 7.5 | `thm:plm-numerator` | `thm:plm-numerator` | `sections/main/examples.tex:268-282` | `Papers.GeneralFunctional.PlmNumerator` |
| Theorem 7.6 | `thm:ds` | `thm:ds` | `sections/main/examples.tex:311-327` | `Papers.GeneralFunctional.Ds` |
| Theorem 7.7 | `thm:lod` | `thm:lod` | `sections/main/examples.tex:355-371` | `Papers.GeneralFunctional.ExampleWitnessComponents.LodFromExistentialOverlap` |
| Theorem 7.8 | `thm:eqd` | `thm:eqd` | `sections/main/examples.tex:397-426` | `Papers.GeneralFunctional.SourceEqdScopeRepair.SourceEqdQuarterWeakApplication` |
| Theorem A.1 | `thm:semi-param-thm` | `semi-param-thm` | `sections/appendix/sec_fuzzy.tex:27-87` | `Papers.GeneralFunctional.SemiParamThm` |
| Theorem A.2 | `thm:fuzzy-thm` | `fuzzy-thm` | `sections/appendix/sec_fuzzy.tex:434-454` | `Papers.GeneralFunctional.FuzzyThm` |
| Theorem B.1 | `thm:ham-sandwich` | `thm:ham-sandwich` | `sections/appendix/sec_technical_lemmas.tex:8-28` | `Papers.GeneralFunctional.HamSandwich` |
| Corollary B.1 | `thm:cor-ham-sandwich-implication` | `cor:ham-sandwich-implication` | `sections/appendix/sec_technical_lemmas.tex:92-99` | `Papers.GeneralFunctional.CorHamSandwichImplication` |
| Lemma B.1 | `lem:bump-derivative` | `lemma:bump-derivative` | `sections/appendix/sec_technical_lemmas.tex:200-235` | `Papers.GeneralFunctional.PopulationLawBump.population_unified_bump_complete_law` |
| Corollary B.1.1 | `lem:cor-fix-2bba4a01` | — | `sections/appendix/sec_technical_lemmas.tex:200-235` | `Papers.GeneralFunctional.PopulationBumpDerivatives.population_bump_reference_derivatives_law` |
| Corollary B.3 | `thm:cor-bump-invariance` | `cor:bump-invariance` | `sections/appendix/sec_technical_lemmas.tex:298-312` | `Papers.GeneralFunctional.PopulationLawRadius.Physical.SourceCorBumpInvarianceSelectedRadiusLaw` |
| Lemma D.1 | `lem:mixture-dist-equal` | `lemma:mixture-dist-equal` | `sections/appendix/sec_ate_simple_proof.tex:40-46` | `Papers.GeneralFunctional.MixtureDistEqual` |
| Lemma D.2 | `lem:inside-uncertainty-set` | `lemma:inside-uncertainty-set` | `sections/appendix/sec_ate_simple_proof.tex:68-76` | `Papers.GeneralFunctional.OverlapLowerClassRepair.paired_closed_bounds_and_overlap_if_strict` |
| Lemma D.3 | `lem:hellinger-bound-ate` | `lemma:hellinger-bound-ate` | `sections/appendix/sec_ate_simple_proof.tex:92-98` | `Papers.GeneralFunctional.HellingerBoundAte` |
| Lemma D.4 | `lem:ate-separation` | `lemma:ate-separation` | `sections/appendix/sec_ate_simple_proof.tex:119-122` | `Papers.GeneralFunctional.OverlapLowerClassRepair.pairedIntrinsicSeparationOfOverlap` |
| Proposition E.1 | `prop:compute-2nd-order-differential` | `prop:compute-2nd-order-differential` | `sections/appendix/appendix_derivatives_updated.tex:2-78` | `Papers.GeneralFunctional.SourcePopulationLawDifferential.Physical.SourceCompute2ndOrderDifferentialAnchorLawGammaVersions` |
| Lemma F.1 | `lem:bumped-slice` | `lemma:bumped-slice` | `sections/appendix/sec_main_proof.tex:59-108` | `Papers.GeneralFunctional.PopulationBumpedSlicePorts.source_bump_with_linked_arities` |
| Corollary F.1 | `thm:cor-ham-sandwich` | `cor:ham-sandwich` | `sections/appendix/sec_main_proof.tex:289-296` | `Papers.GeneralFunctional.ProductReferenceBalanceRepair.CorHamSandwichProductReference` |
| Lemma F.2 | `lem:case1-bump-perturbations-feasible` | `lemma:case1-bump-perturbations-feasible` | `sections/appendix/sec_main_proof.tex:336-338` | `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_feasible_law_forχ` |
| Lemma F.3 | `lem:case1-hellinger-bound` | `lemma:case1-hellinger-bound` | `sections/appendix/sec_main_proof.tex:356-363` | `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_hellinger_law` |
| Lemma F.4 | `lem:case1-functional-value-gap` | `lemma:case1-functional-value-gap` | `sections/appendix/sec_main_proof.tex:372-377` | `Papers.GeneralFunctional.PopulationCase1Ports.population_case1_gap_law_forχ` |
| Lemma F.5 | `lem:parametric-rootn` | `lemma:parametric-rootn` | `sections/appendix/sec_main_proof.tex:401-407` | `Papers.GeneralFunctional.PopulationParametric.population_parametric_rootn_law_forχ` |
| Lemma F.6 | `lem:case1-asymptotic-separation` | `lemma:case1-asymptotic-separation` | `sections/appendix/sec_main_proof.tex:430-433` | `Papers.GeneralFunctional.PopulationCaseRates.population_case1_rate_law_forχ` |
| Lemma F.7 | `lem:case2-quadratic-gap` | `lemma:case2-quadratic-gap` | `sections/appendix/sec_main_proof.tex:464-470` | `Papers.GeneralFunctional.PopulationQuadraticGap.population_quadratic_gap_law_forχ` |
| Lemma F.8 | `lem:case2-asymptotic-separation` | `lemma:case2-asymptotic-separation` | `sections/appendix/sec_main_proof.tex:481-484` | `Papers.GeneralFunctional.PopulationCaseRates.population_case2_rate_law_forχ` |
| Proposition G.1 | `prop:eqd-feasible-perturbation` | `prop:eqd-feasible-perturbation` | `sections/appendix/examples/sec_eqd_proof.tex:1-42` | `Papers.GeneralFunctional.EqdForwardRegularityProposal.EqdFeasiblePerturbationJointBundle` |
| Lemma G.1 | `lem:eqd-gamma-bound` | `lem:eqd-gamma-bound` | `sections/appendix/examples/sec_eqd_proof.tex:108-117` | `Papers.GeneralFunctional.EqdGammaBound` |
| Lemma G.2 | `lem:eqd-gamma-x1-derivative` | `lem:eqd-gamma-x1-derivative` | `sections/appendix/examples/sec_eqd_proof.tex:132-144` | `Papers.GeneralFunctional.EqdGammaX1Derivative` |
| Lemma G.3 | `lem:alpha-invariant-perturbation` | `lem:alpha-invariant-perturbation` | `sections/appendix/examples/sec_eqd_proof.tex:423-443` | `Papers.GeneralFunctional.PositiveQuantileDomainComponents.source_perturbation_arbitrary_quantiles` |
| Corollary G.1 | `thm:cor-eqd-alpha-invariant-perturbation` | `cor:eqd-alpha-invariant-perturbation` | `sections/appendix/examples/sec_eqd_proof.tex:469-479` | `Papers.GeneralFunctional.PhysicalAffinePathComponents.SourceCorEqdAlphaInvariantPerturbationJoint` |

## Addendum, 2026-12-05: lower bounds without the floor on the radii

The running draft (`submission/`) lets the two main lower-bound theorems and the root-n lemma
assume either the floor on the radii or a nuisance-preserving parametric direction. The entries
above cover the floor versions. The versions without the floor are in new modules under
`Papers/GeneralFunctional/Helpers/`, written outside the PaperFormalizer pipeline stages
(no statement-alignment review); each compiles and depends only on `propext`,
`Classical.choice`, `Quot.sound` (`formalization/checks/rootn_fix_20261205/FloorFreeAxioms.out`).

| Draft result | Lean declaration |
|---|---|
| Nuisance-preserving direction (Assumption main, item 4) | `AEParametricRatePreserving.NuisancePreservingParametricDirection` |
| Root-n lemma, second case | `AEParametricRatePreserving.parametric_rootn_preserving_forχ`, `PopulationParametricPreserving.population_parametric_rootn_preserving_law_forχ` |
| Main theorem (non-affine), without floor | `PopulationLawMainPreserving.source_population_general_main_law_preserving_forχ` |
| Main theorem (mixed bias), without floor | `PopulationLawMainPreserving.source_population_mixed_main_law_preserving_forχ` |

Supporting: `FloorFreeGlue.floor_free_mixed`, `FloorFreeGlue.floor_free_general`,
`AECase2QuadraticOnly.source_case2_quadratic_only_forχ`,
`PopulationCase2QuadraticOnly.population_case2_quadratic_only`.

In Lean the direction preserves the selected versions of the two nuisances almost everywhere
with respect to the reference product measure, for all path parameters in a neighbourhood of 0.

Not formalized: the Section 3 ATE theorem with unknown covariate density (Lean proves the
statement now given in the remark for known covariate law), and the floor-free sentences of the
ATE, ATT, WAD, APE, LOD and EQD example theorems (existence of the covariate-reweighting
direction in each concrete model).

## Addendum, 2026-12-06 — Section 3 and the six floor-free example sentences

Declarations below share the prefix `Papers.GeneralFunctional.`. Paths are relative to `formalization/toolkit/Papers/GeneralFunctional/`.

Section 3 ATE (`thm:ate-only`, `submission/sections/main/main_result.tex:135–140`). The nuisance-radius product plus the inverse square root of sample size, over both the overlap subclass and all triples. `AteUnknownCovariate.AteUnknownCovariateRate` in `AteUnknownCovariateRate.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, ghat true x - ghat false x = a)
```

ATE example (`thm:ate`). In `submission/sections/main/examples.tex:60`, “If, in addition, $g(1,x;\hat P)-g(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without the lower floor on the radii.” `AteFloorFree.SourceAtePinnedAllRadii` in `AteFloorFree.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, binaryArmContrast phat x = a)
```

ATT example (`thm:att`). In `submission/sections/main/examples.tex:141`, “If, in addition, there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ for $\hat P_X$-almost every $x$, the displayed bound for $\chi_{\att}$ holds without the lower floor on the radii.” `AttFloorFree.AttAllRadii` in `AttAllRadii.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => phat (o.1.1,(o.1.2,o.2))) false x =
      c₀ + c₁ * binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x)
```

WAD example (`thm:wad`). In `submission/sections/main/examples.tex:191`, “If, in addition, $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,\dd u$ is not $\hat P_X$-almost everywhere constant, this bound holds without the lower floor on the radii.” `WadFloorFree.WadAllRadii` in `WadAllRadii.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c)
```

APE example (`thm:ape`). In `submission/sections/main/examples.tex:231`, “If, in addition, $x\mapsto\E_{\hat P}[g\{X,\tau(D);\hat P\}-g(X,D;\hat P)\mid X=x]$ is not $\hat P_X$-almost everywhere constant, this bound holds without the lower floor on the radii.” `ApeFloorFree.ApePinnedAllRadii` in `ApeFloorFree.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalPolicyEffect τ phat x = c)
```

LOD example (`thm:lod`). In `submission/sections/main/examples.tex:383`, “If, in addition, $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without the lower floor on the radii.” `LodFloorFree.LodAllRadii` in `LodFloorFree.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, lodContrast phat x = a)
```

EQD example (`thm:eqd`). In `submission/sections/main/examples.tex:440`, “If, in addition, $x_{-1}\mapsto\E_{\hat P}[w(X)\,\partial\gamma(X;\hat P)/\partial x_1\mid X_{-1}=x_{-1}]$ is not almost everywhere constant, this bound holds without the lower floor on the radii.” `EqdFloorFree.EqdPinnedAllRadii` in `EqdAllRadii.lean`. Lake build passed. `#print axioms` returned `[propext, Classical.choice, Quot.sound]`.

```lean
(hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalQuantileDerivative phat q w x = c)
```

Section 3 makes measurability of the fitted functions and positive cube dimension explicit. A zero-dimensional cube could not satisfy the contrast hypothesis. The Section 3 quantile uses the product law of the n observations. The draft’s preceding risk definition prints the single-observation law. The example inequalities use all vanishing nonnegative radii, including zero. The quantile-risk examples use the paper’s two independent samples. For the no-shift examples the additional marginal sample makes the lower bound stronger. LOD directly uses expected absolute error in the one-sample experiment.

The example classes use measurable density and nuisance versions, and the two nuisance errors are measured under each candidate’s training covariate marginal. The example non-constancy conditions use the covariate reference measure. The anchor’s positive covariate density gives it the same null sets as the anchor marginal. In WAD the score times the weight is represented by the negative weight derivative under the dose integral. Its statement includes the compatible and smooth subclasses and uses a non-strict derivative budget at the anchor. ATT states the last sentence for the control mean among the treated. Its positive locality radius is arbitrary, and the density of the treated covariate law is supplied as a witness. ATE and APE fix a positive locality radius from the anchor lower bound. WAD and APE allow any probability reference satisfying their slicing assumption. LOD supplies such a radius existentially. EQD fixes one quarter of the lower bound and quantifies over a general covariate reference satisfying the slicing assumption. Its inherited alpha hypothesis asks for positive measure of the nonzero set, which follows from the draft’s almost-everywhere nonzero assumption. The intermediate smooth class uses C¹ dose sections and C² outcome sections, with pointwise derivative bounds. The paper describes jointly continuous derivatives in its slice class. The transferred inequality uses the weak derivatives and almost-everywhere bounds in the paper’s displayed uncertainty class.

All seven headline modules passed the final named-target build and all seven printed exactly the three axioms above. The check covers fixed fits or anchors and allows the positive rate constant to depend on them. The extended checker also printed the nine earlier helper results. [Exact Lean output](../../../../checks/rootn_fix_20261205/FloorFreeAxioms.out) · [Build commands, hashes, and versions](../../../../checks/rootn_fix_20261205/FloorFreeBuild.json).

### 2026-12-06 — Full paper build and axiom check

The paper root now imports all 31 new modules for Section 3 ATE, the six floor-free examples, and their supporting results. `lake build Papers` passed with 9,413 jobs and exit status 0. With `Papers` as its only import, Lean printed exactly `propext`, `Classical.choice`, and `Quot.sound` for each of the seven new theorems, nine floor-free helper results, and 42 previously verified paper results. All 723 declarations from the previous audit reproduced their axiom lists. The 504 reachable project sources contained no `sorry`, `admit`, or `axiom` code tokens. [Build, hashes, and source scan](../../../../checks/rootn_fix_20261205/FullPaperVerification_20261206.json) · [Exact axiom output](../../../../checks/rootn_fix_20261205/FullPaperAxioms_20261206.out).

## Addendum, 2026-12-06 — Exact revised Section 7 lower-bound statements

Scope: the eight current Section 7 examples, with one headline for each requested bound sentence, the six final sentences without a radius floor, and ATT's separate full-target sentence (15 headlines). The existing structural application proofs and all earlier proof bodies remain intact.

Source: `submission/sections/main/examples.tex`, SHA256 `2cf4f829fe8f54c0a385c4609d0756610b2b6fd459e64b3bedf0b5b0ad71c128`. The complete current theorem text is quoted below; earlier quotations are historical.

All 15 headlines build through `Papers`. The full `lake build Papers` passed. With `Papers` as the sole import, each headline printed exactly `[propext, Classical.choice, Quot.sound]`. The same audit reproduced these axioms for the 42 historical declarations. No new pipeline/model review is claimed.

The source comparison checks mathematical hypotheses and statistical conclusions. The paper explicitly identifies nuisance functions as L2 equivalence classes. The common formal encodings and proved bridges are:

- The paper's asmp:cond-prob-functional explicitly uses L2 equivalence classes and admissible density versions.
- Bool encodes the two binary values. Continuous coordinates use real extensions restricted by the unit-interval reference and within-derivatives.
- The WAD score-weight equality is a.e.; wad_linear_map_score proves exact equality of the two integrals. This preserves the stated Riesz class and non-constancy condition.
- The headline law classes have the paper's density boxes and regularity, with no extra density-distance restriction. Local subclasses occur only inside the proofs.
- The EQD class retains joint continuity of the three printed derivatives; weak and smooth nuisance representatives give the same L2 classes by the existing weak/smooth bridge results.

Common hypotheses (where present in a headline):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, S, μX, [IsProbabilityMeasure μX], _hUniform` | The stated covariate support in real coordinate space and its uniform probability reference. Compactness is not assumed. |
| `Phat, phat, hp` | The fixed anchor probability law and its density with respect to the displayed product reference; measurability and the density representation are part of saying it is a density. |
| `ξ, hξ` | The opening convention: all quantile lower bounds use ξ in (1/2,1). |
| `cmin, hfloor, ExampleRadiusRegime` | Assumption asmp:radius-floor, together with the opening requirement that both radius sequences vanish. One positive constant precedes all such sequences. |
| `TolerancesVanish` | The opening o(1) convention, with no lower floor in the final sentence. |

### ATE — `thm:ate`

Current paper statement:

```latex
\begin{theorem}[Average treatment effect (mixed-bias) lower bound]
\label{thm:ate}
    Let $c\in(0,\frac{1}{2})$ be some constant. Suppose that $\hat{P}$ satisfies:
    \begin{enumerate}[(1).]
        \item $c \leq \pi(x;\hat{P}), g(d,x;\hat{P}) \leq 1-c, \forall x\in\gX, d\in\{0,1\}$, and
        \item The marginal density of $\hat{P}$ on $\gX$, which we denote by $\hat{p}_{\gX}(\cdot)$, satisfies $l_{\hat{P}}\leq \hat{p}_{\gX} (x)\leq u_{\hat{P}}, \forall x\in\gX$ for some constants $l_{\hat{P}},u_{\hat{P}}>0$,
    \end{enumerate}
    and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX}$ being the uniform distribution on $\gX$.
    Let $Z_1=X$, $Z_2=D\in\{0,1\}$ and $W=Y\in\{0,1\}$.
Take $\gM$ to be the convex class of functions $h:\{0,1\}^2\to\R$ with $b_0/2\le h\le 2b_1$, where $b_0=c^2l_{\hat P}$ and $b_1=u_{\hat P}$ are lower and upper bounds on the density $\hat p$ implied by (1) and (2), and set
\[
\begin{aligned}
\gamma(x,d;P)&=g(d,x;P),&
\alpha(x,d;P)&=\frac{2d-1}{\pi(x;P)^d(1-\pi(x;P))^{1-d}},\\
m_1(o,h)&=h(x,1)-h(x,0),&
\rho(o,\gamma)&=y-\gamma(x,d).
\end{aligned}
\]
Then Assumptions~\ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold.
There exist perturbations satisfying Assumption~\ref{asmp:main}, with both required mixed second derivatives nonzero.
Since $\rho$ is affine in $\gamma$, under Assumption~\ref{asmp:radius-floor} we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \big\}.$
    If $g(1,x;\hat P)-g(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `c, hc` | Let c in (0,1/2). |
| `hoverlap` | Item (1): propensity and both arm means lie between c and 1-c for all x,d. |
| `lX, uX, hmarginal` | Item (2): two positive constants bound the anchor covariate density at every x. |
| `hnondeg` | Assumption asmp:cond-space-nontrivial (10-nondegeneracy) for (X,μX). |
| `hNonconst` | The anchor treated-arm mean minus control-arm mean is not almost everywhere constant under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.AteRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:111`.

Exact sentence/context now printed:

```latex
Since $\rho$ is affine in $\gamma$, under Assumption~\ref{asmp:radius-floor} we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \big\}.$
```

Exact Lean statement:

```lean
theorem AteRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.AteAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:141`.

Exact sentence/context now printed:

```latex
If $g(1,x;\hat P)-g(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem AteAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
      AteFloorFree.binaryArmContrast phat x = a) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### ATT — `thm:att`

Current paper statement:

```latex
\begin{theorem}[Average treatment effect on the treated (mixed-bias) lower bound]
\label{thm:att}
Let $c\in(0,\frac{1}{2})$ be a constant. Take the coupled model $Q=P(X\in\cdot\mid D=1)$ and an anchor satisfying $\hat Q=\hat P(X\in\cdot\mid D=1)$, with:
\begin{enumerate}[(1).]
\item $c\le \pi(x;\hat P)\le 1-c$ and $c\le g(d,x;\hat P)\le 1-c$ for all $x\in\gX$ and $d\in\{0,1\}$, where
$\pi(x;P)=\E_P[D\mid X=x]$ and $g(d,x;P)=\E_P[Y\mid X=x,D=d]$;
\item the $X$-marginal density of $\hat P$ satisfies $0<l\le \hat p_{\gX}(x)\le u<\infty$ for all $x\in\gX$ for some constants $l,u$; and
\item $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, where $\mu_{\gX}$ is the uniform
distribution on $\gX$.
\end{enumerate}
Let $\mu=\mu_{\gX}\otimes\mu_{\{0,1\}}\otimes\mu_{\{0,1\}}$, $Z=X$, $W=(D,Y)$, and let $\gM$ be the convex class of functions $h:\{0,1\}^2\to\R$ with $b_0/2\le h\le 2b_1$, where $b_0=c^2l$ and $b_1=u$ are lower and upper bounds on the density of $\hat P$ implied by (1) and (2). Define $m_1(z,h)=h(z)$ and $\rho(o,\gamma)=(1-d)(y-\gamma(x))$ for $o=(x,d,y)$.
Let $\gamma(x;P)=\E_P[Y\mid X=x,D=0]$ and let
\[
\alpha(x;P,Q):=\frac{\dd Q}{\dd P_X}(x)\cdot\frac{1}{1-\pi(x;P)},
\]
where $P_X$ is the $X$-marginal of $P$. Then Assumptions \ref{asmp:density-bounded},
\ref{asmp:cond-prob-functional}, and \ref{asmp:regularity} hold for the functional $\chi_{\att}$ in
\eqref{eq:att-cs-functional}, and one can construct feasible perturbation pairs satisfying the invariance and
non-degeneracy requirements of Assumption~\ref{asmp:main}. Moreover, $\rho$ is affine in $\gamma$ and
$\chi_{\att}$ satisfies the mixed-bias property. Consequently, under Assumption~\ref{asmp:radius-floor}, Theorem~\ref{thm:main-mixed-bias} implies that for
any $\xi\in(1/2,1)$,
\[
\mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right)
~=~
\Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right).
\]
The same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}.
If there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ for $\hat P_X$-almost every $x$, the displayed bound for $\chi_{\att}$ holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `c, hc` | Let c in (0,1/2). |
| `hoverlap` | Item (1): actual conditional propensity and both arm-mean versions have the stated pointwise overlap bounds. |
| `l, u, hb` | Item (2): 0<l≤p_X(x)≤u for every x. Positivity of u is derived. There is no treated-law density hypothesis. |
| `hnondeg` | Item (3): the uniform covariate reference satisfies 10-nondegeneracy. |
| `attTargetLaw, coupledApplicationClass` | The definition Q=P(X in · | D=1), including the anchor coupling, is built into the law class. |
| `hNonconst` | No constants a,b make π(x)g(0,x)=a+bπ(x) almost everywhere under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:913`.

Exact sentence/context now printed:

```latex
Consequently, under Assumption~\ref{asmp:radius-floor}, Theorem~\ref{thm:main-mixed-bias} implies that for
any $\xi\in(1/2,1)$,
\[
\mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right)
~=~
\Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right).
\]
```

Exact Lean statement:

```lean
theorem AttRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the full ATT target with radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttThetaRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:936`.

Exact sentence/context now printed:

```latex
The same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}.
```

Exact Lean statement:

```lean
theorem AttThetaRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:959`.

Exact sentence/context now printed:

```latex
If there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ for $\hat P_X$-almost every $x$, the displayed bound for $\chi_{\att}$ holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem AttAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a b : ℝ, ∀ᵐ x ∂(trainingMarginal Phat : Measure S),
      binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x *
        binaryArmMean (fun o => phat (o.1.1, (o.1.2, o.2))) false x =
      a + b * binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x) :
    ConcreteLowerRateAllRadii (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### WAD — `thm:wad`

Current paper statement:

```latex
\begin{theorem}[Weighted average derivative (mixed-bias) lower bound]
\label{thm:wad}
    Fix $C_d>0$, let $\mu=\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and suppose that the density $\hat{p}=\dd\hat{P}/\dd\mu$ satisfies: 
    \begin{enumerate}[(1).]
        \item For all $x\in\gX, y\in\gY$, $\hat{p}(x,d,y)$ is continuously differentiable in $d$ on $[0,1]$ with derivative uniformly bounded by $C_d$, and
        \item There exist constants $l_{\hat{p}}, u_{\hat{p}}>0$ such that $l_{\hat{p}} \leq \hat{p}(x,d,y) \leq u_{\hat{p}}$ holds for all $(x,d,y)\in\gX\times\gD\times\gY$ outside a $\mu$-null subset,
    \end{enumerate}
    and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}.
    Let $Z_1=X\in\gX, Z_2=D\in\gD=[0,1], W=Y\in\gY=\{0,1\}$, $\gM$ be the set of all functions $h:\gD\times\gY\mapsto\R$ with $l_{\hat p}/2\le h\le 2u_{\hat p}$ such that $h(d,y)$ is continuously differentiable in $d$ satisfying $|{\partial h}/{\partial d}|\leq 2C_d$. For every $\gM$-feasible distribution, we define $\gamma(z;P)=g(x,d;P)$ for $z=(x,d)$,
    \[
        m_1(o,h)=\int_0^1 s(u)h(x,u)\omega(u)\dd u,\quad \rho(o,\gamma)=y-\gamma(x,d),
    \]
    and
    \[
        \alpha(z;P)=-\frac{\omega'(d)}{p(d\mid x)}=\frac{s(d)\omega(d)}{p(d\mid x)}.
    \]
    Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exist perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and that $\chi''_{\wad}(\hat{P})[G_0,G_1], \chi''_{\wad}(\hat{P})[H_0,H_1]\neq 0$. Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})= \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}$, and $\sup_{o=(x,d,y)\in\gO}\big|{\partial p(x,d,y)}/{\partial d}\Big| \leq 2C_d \big\}.$
    If $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,\dd u$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `ω, hω` | The subsection defines a known C1 probability density on [0,1], zero at both endpoints. |
| `Cd, hd` | Fix Cd>0; every anchor density section is C1 in d with derivative bounded by Cd. |
| `l, u, hb` | Positive lower and upper density bounds outside a product-reference null set. |
| `hnondeg` | The covariate reference satisfies 10-nondegeneracy. |
| `hNonconst` | The integral of s(u)ω(u)g(x,u;Phat) is not almost everywhere constant under the anchor covariate marginal. |
| `wad_score_weight, wad_linear_map_score` | The new zero branch of s is represented explicitly. Its product with ω agrees a.e. with -ω′, and the two displayed linear-map integrals agree exactly. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.WadRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:330`.

Exact sentence/context now printed:

```latex
Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})= \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}$, and $\sup_{o=(x,d,y)\in\gO}\big|{\partial p(x,d,y)}/{\partial d}\Big| \leq 2C_d \big\}.$
```

Exact Lean statement:

```lean
theorem WadRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.WadAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:356`.

Exact sentence/context now printed:

```latex
If $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,\dd u$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem WadAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        WadFloorFree.conditionalWeightedDerivative ω phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### APE — `thm:ape`

Current paper statement:

```latex
\begin{theorem}[Average policy effect (mixed-bias) lower bound]\label{thm:ape}
Let $\mu=\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and let $\hat P$ have a density $\hat p$ with respect to $\mu$ satisfying $b_0\le\hat p\le b_1$ for constants $0<b_0\le b_1$. Let $Z_1=X$, $Z_2=D\in\gD=[0,1]$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the convex class of integrable functions $h:\gD\times\gY\to\R$ with $b_0/2\le h\le 2b_1$. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu$), define
\[
  \begin{aligned}
  \gamma(z;P) &= g(x,d;P),\\
  \alpha(z;P) &= \frac{p_{\tau}(d\mid x)}{p(d\mid x)}-1,\\
  m_1(o,h) &= h\{x,\tau(d)\}-h(x,d),\\
  \rho(o,\gamma) &= y-\gamma(x,d),
  \end{aligned}
\]
where $p(d\mid x)=p(x,d,\cdot)/p(x,\cdot,\cdot)$ is the conditional density of $D$ given $X=x$ and $p_{\tau}(\cdot\mid x)$ is the conditional density of $\tau(D)$ given $X=x$ (equivalently,
$p_{\tau}(d\mid x)=p\{x,\tau^{-1}(d),\cdot\}/\{|\tau'|\{\tau^{-1}(d)\}p(x,\cdot,\cdot)\}$).
Assume $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial} and $\|\alpha(\cdot;\hat P)\|_{\hat P_Z,2}>0$. Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}\}.$
If $x\mapsto\E_{\hat P}[g\{X,\tau(D);\hat P\}-g(X,D;\hat P)\mid X=x]$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `l, u, hpointwise` | 0<b0≤b1, with b0≤phat≤b1 at every physical covariate/dose/outcome point. |
| `τ, τlower, τupper, hpolicy` | The subsection requires a C1 bijection of [0,1] onto itself with the printed positive lower and finite upper absolute derivative bounds. |
| `hnondeg` | The uniform covariate reference satisfies 10-nondegeneracy. |
| `hnonzero` | The L2 norm of the anchor Riesz representer is positive. There is no nonidentity premise; it is derived. |
| `hNonconst` | The conditional policy effect is not almost everywhere constant under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.ApeRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:236`.

Exact sentence/context now printed:

```latex
Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}\}.$
```

Exact Lean statement:

```lean
theorem ApeRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.ApeAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:274`.

Exact sentence/context now printed:

```latex
If $x\mapsto\E_{\hat P}[g\{X,\tau(D);\hat P\}-g(X,D;\hat P)\mid X=x]$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem ApeAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        ApeFloorFree.conditionalPolicyEffect τ phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### PLM — `thm:plm-numerator`

Current paper statement:

```latex
\begin{theorem}[PLM expected conditional covariance (mixed-bias) lower bound]\label{thm:plm-numerator}
Let $K\ge1$ and $\xi\in(1/2,1)$.
Assume that the density of $\hat P\in\mathcal P_{\mathrm{PLM}}$ with respect to $\mu_{\gX}\otimes\mu_{\{0,1\}}\otimes\mu_{\{0,1\}}$, where $\mu_{\gX}$ is the Lebesgue measure on $\gX$, lies between two positive constants.
Then
\begin{equation}\label{eq:plm-num-lb}
\mathfrak{M}_{N,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{N,g},\eps_{N,q})\Big)
=
\Omega\Big(\eps_{N,g}\eps_{N,q}+\frac{1}{\sqrt N}\Big),
\end{equation}
for all sufficiently large $N$ and all $0<\eps_{N,g},\eps_{N,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; Assumption~\ref{asmp:radius-floor} is not needed.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, ξ, hpar` | K≥1 and ξ in (1/2,1). |
| `PX, hU` | The fixed covariate marginal is the uniform law on the cube. |
| `Phat, phat, hp, hplm` | The anchor belongs to P_PLM: the conditional residual mean is zero for a scalar constant effect and a covariate baseline, and the covariate marginal is PX. |
| `hbounded` | Its joint density lies between two positive constants. No overlap hypothesis, chosen bounded mean versions, or ordering premise is added. |
| `εg, εq` | The conclusion retains all 0<εg,εq≤ε0 at all sufficiently large N, without a lower floor. |

Headline for the all positive radii, no floor:

`Papers.GeneralFunctional.RevisedExamples.PlmNumerator` — `formalization/toolkit/Papers/GeneralFunctional/RevisedPlm.lean:71`.

Exact sentence/context now printed:

```latex
Then
\begin{equation}\label{eq:plm-num-lb}
\mathfrak{M}_{N,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{N,g},\eps_{N,q})\Big)
=
\Omega\Big(\eps_{N,g}\eps_{N,q}+\frac{1}{\sqrt N}\Big),
\end{equation}
for all sufficiently large $N$ and all $0<\eps_{N,g},\eps_{N,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; Assumption~\ref{asmp:radius-floor} is not needed.
```

Exact Lean statement:

```lean
theorem PlmNumerator (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hbounded : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ phat o ∧ phat o ≤ u) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, 0 < N → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt N)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) N ξ
          (plmNeighborhoodClass PX Phat εg εq)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### DS — `thm:ds`

Current paper statement:

```latex
\begin{theorem}[Distribution shift (mixed-bias) lower bound]\label{thm:ds}
Let $\mu=\mu_{\gX}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and let $\hat P$ satisfy Assumption \ref{asmp:density-bounded} with constants $b_0\le b_1$. Let $Z_1=X$, $Z_2=\varnothing$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the set of all functions $h:\gY\to\R$ with $b_0/2\le h\le 2b_1$. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu$), define
\[
  \gamma(x;P)=\frac{p(x,1)}{p(x,\cdot)},\qquad 
  \alpha(x;P)=\frac{f_2(x)-f_1(x)}{f(x)}
\]
and
\[
    m_1(o,h)=\int_{\gX}h(x)\{f_2(x)-f_1(x)\}\,\dd\mu_{\gX}(x),\qquad 
  \rho(o,\gamma)=y-\gamma(x),
\]
where $p(x,\cdot)=p(x,0)+p(x,1)$ and $f(x)=p(x,\cdot)$ is the marginal density of $X$ under $P$. Assume that $|f_1(x)|,|f_2(x)|\le C_F$ for all $x$. Assume $F_1\ne F_2$ and $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}. Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \Big\}.$
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `l, u, hb` | Assumption asmp:density-bounded with the displayed ordered density constants b0≤b1. |
| `F₁, F₂, f₁, f₂, hf₁, hf₂` | The two known probability laws and their specified densities with respect to μX. |
| `CF, hknown` | Both known densities are absolutely bounded by CF at every x. Positivity of CF follows from their unit total mass. |
| `hdistinct` | F1 differs from F2. |
| `hnondeg` | The uniform covariate reference satisfies 10-nondegeneracy. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.DsRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:574`.

Exact sentence/context now printed:

```latex
Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \Big\}.$
```

Exact Lean statement:

```lean
theorem DsRadiusFloor (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × Bool)) (phat : S × Bool → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Phat phat)
    (F₁ F₂ : ProbabilityMeasure S) (f₁ f₂ : S → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (l u CF ξ cmin : ℝ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),
      l ≤ phat o ∧ phat o ≤ u)
    (hknown : ∀ x, |f₁ x| ≤ CF ∧ |f₂ x| ≤ CF)
    (hdistinct : F₁ ≠ F₂)
    (hnondeg : Assumptions.DsSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) Phat phat
    let γ := fun P => binaryMean (p P)
    let α := fun P (_Q : ProbabilityMeasure S) x =>
      (f₂ x - f₁ x) / (p P (x,false) + p P (x,true))
    let χ := fun P (_Q : ProbabilityMeasure S) => Definitions.DsTarget μX P F₁ F₂
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (μX.prod (Measure.count : Measure Bool))
        (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### LOD — `thm:lod`

Current paper statement:

```latex
\begin{theorem}[Log-odds difference (non-affine) lower bound]
\label{thm:lod}
Fix $K\geq 1$ and let $\mu=\mu_X\otimes\mu_D\otimes\mu_Y$, where $\mu_X$ is Lebesgue measure on $\gX=[0,1]^K$ and $\mu_D,\mu_Y$ are counting measures on $\{0,1\}$. Let $\hat P\ll\mu$ with density $\hat p$ satisfying $0<p_{\mathrm{lb}}\leq \hat p\leq p_{\mathrm{ub}}<\infty$, and let $\gM$ be the convex class of functions $h:\{0,1\}^2\to\R$ with $p_{\mathrm{lb}}/2\le h\le 2p_{\mathrm{ub}}$.
Assume that $\hat P_X\{x:g(1,x;\hat P)\neq 1/2\}>0$.
Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:regularity}, and \ref{asmp:main} hold for the log-odds-difference estimand $\chi_{\mathrm{LOD}}$ defined above and, in addition, there exists an $\gM$-feasible perturbation direction $H_0$ such that $\chi_{\mathrm{LOD}}''(\hat P)[H_0,H_0]\neq 0$.
Consequently, under Assumption~\ref{asmp:radius-floor},
\[
\inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha})}\E_P\big[|\hat\chi-\chi_{\mathrm{LOD}}(P)|\big]
=\Omega\left(\eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\right),
\]
where the infimum ranges over all estimators $\hat\chi$ based on $N$ i.i.d. observations from $P$.
If $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, hK` | K≥1; the covariate reference is Lebesgue measure on [0,1]^K. |
| `Phat, phat, hp` | The anchor has the displayed product-reference density. |
| `l, u, hl, hb` | 0<p_lb≤phat≤p_ub at every observation point. The ordering of l and u is derived. |
| `hnonzero` | The anchor covariate marginal assigns positive mass to g(1,x)≠1/2. |
| `cmin, hfloor` | The radius floor for the expected-error conclusion. No quantile level is added to this expected-risk theorem. |
| `hNonconst` | The treated-minus-control log-odds regression is not almost everywhere constant under the anchor covariate marginal. |
| `removed hypotheses` | Overlap and cube nondegeneracy are both derived, not supplied as premises. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.LodRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:448`.

Exact sentence/context now printed:

```latex
Consequently, under Assumption~\ref{asmp:radius-floor},
\[
\inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha})}\E_P\big[|\hat\chi-\chi_{\mathrm{LOD}}(P)|\big]
=\Omega\left(\eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\right),
\]
where the infimum ranges over all estimators $\hat\chi$ based on $N$ i.i.d. observations from $P$.
```

Exact Lean statement:

```lean
theorem LodRadiusFloor (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u cmin : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hfloor : 0 < cmin) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) =>
      Definitions.LodTarget (ateCubeReference K) P
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.LodAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:503`.

Exact sentence/context now printed:

```latex
If $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem LodAllRadii (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure (AteCube K)),
        LodFloorFree.lodContrast phat x = a) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### EQD — `thm:eqd`

Current paper statement:

```latex
\begin{theorem}[Expected derivative of conditional quantiles (non-affine) lower bound]
    \label{thm:eqd}
    Suppose that $K\geq 2$, Assumptions \ref{asmp:eqd-weight} and \ref{asmp:eqd-density} are satisfied, and $(\gX_{-1}, \mu_{\gX_{-1}})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}, where $\mu_{\gX_{-1}}$ is the uniform distribution on $\gX_{-1}$; write $\mu_X:=\mu_{\gX_{-1}}\otimes\mathrm{Leb}$.
    Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of integrable functions $h:\gX_1\times\gY\to\R$ with $l_{\hat P}/2\le h\le 2u_{\hat P}$ and jointly continuous first $x_1$-derivative and first two $y$-derivatives, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$.
    For all $\gM$-feasible distributions, we define $\gamma(x;P)$ as above, $\alpha(x;P)=p(x,\gamma(x;P))^{-1}{\partial(w(x)p(x,\cdot))}/{\partial x_1}$, where $p$ is the density of $P$ and $p(x,\cdot)$ is the marginal density of $X$ under $P$,
    \[
    m_1(o,h)= w(x)\frac{\partial h(x)}{\partial x_1},\qquad
    \rho(o,\gamma)=\mathbbm{1}\{y<\gamma(x)\}-q,
    \]
    \[
    \nu_m(x;P)=-p(x,\cdot)^{-1}\frac{\partial (w(x)p(x,\cdot))}{\partial x_1},\quad
    \nu_{\rho}(x;P)=\frac{p(x,\gamma(x;P))}{p(x,\cdot)},\quad
    \upsilon_{\rho}(x;P)=\frac{p_y'(x,\gamma(x;P))}{p(x,\cdot)},
    \]
    for all $o=(x,y)$. Suppose that $\mu_X\big(\big\{x:\alpha(x;\hat{P})\upsilon_{\rho}(x;\hat{P})\neq 0\big\}\big)>0$. Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exist perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and $\chi_{\eqd}''(\hat{P})[G_0,G_1], \chi_{\eqd}''(\hat{P})[H_0,H_0]\neq 0$. Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main} that
    \[
    \mathfrak{M}_{N,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right)
    = \Omega\Big( \eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\Big),
    \]
    where
    \[
    \gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})
    = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \begin{aligned}[t]
    &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma},\\
    &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{N,\alpha},\\
    &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\
    &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2
    \end{aligned}\Big\}.
    \]
    Here the derivatives of $p$ are weak derivatives and their bounds hold $\mu$-almost everywhere.
    If $x_{-1}\mapsto\E_{\hat P}[w(X)\,\partial\gamma(X;\hat P)/\partial x_1\mid X_{-1}=x_{-1}]$ is not $\mu_{\gX_{-1}}$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, _hK, S` | K≥2, with control covariates in a subset of R^(K-1). |
| `q, hq` | The fixed conditional quantile index belongs to (0,1). |
| `w, W, CW, hw, hwmeas, hboundary` | Assumption asmp:eqd-weight: measurable weight, C1 in x1, the two printed bounds, and zero endpoint values. No sign hypothesis on the bound constants is added. |
| `hc` | The corrected density predicate requires one x1 derivative and two y derivatives on the physical square. |
| `l, u, hb` | The positive lower and upper density bounds outside a product-reference null set. |
| `hmixed` | The printed bounded mixed derivatives, x1 orders 0,1 and y orders 0 through 3, continuous on each physical square. |
| `CX, CY₁, CY₂, hslack` | The three derivative budgets strictly exceed their essential suprema. Positivity and non-strict budget inequalities are derived. |
| `hnondeg` | The uniform control reference satisfies 10-nondegeneracy. |
| `hcurvature` | Positive μX-measure of the set where alpha times upsilon is nonzero. There is no separate alpha-nonzero hypothesis. |
| `hNonconst` | The conditional expectation of the weighted quantile derivative is not almost everywhere constant under the control reference. |
| `sourceJointDensityDomain` | The candidate slices have the printed joint continuity of first x1 and first two y derivatives. The all-radii proof was extended to this exact class. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.EqdRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedEqd.lean:27`.

Exact sentence/context now printed:

```latex
Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main} that
    \[
    \mathfrak{M}_{N,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right)
    = \Omega\Big( \eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\Big),
    \]
    where
    \[
    \gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})
    = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \begin{aligned}[t]
    &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma},\\
    &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{N,\alpha},\\
    &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\
    &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2
    \end{aligned}\Big\}.
    \]
    Here the derivatives of $p$ are weak derivatives and their bounds hold $\mu$-almost everywhere.
```

Exact Lean statement:

```lean
theorem EqdRadiusFloor
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.EqdAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedEqd.lean:94`.

Exact sentence/context now printed:

```latex
If $x_{-1}\mapsto\E_{\hat P}[w(X)\,\partial\gamma(X;\hat P)/\partial x_1\mid X_{-1}=x_{-1}]$ is not $\mu_{\gX_{-1}}$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem EqdAllRadii
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX,
      EqdFloorFree.conditionalQuantileDerivative phat q w x = a) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### Check and preservation record

Build commands and all attempts: `formalization/checks/lean_match_20261206/final_check_commands.json`. Exact axiom/type output: `HeadlineAudit_1.log` in the same folder. Code-token scan: `SourceScan.json`. This is an incremental full-target Lake build with cached dependencies; every new production module also has a successful named build.

The manuscript and all pre-existing Lean proof-source hashes are preserved; only the paper root gained imports. The 42-result `report.json` and other historical run records remain unchanged. The viewer evidence is an independent dated conversation update, written with the supported `orch.mjs reply` command. The original result cards retain their historical statements.

Efficiency review: reused proved rate and transport machinery; shared the one-sample/full-class transfers; copied only the EQD declarations affected by the corrected differentiability predicate while keeping original proofs untouched. Final source reading found no further result-preserving simplification worth changing. Builds are sequential and use one Lean thread. The existing clean-import-page memory helper was retained; the profiling wrapper that stripped its environment variable was removed after direct probes confirmed the cause.

## Addendum, 2026-12-06 — Exact revised Section 7 lower-bound statements (final cross-reference check)

This final addendum supersedes the earlier statement-match addendum and its DS binding. The earlier DS theorem was a proved stronger result, but its premise list omitted the marginal-density bound retained by the paper's citation to Assumption `asmp:density-bounded`. The current DS headline states that complete common-constant hypothesis. The other 14 mathematical statements are unchanged. Fresh full-build and axiom checks cover all 15 current headlines.

Scope: the eight current Section 7 examples, with one headline for each requested bound sentence, the six final sentences without a radius floor, and ATT's separate full-target sentence (15 headlines). The existing structural application proofs and all earlier proof bodies remain intact.

Source: `submission/sections/main/examples.tex`, SHA256 `2cf4f829fe8f54c0a385c4609d0756610b2b6fd459e64b3bedf0b5b0ad71c128`. The complete current theorem text is quoted below; earlier quotations are historical.

All 15 headlines build through `Papers`. The full `lake build Papers` passed. With `Papers` as the sole import, each headline printed exactly `[propext, Classical.choice, Quot.sound]`. The same audit reproduced these axioms for the 42 historical declarations. No new pipeline/model review is claimed.

The source comparison checks mathematical hypotheses and statistical conclusions. The paper explicitly identifies nuisance functions as L2 equivalence classes. The common formal encodings and proved bridges are:

- The paper's asmp:cond-prob-functional explicitly uses L2 equivalence classes and admissible density versions.
- Bool encodes the two binary values. Continuous coordinates use real extensions restricted by the unit-interval reference and within-derivatives.
- The WAD score-weight equality is a.e.; wad_linear_map_score proves exact equality of the two integrals. This preserves the stated Riesz class and non-constancy condition.
- The headline law classes have the paper's density boxes and regularity, with no extra density-distance restriction. Local subclasses occur only inside the proofs.
- The EQD class retains joint continuity of the three printed derivatives; weak and smooth nuisance representatives give the same L2 classes by the existing weak/smooth bridge results.

Common hypotheses (where present in a headline):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, S, μX, [IsProbabilityMeasure μX], _hUniform` | The stated covariate support in real coordinate space and its uniform probability reference. Compactness is not assumed. |
| `Phat, phat, hp` | The fixed anchor probability law and its density with respect to the displayed product reference; measurability and the density representation are part of saying it is a density. |
| `ξ, hξ` | The opening convention: all quantile lower bounds use ξ in (1/2,1). |
| `cmin, hfloor, ExampleRadiusRegime` | Assumption asmp:radius-floor, together with the opening requirement that both radius sequences vanish. One positive constant precedes all such sequences. |
| `TolerancesVanish` | The opening o(1) convention, with no lower floor in the final sentence. |

### ATE — `thm:ate`

Current paper statement:

```latex
\begin{theorem}[Average treatment effect (mixed-bias) lower bound]
\label{thm:ate}
    Let $c\in(0,\frac{1}{2})$ be some constant. Suppose that $\hat{P}$ satisfies:
    \begin{enumerate}[(1).]
        \item $c \leq \pi(x;\hat{P}), g(d,x;\hat{P}) \leq 1-c, \forall x\in\gX, d\in\{0,1\}$, and
        \item The marginal density of $\hat{P}$ on $\gX$, which we denote by $\hat{p}_{\gX}(\cdot)$, satisfies $l_{\hat{P}}\leq \hat{p}_{\gX} (x)\leq u_{\hat{P}}, \forall x\in\gX$ for some constants $l_{\hat{P}},u_{\hat{P}}>0$,
    \end{enumerate}
    and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial} with $\mu_{\gX}$ being the uniform distribution on $\gX$.
    Let $Z_1=X$, $Z_2=D\in\{0,1\}$ and $W=Y\in\{0,1\}$.
Take $\gM$ to be the convex class of functions $h:\{0,1\}^2\to\R$ with $b_0/2\le h\le 2b_1$, where $b_0=c^2l_{\hat P}$ and $b_1=u_{\hat P}$ are lower and upper bounds on the density $\hat p$ implied by (1) and (2), and set
\[
\begin{aligned}
\gamma(x,d;P)&=g(d,x;P),&
\alpha(x,d;P)&=\frac{2d-1}{\pi(x;P)^d(1-\pi(x;P))^{1-d}},\\
m_1(o,h)&=h(x,1)-h(x,0),&
\rho(o,\gamma)&=y-\gamma(x,d).
\end{aligned}
\]
Then Assumptions~\ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold.
There exist perturbations satisfying Assumption~\ref{asmp:main}, with both required mixed second derivatives nonzero.
Since $\rho$ is affine in $\gamma$, under Assumption~\ref{asmp:radius-floor} we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \big\}.$
    If $g(1,x;\hat P)-g(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `c, hc` | Let c in (0,1/2). |
| `hoverlap` | Item (1): propensity and both arm means lie between c and 1-c for all x,d. |
| `lX, uX, hmarginal` | Item (2): two positive constants bound the anchor covariate density at every x. |
| `hnondeg` | Assumption asmp:cond-space-nontrivial (10-nondegeneracy) for (X,μX). |
| `hNonconst` | The anchor treated-arm mean minus control-arm mean is not almost everywhere constant under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.AteRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:111`.

Exact sentence/context now printed:

```latex
Since $\rho$ is affine in $\gamma$, under Assumption~\ref{asmp:radius-floor} we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\ate}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \big\}.$
```

Exact Lean statement:

```lean
theorem AteRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.AteAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:141`.

Exact sentence/context now printed:

```latex
If $g(1,x;\hat P)-g(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem AteAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
      AteFloorFree.binaryArmContrast phat x = a) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### ATT — `thm:att`

Current paper statement:

```latex
\begin{theorem}[Average treatment effect on the treated (mixed-bias) lower bound]
\label{thm:att}
Let $c\in(0,\frac{1}{2})$ be a constant. Take the coupled model $Q=P(X\in\cdot\mid D=1)$ and an anchor satisfying $\hat Q=\hat P(X\in\cdot\mid D=1)$, with:
\begin{enumerate}[(1).]
\item $c\le \pi(x;\hat P)\le 1-c$ and $c\le g(d,x;\hat P)\le 1-c$ for all $x\in\gX$ and $d\in\{0,1\}$, where
$\pi(x;P)=\E_P[D\mid X=x]$ and $g(d,x;P)=\E_P[Y\mid X=x,D=d]$;
\item the $X$-marginal density of $\hat P$ satisfies $0<l\le \hat p_{\gX}(x)\le u<\infty$ for all $x\in\gX$ for some constants $l,u$; and
\item $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}, where $\mu_{\gX}$ is the uniform
distribution on $\gX$.
\end{enumerate}
Let $\mu=\mu_{\gX}\otimes\mu_{\{0,1\}}\otimes\mu_{\{0,1\}}$, $Z=X$, $W=(D,Y)$, and let $\gM$ be the convex class of functions $h:\{0,1\}^2\to\R$ with $b_0/2\le h\le 2b_1$, where $b_0=c^2l$ and $b_1=u$ are lower and upper bounds on the density of $\hat P$ implied by (1) and (2). Define $m_1(z,h)=h(z)$ and $\rho(o,\gamma)=(1-d)(y-\gamma(x))$ for $o=(x,d,y)$.
Let $\gamma(x;P)=\E_P[Y\mid X=x,D=0]$ and let
\[
\alpha(x;P,Q):=\frac{\dd Q}{\dd P_X}(x)\cdot\frac{1}{1-\pi(x;P)},
\]
where $P_X$ is the $X$-marginal of $P$. Then Assumptions \ref{asmp:density-bounded},
\ref{asmp:cond-prob-functional}, and \ref{asmp:regularity} hold for the functional $\chi_{\att}$ in
\eqref{eq:att-cs-functional}, and one can construct feasible perturbation pairs satisfying the invariance and
non-degeneracy requirements of Assumption~\ref{asmp:main}. Moreover, $\rho$ is affine in $\gamma$ and
$\chi_{\att}$ satisfies the mixed-bias property. Consequently, under Assumption~\ref{asmp:radius-floor}, Theorem~\ref{thm:main-mixed-bias} implies that for
any $\xi\in(1/2,1)$,
\[
\mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right)
~=~
\Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right).
\]
The same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}.
If there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ for $\hat P_X$-almost every $x$, the displayed bound for $\chi_{\att}$ holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `c, hc` | Let c in (0,1/2). |
| `hoverlap` | Item (1): actual conditional propensity and both arm-mean versions have the stated pointwise overlap bounds. |
| `l, u, hb` | Item (2): 0<l≤p_X(x)≤u for every x. Positivity of u is derived. There is no treated-law density hypothesis. |
| `hnondeg` | Item (3): the uniform covariate reference satisfies 10-nondegeneracy. |
| `attTargetLaw, coupledApplicationClass` | The definition Q=P(X in · | D=1), including the anchor coupling, is built into the law class. |
| `hNonconst` | No constants a,b make π(x)g(0,x)=a+bπ(x) almost everywhere under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:916`.

Exact sentence/context now printed:

```latex
Consequently, under Assumption~\ref{asmp:radius-floor}, Theorem~\ref{thm:main-mixed-bias} implies that for
any $\xi\in(1/2,1)$,
\[
\mathfrak{M}^{\chi_{\att}}_{N,\xi}\!\left(\gM\!\left((\hat P,\hat Q);\eps_{N,\gamma},\eps_{N,\alpha}\right)\right)
~=~
\Omega\!\left(\eps_{N,\gamma}\eps_{N,\alpha}+N^{-1/2}\right).
\]
```

Exact Lean statement:

```lean
theorem AttRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the full ATT target with radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttThetaRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:939`.

Exact sentence/context now printed:

```latex
The same lower bound holds for estimating $\theta_{\att}$ in \eqref{eq:att-id}.
```

Exact Lean statement:

```lean
theorem AttThetaRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.AttAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:962`.

Exact sentence/context now printed:

```latex
If there are no constants $a,b$ with $\pi(x;\hat P)\,g(0,x;\hat P)=a+b\,\pi(x;\hat P)$ for $\hat P_X$-almost every $x$, the displayed bound for $\chi_{\att}$ holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem AttAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a b : ℝ, ∀ᵐ x ∂(trainingMarginal Phat : Measure S),
      binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x *
        binaryArmMean (fun o => phat (o.1.1, (o.1.2, o.2))) false x =
      a + b * binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x) :
    ConcreteLowerRateAllRadii (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### WAD — `thm:wad`

Current paper statement:

```latex
\begin{theorem}[Weighted average derivative (mixed-bias) lower bound]
\label{thm:wad}
    Fix $C_d>0$, let $\mu=\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and suppose that the density $\hat{p}=\dd\hat{P}/\dd\mu$ satisfies: 
    \begin{enumerate}[(1).]
        \item For all $x\in\gX, y\in\gY$, $\hat{p}(x,d,y)$ is continuously differentiable in $d$ on $[0,1]$ with derivative uniformly bounded by $C_d$, and
        \item There exist constants $l_{\hat{p}}, u_{\hat{p}}>0$ such that $l_{\hat{p}} \leq \hat{p}(x,d,y) \leq u_{\hat{p}}$ holds for all $(x,d,y)\in\gX\times\gD\times\gY$ outside a $\mu$-null subset,
    \end{enumerate}
    and that $(\gX,\mu_{\gX})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}.
    Let $Z_1=X\in\gX, Z_2=D\in\gD=[0,1], W=Y\in\gY=\{0,1\}$, $\gM$ be the set of all functions $h:\gD\times\gY\mapsto\R$ with $l_{\hat p}/2\le h\le 2u_{\hat p}$ such that $h(d,y)$ is continuously differentiable in $d$ satisfying $|{\partial h}/{\partial d}|\leq 2C_d$. For every $\gM$-feasible distribution, we define $\gamma(z;P)=g(x,d;P)$ for $z=(x,d)$,
    \[
        m_1(o,h)=\int_0^1 s(u)h(x,u)\omega(u)\dd u,\quad \rho(o,\gamma)=y-\gamma(x,d),
    \]
    and
    \[
        \alpha(z;P)=-\frac{\omega'(d)}{p(d\mid x)}=\frac{s(d)\omega(d)}{p(d\mid x)}.
    \]
    Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exist perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and that $\chi''_{\wad}(\hat{P})[G_0,G_1], \chi''_{\wad}(\hat{P})[H_0,H_1]\neq 0$. Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})= \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}$, and $\sup_{o=(x,d,y)\in\gO}\big|{\partial p(x,d,y)}/{\partial d}\Big| \leq 2C_d \big\}.$
    If $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,\dd u$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `ω, hω` | The subsection defines a known C1 probability density on [0,1], zero at both endpoints. |
| `Cd, hd` | Fix Cd>0; every anchor density section is C1 in d with derivative bounded by Cd. |
| `l, u, hb` | Positive lower and upper density bounds outside a product-reference null set. |
| `hnondeg` | The covariate reference satisfies 10-nondegeneracy. |
| `hNonconst` | The integral of s(u)ω(u)g(x,u;Phat) is not almost everywhere constant under the anchor covariate marginal. |
| `wad_score_weight, wad_linear_map_score` | The new zero branch of s is represented explicitly. Its product with ω agrees a.e. with -ω′, and the two displayed linear-map integrals agree exactly. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.WadRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:330`.

Exact sentence/context now printed:

```latex
Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main-mixed-bias} that
    \begin{equation}
        \notag
        \mathfrak{M}_{N,\xi}^{\chi_{\wad}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right) = \Omega\big( \eps_{N,\gamma}\eps_{N,\alpha}+{1}/{\sqrt{N}}\big),
    \end{equation}
    where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})= \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}$, and $\sup_{o=(x,d,y)\in\gO}\big|{\partial p(x,d,y)}/{\partial d}\Big| \leq 2C_d \big\}.$
```

Exact Lean statement:

```lean
theorem WadRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.WadAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:356`.

Exact sentence/context now printed:

```latex
If $x\mapsto\int_0^1 s(u)\omega(u)g(x,u;\hat P)\,\dd u$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem WadAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        WadFloorFree.conditionalWeightedDerivative ω phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### APE — `thm:ape`

Current paper statement:

```latex
\begin{theorem}[Average policy effect (mixed-bias) lower bound]\label{thm:ape}
Let $\mu=\mu_{\gX}\otimes\mathrm{Leb}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and let $\hat P$ have a density $\hat p$ with respect to $\mu$ satisfying $b_0\le\hat p\le b_1$ for constants $0<b_0\le b_1$. Let $Z_1=X$, $Z_2=D\in\gD=[0,1]$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the convex class of integrable functions $h:\gD\times\gY\to\R$ with $b_0/2\le h\le 2b_1$. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu$), define
\[
  \begin{aligned}
  \gamma(z;P) &= g(x,d;P),\\
  \alpha(z;P) &= \frac{p_{\tau}(d\mid x)}{p(d\mid x)}-1,\\
  m_1(o,h) &= h\{x,\tau(d)\}-h(x,d),\\
  \rho(o,\gamma) &= y-\gamma(x,d),
  \end{aligned}
\]
where $p(d\mid x)=p(x,d,\cdot)/p(x,\cdot,\cdot)$ is the conditional density of $D$ given $X=x$ and $p_{\tau}(\cdot\mid x)$ is the conditional density of $\tau(D)$ given $X=x$ (equivalently,
$p_{\tau}(d\mid x)=p\{x,\tau^{-1}(d),\cdot\}/\{|\tau'|\{\tau^{-1}(d)\}p(x,\cdot,\cdot)\}$).
Assume $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial} and $\|\alpha(\cdot;\hat P)\|_{\hat P_Z,2}>0$. Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}\}.$
If $x\mapsto\E_{\hat P}[g\{X,\tau(D);\hat P\}-g(X,D;\hat P)\mid X=x]$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `l, u, hpointwise` | 0<b0≤b1, with b0≤phat≤b1 at every physical covariate/dose/outcome point. |
| `τ, τlower, τupper, hpolicy` | The subsection requires a C1 bijection of [0,1] onto itself with the printed positive lower and finite upper absolute derivative bounds. |
| `hnondeg` | The uniform covariate reference satisfies 10-nondegeneracy. |
| `hnonzero` | The L2 norm of the anchor Riesz representer is positive. There is no nonidentity premise; it is derived. |
| `hNonconst` | The conditional policy effect is not almost everywhere constant under the anchor covariate marginal. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.ApeRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:236`.

Exact sentence/context now printed:

```latex
Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\ape}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha}\}.$
```

Exact Lean statement:

```lean
theorem ApeRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.ApeAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:274`.

Exact sentence/context now printed:

```latex
If $x\mapsto\E_{\hat P}[g\{X,\tau(D);\hat P\}-g(X,D;\hat P)\mid X=x]$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem ApeAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        ApeFloorFree.conditionalPolicyEffect τ phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### PLM — `thm:plm-numerator`

Current paper statement:

```latex
\begin{theorem}[PLM expected conditional covariance (mixed-bias) lower bound]\label{thm:plm-numerator}
Let $K\ge1$ and $\xi\in(1/2,1)$.
Assume that the density of $\hat P\in\mathcal P_{\mathrm{PLM}}$ with respect to $\mu_{\gX}\otimes\mu_{\{0,1\}}\otimes\mu_{\{0,1\}}$, where $\mu_{\gX}$ is the Lebesgue measure on $\gX$, lies between two positive constants.
Then
\begin{equation}\label{eq:plm-num-lb}
\mathfrak{M}_{N,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{N,g},\eps_{N,q})\Big)
=
\Omega\Big(\eps_{N,g}\eps_{N,q}+\frac{1}{\sqrt N}\Big),
\end{equation}
for all sufficiently large $N$ and all $0<\eps_{N,g},\eps_{N,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; Assumption~\ref{asmp:radius-floor} is not needed.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, ξ, hpar` | K≥1 and ξ in (1/2,1). |
| `PX, hU` | The fixed covariate marginal is the uniform law on the cube. |
| `Phat, phat, hp, hplm` | The anchor belongs to P_PLM: the conditional residual mean is zero for a scalar constant effect and a covariate baseline, and the covariate marginal is PX. |
| `hbounded` | Its joint density lies between two positive constants. No overlap hypothesis, chosen bounded mean versions, or ordering premise is added. |
| `εg, εq` | The conclusion retains all 0<εg,εq≤ε0 at all sufficiently large N, without a lower floor. |

Headline for the all positive radii, no floor:

`Papers.GeneralFunctional.RevisedExamples.PlmNumerator` — `formalization/toolkit/Papers/GeneralFunctional/RevisedPlm.lean:71`.

Exact sentence/context now printed:

```latex
Then
\begin{equation}\label{eq:plm-num-lb}
\mathfrak{M}_{N,\xi}^{\chi_{\ecc}}\Big(\gM_{\mathrm{PLM}}(\hat P;\eps_{N,g},\eps_{N,q})\Big)
=
\Omega\Big(\eps_{N,g}\eps_{N,q}+\frac{1}{\sqrt N}\Big),
\end{equation}
for all sufficiently large $N$ and all $0<\eps_{N,g},\eps_{N,q}\le\eps_0$, for a fixed sufficiently small $\eps_0>0$; Assumption~\ref{asmp:radius-floor} is not needed.
```

Exact Lean statement:

```lean
theorem PlmNumerator (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hbounded : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ phat o ∧ phat o ≤ u) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, 0 < N → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt N)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) N ξ
          (plmNeighborhoodClass PX Phat εg εq)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### DS — `thm:ds`

Current paper statement:

```latex
\begin{theorem}[Distribution shift (mixed-bias) lower bound]\label{thm:ds}
Let $\mu=\mu_{\gX}\otimes\mu_{\{0,1\}}$ with $\mu_{\gX}$ the uniform distribution on $\gX$, and let $\hat P$ satisfy Assumption \ref{asmp:density-bounded} with constants $b_0\le b_1$. Let $Z_1=X$, $Z_2=\varnothing$, $W=Y\in\gY=\{0,1\}$, and let $\gM$ be the set of all functions $h:\gY\to\R$ with $b_0/2\le h\le 2b_1$. For any $\gM$-feasible distribution $P$ with density $p$ (w.r.t.~$\mu$), define
\[
  \gamma(x;P)=\frac{p(x,1)}{p(x,\cdot)},\qquad 
  \alpha(x;P)=\frac{f_2(x)-f_1(x)}{f(x)}
\]
and
\[
    m_1(o,h)=\int_{\gX}h(x)\{f_2(x)-f_1(x)\}\,\dd\mu_{\gX}(x),\qquad 
  \rho(o,\gamma)=y-\gamma(x),
\]
where $p(x,\cdot)=p(x,0)+p(x,1)$ and $f(x)=p(x,\cdot)$ is the marginal density of $X$ under $P$. Assume that $|f_1(x)|,|f_2(x)|\le C_F$ for all $x$. Assume $F_1\ne F_2$ and $(\gX,\mu_{\gX})$ satisfies Assumption~\ref{asmp:cond-space-nontrivial}. Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \Big\}.$
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `F₁, F₂, f₁, f₂, hf₁, hf₂` | The two known probability laws and their specified densities with respect to μX. |
| `CF, hknown` | Both known densities are absolutely bounded by CF at every x. Positivity of CF follows from their unit total mass. |
| `hdistinct` | F1 differs from F2. |
| `hnondeg` | The uniform covariate reference satisfies 10-nondegeneracy. |
| `Phat, phat, l, u, hb` | The entire cited asmp:density-bounded with the SAME constants b0,b1: valid joint and covariate-marginal density representations, 0<b0≤b1, and both densities between b0 and b1 almost everywhere. The no-shift anchor is Qhat=Phat_X and its natural density is phat(x,0)+phat(x,1). The marginal bound is retained even though the lower-bound proof does not need it. |

The cited density assumption, retained in full:

```latex
\begin{assumption}[Bounded densities]
\label{asmp:density-bounded}
The anchor pair $(\hat P,\hat Q)$ is absolutely continuous with respect to dominating measures $\mu$ on $\gO$
and $\mu_Z$ on $\gZ$, with densities $\hat p:=d\hat P/d\mu$ and $\hat q:=d\hat Q/d\mu_Z$ satisfying, for some
constants $0<b_0\le b_1<\infty$,
\[
b_0\le \hat p(o)\le b_1 \ \ \text{for $\mu$-a.e.\ $o\in\gO$},
\qquad
b_0\le \hat q(z)\le b_1 \ \ \text{for $\mu_Z$-a.e.\ $z\in\gZ$}.
\]
\end{assumption}
```


Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.DsRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:574`.

Exact sentence/context now printed:

```latex
Then, under Assumption~\ref{asmp:radius-floor}, Theorem \ref{thm:main-mixed-bias} implies that
\[
  \mathfrak M_{N,\xi}^{\chi_{\dis}}(\gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha}))\gtrsim \eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}},
\]
where by definition, we have $\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha}) = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma}, \|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2} \leq \eps_{N,\alpha} \Big\}.$
```

Exact Lean statement:

```lean
theorem DsRadiusFloor (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × Bool)) (phat : S × Bool → ℝ)
    (F₁ F₂ : ProbabilityMeasure S) (f₁ f₂ : S → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (l u CF ξ cmin : ℝ)
    (hb : Assumptions.AnchorDensityBounds (μX.prod (Measure.count : Measure Bool)) μX
      Phat (trainingMarginal Phat) phat
      (fun x => phat (x,false) + phat (x,true)) l u)
    (hknown : ∀ x, |f₁ x| ≤ CF ∧ |f₂ x| ≤ CF)
    (hdistinct : F₁ ≠ F₂)
    (hnondeg : Assumptions.DsSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) Phat phat
    let γ := fun P => binaryMean (p P)
    let α := fun P (_Q : ProbabilityMeasure S) x =>
      (f₂ x - f₁ x) / (p P (x,false) + p P (x,true))
    let χ := fun P (_Q : ProbabilityMeasure S) => Definitions.DsTarget μX P F₁ F₂
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (μX.prod (Measure.count : Measure Bool))
        (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### LOD — `thm:lod`

Current paper statement:

```latex
\begin{theorem}[Log-odds difference (non-affine) lower bound]
\label{thm:lod}
Fix $K\geq 1$ and let $\mu=\mu_X\otimes\mu_D\otimes\mu_Y$, where $\mu_X$ is Lebesgue measure on $\gX=[0,1]^K$ and $\mu_D,\mu_Y$ are counting measures on $\{0,1\}$. Let $\hat P\ll\mu$ with density $\hat p$ satisfying $0<p_{\mathrm{lb}}\leq \hat p\leq p_{\mathrm{ub}}<\infty$, and let $\gM$ be the convex class of functions $h:\{0,1\}^2\to\R$ with $p_{\mathrm{lb}}/2\le h\le 2p_{\mathrm{ub}}$.
Assume that $\hat P_X\{x:g(1,x;\hat P)\neq 1/2\}>0$.
Then Assumptions \ref{asmp:density-bounded}, \ref{asmp:cond-prob-functional}, \ref{asmp:cond-space-nontrivial}, \ref{asmp:regularity}, and \ref{asmp:main} hold for the log-odds-difference estimand $\chi_{\mathrm{LOD}}$ defined above and, in addition, there exists an $\gM$-feasible perturbation direction $H_0$ such that $\chi_{\mathrm{LOD}}''(\hat P)[H_0,H_0]\neq 0$.
Consequently, under Assumption~\ref{asmp:radius-floor},
\[
\inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha})}\E_P\big[|\hat\chi-\chi_{\mathrm{LOD}}(P)|\big]
=\Omega\left(\eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\right),
\]
where the infimum ranges over all estimators $\hat\chi$ based on $N$ i.i.d. observations from $P$.
If $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, hK` | K≥1; the covariate reference is Lebesgue measure on [0,1]^K. |
| `Phat, phat, hp` | The anchor has the displayed product-reference density. |
| `l, u, hl, hb` | 0<p_lb≤phat≤p_ub at every observation point. The ordering of l and u is derived. |
| `hnonzero` | The anchor covariate marginal assigns positive mass to g(1,x)≠1/2. |
| `cmin, hfloor` | The radius floor for the expected-error conclusion. No quantile level is added to this expected-risk theorem. |
| `hNonconst` | The treated-minus-control log-odds regression is not almost everywhere constant under the anchor covariate marginal. |
| `removed hypotheses` | Overlap and cube nondegeneracy are both derived, not supplied as premises. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.LodRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:448`.

Exact sentence/context now printed:

```latex
Consequently, under Assumption~\ref{asmp:radius-floor},
\[
\inf_{\hat\chi}\sup_{P\in \gM(\hat P;\eps_{N,\gamma},\eps_{N,\alpha})}\E_P\big[|\hat\chi-\chi_{\mathrm{LOD}}(P)|\big]
=\Omega\left(\eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\right),
\]
where the infimum ranges over all estimators $\hat\chi$ based on $N$ i.i.d. observations from $P$.
```

Exact Lean statement:

```lean
theorem LodRadiusFloor (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u cmin : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hfloor : 0 < cmin) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) =>
      Definitions.LodTarget (ateCubeReference K) P
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.LodAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedExamples.lean:503`.

Exact sentence/context now printed:

```latex
If $\gamma(1,x;\hat P)-\gamma(0,x;\hat P)$ is not $\hat P_X$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem LodAllRadii (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure (AteCube K)),
        LodFloorFree.lodContrast phat x = a) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### EQD — `thm:eqd`

Current paper statement:

```latex
\begin{theorem}[Expected derivative of conditional quantiles (non-affine) lower bound]
    \label{thm:eqd}
    Suppose that $K\geq 2$, Assumptions \ref{asmp:eqd-weight} and \ref{asmp:eqd-density} are satisfied, and $(\gX_{-1}, \mu_{\gX_{-1}})$ satisfies Assumption \ref{asmp:cond-space-nontrivial}, where $\mu_{\gX_{-1}}$ is the uniform distribution on $\gX_{-1}$; write $\mu_X:=\mu_{\gX_{-1}}\otimes\mathrm{Leb}$.
    Let $Z_1=X_{-1}\in\gX_{-1}, Z_2=X_1\in\gX_1=[0,1], W=Y\in\gY=[0,1]$, $\gM$ be the convex class of integrable functions $h:\gX_1\times\gY\to\R$ with $l_{\hat P}/2\le h\le 2u_{\hat P}$ and jointly continuous first $x_1$-derivative and first two $y$-derivatives, such that $|{\partial h}/{\partial x_1}|\leq 2C_{X,1}$ and $|{\partial^k h}/{\partial y^k}|\leq 2C_{Y,k}, k\in\{1,2\}$.
    For all $\gM$-feasible distributions, we define $\gamma(x;P)$ as above, $\alpha(x;P)=p(x,\gamma(x;P))^{-1}{\partial(w(x)p(x,\cdot))}/{\partial x_1}$, where $p$ is the density of $P$ and $p(x,\cdot)$ is the marginal density of $X$ under $P$,
    \[
    m_1(o,h)= w(x)\frac{\partial h(x)}{\partial x_1},\qquad
    \rho(o,\gamma)=\mathbbm{1}\{y<\gamma(x)\}-q,
    \]
    \[
    \nu_m(x;P)=-p(x,\cdot)^{-1}\frac{\partial (w(x)p(x,\cdot))}{\partial x_1},\quad
    \nu_{\rho}(x;P)=\frac{p(x,\gamma(x;P))}{p(x,\cdot)},\quad
    \upsilon_{\rho}(x;P)=\frac{p_y'(x,\gamma(x;P))}{p(x,\cdot)},
    \]
    for all $o=(x,y)$. Suppose that $\mu_X\big(\big\{x:\alpha(x;\hat{P})\upsilon_{\rho}(x;\hat{P})\neq 0\big\}\big)>0$. Then Assumptions \ref{asmp:cond-prob-functional} and \ref{asmp:regularity} hold and there exist perturbations $G_i,H_i,i\in\{0,1\}$ that satisfy Assumption \ref{asmp:main} and $\chi_{\eqd}''(\hat{P})[G_0,G_1], \chi_{\eqd}''(\hat{P})[H_0,H_0]\neq 0$. Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main} that
    \[
    \mathfrak{M}_{N,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right)
    = \Omega\Big( \eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\Big),
    \]
    where
    \[
    \gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})
    = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \begin{aligned}[t]
    &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma},\\
    &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{N,\alpha},\\
    &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\
    &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2
    \end{aligned}\Big\}.
    \]
    Here the derivatives of $p$ are weak derivatives and their bounds hold $\mu$-almost everywhere.
    If $x_{-1}\mapsto\E_{\hat P}[w(X)\,\partial\gamma(X;\hat P)/\partial x_1\mid X_{-1}=x_{-1}]$ is not $\mu_{\gX_{-1}}$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
\end{theorem}
```

Hypothesis correspondence (the common rows above also apply):

| Lean inputs | Current paper wording or mathematical content |
|---|---|
| `K, _hK, S` | K≥2, with control covariates in a subset of R^(K-1). |
| `q, hq` | The fixed conditional quantile index belongs to (0,1). |
| `w, W, CW, hw, hwmeas, hboundary` | Assumption asmp:eqd-weight: measurable weight, C1 in x1, the two printed bounds, and zero endpoint values. No sign hypothesis on the bound constants is added. |
| `hc` | The corrected density predicate requires one x1 derivative and two y derivatives on the physical square. |
| `l, u, hb` | The positive lower and upper density bounds outside a product-reference null set. |
| `hmixed` | The printed bounded mixed derivatives, x1 orders 0,1 and y orders 0 through 3, continuous on each physical square. |
| `CX, CY₁, CY₂, hslack` | The three derivative budgets strictly exceed their essential suprema. Positivity and non-strict budget inequalities are derived. |
| `hnondeg` | The uniform control reference satisfies 10-nondegeneracy. |
| `hcurvature` | Positive μX-measure of the set where alpha times upsilon is nonzero. There is no separate alpha-nonzero hypothesis. |
| `hNonconst` | The conditional expectation of the weighted quantile derivative is not almost everywhere constant under the control reference. |
| `sourceJointDensityDomain` | The candidate slices have the printed joint continuity of first x1 and first two y derivatives. The all-radii proof was extended to this exact class. |
| `μX, _hUniform` | Lean μX is the paper's control reference μ_{X_{-1}}. The paper's full covariate reference μ_X is μX.prod intervalReference in Lean. |

Headline for the bound under radius floor:

`Papers.GeneralFunctional.RevisedExamples.EqdRadiusFloor` — `formalization/toolkit/Papers/GeneralFunctional/RevisedEqd.lean:27`.

Exact sentence/context now printed:

```latex
Hence, under Assumption~\ref{asmp:radius-floor}, we can deduce from Theorem \ref{thm:main} that
    \[
    \mathfrak{M}_{N,\xi}^{\chi_{\eqd}}\left(\gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})\right)
    = \Omega\Big( \eps_{N,\gamma}^2+\eps_{N,\gamma}\eps_{N,\alpha}+\frac{1}{\sqrt{N}}\Big),
    \]
    where
    \[
    \gM(\hat{P}; \eps_{N,\gamma},\eps_{N,\alpha})
    = \Big\{ P\ll\mu\ \text{$\gM$-feasible}: \begin{aligned}[t]
    &\|\gamma(Z;\hat{P})-\gamma(Z;P)\|_{P,2} \leq \eps_{N,\gamma},\\
    &\|\alpha(Z;\hat{P})-\alpha(Z;P)\|_{P,2}\leq \eps_{N,\alpha},\\
    &\big|{\partial p(x,y)}/{\partial x_1}\big| \leq 2C_{X,1},\\
    &\big|{\partial^k p(x,y)}/{\partial y^k}\big| \leq 2C_{Y,k},\qquad k=1,2
    \end{aligned}\Big\}.
    \]
    Here the derivatives of $p$ are weak derivatives and their bounds hold $\mu$-almost everywhere.
```

Exact Lean statement:

```lean
theorem EqdRadiusFloor
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (Assumptions.ExampleRadiusRegime cmin)
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

Headline for the without radius floor:

`Papers.GeneralFunctional.RevisedExamples.EqdAllRadii` — `formalization/toolkit/Papers/GeneralFunctional/RevisedEqd.lean:94`.

Exact sentence/context now printed:

```latex
If $x_{-1}\mapsto\E_{\hat P}[w(X)\,\partial\gamma(X;\hat P)/\partial x_1\mid X_{-1}=x_{-1}]$ is not $\mu_{\gX_{-1}}$-almost everywhere constant, this bound holds without Assumption~\ref{asmp:radius-floor}.
```

Exact Lean statement:

```lean
theorem EqdAllRadii
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX,
      EqdFloorFree.conditionalQuantileDerivative phat q w x = a) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ)))
```

Build: PASS. Axioms: `[propext, Classical.choice, Quot.sound]`. Hypotheses and statistical conclusion: MATCH. Remaining mathematical differences: none.

### Check and preservation record

Build commands and all attempts: `formalization/checks/lean_match_20261206/final_check_commands.json`. Exact axiom/type output: `HeadlineAudit_2.log` in the same folder. Code-token scan: `SourceScan.json`. This is an incremental full-target Lake build with cached dependencies; every new production module also has a successful named build.

The manuscript and all pre-existing Lean proof-source hashes are preserved; only the paper root gained imports. The 42-result `report.json` and other historical run records remain unchanged. The viewer evidence is an independent dated conversation update, written with the supported `orch.mjs reply` command. The original result cards retain their historical statements.

Efficiency review: reused proved rate and transport machinery; shared the one-sample/full-class transfers; copied only the EQD declarations affected by the corrected differentiability predicate while keeping original proofs untouched. Final source reading found no further result-preserving simplification worth changing. Builds are sequential and use one Lean thread. The existing clean-import-page memory helper was retained; the profiling wrapper that stripped its environment variable was removed after direct probes confirmed the cause.
