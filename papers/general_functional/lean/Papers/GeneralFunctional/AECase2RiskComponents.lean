module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEInvariantComponents

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AECase2RiskComponents
/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [nonnegativity of `L₁`](hyp:hL₁); [nonnegativity of `L₂`](hyp:hL₂); [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [admissibility of the base laws and raw density versions in the regularity neighborhood (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase); [a local finite direction, a regular segment of cap a, time inside that segment, and absolute time times the raw direction size at most ct (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom); [uniform first and mixed second nuisance derivative bounds with their direction-norm factors (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds); [the two nuisance L2 Taylor remainder bounds along admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor); [the numerical bounds `↑(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) ≤ 2 • ↑P`](hyp:hTrain); [almost-everywhere equality `rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα pRaw qRaw`](hyp:hAlphaInv); [the nonnegative real parameter `εγ`](hyp:εγ,εα); [the numerical bounds `2 * (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK d * |t| + L₂ * t ^ 2 * rawDirectionNorm μ₁ μ₂ μW normG normK d ^ 2) ≤ ↑εγ`](hyp:hBudget). Then [The actual joint and target signed-path laws belong to the fitted uncertainty class at the two given nuisance radii](goal).

In notation: `(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t, signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V)) (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα`. -/
lemma alpha_invariant_fitted_membership_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hTrain : (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t : Measure ((Z₁ × Z₂) × W)) ≤
      (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (hAlphaInv : rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
      (Definitions.affineDensity qRaw d.2 t) =ᵐ[μ₁.prod μ₂] rawAlpha valueα pRaw qRaw)
    (εγ εα : ℝ≥0)
    (hBudget : 2*(L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+
      L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U))
        (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hAt := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hErr := ParametricPathComponents.actual_nuisance_step_error μ₁ μ₂ μW M p q coupling P Q pRaw qRaw normG normK
    γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  apply ParametricPathComponents.fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P _ Q _ pRaw _ qRaw _
    γClass αClass Γγ Γα valueγ valueα hOwner hBase.1 hAt.1 hTrain
    (L₁*rawDirectionNorm μ₁ μ₂ μW normG normK d*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)
    0 εγ εα hErr.1 _ hBudget
  · simpa only [mul_zero] using (NNReal.coe_nonneg εα)
  · have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
    have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hZero : (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t)
        (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) =ᵐ[(trainingMarginal P : Measure _)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hAlphaInv.filter_mono hAC.ae_le] with z hz
      rw [hz, sub_self]
    rw [eLpNorm_congr_ae hZero]
    simp


end Papers.GeneralFunctional.AECase2RiskComponents

namespace Papers.GeneralFunctional
open Case2RiskComponents Case2GapComponents Case1FeasibilityComponents Case1GapComponents

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw training density g, the normG size of the signed measure with density ψ(o.1.1)g(o) is at most ENNReal.ofReal C times the normG size of the signed measure with density g](hyp:h_normModG), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw target density k, the normK size of the signed measure with density ψ(z.1)k(z) is at most ENNReal.ofReal C times the normK size of the signed measure with density k](hyp:h_normModK), and [representations of both anchor laws by densities between the same positive ordered lower and upper constants almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:h_directions), and [almost-everywhere invariance of the designated raw nuisances at each fixed allowed path time (`AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`)](hyp:h_mixed), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc`)](hyp:h_parametric), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant), and [for each of the five fixed raw direction pairs, a positive radius realizing coupled probability paths for every unit-bounded measurable covariate modulation whose two signed components are centered (`Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc`)](hyp:h_modulation), and [a nonzero actual diagonal target Hessian in the designated auxiliary-invariant direction (`Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀`)](hyp:hpure). Then [One positive constant C, chosen before both radius sequences, gives an eventual fitted-class minimax lower bound of C times the sum εγ(N)² + 1/√N for every sequence pair satisfying the example radius regime and the Case2 ordering εα(N)<εγ(N)](goal).

The conclusion in notation is `∃ C, 0 < C ∧ ∀ (εγ εα : ℕ → NNReal), Assumptions.ExampleRadiusRegime cmin εγ εα → Assumptions.Case2RadiusOrder εγ εα → ∃ N₀, ∀ N ≥ N₀, ∀ (hN : 0 < N), ENNReal.ofReal (C * (↑(εγ N) ^ 2 + (√↑N)⁻¹)) ≤ Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) N hN ξ ⋯ (fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) ((fun P => Definitions.selectedGamma valueγ (p P)) Phat) ((fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) Phat Qhat) (εγ N) (εα N))`. -/
lemma Case2AsymptoticSeparationAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case2RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  let a₀ := min 1 (min (r/4) (min (ct/4) (|I|/(2*(Lχ₃+1)))))
  let t₀ := min a₀ (b₀/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have ht₀ : 0 < t₀ := lt_min ha₀ (by linarith [h_density.2.2.1])
  have hta : t₀ ≤ a₀ := min_le_left _ _
  have ht1 : t₀ ≤ 1 := hta.trans (min_le_left _ _)
  have htb : t₀ ≤ b₀/4 := min_le_right _ _
  have hr4 : 4*t₀ ≤ r := by
    have hh : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ct := by
    have hh : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : a₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hd := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ hd₀.1
  have he := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₁ hd₁.1
  have hnd := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hne := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₁
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hnE := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK e he hne
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd : RawCentered μ₁ μ₂ μW d := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hce : RawCentered μ₁ μ₂ μW e := raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let Cη := 8*(L₁+L₂+1)
  have hCη : 0 < Cη := by dsimp only [Cη]; positivity
  let Cnp := |I|/(8*Cη^2)
  have hCnp : 0 < Cnp := div_pos hIpos (by positivity)
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let C := min Cnp Cp/2
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg _hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  have hsmall : ∀ᶠ N in atTop, (εγ N : ℝ) < t₀*Cη := hReg.2.1.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨Ns,hNs⟩ := eventually_atTop.1 hsmall
  refine ⟨max Ns Np,?_⟩
  intro N hNN hN
  have hNsN : Ns ≤ N := (le_max_left _ _).trans hNN
  have hNpN : Np ≤ N := (le_max_right _ _).trans hNN
  let t := (εγ N : ℝ)/Cη
  have ht : 0 ≤ t := div_nonneg (NNReal.coe_nonneg _) hCη.le
  have htt : t ≤ t₀ := (div_le_iff₀ hCη).mpr (hNs N hNsN).le
  have htct : |t| ≤ ct := by rw [abs_of_nonneg ht]; linarith
  have htOne : t ≤ 1 := htt.trans ht1
  have hCal : Cη*t=(εγ N : ℝ) := by dsimp only [t]; field_simp
  let k := ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := 2^k
  have hm : 0 < m := Nat.pow_pos (by norm_num)
  have hSize : m=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := rfl
  obtain ⟨B,hPart⟩ := Case1RiskComponents.selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ d e hpInt hqInt
    hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hvD hvE k
  have hB := hPart.2.1
  let bump := fun signs => Definitions.GeneralPairedBump m hm B hB signs
  let alternatives := fun signs =>
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw (bump signs) d).1) t,
     signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ (modulateRaw (bump signs) d).2) t)
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hPacket (signs : Fin m → Bool) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (alternatives signs).1 (alternatives signs).2
        (Definitions.affineDensity (p Phat) (modulateRaw (bump signs) d).1 t)
        (Definitions.affineDensity (q Qhat) (modulateRaw (bump signs) d).2 t) ∧
      alternatives signs ∈ classN ∧
      |I| *t^2/4 ≤ Real.sign I*(χ (alternatives signs).1 (alternatives signs).2-χ Phat Qhat) := by
    let ψ := bump signs
    let u := modulateRaw ψ d
    let v := modulateRaw ψ e
    have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
    have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
      have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
    have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
    have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK e he hne ψ hmψ hbψ
    have hc := case1_partition_centered μ₁ μ₂ μW (p Phat) (q Qhat) Φ d e hm B hB hPart signs
    have hRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ ψ ct
      (h_rectangle ψ hmψ hbψ).2 hc.1 hc.2
    have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
      r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
    rw [hp00,hq00] at hAt
    simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
    obtain ⟨_hBase,R,S,_hR,_hS,_hEndBase,hStep,_hOtherStep⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat (p Phat) (q Qhat)
      u v hu.1 hv.1 hu.2.2 hv.2.2 hu.2.1 hv.2.1 r ct t₀ t 0 ht₀ ht (by norm_num) htt ht₀.le hr4 hct4 hRect
    have hCand := ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) u r (2*t₀) t hStep.2.1 hStep.2.2.1
    have hPD : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal t := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
        funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero,abs_of_nonneg ht] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (alternatives signs).1 (p Phat)
      (Definitions.affineDensity (p Phat) u.1 t) h_density.1 hCand.1.2.1 b₀ h_density.2.2.1
      (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hPD.trans (ENNReal.ofReal_le_ofReal (by linarith [h_density.2.2.1])))
    have hAlphaInv := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ htct (fun s hs => (h_invariant s hs).2)
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK u
    have hn₀ : 0 ≤ n := ENNReal.toReal_nonneg
    have hn₁ : n ≤ 1 := hu.2.1
    have hnt : n*t ≤ t := by nlinarith
    have hn₂ : n^2 ≤ 1 := by nlinarith
    have ht₂ : t^2 ≤ t := by nlinarith
    have hnt₂ : t^2*n^2 ≤ t := by
      calc
        _ ≤ t^2*1 := mul_le_mul_of_nonneg_left hn₂ (sq_nonneg t)
        _ ≤ _ := by simpa only [mul_one] using ht₂
    have hBudget : 2*(L₁*n*|t|+L₂*t^2*n^2) ≤ (εγ N : ℝ) := by
      rw [abs_of_nonneg ht]
      have h₁ := mul_le_mul_of_nonneg_left hnt hL₁.le
      have h₂ := mul_le_mul_of_nonneg_left hnt₂ hL₂.le
      dsimp only [Cη] at hCal
      nlinarith
    have hFit := AECase2RiskComponents.alpha_invariant_fitted_membership_ae μ₁ μ₂ μW M p q coupling Phat Qhat (p Phat) (q Qhat) normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ (2*t₀) t hL₁.le hL₂.le u h_owner hAt.1 hStep
      h_nuisanceBounds h_remainder hTrain hAlphaInv (εγ N) (εα N) hBudget
    obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
    have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
    have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
      rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      have hh := hPart.2.2.2.2 d (by left; rfl)
      exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hh.1 hh.2
    have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
      rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
        h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
      change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
      simp_rw [slice_second_modulation]
      have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
      simp_rw [hsq,one_mul]
      exact hCurvOriginal.symm
    have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct hRect
    have hGap := quadratic_gap_on_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK v u
      hv.1 hu.1 hv.2.2 hu.2.2 hv.2.1 hu.2.1 r ct t₀ t ht₀ htt hr4 hct4 hSwap χ Lχ₂ Lχ₃ hL₃.le h_targetC2 h_hessian
      I hI ht hFirst hSecond hSmall
    exact ⟨hCand.1,hFit,hGap⟩
  let dg : (Z₁ × Z₂) × W → ℝ := fun x => t*d.1 x
  let dk : Z₁ × Z₂ → ℝ := fun x => t*d.2 x
  have hdg : Integrable dg ((μ₁.prod μ₂).prod μW) := hd.2.1.const_mul t
  have hdk : Integrable dk (μ₁.prod μ₂) := hd.2.2.2.1.const_mul t
  have hdgN : eLpNorm dg ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) d.1 e.1 hd.1 he.1 hnD.1 hnE.1 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.1 e.1 t 0 x-0)=dg := by funext x; simp [Definitions.twoParameterDensity,dg]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hdkN : eLpNorm dk ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have hh := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) d.2 e.2 hd.2.2.1 he.2.2.1 hnD.2 hnE.2 t 0
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) d.2 e.2 t 0 x-0)=dk := by funext x; simp [Definitions.twoParameterDensity,dk]
    change eLpNorm _ ⊤ _ ≤ _ at hh
    rw [heq] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ht,abs_zero,add_zero]
    linarith [h_density.2.2.1]
  have hpB := (hPart.2.2.1 (p Phat) (by left; rfl)).2
  have hqB := (hPart.2.2.2.1 (q Qhat) (by left; rfl)).2
  have hdgB (i : Fin m) : (∫ x in {x | x.1.1 ∈ B (i,true)}, dg x ∂(μ₁.prod μ₂).prod μW)=
      ∫ x in {x | x.1.1 ∈ B (i,false)}, dg x ∂(μ₁.prod μ₂).prod μW := by
    dsimp only [dg]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.1 d.1 (by right; left; rfl)).2 (i,false)).symm
  have hdkB (i : Fin m) : (∫ x in {x | x.1 ∈ B (i,true)}, dk x ∂μ₁.prod μ₂)=
      ∫ x in {x | x.1 ∈ B (i,false)}, dk x ∂μ₁.prod μ₂ := by
    dsimp only [dk]
    rw [integral_const_mul,integral_const_mul]
    congr 1
    exact ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,true)).trans ((hPart.2.2.2.1 d.2 (by right; left; rfl)).2 (i,false)).symm
  have hPRep (signs : Fin m → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+bump signs x.1.1*dg x) := by
    have heq : Definitions.affineDensity (p Phat) (modulateRaw (bump signs) d).1 t=
        (fun x => p Phat x+bump signs x.1.1*dg x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dg]; ring
    exact heq ▸ (hPacket signs).1.2.1
  have hQRep (signs : Fin m → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+bump signs x.1*dk x) := by
    have heq : Definitions.affineDensity (q Qhat) (modulateRaw (bump signs) d).2 t=
        (fun x => q Qhat x+bump signs x.1*dk x) := by
      funext x; dsimp only [Definitions.affineDensity,modulateRaw,dk]; ring
    exact heq ▸ (hPacket signs).1.2.2.1
  have hsz := Case1HellingerComponents.testing_size_bounds N hN ξ h_quantile
  rw [← hSize] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) dg (q Qhat) dk (fun x => x.1.1) Prod.fst B hB N hm hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hdg hdk hpB hqB hdgB hdkB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdgN hdkN
  let π : ProbabilityMeasure (Fin m → Bool) := ⟨(PMF.uniformOfFintype (Fin m → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin m → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 := by
    have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
    apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
    exact hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hPacket signs).2.1
  have hRiskSigned := Case1RiskComponents.cs_risk_ge_of_full_joint_mixture (fun P Q => Real.sign I*χ P Q) N hN ξ h_quantile
    classN Phat Qhat hAnchor alternatives hAlt π (|I| *t^2/8)
    (fun signs => by have hh := (hPacket signs).2.2; linarith) hH
  have hσ : |Real.sign I|=1 := by
    rcases lt_or_gt_of_ne hI with hneg|hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  have hRiskQuad := hRiskSigned.trans (cs_minimax_unit_mul_le χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN (Real.sign I) hσ)
  have hScale : Cnp*(εγ N : ℝ)^2=|I| *t^2/8 := by
    dsimp only [Cnp,t]
    field_simp
  rw [← hScale] at hRiskQuad
  have hRiskParam := hParamN N hNpN hN
  let u := (εγ N : ℝ)^2
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u] using hRiskQuad) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional


