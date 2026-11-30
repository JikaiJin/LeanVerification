module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEMixedBias
public import Papers.GeneralFunctional.LawInvariantComponents

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional
open MainRateComponents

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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw training density g, the normG size of the signed measure with density ψ(o.1.1)g(o) is at most ENNReal.ofReal C times the normG size of the signed measure with density g](hyp:h_normModG), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw target density k, the normK size of the signed measure with density ψ(z.1)k(z) is at most ENNReal.ofReal C times the normK size of the signed measure with density k](hyp:h_normModK), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [one common tuple of finite feasible directions with law-level nuisance invariance, shared modulated rectangles, nonzero mixed target curvature, and a feasible nonzero first target derivative, plus the flag-dependent modulation and diagonal-curvature requirements (`Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ γClass αClass true false`)](hyp:h_directions), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant), and [the score affine in its scalar argument at every observation (`Assumptions.MixedBiasAffineScore ρ`)](hyp:h_affine), and [the quantified membership and closure requirements `∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ`](hyp:h_score). Then [There exist positive numbers δ and C, chosen before the nuisance-radius sequences, such that every pair of vanishing sequences satisfying the common mixed-bias tolerance floor eventually has fitted-class minimax quantile risk at least C times the sum of their radius product and the inverse square root of sample size](goal).

The conclusion in notation is `∃ δ, 0 < δ ∧ ∃ C, 0 < C ∧ ∀ (εγ εα : ℕ → NNReal), (Assumptions.TolerancesVanish (fun N => ↑(εγ N)) fun N => ↑(εα N)) → (Assumptions.MainMixedBiasToleranceFloor cmin (fun N => ↑(εγ N)) fun N => ↑(εα N)) → ∃ N₀, ∀ N ≥ N₀, ∀ (hN : 0 < N), ENNReal.ofReal (C * (↑(εγ N) * ↑(εα N) + (√↑N)⁻¹)) ≤ Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) N hN ξ ⋯ (fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) ((fun P => Definitions.selectedGamma valueγ (p P)) Phat) ((fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) Phat Qhat) (εγ N) (εα N))`. -/
theorem MainMixedBiasLaw
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ γClass αClass true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hDirectionsAE := (Assumptions.law_main_directions_iff_ae
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
    (Phat := Phat) (Qhat := Qhat) (p := p) (q := q)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    («model» := model) (phat := p Phat) (qhat := q Qhat) («χ» := χ)
    (modulated := true) (quadratic := false) h_anchor h_owner).mp h_directions
  exact MainMixedBiasAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (p := p) (q := q)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := m₁)
    (ρ := ρ) (νm := νm) (νρ := νρ)
    (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ)
    (valueα := valueα) (Φ := Φ) (r := r)
    (ct := ct) (L₁ := L₁) (L₂ := L₂)
    (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin)
    (ξ := ξ) (h_anchor := h_anchor) (h_normG := h_normG)
    (h_normK := h_normK) (h_normModG := h_normModG) (h_normModK := h_normModK)
    (h_density := h_density) (h_nontrivial := h_nontrivial) (h_convex := h_convex)
    (h_slice := h_slice) (h_riesz := h_riesz) (h_integrable := h_integrable)
    (h_representation := h_representation) (h_dominated := h_dominated) (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2) (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder)
    (h_change := h_change) (h_targetC2 := h_targetC2) (h_hessian := h_hessian)
    (h_directions := hDirectionsAE) (h_owner := h_owner) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_affine := h_affine) (h_score := h_score)

end Papers.GeneralFunctional

