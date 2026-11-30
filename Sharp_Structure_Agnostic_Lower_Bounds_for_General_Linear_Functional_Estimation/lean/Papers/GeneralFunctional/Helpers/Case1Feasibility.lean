module

public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.Helpers.PartitionModel

/-!
# Case1BumpPerturbationsFeasible on the actual presented probability-law paths
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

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


open Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK); [the quantified measurability, integrability, bound requirements `∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ (z : Z₁), |ψ z| ≤ C) → ∀ (g : (Z₁ × Z₂) × W → ℝ), Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ fun o => ψ o.1.1 * g o) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g)`](hyp:h_normModG); [the quantified measurability, integrability, bound requirements `∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ (z : Z₁), |ψ z| ≤ C) → ∀ (k : Z₁ × Z₂ → ℝ), Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * k z) ≤ ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k)`](hyp:h_normModK); [valid anchor law representations with common positive lower and finite upper density bounds almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density); [positivity of the regularity radii and derivative-bound constants (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood); [existence of both nuisance statistical L2 directional derivatives, with first-derivative linearity and mixed-derivative bilinearity on the admitted directions and rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2); [uniform first and mixed second nuisance derivative bounds with their direction-norm factors (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds); [the two nuisance L2 Taylor remainder bounds along admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder); [the nuisance first-derivative change bounds along admitted paths (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change); [twice differentiability of the target along admissible density paths (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r`)](hyp:h_targetC2); [the target second derivative bounds and their change bounds (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r ct Lχ₂ Lχ₃`)](hyp:h_hessian); [the conditional-space nontriviality condition (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial); [convexity of the raw conditional density slice class (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [almost-everywhere agreement of global nuisance classes with their conditional-slice constructions (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice); [the common dense function domain, continuous linear moment extension, its Riesz representation, and the score-derivative identity (`Assumptions.LinearRieszObjects μW (feasibleModel μ₁ μ₂ μW M p q coupling) p (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm νρ m₁ ρ domain`)](hyp:h_riesz); [integrability of the domain target moments, Riesz products, true score, and cross-law auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm m₁ ρ domain`)](hyp:h_integrable); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) m₁ (fun P => Definitions.selectedGamma valueγ (p P)) Φ`)](hyp:h_representation); [one common almost-everywhere set, parameter neighborhood, and integrable derivative envelopes for each fixed admissible slice path (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [a positive value of ct and finiteness plus joint-perturbation feasibility of each of the four main raw directions (`Assumptions.MainDirectionsAt μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct`)](hyp:h_directions); [pointwise invariance of each raw nuisance along its designated density direction (`Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant); [feasible two-step modulated main-direction rectangles (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle); [nonzero target mixed curvature in both specified direction orders (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d₀ d₁ e₀ e₁`)](hyp:h_mixed); [a finite feasible parametric direction with nonzero first target derivative (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat p q normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) dc`)](hyp:h_parametric); [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner); [the numerical bounds `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile); [positivity of `cmin`](hyp:h_floorConstant); [the required main-direction modulation closure for the mixed-bias rate (`Assumptions.MainMixedBiasModulation μ₁ μ₂ μW (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat d₀ d₁ e₀ e₁ dc`)](hyp:h_modulation); [positivity of `a₀`](hyp:ha₀); [the numerical bounds `a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`](hyp:hcap); [the function `εγ` with domain and codomain `ℕ → NNReal`](hyp:εγ,εα); [both nuisance tolerance sequences tending to zero (`Assumptions.TolerancesVanish (fun N => ↑(εγ N)) fun N => ↑(εα N)`)](hyp:hvanish); [the regression radius is at most the auxiliary radius at every sample index (`Assumptions.Case1RadiusOrder εγ εα`)](hyp:horder); [the quantified bounds `∀ (N : ℕ), 0 < m N`](hyp:hm); [the paired-partition property at every sample size (`∀ (N : ℕ), Definitions.IsPairedPartition (B N)`)](hyp:hB); [equal paired-cell balancing of all eight training, target, and first-slice-derivative weights at every sample size (`∀ (N : ℕ), have dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d₀ d₁; Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N)`)](hyp:hpartition); [the numerical bounds `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d₀ d₁; have I := targetSecondRaw μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) dd.1 dd.2; a₀ ≤ I / (16 * (Lχ₃ + 1))`](hyp:hbalance). Then [For all sufficiently large sample sizes, every paired-bump alternative at the Case1 scales belongs to the fitted uncertainty class and both its training and target density distances from the anchor are at most half the model radius](goal). -/
lemma Case1BumpPerturbationsFeasible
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
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have hba : b ≤ a := hSc.2.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hba.trans haa
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  obtain ⟨hBaseA,R,S,_hR,_hS,hBaseM,hDom₀,hDom₁⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat
    (p Phat) (q Qhat) u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity (p Phat) u₀.1 a
  let qM := Definitions.affineDensity (q Qhat) u₀.2 a
  let pF := Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat (p Phat) (q Qhat) h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ (p Phat) (q Qhat)
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα (p Phat) (q Qhat)
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : Measurable gA := hOwnA.1
  have haA : Measurable aA := hOwnA.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat (p Phat) h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) (p Phat) (q Qhat) u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat (p Phat) (q Qhat) hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat (p Phat) (q Qhat) hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    hgA.aestronglyMeasurable hgM haA.aestronglyMeasurable haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have hgInv : gM=gA := funext (normalized_bump_gamma_invariant μ₁ μ₂ μW normG normK (p Phat) (q Qhat) valueγ d₀ ψ a ct
    hbψ hs (fun t ht => (h_invariant t ht).1))
  let Cg := L₁*b+L₂*b^2
  let Ca := L₁*(a+b)+L₂*(a+b)^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    simpa only [hgInv,abs_of_nonneg hb] using hStep₁.1
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have h0 : eLpNorm (fun z => aM z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.2
    have h1 : eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.2
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) aA aM aF haA.aestronglyMeasurable haM haF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Ca]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) (q Qhat) u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF (q Qhat) ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF (p Phat) ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 (p Phat) pF h_density.1 hFinalAd.2.1 b₀ hb₀
    (h_density.2.2.2.2.1.mono fun _ hz => hz.1) hDPb
  have hMarg := training_marginal_domination Phat PQ.1 hJoint
  have hAC : (trainingMarginal PQ.1 : Measure _) ≪ μ₁.prod μ₂ :=
    (Measure.absolutelyContinuous_of_le_smul hMarg).trans hACa
  have hGc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => gF z-gA z) Cg hGamma
  have hAc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => aF z-aA z) Ca hAlpha
  have hCal := error_calibration a b L₁ L₂ ha hb hba (haa.trans hcaps.1) hL₁.le hL₂.le
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hGe : eLpNorm (fun z => gA z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εγ N : ℝ≥0∞) := by
    have heq : (fun z => gA z-gF z) = -(fun z => gF z-gA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hGc.trans (ENNReal.ofReal_le_ofReal hGbudget)
  have hAe : eLpNorm (fun z => aA z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εα N : ℝ≥0∞) := by
    have heq : (fun z => aA z-aF z) = -(fun z => aF z-aA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hAc.trans (ENNReal.ofReal_le_ofReal hAbudget)
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd gA aA hgA haA (εγ N) (εα N) hAC hGe hAe
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional
