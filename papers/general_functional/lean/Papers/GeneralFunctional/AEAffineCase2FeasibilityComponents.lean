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

namespace Papers.GeneralFunctional.AEAffineCase2TestingComponents
open Case2RiskComponents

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
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw training density by ψ on that coordinate gives a signed measure whose normG size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModG), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw target density by ψ on that coordinate gives a signed measure whose normK size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModK), and [representations of both anchor laws by densities between the same positive ordered lower and upper constants almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [on every model pair, a dense linear domain containing the regression and supporting moment linearity, a measurable score-derivative version that agrees with the density-defined derivative and is nonzero almost everywhere under the training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer giving a continuous extension of all domain target pairings](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:h_directions), and [almost-everywhere invariance of the designated raw nuisances at each fixed allowed path time (`AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`)](hyp:h_mixed), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc`)](hyp:h_parametric), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant), and [for each of the five fixed raw direction pairs, a positive radius realizing coupled probability paths for every unit-bounded measurable covariate modulation whose two signed components are centered (`Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc`)](hyp:h_modulation), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`](hyp:hcap), and [the sample-size-indexed nonnegative nuisance-radius sequences `εγ, εα`](hyp:εγ,εα), and [convergence of both tolerance sequences to zero (`Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`)](hyp:hvanish), and [the auxiliary radius strictly smaller than the regression radius at every sample index (`Assumptions.Case2RadiusOrder εγ εα`)](hyp:horder), and [the quantified bounds and implications `∀ N, 0 < m N`](hyp:hm), and [a paired measurable partition at every sample index `∀ N, Definitions.IsPairedPartition (B N)`](hyp:hB), and [paired partitions balancing the base densities, oriented raw direction densities and first target-slice derivatives at every sample index with the locally defined oriented direction pair (`∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N)`)](hyp:hpartition), and [the quantitative bound `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 a₀ ≤ I / (16 * (Lχ₃ + 1))`](hyp:hbalance). Then [Eventually at every sample index and for every sign vector, the oriented case-two alternatives at scales Case1Scales(εα N,εγ N) lie in the fitted uncertainty class with radii εγ N and εα N, and both raw density distances from the anchors are at most r/2](goal).

The conclusion in notation is `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) e₀ e₁; have I := targetSecondRaw μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) dd.1 dd.2; ∃ N₀, ∀ N ≥ N₀, ∀ (signs : Fin (m N) → Bool), have ψ := Definitions.GeneralPairedBump (m N) ⋯ (B N) ⋯ signs; have ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀; have PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2; PQ ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) ((fun P => Definitions.selectedGamma valueγ (p P)) Phat) ((fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) Phat Qhat) (εγ N) (εα N) ∧ densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1 (p Phat) ≤ ENNReal.ofReal (r / 2) ∧ densityDistance (μ₁.prod μ₂) (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2 (q Qhat) ≤ ENNReal.ofReal (r / 2)`. -/
lemma case2_affine_perturbations_feasible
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
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case2RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).1
          (p Phat) ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2 ψ ab.1 ab.2).2
          (q Qhat) ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 e₀ (by simp)).1
  have hfd₁ := (h_directions.2 e₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εα N) (εγ N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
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
  have haInv : aM =ᵐ[μ₁.prod μ₂] aA :=
    AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      a ct hbψ hs (fun t ht => (h_invariant t ht).2)
  have haInvActual : aM =ᵐ[(trainingMarginal Phat : Measure _)] aA := hACa.ae_le haInv
  let Cg := L₁*(a+b)+L₂*(a+b)^2
  let Ca := L₁*b+L₂*b^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have h0 : eLpNorm (fun z => gM z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.1
    have h1 : eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.1
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) gA gM gF hgA.aestronglyMeasurable hgM hgF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Cg]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have hNorm : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) =
        eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) :=
      eLpNorm_congr_ae (haInvActual.mono fun z hz => by
        change aF z-aA z = aF z-aM z
        rw [hz])
    rw [hNorm]
    simpa only [abs_of_nonneg hb] using hStep₁.2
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
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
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

end Papers.GeneralFunctional.AEAffineCase2TestingComponents
