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

namespace Papers.GeneralFunctional.AECase1GapComponents
/-- Assume [every admissible presentation gives selected global and slice L2 versions of the fixed classes, and statistically selected admissible nuisance functions are measurable (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw`)](hyp:hRaw); [`Definitions.selectedGamma valueγ pRaw` equals `g` almost everywhere under `μ₁.prod μ₂`](hyp:hInv). Then [The selected regression equals `g` almost everywhere under the actual training marginal of `P`](goal). -/
lemma actual_invariant_gamma_ae_of_raw_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ) (g : Z₁ × Z₂ → ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pRaw qRaw)
    (hInv : Definitions.selectedGamma valueγ pRaw =ᵐ[μ₁.prod μ₂] g) :
    Definitions.selectedGamma valueγ (p P) =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))] g := by
  have hVersions := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
    γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hRaw
  have hRef : Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂] g :=
    hVersions.2.2.2.2.1.symm.trans hInv
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hRaw.2.1
  have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  exact hRef.filter_mono hAC.ae_le

end Papers.GeneralFunctional.AECase1GapComponents

namespace Papers.GeneralFunctional
open Case1FeasibilityComponents Case1GapComponents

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


-- Derived source-faithfulness proposal; original production annotation preserved.
set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw training density g, the normG size of the signed measure with density ψ(o.1.1)g(o) is at most ENNReal.ofReal C times the normG size of the signed measure with density g](hyp:h_normModG), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ(z₁)| ≤ C everywhere, and every integrable raw target density k, the normK size of the signed measure with density ψ(z.1)k(z) is at most ENNReal.ofReal C times the normK size of the signed measure with density k](hyp:h_normModK), and [representations of both anchor laws by densities between the same positive ordered lower and upper constants almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:h_directions), and [almost-everywhere invariance of the designated raw nuisances at each fixed allowed path time (`AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`)](hyp:h_mixed), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc`)](hyp:h_parametric), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant), and [for each of the five fixed raw direction pairs, a positive radius realizing coupled probability paths for every unit-bounded measurable covariate modulation whose two signed components are centered (`Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc`)](hyp:h_modulation), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4)))`](hyp:hcap), and [the sample-size-indexed nonnegative nuisance-radius sequences `εγ, εα`](hyp:εγ,εα), and [convergence of both tolerance sequences to zero (`Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ))`)](hyp:hvanish), and [the regression radius is at most the auxiliary radius at every sample index (`Assumptions.Case1RadiusOrder εγ εα`)](hyp:horder), and [the quantified bounds and implications `∀ N, 0 < m N`](hyp:hm), and [a paired measurable partition at every sample index `∀ N, Definitions.IsPairedPartition (B N)`](hyp:hB), and [at every sample index, the paired partition balances the base training and target densities, both oriented raw direction densities, and both first target-slice derivatives, with their required integrability](hyp:hpartition), and [the quantitative bound `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 a₀ ≤ I / (16 * (Lχ₃ + 1))`](hyp:hbalance). Then [Eventually at every sample index and for every sign vector, the target value of the oriented case-one alternative exceeds the anchor target by at least I times the product of its two Case1Scales coefficients divided by four](goal).

The conclusion in notation is `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d₀ d₁; have I := targetSecondRaw μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) dd.1 dd.2; ∃ N₀, ∀ N ≥ N₀, ∀ (signs : Fin (m N) → Bool), have ψ := Definitions.GeneralPairedBump (m N) ⋯ (B N) ⋯ signs; have ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀; have PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2; Definitions.CsTargetFunctional m₁ (fun P => Definitions.selectedGamma valueγ (p P)) PQ.1 PQ.2 - Definitions.CsTargetFunctional m₁ (fun P => Definitions.selectedGamma valueγ (p P)) Phat Qhat ≥ I * ab.1 * ab.2 / 4`. -/
lemma Case1FunctionalValueGapAE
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
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hI : 0 < I := by
    have hd : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hd).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hAdAxis (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) := by
    have htct : |t| ≤ ct := ht.trans (by linarith)
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u₀ u₁ ct ct t 0 hRect htct (by simpa using hct₀)
    have hp : Definitions.twoParameterDensity (p Phat) u₀.1 u₁.1 t 0=Definitions.affineDensity (p Phat) u₀.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity (q Qhat) u₀.2 u₁.2 t 0=Definitions.affineDensity (q Qhat) u₀.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hPathQ (t : ℝ) (ht : |t| ≤ a₀) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hRect t 0 (ht.trans (by linarith)) (by simpa using hct₀)
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hExtAxis (t : ℝ) (ht : |t| ≤ a₀) : (γ (signedPathLaw Phat G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw Phat G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw Phat G t) : Measure _),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Qhat H t : Measure _) := by
    obtain ⟨_hDomain,hγt,_hLinear,_hMeas,_hPos,_hScore,_hAlpha,_hMem,L,_hRiesz,hExt⟩ :=
      h_riesz (signedPathLaw Phat G t,signedPathLaw Qhat H t) (hAdAxis t ht).1
    exact ⟨hγt,L,hExt⟩
  have hInvAxis (t : ℝ) (ht : |t| ≤ a₀) : γ (signedPathLaw Phat G t) =ᵐ[(trainingMarginal (signedPathLaw Phat G t) : Measure _)] γ Phat := by
    apply AECase1GapComponents.actual_invariant_gamma_ae_of_raw_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity (p Phat) u₀.1 t) (Definitions.affineDensity (q Qhat) u₀.2 t) (γ Phat) (hAdAxis t ht)
    exact AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      t ct hbψ (ht.trans (by linarith)) (fun v hv => (h_invariant v hv).1)
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H (-a₀) : Measure _) :=
    ((h_integrable (signedPathLaw Phat G (-a₀),signedPathLaw Qhat H (-a₀)) (hAdAxis (-a₀) (by rw [abs_neg,abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H a₀ : Measure _) :=
    ((h_integrable (signedPathLaw Phat G a₀,signedPathLaw Qhat H a₀) (hAdAxis a₀ (by rw [abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis := target_constant_of_invariant_gamma Phat Qhat G H m₁ γ domain a₀ ha₀ hγAnchor hPathQ hExtAxis hInvAxis hMinus hPlus hDerivAxis
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  let F := fun s t => χ
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t)
  let J := fun s t => targetSecondRaw μ₁ μ₂ μW
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t) χ u₀ u₁
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional


