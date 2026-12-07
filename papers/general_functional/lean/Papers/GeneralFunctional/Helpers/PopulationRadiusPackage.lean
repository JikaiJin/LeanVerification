module
public import Papers.GeneralFunctional.Helpers.PopulationRawRadius
public import Papers.GeneralFunctional.Helpers.PopulationDirectionPackage
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationRawRadius
open BumpCommonRadiusComponents BumpSafeWitnessComponents PopulationModelRestriction
section Package
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
/-- [The original reference measures, slice class, model and anchor laws](hyp:μ₁,μ₂,μW,M,model,Phat,Qhat), [density choices and supplied anchor versions](hyp:p,q,phat,qhat), [gauges and target](hyp:normG,normK,χ), and [reference regression and population auxiliary classes](hyp:γClass,αClass) define [the same five-direction package with both original flags and literal density rectangles](goal), for [the original flags](hyp:modulated,quadratic). -/
def PopulationMainDirectionsWithRaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
    (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct ∧
    PopulationLawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct ∧
    Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

end Package
section Port1


variable {X V W : Type*} [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace W]
  (μX : Measure X) (μV : Measure V) (μW : Measure W)
  [SigmaFinite μX] [SigmaFinite μV] [SigmaFinite μW]
  (M : Set (V × W → ℝ))
  (p : ProbabilityMeasure ((X × V) × W) → (X × V) × W → ℝ)
  (q : ProbabilityMeasure (X × V) → X × V → ℝ)
  (coupling : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Prop)
  (P : ProbabilityMeasure ((X × V) × W)) (Q : ProbabilityMeasure (X × V))
  (normG : SignedMeasure ((X × V) × W) → ℝ≥0∞)
  (normK : SignedMeasure (X × V) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((X × V) × W) → Lp ℝ 2 (μX.prod μV))
  (αClass : (A : ProbabilityMeasure ((X × V) × W)) → ProbabilityMeasure (X × V) → PopulationL2 A)
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ) (modulated quadratic : Bool)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- [One positive radius chosen before all bump multipliers preserves the five directions,
the nuisance invariances, feasibility rectangles, curvature and parametric properties, and all
regularity bounds involving the time cap; regression invariance then holds for zero bumps at every
time and for nonzero centered bumps up to the radius divided by their supremum magnitude](goal).
Assume [anchor admissibility](hyp:hAnchor), [the training and target direction-norm axioms](hyp:hNormG,hNormK),
[the training and target norm-modulation inequalities](hyp:hModG,hModK),
[the positive lower and upper anchor density bounds](hyp:hDensity),
[convexity and integrability of the slice class](hyp:hConvex),
[nuisance version agreement for every admissible presentation](hyp:hOwner),
[the finite feasible direction tuple](hyp:hDirs), [both nuisance invariances along the original paths](hyp:hInv),
[both centered-modulation feasibility rectangles](hyp:hRect), [both nonzero mixed target curvatures](hyp:hCurv),
[the feasible direction with nonzero first target derivative](hyp:hParam),
[modulation feasibility for all five directions when enabled](hyp:hMainMod),
[nonzero diagonal target curvature when enabled](hyp:hPure),
[centered modulation feasibility at the fixed radius](hyp:hMod), [a positive regularity radius](hyp:hr),
[a nonnegative first-derivative coefficient](hyp:hL₁), [twice differentiable nuisances](hyp:hC2),
[uniform nuisance derivative bounds](hyp:hBounds), [admissible neighborhood constants](hyp:hNeighborhood),
[the nuisance Taylor remainder bound](hyp:hTaylor), [the first-derivative change bound](hyp:hChange),
and [the target Hessian magnitude and variation bounds](hyp:hHessian). -/
lemma same_direction_bump_safe_witness_raw
    (hAnchor : Assumptions.AdmissiblePresentation μX μV μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : PopulationNuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
    (hRect : Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q p q normG normK χ dc)
    (hMainMod : modulated = true → Assumptions.MainModulation μX μV μW model P Q d₀ d₁ e₀ e₁ dc)
    (hPure : quadratic = true → Assumptions.NonaffineExtraCurvature μX μV μW P Q χ e₀)
    (hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod)
    (hr : 0 < r) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μX μV μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μX μV μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hNeighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hChange : Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₁)
    (hHessian : Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
      normG normK χ r ct Lχ₂ Lχ₃) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ b ∧
      PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      PopulationMainDirectionsWithRaw μX μV μW M model P Q p q (p P) (q Q)
        normG normK χ γClass αClass modulated quadratic ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) := by
  have hD₀ := hDirs.2 d₀ (by simp)
  obtain ⟨b,hb,hbct,hbm,hBump⟩ := PopulationRawRadius.source_arbitrary_bump_common_radius_raw
    (μ₁ := μX) (μ₂ := μV) (μW := μW) (M := M) (p := p) (q := q)
    (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (d := d₀) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (b₀ := b₀) (b₁ := b₁) (rmod := rmod)
    hAnchor hNormG hNormK hModG hModK hDensity hConvex hOwner
    hD₀.1 hD₀.2 hMod hr hDirs.1 hL₁ hC2 hBounds (fun t ht => (hInv t ht).1)
  have hDb : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ b :=
    ⟨hb,hDirs.2⟩
  have hIb : PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b :=
    fun t ht => hInv t (ht.trans hbct)
  have hRb : Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ b := by
    intro ψ hm hB
    obtain ⟨hG,hE⟩ := hRect ψ hm hB
    constructor
    · intro hc₀ hc₁ s t hs ht
      exact hG hc₀ hc₁ s t (hs.trans hbct) (ht.trans hbct)
    · intro hc₀ hc₁ s t hs ht
      exact hE hc₀ hc₁ s t (hs.trans hbct) (ht.trans hbct)
  have hNb : Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨hNeighborhood.1,hb,hNeighborhood.2.2⟩
  have hTb := MainRateComponents.nuisance_taylor_shrink_ct μX μV μW M model (p P) (q Q)
    normG normK r b ct P valueγ valueα L₂ hbct hTaylor
  have hCb := MainRateComponents.first_change_shrink_ct μX μV μW M model (p P) (q Q)
    normG normK r b ct P valueγ valueα L₁ hbct hChange
  have hHb := MainRateComponents.target_hessian_shrink_ct μX μV μW M model (p P) (q Q)
    normG normK r b ct χ Lχ₂ Lχ₃ hbct hHessian
  refine ⟨b,hb,hbct,hbm,hDb,hIb,hRb,hNb,hTb,hCb,hHb,?_,hBump⟩
  exact ⟨d₀,d₁,e₀,e₁,dc,b,hDb,hIb,hRb,hCurv,hParam,hMainMod,hPure⟩

end Port1

section Port2

variable {X V W : Type*} [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace W]
  (μX : Measure X) (μV : Measure V) (μW : Measure W)
  [SigmaFinite μX] [SigmaFinite μV] [SigmaFinite μW]
  (M : Set (V × W → ℝ))
  (p : ProbabilityMeasure ((X × V) × W) → (X × V) × W → ℝ)
  (q : ProbabilityMeasure (X × V) → X × V → ℝ)
  (coupling : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Prop)
  (P : ProbabilityMeasure ((X × V) × W)) (Q : ProbabilityMeasure (X × V))
  (normG : SignedMeasure ((X × V) × W) → ℝ≥0∞)
  (normK : SignedMeasure (X × V) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((X × V) × W) → Lp ℝ 2 (μX.prod μV))
  (αClass : (A : ProbabilityMeasure ((X × V) × W)) → ProbabilityMeasure (X × V) → PopulationL2 A)
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- Assume [anchor admissibility](hyp:hAnchor), [the training and target direction-norm axioms](hyp:hNormG,hNormK),
[the training and target norm-modulation inequalities](hyp:hModG,hModK),
[the positive lower and upper anchor density bounds](hyp:hDensity),
[convexity and integrability of the slice class](hyp:hConvex),
[nuisance version agreement for every admissible presentation](hyp:hOwner),
[the finite feasible direction tuple](hyp:hDirs), [both original nuisance invariances](hyp:hInv),
[both centered-modulation feasibility rectangles](hyp:hRect), [both nonzero mixed target curvatures](hyp:hCurv),
[the feasible direction with nonzero first target derivative](hyp:hParam),
[centered modulation feasibility at the fixed radius](hyp:hMod), [a positive regularity radius](hyp:hr),
[a nonnegative first-derivative coefficient](hyp:hL₁), [twice differentiable nuisances](hyp:hC2),
[uniform nuisance derivative bounds](hyp:hBounds), [admissible neighborhood constants](hyp:hNeighborhood),
[the nuisance Taylor remainder bound](hyp:hTaylor), [the first-derivative change bound](hyp:hChange),
and [the target Hessian magnitude and variation bounds](hyp:hHessian).
Then [one positive radius below the original caps preserves the same direction tuple and all
time-dependent regularity bounds, and guarantees regression invariance for every bounded measurable
bump, at every time for a zero bump and up to the radius divided by the supremum magnitude for a
nonzero centered bump](goal). -/
theorem CorBumpInvarianceSelectedRadiusRaw
    (hAnchor : Assumptions.AdmissiblePresentation μX μV μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : PopulationNuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
    (hRect : Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ ct)
    (hCurv : Assumptions.MixedCurvatureNonzero μX μV μW P Q χ d₀ d₁ e₀ e₁)
    (hParam : Assumptions.ParametricDirectionAt μX μV μW model P Q p q normG normK χ dc)
    (hMod : ModulationAtRadius μX μV μW model P Q d₀ rmod)
    (hr : 0 < r) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μX μV μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μX μV μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hNeighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hChange : Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
      normG normK r ct valueγ valueα L₁)
    (hHessian : Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
      normG normK χ r ct Lχ₂ Lχ₃) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ b ∧
      PopulationLawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      PopulationMainDirectionsWithRaw μX μV μW M model P Q p q (p P) (q Q)
        normG normK χ γClass αClass false false ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P)  := by
  exact PopulationRawRadius.same_direction_bump_safe_witness_raw
    (μX := μX) (μV := μV) (μW := μW) (M := M) (p := p) (q := q)
    (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (χ := χ)
    (d₀ := d₀) (d₁ := d₁) (e₀ := e₀) (e₁ := e₁) (dc := dc)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (rmod := rmod) (modulated := false) (quadratic := false)
    hAnchor hNormG hNormK hModG hModK hDensity hConvex hOwner
    hDirs hInv hRect hCurv hParam (by intro h; cases h) (by intro h; cases h)
    hMod hr hL₁ hC2 hBounds hNeighborhood hTaylor hChange hHessian

end Port2

end Papers.GeneralFunctional.PopulationRawRadius
