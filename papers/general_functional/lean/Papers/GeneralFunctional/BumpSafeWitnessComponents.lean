module
public import Papers.GeneralFunctional.BumpCommonRadiusComponents
public import Papers.GeneralFunctional.MainRateComponents

/-!
Saved selected-radius invariance API and its closed proof; the full-law source frontend is in
SourceLawRadius.
-/

public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.BumpSafeWitnessComponents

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
  (αClass : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Lp ℝ 2 (μX.prod μV))
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ) (modulated quadratic : Bool)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- [One positive radius chosen before all multipliers retains the same five directions, both law-class invariances, both feasibility rectangles, all curvature and parametric properties, and every regularity bound involving the path parameter cap](goal). Assume [anchor admissibility](hyp:hAnchor), [the full training direction-norm certificate](hyp:hNormG) and [the full target direction-norm certificate](hyp:hNormK). Assume [the training norm-modulation inequality](hyp:hModG), [the target norm-modulation inequality](hyp:hModK) and [the standing positive anchor density bounds](hyp:hDensity). Assume [convexity and integrability of the slice class](hyp:hConvex), [all-presentation ownership of the nuisance classes](hyp:hOwner) and [the same finite feasible direction tuple](hyp:hDirs). Assume [both original law-class nuisance invariance conditions](hyp:hInv), [both centered-modulation feasibility rectangles](hyp:hRect) and [both nonzero mixed target curvatures](hyp:hCurv). Assume [the feasible nonzero parametric direction](hyp:hParam), [the required modulation conditions for all five directions](hyp:hMainMod) and [the requested nonzero diagonal target curvature](hyp:hPure). Assume [centered modulation feasibility at the fixed radius](hyp:hMod), [a positive regularity radius](hyp:hr) and [a nonnegative first-derivative coefficient](hyp:hL₁). Assume [both local L2 nuisance differentiability conditions](hyp:hC2), [both uniform nuisance derivative bounds](hyp:hBounds) and [the positive regularity constants](hyp:hNeighborhood). Assume [the original nuisance Taylor remainder bound](hyp:hTaylor), [the original first derivative-change bound](hyp:hChange) and [both original target Hessian bounds](hyp:hHessian). -/
lemma same_direction_bump_safe_witness
    (hAnchor : Assumptions.AdmissiblePresentation μX μV μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : Assumptions.BkOwner1 μX μV μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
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
      LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      Assumptions.MainDirectionsWithLaw μX μV μW M model P Q p q (p P) (q Q)
        normG normK χ γClass αClass modulated quadratic ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) := by
  have hD₀ := hDirs.2 d₀ (by simp)
  obtain ⟨b,hb,hbct,hbm,hBump⟩ := BumpCommonRadiusComponents.source_arbitrary_bump_common_radius
    (μ₁ := μX) (μ₂ := μV) (μW := μW) (M := M) (p := p) (q := q)
    (coupling := coupling) (P := P) (Q := Q) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (d := d₀) (r := r) (ct := ct)
    (L₁ := L₁) (L₂ := L₂) (b₀ := b₀) (b₁ := b₁) (rmod := rmod)
    hAnchor hNormG hNormK hModG hModK hDensity hConvex hOwner
    hD₀.1 hD₀.2 hMod hr hDirs.1 hL₁ hC2 hBounds (fun t ht => (hInv t ht).1)
  have hDb : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ b :=
    ⟨hb,hDirs.2⟩
  have hIb : LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b :=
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

end Papers.GeneralFunctional.BumpSafeWitnessComponents

namespace Papers.GeneralFunctional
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
  (αClass : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Lp ℝ 2 (μX.prod μV))
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- [The selected-radius L2 corollary holds with one positive radius chosen before every multiplier, while the same direction tuple and regularity constants remain valid](goal). Assume [anchor admissibility](hyp:hAnchor), [the full training direction-norm certificate](hyp:hNormG) and [the full target direction-norm certificate](hyp:hNormK). Assume [the training norm-modulation inequality](hyp:hModG), [the target norm-modulation inequality](hyp:hModK) and [the standing positive anchor density bounds](hyp:hDensity). Assume [convexity and integrability of the slice class](hyp:hConvex), [all-presentation ownership of the nuisance classes](hyp:hOwner) and [the same finite feasible direction tuple](hyp:hDirs). Assume [both original law-class nuisance invariance conditions](hyp:hInv), [both centered-modulation feasibility rectangles](hyp:hRect) and [both nonzero mixed target curvatures](hyp:hCurv). Assume [the feasible nonzero parametric direction](hyp:hParam), [centered modulation feasibility at the fixed radius](hyp:hMod) and [a positive regularity radius](hyp:hr). Assume [a nonnegative first-derivative coefficient](hyp:hL₁), [both local L2 nuisance differentiability conditions](hyp:hC2) and [both uniform nuisance derivative bounds](hyp:hBounds). Assume [the positive regularity constants](hyp:hNeighborhood), [the original nuisance Taylor remainder bound](hyp:hTaylor) and [the original first derivative-change bound](hyp:hChange). Assume [both original target Hessian bounds](hyp:hHessian). -/
-- Saved legacy API; its statement and proof remain available for interface comparison.
-- keep: Previously verified selected-radius L2 corollary endpoint retained for its
-- public API and saved audit reproducibility.
theorem CorBumpInvarianceSelectedRadius
    (hAnchor : Assumptions.AdmissiblePresentation μX μV μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μX.prod μV).prod μW) normG)
    (hNormK : IsDirectionNorm (μX.prod μV) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μX.prod μV).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μX.prod μV) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μX.prod μV).prod μW) (μX.prod μV)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μV μW M)
    (hOwner : Assumptions.BkOwner1 μX μV μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hDirs : Assumptions.MainDirectionsAt μX μV μW model P Q p q normG normK d₀ d₁ e₀ e₁ ct)
    (hInv : LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ ct)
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
      LawInvariantComponents.LawInvariantDirections μX μV μW P Q γClass αClass d₀ e₀ b ∧
      Assumptions.TwoStepFeasibility μX μV μW M model P Q (p P) (q Q) d₀ d₁ e₀ e₁ b ∧
      Assumptions.RegularityNeighborhood r b L₁ L₂ Lχ₂ Lχ₃ ∧
      Assumptions.NuisanceTaylorRemainders μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₂ ∧
      Assumptions.FirstDerivativeChanges μX μV μW M model P (p P) (q Q)
        normG normK r b valueγ valueα L₁ ∧
      Assumptions.TargetHessianBounds μX μV μW M model (p P) (q Q)
        normG normK χ r b Lχ₂ Lχ₃ ∧
      Assumptions.MainDirectionsWithLaw μX μV μW M model P Q p q (p P) (q Q)
        normG normK χ γClass αClass false false ∧
      ∀ ψ : X → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μX μV μW (modulateRaw ψ d₀) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μX.prod μV).prod μW).withDensityᵥ (modulateRaw ψ d₀).1) s) = γClass P)  := by
  exact BumpSafeWitnessComponents.same_direction_bump_safe_witness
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
end Papers.GeneralFunctional
