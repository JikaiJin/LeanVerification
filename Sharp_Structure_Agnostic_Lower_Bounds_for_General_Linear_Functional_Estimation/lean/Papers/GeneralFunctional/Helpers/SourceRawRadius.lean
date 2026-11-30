module

public import Papers.GeneralFunctional.BumpSafeWitnessComponents
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions

/-! The selected common-radius proof needs only law-indexed L2 version agreements. -/

public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourceRawRadius
open BumpCommonRadiusComponents BumpSafeWitnessComponents

section Port0

open MeasureTheory Filter
open scoped ENNReal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (d : RawDirection (Z₁ × Z₂) W) (r ct L₁ L₂ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling

/-- Assume [an admissible anchor presentation](hyp:hAnchor), [the training gauge satisfies the direction-norm axioms](hyp:hNormG), [the target gauge satisfies those axioms](hyp:hNormK), [the training gauge obeys the bounded-modulation inequality](hyp:hModG), [the target gauge obeys that inequality](hyp:hModK), [positive lower and finite upper anchor-density bounds](hyp:hDensity), [convex integrable slices](hyp:hConvex), [pointwise nuisance versions valid on every admissible presentation](hyp:hOwner), and [a finite raw direction](hyp:hd).
Suppose [the original joint perturbation is feasible](hyp:hJoint), [centered modulations are feasible at the fixed radius](hyp:hMod), [the regularity radius is positive](hyp:hr), [the invariance time cap is positive](hyp:hct), [the first derivative bound is nonnegative](hyp:hL₁), [the nuisances are twice L2 differentiable](hyp:hC2) with [uniform derivative bounds](hyp:hBounds), and [the regression class is invariant along the original interval](hyp:hInv).
Then [there exists a positive radius no larger than the time and modulation caps such that every bounded measurable multiplier preserves the regression class: the zero multiplier does so at all times, and every nonzero centered modulation does so on the interval scaled by the reciprocal of its supremum norm](goal). -/
lemma source_arbitrary_bump_common_radius_raw
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      P Q (p P) (q Q) b₀ b₁)
    (hConvex : Assumptions.SliceClassConvex μ₂ μW M)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2))
    (hMod : ModulationAtRadius μ₁ μ₂ μW model P Q d rmod)
    (hr : 0 < r) (hct : 0 < ct) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hInv : ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γClass P) :
    ∃ b : ℝ, 0 < b ∧ b ≤ ct ∧ b ≤ rmod ∧
      ∀ ψ : Z₁ → ℝ, Assumptions.BumpInvariantFunction ψ →
        ((∀ x, ψ x = 0) → ∀ s : ℝ,
          γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) ∧
        ((∃ x, ψ x ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d) →
          ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun x => |ψ x|)))⁻¹ * min b rmod →
            γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s) = γClass P) := by
  have hRef := BumpReferenceComponents.anchor_reference_data (μ₁.prod μ₂) μW P Q
    (p P) (q Q) b₀ b₁ hDensity
  let : IsFiniteMeasure (μ₁.prod μ₂) := hRef.1
  have hBump : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d rmod := ⟨hJoint,hMod,hd.2.1,hd.2.2.2.1⟩
  obtain ⟨p0,q0,e,hCompat⟩ := BumpPresentationComponents.Full.full_compatible_presentations
    μ₁ μ₂ μW M hConvex.1 p q coupling P Q d hd.1 hd.2.2.1 hd.2.1 hd.2.2.2.1 hAnchor rmod hBump
  let N := rawDirectionNorm μ₁ μ₂ μW normG normK d+1
  have hBudget := ParametricPathComponents.finite_norm_density_bound ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK hNormG hNormK d hd
  have hN : 0 ≤ N := by dsimp only [N,rawDirectionNorm]; positivity
  have hVersionΓ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass U) (rawGamma valueγ f g) :=
    fun U V f g hAd => (hOwner U V f g hAd).1
  have hVersionΑ : ∀ U V f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model U V f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass U V) (rawAlpha valueα f g) :=
    fun U V f g hAd => (hOwner U V f g hAd).2.1
  exact arbitrary_bump_common_radius μ₁ μ₂ μW M model P Q p q (p P) p0 (q Q) q0
    normG normK d e rmod r L₁ L₂ valueγ valueα γClass αClass
    hVersionΓ hVersionΑ hModG hModK hBump hCompat hd hC2 hBounds hRef.2 hL₁ N hN
    hBudget.2.1 hBudget.2.2 hr ct hct hInv

end Port0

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
  (αClass : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Lp ℝ 2 (μX.prod μV))
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ) (modulated quadratic : Bool)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- Assume [anchor admissibility](hyp:hAnchor), [the training and target direction-norm axioms](hyp:hNormG,hNormK), [both norm-modulation inequalities](hyp:hModG,hModK), [positive lower and finite upper anchor-density bounds](hyp:hDensity), [convex integrable slices](hyp:hConvex), and [pointwise nuisance versions valid on every admissible presentation](hyp:hOwner).
Suppose [the five directions are finite and feasible](hyp:hDirs), [the two nuisance-class invariances hold](hyp:hInv), [both centered-modulation rectangles are feasible](hyp:hRect), [both mixed target curvatures are nonzero](hyp:hCurv), [the parametric direction is feasible with nonzero first derivative](hyp:hParam), [all five directions admit modulation when requested](hyp:hMainMod), and [the diagonal curvature is nonzero when requested](hyp:hPure).
Given [centered modulation feasibility at the fixed radius](hyp:hMod), [a positive regularity radius](hyp:hr), [a nonnegative first derivative bound](hyp:hL₁), [twice L2 differentiability](hyp:hC2), [uniform nuisance derivative bounds](hyp:hBounds), [positive regularity constants](hyp:hNeighborhood), [nuisance Taylor remainder bounds](hyp:hTaylor), [first-derivative change bounds](hyp:hChange), and [target Hessian bounds](hyp:hHessian), [one positive radius no larger than the original time and modulation caps preserves the same directions, nuisance invariances, rectangles, curvature and parametric properties and regularity bounds, while guaranteeing regression invariance for every bounded measurable centered modulation on its inverse-supremum-scaled interval and for the zero multiplier at every time](goal). -/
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
    (hOwner : AENuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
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
  obtain ⟨b,hb,hbct,hbm,hBump⟩ := SourceRawRadius.source_arbitrary_bump_common_radius_raw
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
  (αClass : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → Lp ℝ 2 (μX.prod μV))
  (Γγ : X → (V × W → ℝ) → Lp ℝ 2 μV)
  (Γα : X → (V × W → ℝ) → (V → ℝ) → Lp ℝ 2 μV)
  (valueγ : X → (V × W → ℝ) → V → ℝ)
  (valueα : X → (V × W → ℝ) → (V → ℝ) → V → ℝ)
  (χ : ProbabilityMeasure ((X × V) × W) → ProbabilityMeasure (X × V) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (X × V) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ rmod : ℝ)

local notation "model" => feasibleModel μX μV μW M p q coupling

/-- Assume [anchor admissibility](hyp:hAnchor), [the training and target direction-norm axioms](hyp:hNormG,hNormK), [both norm-modulation inequalities](hyp:hModG,hModK), [positive lower and finite upper anchor-density bounds](hyp:hDensity), [convex integrable slices](hyp:hConvex), and [pointwise nuisance versions valid on every admissible presentation](hyp:hOwner).
With [the finite feasible direction tuple](hyp:hDirs), [both nuisance-class invariances](hyp:hInv), [both centered-modulation feasibility rectangles](hyp:hRect), [nonzero mixed target curvatures](hyp:hCurv), [a feasible parametric direction with nonzero first derivative](hyp:hParam), [centered modulation feasibility at the fixed radius](hyp:hMod), [a positive regularity radius](hyp:hr), [a nonnegative first derivative bound](hyp:hL₁), [twice L2 differentiability](hyp:hC2), [uniform nuisance derivative bounds](hyp:hBounds), [positive regularity constants](hyp:hNeighborhood), [nuisance Taylor remainder bounds](hyp:hTaylor), [first-derivative change bounds](hyp:hChange), and [target Hessian bounds](hyp:hHessian), [there exists a positive radius no larger than the time and modulation caps that preserves the same directions, invariances, rectangles and regularity conditions and guarantees regression invariance for every bounded measurable centered modulation on its inverse-supremum-scaled interval, including invariance at all times for the zero multiplier](goal). -/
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
    (hOwner : AENuisanceVersions.RawOwner μX μV μW M model γClass αClass Γγ Γα valueγ valueα)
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
  exact SourceRawRadius.same_direction_bump_safe_witness_raw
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

end Papers.GeneralFunctional.SourceRawRadius
