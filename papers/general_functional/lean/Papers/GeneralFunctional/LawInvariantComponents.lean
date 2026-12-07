module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEInvariantComponents
public import Papers.GeneralFunctional.AEModel

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.LawInvariantComponents
open MeasureTheory Filter
open scoped ENNReal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)

/-- For the [first covariate reference](hyp:μ₁), [second covariate reference](hyp:μ₂), and [outcome reference](hyp:μW), fix [training](hyp:Phat) and [target](hyp:Qhat) anchor laws and their [gamma](hyp:γClass) and [alpha](hyp:αClass) statistical L2 class maps. [This invariance condition](goal) requires every real time of absolute value at most the [common radius](hyp:ct) to preserve gamma along the [first direction](hyp:d₀) and alpha along the [second direction](hyp:e₀), using the actual signed probability-law paths. Equality concerns L2 classes; no equality of arbitrary selected function values at every covariate is required. -/
def LawInvariantDirections : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    γClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t) = γClass Phat ∧
    αClass (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e₀.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e₀.2) t) = αClass Phat Qhat

/-- With first (μ₁) and second (μ₂) covariate references and an outcome reference (μW), consider a slice class (M), a coupled law model (model), training (Phat) and target (Qhat) anchors, training (p) and target (q) density selectors, and supplied training (phat) and target (qhat) anchor presentations. The [shared feasible finite-direction certificate](hyp:hDirs), measured by the prescribed training (normG) and target (normK) size functions, and the [centered-modulation rectangle condition](hyp:hRect) imply [both original unmodulated rectangles](goal). They use the same first training pair direction (d₀), second training pair direction (d₁), first alpha pair direction (e₀), and second alpha pair direction (e₁), throughout the entire common radius (ct). The constant-one modulation supplies the rectangles, including their endpoints, without changing any direction or radius. -/
lemma original_rectangles
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK
      d₀ d₁ e₀ e₁ ct)
    (hRect : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat
      d₀ d₁ e₀ e₁ ct) :
    PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ ct ct ∧
    PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat e₀ e₁ ct ct := by
  have hCenter (d : RawDirection (Z₁ × Z₂) W)
      (hd : d ∈ ({d₀, d₁, e₀, e₁} : Set (RawDirection (Z₁ × Z₂) W))) :
      RawCentered μ₁ μ₂ μW (modulateRaw (fun _ => 1) d) := by
    have h := (hDirs.2 d hd).2.density
    simpa only [RawCentered, modulateRaw, one_mul] using And.intro h.1 h.2.1
  have h := hRect (fun _ => 1) measurable_const (by intro x; norm_num)
  have hg := h.1 (hCenter d₀ (by simp)) (hCenter d₁ (by simp))
  have he := h.2 (hCenter e₀ (by simp)) (hCenter e₁ (by simp))
  simpa only [modulateRaw, one_mul, Prod.eta] using And.intro hg he

/-- For first (μ₁) and second (μ₂) covariate references and an outcome reference (μW), fix a slice class (M), law model (model), training (Phat) and target (Qhat) anchor laws, their supplied training (phat) and target (qhat) presentations, and first (d₀) and second (d₁) raw directions. Given the [presented rectangle](hyp:hRect) with the same radius on both axes (ct), any [time](hyp:t) satisfying the [closed interval bound](hyp:ht) yields [admissible actual first-axis laws with their literal affine presentations](goal). Both endpoint times are included; the second coordinate is set to zero in the supplied rectangle. -/
lemma first_axis_admissible
    (hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ ct ct)
    (t : ℝ) (ht : |t| ≤ ct) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ d₀.2) t)
      (Definitions.affineDensity phat d₀.1 t) (Definitions.affineDensity qhat d₀.2 t) := by
  have h := Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat
    phat qhat d₀ d₁ ct ct t 0 hRect ht (by simpa using (abs_nonneg t).trans ht)
  have hp : Definitions.twoParameterDensity phat d₀.1 d₁.1 t 0 =
      Definitions.affineDensity phat d₀.1 t := by
    funext x
    simp [Definitions.twoParameterDensity, Definitions.affineDensity]
  have hq : Definitions.twoParameterDensity qhat d₀.2 d₁.2 t 0 =
      Definitions.affineDensity qhat d₀.2 t := by
    funext x
    simp [Definitions.twoParameterDensity, Definitions.affineDensity]
  rw [hp, hq] at h
  simpa only [signedTwoParameterLaw, Case1GapComponents.signedPathLaw_time_zero] using h

/-- Under a [reference measure](hyp:μ), let [the first](hyp:u) and [second](hyp:v) L2 classes have supplied function versions [f](hyp:f) and [g](hyp:g), with their respective [first](hyp:hf) and [second](hyp:hg) version certificates. [Equality of the classes is equivalent to almost-everywhere equality of the functions](goal). The certificates supply membership in L2 and identify each function with its own class; the equivalence does not identify arbitrary representatives pointwise. -/
lemma selected_class_eq_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u v : Lp ℝ 2 μ) (f g : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ u f)
    (hg : Assumptions.IsSelectedL2Version μ v g) :
    u = v ↔ f =ᵐ[μ] g := by
  obtain ⟨_, hf, hfu⟩ := hf
  obtain ⟨_, hg, hgv⟩ := hg
  rw [← hfu, ← hgv]
  exact hf.toLp_eq_toLp_iff hg

/-- For first (μ₁) and second (μ₂) covariate references and an outcome reference (μW), fix the slice class (M), law model (model), training (Phat) and target (Qhat) anchors, training (p) and target (q) density selectors, and supplied training (phat) and target (qhat) anchor presentations. The [anchor admissibility](hyp:hAnchor), [owner version certificate](hyp:hOwner), [shared feasible-direction data](hyp:hDirs), and [two-step rectangle condition](hyp:hRect) establish [equivalence of law-class invariance and fixed-time raw almost-everywhere invariance](goal). The comparison connects the statistical classes γClass and αClass with slice classes Γγ and Γα and raw value maps valueγ and valueα. It retains the prescribed training and target size functions normG and normK and the same four directions d₀, d₁, e₀ and e₁. The equivalence holds on the complete common closed interval (ct), including its endpoints, with an almost-everywhere equality at each fixed time. -/
lemma law_invariance_iff_raw_ae
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat phat qhat)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK
      d₀ d₁ e₀ e₁ ct)
    (hRect : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat
      d₀ d₁ e₀ e₁ ct) :
    LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct ↔
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat
        valueγ valueα d₀ e₀ ct := by
  have hRects := original_rectangles μ₁ μ₂ μW M model Phat Qhat p q phat qhat
    normG normK d₀ d₁ e₀ e₁ ct hDirs hRect
  have hAdG := first_axis_admissible μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ ct hRects.1
  have hAdE := first_axis_admissible μ₁ μ₂ μW M model Phat Qhat phat qhat e₀ e₁ ct hRects.2
  have hBase := hOwner Phat Qhat phat qhat hAnchor
  constructor
  · intro hLaw t ht
    have hG := hOwner _ _ _ _ (hAdG t ht)
    have hE := hOwner _ _ _ _ (hAdE t ht)
    exact ⟨(selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hG.1 hBase.1).mp (hLaw t ht).1,
      (selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hE.2.1 hBase.2.1).mp (hLaw t ht).2⟩
  · intro hAE t ht
    have hG := hOwner _ _ _ _ (hAdG t ht)
    have hE := hOwner _ _ _ _ (hAdE t ht)
    exact ⟨(selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hG.1 hBase.1).mpr (hAE t ht).1,
      (selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hE.2.1 hBase.2.1).mpr (hAE t ht).2⟩

end Papers.GeneralFunctional.LawInvariantComponents


namespace Papers.GeneralFunctional.Assumptions
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  -- @realizes G_0(signed training measure of d0 via directionMeasures)
  -- @realizes K_0(signed target measure of d0 via directionMeasures)
  -- @realizes G_1(signed training measure of d1 via directionMeasures)
  -- @realizes K_1(signed target measure of d1 via directionMeasures)
  -- @realizes H_0(signed training measure of e0 via directionMeasures)
  -- @realizes L_0(signed target measure of e0 via directionMeasures)
  -- @realizes H_1(signed training measure of e1 via directionMeasures)
  -- @realizes L_1(signed target companion of e1)
  -- @realizes G_{\mathrm{LC}}(signed training measure of dc via directionMeasures)
  -- @realizes K_{\mathrm{LC}}(signed target measure of dc via directionMeasures)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ)


variable
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
/-- For [first](hyp:μ₁) and [second](hyp:μ₂) covariate references and an [outcome reference](hyp:μW), specify a [slice class](hyp:M), [coupled law model](hyp:model), [training](hyp:Phat) and [target](hyp:Qhat) anchors, [training](hyp:p) and [target](hyp:q) density selectors, supplied [training](hyp:phat) and [target](hyp:qhat) presentations, and [training](hyp:normG) and [target](hyp:normK) direction sizes. [This shared-witness condition](goal) selects five raw directions and one positive radius. Four directions have finite size and feasible paths, and their two centered-modulation rectangles share that radius. Their designated paths preserve the [gamma](hyp:γClass) and [alpha](hyp:αClass) statistical L2 classes, and the [actual target](hyp:χ) has nonzero mixed curvature for both direction pairs. The fifth direction is feasible, has finite size and gives a nonzero first derivative of the same target. The [modulation flag](hyp:modulated), when true, also requires closure of the same five directions under bounded centered modulation; the [quadratic flag](hyp:quadratic), when true, requires nonzero diagonal target curvature in the alpha-invariant direction. No risk or rate conclusion is part of this condition. -/
def MainDirectionsWithLaw (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ctMain : ℝ),
    MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ctMain ∧
    LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ctMain ∧
    TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctMain ∧
    MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)



variable
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)

/-- Use reference measures μ₁, μ₂ and μW, a slice class M, a law model model, and training and target anchors Phat and Qhat. Fix density selectors p and q, supplied anchor presentations phat and qhat, and training and target direction sizes normG and normK. Under [anchor admissibility](hyp:hAnchor) and the [owner version certificate](hyp:hOwner), [the complete shared-direction conditions with law-class invariance and raw almost-everywhere invariance are equivalent](goal). They retain the same five witnesses, common radius, target functional (χ), [modulation](hyp:modulated) and [quadratic](hyp:quadratic) flags, and all other feasibility and curvature clauses. The owner certificate connects the gamma (γClass) and alpha (αClass) statistical classes to the gamma (Γγ) and alpha (Γα) slice classes and the gamma (valueγ) and alpha (valueα) raw value maps throughout those admissible paths. -/
lemma law_main_directions_iff_ae (modulated quadratic : Bool)
    (hAnchor : AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat phat qhat)
    (hOwner : BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q) :
    MainDirectionsWithLaw μ₁ μ₂ μW M model Phat Qhat p q phat qhat
      normG normK χ γClass αClass modulated quadratic ↔
    MainDirectionsWithAE μ₁ μ₂ μW M model Phat Qhat p q phat qhat
      normG normK χ valueγ valueα modulated quadratic := by
  constructor
  · rintro ⟨d₀,d₁,e₀,e₁,dc,ctMain,hd,hi,hr,hc,hp,hm,hq⟩
    refine ⟨d₀,d₁,e₀,e₁,dc,ctMain,hd,?_,hr,hc,hp,hm,hq⟩
    exact (LawInvariantComponents.law_invariance_iff_raw_ae
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
      («model» := model) (Phat := Phat) (Qhat := Qhat) (p := p)
      (q := q) (phat := phat) (qhat := qhat) (normG := normG)
      (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ)
      (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (d₀ := d₀)
      (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
      (ct := ctMain) hAnchor hOwner hd hr).mp hi
  · rintro ⟨d₀,d₁,e₀,e₁,dc,ctMain,hd,hi,hr,hc,hp,hm,hq⟩
    refine ⟨d₀,d₁,e₀,e₁,dc,ctMain,hd,?_,hr,hc,hp,hm,hq⟩
    exact (LawInvariantComponents.law_invariance_iff_raw_ae
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
      («model» := model) (Phat := Phat) (Qhat := Qhat) (p := p)
      (q := q) (phat := phat) (qhat := qhat) (normG := normG)
      (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ)
      (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (d₀ := d₀)
      (d₁ := d₁) (e₀ := e₀) (e₁ := e₁)
      (ct := ctMain) hAnchor hOwner hd hr).mpr hi

end Papers.GeneralFunctional.Assumptions

