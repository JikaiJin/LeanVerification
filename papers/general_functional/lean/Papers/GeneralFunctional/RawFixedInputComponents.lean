module
public import Papers.GeneralFunctional.LinearRatioRegularityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawFixedInputComponents

/-- [Retains the joint raw direction and zeroes the second raw function solely for pure analytic transport](goal). -/
def jointProjection {Z W : Type*} : RawDirection Z W →ₗ[ℝ] RawDirection Z W where
  toFun d := (d.1,0)
  map_add' := by
    intro d e
    apply Prod.ext
    · rfl
    · simp
  map_smul' := by
    intro a d
    apply Prod.ext
    · rfl
    · simp

/-- For [the function `η` with input and output type `(Z × W → ℝ) → (Z → ℝ) → Z → ℝ`](hyp:η); [the function `b` with input and output type `Z → ℝ`](hyp:b); [the function `p` with input and output type `Z × W → ℝ`](hyp:p); [the function `_q` with input and output type `Z → ℝ`](hyp:_q), [Freezes the second raw-function argument at a known coefficient function;this does not replace any probability law or model coupling](goal). -/
def fixedSecondInput {Z W : Type*}
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (_q : Z → ℝ) : Z → ℝ := η p b

/-- [The frozen-input affine curve is exactly the original pure operator curve at the fixed base and projected direction](goal). -/
lemma fixed_affine_curve {Z W : Type*}
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) (t : ℝ) :
    fixedSecondInput η b (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)=
      η (Definitions.affineDensity p (jointProjection d).1 t) (Definitions.affineDensity b (jointProjection d).2 t) := by
  change η (Definitions.affineDensity p d.1 t) b=η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity b 0 t)
  congr 1
  funext z
  simp [Definitions.affineDensity]

/-- [Exact two-parameter curve equality retains the full real parameter domain without shrinking any feasible rectangle](goal). -/
lemma fixed_two_parameter_curve {Z W : Type*}
    (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W) (s t : ℝ) :
    fixedSecondInput η b (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)=
      η (Definitions.twoParameterDensity p (jointProjection d).1 (jointProjection e).1 s t)
        (Definitions.twoParameterDensity b (jointProjection d).2 (jointProjection e).2 s t) := by
  change η (Definitions.twoParameterDensity p d.1 e.1 s t) b=
    η (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity b 0 0 s t)
  congr 1
  funext z
  simp [Definitions.twoParameterDensity]

/-- [Identifies the actual L2 first derivative of the frozen raw operator with the original first derivative at the projected direction](goal). -/
lemma fixed_nuisance_first {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) :
    nuisanceFirst μ (fixedSecondInput η b) p q d=nuisanceFirst μ η p b (jointProjection d) := by
  unfold nuisanceFirst
  simp_rw [fixed_affine_curve]

/-- [Identifies the complete bumped-base first-derivative family before taking its mixed derivative](goal). -/
lemma fixed_nuisance_first_path {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W) (s : ℝ) :
    nuisanceFirst μ (fixedSecondInput η b) (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e=
      nuisanceFirst μ η (Definitions.affineDensity p (jointProjection d).1 s)
        (Definitions.affineDensity b (jointProjection d).2 s) (jointProjection e) := by
  rw [fixed_nuisance_first]
  change nuisanceFirst μ η (Definitions.affineDensity p d.1 s) b (jointProjection e)=
    nuisanceFirst μ η (Definitions.affineDensity p d.1 s) (Definitions.affineDensity b 0 s) (jointProjection e)
  congr 1
  funext z
  simp [Definitions.affineDensity]

/-- [Identifies the actual mixed L2 derivative of the frozen operator with both original directions projected linearly](goal). -/
lemma fixed_nuisance_second {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W) :
    nuisanceSecond μ (fixedSecondInput η b) p q d e=nuisanceSecond μ η p b (jointProjection d) (jointProjection e) := by
  unfold nuisanceSecond
  simp_rw [fixed_nuisance_first_path]

/-- Assume [the quantified membership requirements `∀ x ∈ S, L x ∈ T`](hyp:hMap); [linearity restricted to the indicated function domain (`LinearOnDomain T f`)](hyp:hLin). Then [Conditional linearity pulls back along a linear map without requiring domain closure or map injectivity](goal).

In notation: `LinearOnDomain S fun x => f (L x)`. -/
lemma linear_on_precomp {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (L : E →ₗ[ℝ] F) (S : Set E) (T : Set F) (f : F → G)
    (hMap : ∀ x ∈ S,L x ∈ T) (hLin : LinearOnDomain T f) :
    LinearOnDomain S (fun x => f (L x)) := by
  constructor
  · intro x hx y hy hxy
    dsimp only
    rw [L.map_add]
    apply hLin.1 (L x) (hMap x hx) (L y) (hMap y hy)
    rw [← L.map_add]
    exact hMap (x+y) hxy
  · intro a x hx hax
    dsimp only
    rw [L.map_smul]
    apply hLin.2 a (L x) (hMap x hx)
    rw [← L.map_smul]
    exact hMap (a • x) hax

/-- Assume [the source nuisance being L2 at the base and on positive local direction neighborhoods and mixed rectangles, with genuine first and mixed L2 derivatives and the corresponding linearity rules on the projected direction domain](hyp:hSource). Then [The COMPLETE original raw C2 predicate transports through a frozen second raw input,with the actual derivative operators and arbitrary original direction relation retained](goal). -/
lemma fixed_input_raw_C2 {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ) (b : Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (S : Set (RawDirection Z W))
    (rel : RawDirection Z W → RawDirection Z W → Prop)
    (hSource : RawC2At μ η p b ((jointProjection : RawDirection Z W →ₗ[ℝ] RawDirection Z W) '' S) (fun _ _ => True)) :
    RawC2At μ (fixedSecondInput η b) p q S rel := by
  obtain ⟨hBase,hOne,hTwo,hFirst,hRight,hLeft⟩ := hSource
  refine ⟨hBase,?_,?_,?_,?_,?_⟩
  · intro d hd
    simpa only [fixed_affine_curve,fixed_nuisance_first] using hOne (jointProjection d) ⟨d,hd,rfl⟩
  · intro d hd e he _hRel
    simpa only [fixed_two_parameter_curve,fixed_nuisance_first_path,fixed_nuisance_second] using
      hTwo (jointProjection d) ⟨d,hd,rfl⟩ (jointProjection e) ⟨e,he,rfl⟩ trivial
  · have hLin := linear_on_precomp jointProjection S (jointProjection '' S)
      (fun d => nuisanceFirst μ η p b d) (fun d hd => ⟨d,hd,rfl⟩) hFirst
    simpa only [fixed_nuisance_first] using hLin
  · intro d hd
    have hLin := linear_on_precomp jointProjection {e | e ∈ S ∧ rel d e} {e | e ∈ jointProjection '' S ∧ True}
      (fun e => nuisanceSecond μ η p b (jointProjection d) e)
      (fun e he => ⟨⟨e,he.1,rfl⟩,trivial⟩) (hRight (jointProjection d) ⟨d,hd,rfl⟩)
    simpa only [fixed_nuisance_second] using hLin
  · intro e he
    have hLin := linear_on_precomp jointProjection {d | d ∈ S ∧ rel d e} {d | d ∈ jointProjection '' S ∧ True}
      (fun d => nuisanceSecond μ η p b d (jointProjection e))
      (fun d hd => ⟨⟨d,hd.1,rfl⟩,trivial⟩) (hLeft (jointProjection e) ⟨e,he,rfl⟩)
    simpa only [fixed_nuisance_second] using hLin

/-- Assume [positivity `0 < b₀`](hyp:hb₀), and [positivity `0 < R₀`](hyp:hR₀), and [measurability of `b`](hyp:hb), and [measurability of `(D p)`](hyp:hm), and [the almost-everywhere bounds `∀ᵐ z ∂μ,b₀ ≤ D p z ∧ |b z| ≤ R₀ ∧ |D p z| ≤ R₀`](hyp:hBase), and [the quantified bounds and implications `∀ d ∈ S,∃ R : ℝ,0 < R ∧ Measurable (D d.1) ∧ ∀ᵐ z ∂μ,|D d.1 z| ≤ R`](hyp:hS). Then [Primitive measurable AE coefficient bounds prove the COMPLETE original raw C2 predicate for a fixed signed numerator over a linear joint denominator,without any probability law for the fixed function](goal).

The conclusion in notation is `RawC2At μ (fun p _q z => b z / D p z) p q S rel`. -/
lemma constant_numerator_raw_C2 {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ]
    (D : (Z × W → ℝ) →ₗ[ℝ] (Z → ℝ))
    (b : Z → ℝ) (p : Z × W → ℝ) (q : Z → ℝ) (b₀ R₀ : ℝ)
    (hb₀ : 0 < b₀) (hR₀ : 0 < R₀) (hb : Measurable b) (hm : Measurable (D p))
    (hBase : ∀ᵐ z ∂μ,b₀ ≤ D p z ∧ |b z| ≤ R₀ ∧ |D p z| ≤ R₀)
    (S : Set (RawDirection Z W))
    (hS : ∀ d ∈ S,∃ R : ℝ,0 < R ∧ Measurable (D d.1) ∧ ∀ᵐ z ∂μ,|D d.1 z| ≤ R)
    (rel : RawDirection Z W → RawDirection Z W → Prop) :
    RawC2At μ (fun p (_q : Z → ℝ) z => b z/D p z) p q S rel := by
  let A : RawDirection Z W →ₗ[ℝ] (Z → ℝ) := LinearMap.snd ℝ (Z × W → ℝ) (Z → ℝ)
  let B : RawDirection Z W →ₗ[ℝ] (Z → ℝ) := D.comp (LinearMap.fst ℝ (Z × W → ℝ) (Z → ℝ))
  change RawC2At μ (fixedSecondInput (LinearRatioRegularityComponents.ratioValue A B) b) p q S rel
  apply fixed_input_raw_C2 μ (LinearRatioRegularityComponents.ratioValue A B) b p q S rel
  apply LinearRatioRegularityComponents.raw_ratio_C2 μ A B p b b₀ R₀ hb₀ hR₀ hb hm hBase
    (jointProjection '' S) ?_ (fun _ _ => True)
  intro d hd
  obtain ⟨e,he,rfl⟩ := hd
  obtain ⟨R,hR,hMeas,hBound⟩ := hS e he
  refine ⟨R,hR,?_,hMeas,?_⟩
  · change Measurable (0 : Z → ℝ)
    exact measurable_const
  · filter_upwards [hBound] with z hz
    change |(0 : ℝ)| ≤ R ∧ |D e.1 z| ≤ R
    exact ⟨by simpa only [abs_zero] using hR.le,hz⟩

end Papers.GeneralFunctional.RawFixedInputComponents
