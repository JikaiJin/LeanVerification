module

public import Papers.GeneralFunctional.AttOwnerSliceComponents
public import Papers.GeneralFunctional.AteGammaRegularityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LinearRatioRegularityComponents

/-- For [the family of raw direction pairs `A, B`](hyp:A,B), and [the function `p` with type `Z × W → ℝ`](hyp:p), and [the function `q` with type `Z → ℝ`](hyp:q), [Define the raw ratio function by dividing the fixed linear-map numerator A(p,q) by the fixed linear-map denominator B(p,q) at every evaluation point](goal).

Names the raw ratio of two fixed linear maps of the original joint and target density pair. -/
noncomputable def ratioValue {Z W : Type*}
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) : Z → ℝ :=
  fun z => A (p,q) z/B (p,q) z

/-- Assume [the raw direction densities `A B`](hyp:A,B); [the function `p` of type `Z × W → ℝ`](hyp:p); [the function `q` of type `Z → ℝ`](hyp:q); [the raw direction density pair `d`](hyp:d). Then [Names the first rational path coefficient whose agreement with the actual L2 derivative is proved under primitive bounds](goal). -/
noncomputable def ratioFirst {Z W : Type*}
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) : Z → ℝ :=
  fun z => (A d z*B (p,q) z-A (p,q) z*B d z)/(B (p,q) z)^2

/-- For [the linear numerator map `A` and the linear denominator map `B`](hyp:A,B), [the raw training density `p`](hyp:p), [the raw target density `q`](hyp:q), [the training-and-target raw direction pair `d` and the second raw direction pair `e`](hyp:d,e), define [the mixed quotient-rule function with numerator 2 A(p,q) B(d) B(e) − A(d) B(p,q) B(e) − A(e) B(p,q) B(d), divided pointwise by B(p,q) cubed](goal).

Names the mixed rational path coefficient including both numerator cross terms.

Given by: `fun z => (2*A (p,q) z*B d z*B e z-A d z*B (p,q) z*B e z-A e z*B (p,q) z*B d z)/(B (p,q) z)^3`. -/
noncomputable def ratioSecond {Z W : Type*}
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ)) (p : Z × W → ℝ) (q : Z → ℝ)
    (d e : RawDirection Z W) : Z → ℝ :=
  fun z => (2*A (p,q) z*B d z*B e z-A d z*B (p,q) z*B e z-A e z*B (p,q) z*B d z)/(B (p,q) z)^3

/-- [Linearity of the raw numerator and denominator maps identifies their exact affine density path](goal). -/
lemma affine_curve {Z W : Type*} (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) (t : ℝ) :
    ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) =
      (fun z => (A (p,q) z+t*A d z)/(B (p,q) z+t*B d z)) := by
  have hPair : (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) = (p,q)+t • d := rfl
  unfold ratioValue
  rw [hPair,A.map_add,A.map_smul,B.map_add,B.map_smul]
  rfl

/-- [The same raw maps identify the exact two-parameter density path without changing either raw input](goal). -/
lemma two_parameter_curve {Z W : Type*} (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W) (s t : ℝ) :
    ratioValue A B (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) =
      (fun z => (A (p,q) z+s*A d z+t*A e z)/(B (p,q) z+s*B d z+t*B e z)) := by
  have hPair : (Definitions.twoParameterDensity p d.1 e.1 s t,Definitions.twoParameterDensity q d.2 e.2 s t) =
      (p,q)+s • d+t • e := rfl
  unfold ratioValue
  rw [hPair,A.map_add,A.map_add,A.map_smul,A.map_smul,B.map_add,B.map_add,B.map_smul,B.map_smul]
  rfl

/-- Assume [`(A (p,q))` is measurable](hyp:hn); [`(B (p,q))` is measurable](hyp:hm); [`(A d)` is measurable](hyp:ha); [`(B d)` is measurable](hyp:hb); [`b₀` is positive](hyp:hb₀); [`R` is positive](hyp:hR); [for almost every `z ∂μ`, `b₀` is at most `B (p,q) z` and `|A (p,q) z|` is at most `R` and `|B (p,q) z|` is at most `R` and `|A d z|` is at most `R` and `|B d z|` is at most `R`](hyp:hc). Then [Primitive measurable bounded coefficients and a positive denominator lower bound make the first coefficient reference L2](goal). -/
lemma first_memLp {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R) :
    MemLp (ratioFirst A B p q d) 2 μ := by
  apply AteApplicationComponents.ratio_memLp μ _ _ ((ha.mul hm).sub (hn.mul hb)) (hm.pow_const 2)
    (b₀^2) (2*R^2) (by positivity)
  · filter_upwards [hc] with z hz
    exact pow_le_pow_left₀ hb₀.le hz.1 2
  · filter_upwards [hc] with z hz
    exact AteApplicationComponents.ratio_coefficient_bound _ _ _ _ R hR.le hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2

/-- Assume [measurability (`Measurable (A (p, q))`)](hyp:hn); [measurability (`Measurable (B (p, q))`)](hyp:hm); [measurability (`Measurable (A d)`)](hyp:ha); [measurability (`Measurable (B d)`)](hyp:hb); [positivity of `b₀`](hyp:hb₀); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, b₀ ≤ B (p, q) z ∧ |A (p, q) z| ≤ R ∧ |B (p, q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R`](hyp:hc). Then [The exact ratio path has a local L2 neighborhood and its actual L2 derivative is the represented first rational coefficient](goal).

In notation: `(∃ a, 0 < a ∧ ∀ (t : ℝ), |t| < a → MemLp (LinearRatioRegularityComponents.ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ) ∧ HasDerivAt (fun t => presentationL2 μ (LinearRatioRegularityComponents.ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) (presentationL2 μ (LinearRatioRegularityComponents.ratioFirst A B p q d)) 0`. -/
lemma first_regular {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R) :
    (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a → MemLp
      (ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ) ∧
    HasDerivAt (fun t => presentationL2 μ
      (ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 μ (ratioFirst A B p q d)) 0 := by
  have hFn : (fun t => presentationL2 μ
      (ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) =
      (fun t => presentationL2 μ (fun z => (A (p,q) z+t*A d z)/(B (p,q) z+t*B d z))) := by
    funext t
    exact congrArg (presentationL2 μ) (affine_curve A B p q d t)
  constructor
  · obtain ⟨a,ha,hMem⟩ := AteApplicationComponents.affine_ratio_local_memLp μ _ _ _ _ hn hm ha hb b₀ R hb₀ hR hc
    refine ⟨a,ha,?_⟩
    intro t ht
    rw [affine_curve]
    exact hMem t ht
  · rw [hFn]
    exact AteApplicationComponents.hasDerivAt_L2_affine_ratio μ _ _ _ _ hn hm ha hb b₀ R hb₀ hR hc

/-- With [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [measurability of `(A d)`](hyp:ha); [measurability of `(B d)`](hyp:hb); [strict positivity of `b₀`](hyp:hb₀); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μ`, the bound `b₀ ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ R` and the bound `|B (p, q) z| ≤ R` and the bound `|A d z| ≤ R` and the bound `|B d z| ≤ R`](hyp:hc), [Identifies the original source nuisanceFirst class with the first coefficient by genuine derivative uniqueness](goal). -/
lemma first_class {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R) :
    nuisanceFirst μ (ratioValue A B) p q d = presentationL2 μ (ratioFirst A B p q d) :=
  (first_regular μ A B p q d hn hm ha hb b₀ R hb₀ hR hc).2.deriv

/-- Assume [measurability (`Measurable (A (p, q))`)](hyp:hn); [measurability (`Measurable (B (p, q))`)](hyp:hm); [measurability (`Measurable (A d)`)](hyp:had); [measurability (`Measurable (B d)`)](hyp:hbd); [measurability (`Measurable (A e)`)](hyp:hae); [measurability (`Measurable (B e)`)](hyp:hbe); [positivity of `b₀`](hyp:hb₀); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, b₀ ≤ B (p, q) z ∧ |A (p, q) z| ≤ R ∧ |B (p, q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R ∧ |A e z| ≤ R ∧ |B e z| ≤ R`](hyp:hc). Then [The mixed rational coefficient is reference L2 with both cross terms and both direction bounds retained](goal).

In notation: `MemLp (LinearRatioRegularityComponents.ratioSecond A B p q d e) 2 μ`. -/
lemma second_memLp {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧
      |A d z| ≤ R ∧ |B d z| ≤ R ∧ |A e z| ≤ R ∧ |B e z| ≤ R) :
    MemLp (ratioSecond A B p q d e) 2 μ := by
  apply AteApplicationComponents.ratio_memLp μ _ _
    (((((hn.const_mul 2).mul hbd).mul hbe).sub ((had.mul hm).mul hbe)).sub ((hae.mul hm).mul hbd)) (hm.pow_const 3)
    (b₀^3) (4*R^3) (by positivity)
  · filter_upwards [hc] with z hz
    exact pow_le_pow_left₀ hb₀.le hz.1 3
  · filter_upwards [hc] with z hz
    exact AteGammaRegularityComponents.mixed_ratio_coefficient_bound _ _ _ _ _ _ R hR.le
      hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2

/-- With [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [measurability of `(A d)`](hyp:had); [measurability of `(B d)`](hyp:hbd); [measurability of `(A e)`](hyp:hae); [measurability of `(B e)`](hyp:hbe); [strict positivity of `b₀`](hyp:hb₀); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μ`, the bound `b₀ ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ R` and the bound `|B (p, q) z| ≤ R` and the bound `|A d z| ≤ R` and the bound `|B d z| ≤ R` and the bound `|A e z| ≤ R` and the bound `|B e z| ≤ R`](hyp:hc), [Proves local L2 rectangle membership and inner differentiability together with the actual mixed L2 derivative](goal). -/
lemma mixed_regular {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧
      |A d z| ≤ R ∧ |B d z| ≤ R ∧ |A e z| ≤ R ∧ |B e z| ≤ R) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (ratioValue A B (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ (ratioValue A B (Definitions.twoParameterDensity p d.1 e.1 s v)
        (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 μ (ratioValue A B (Definitions.twoParameterDensity p d.1 e.1 s v)
          (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst μ (ratioValue A B) (Definitions.affineDensity p d.1 s)
      (Definitions.affineDensity q d.2 s) e) (presentationL2 μ (ratioSecond A B p q d e)) 0 := by
  obtain ⟨a,b,ha,hb,hRect⟩ := AteApplicationComponents.affine_ratio_rectangle_regular μ
    _ _ _ _ _ _ hn hm had hbd hae hbe b₀ R hb₀ hR hc
  refine ⟨⟨a,b,ha,hb,?_⟩,?_⟩
  · intro s t hs ht
    constructor
    · rw [two_parameter_curve]
      exact (hRect s t hs ht).1
    · have hFn : (fun v => presentationL2 μ (ratioValue A B (Definitions.twoParameterDensity p d.1 e.1 s v)
          (Definitions.twoParameterDensity q d.2 e.2 s v))) =
          (fun v => presentationL2 μ (fun z => (A (p,q) z+s*A d z+v*A e z)/(B (p,q) z+s*B d z+v*B e z))) := by
        funext v
        exact congrArg (presentationL2 μ) (two_parameter_curve A B p q d e s v)
      simpa only [hFn] using (hRect s t hs ht).2
  · have hOuter : (fun s => nuisanceFirst μ (ratioValue A B) (Definitions.affineDensity p d.1 s)
          (Definitions.affineDensity q d.2 s) e) =
          (fun s => deriv (fun t => presentationL2 μ
            (fun z => (A (p,q) z+s*A d z+t*A e z)/(B (p,q) z+s*B d z+t*B e z))) 0) := by
      funext s
      change deriv (fun t => presentationL2 μ (ratioValue A B
        (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t))) 0 = _
      congr 1
      funext t
      exact congrArg (presentationL2 μ) (two_parameter_curve A B p q d e s t)
    rw [hOuter]
    exact AteApplicationComponents.hasDerivAt_L2_mixed_affine_ratio μ _ _ _ _ _ _
      hn hm had hbd hae hbe b₀ R hb₀ hR hc

/-- Assume [`(A (p,q))` is measurable](hyp:hn); [`(B (p,q))` is measurable](hyp:hm); [`(A d)` is measurable](hyp:had); [`(B d)` is measurable](hyp:hbd); [`(A e)` is measurable](hyp:hae); [`(B e)` is measurable](hyp:hbe); [`b₀` is positive](hyp:hb₀); [`R` is positive](hyp:hR); [for almost every `z ∂μ`, `b₀` is at most `B (p,q) z` and `|A (p,q) z|` is at most `R` and `|B (p,q) z|` is at most `R` and `|A d z|` is at most `R` and `|B d z|` is at most `R` and `|A e z|` is at most `R` and `|B e z|` is at most `R`](hyp:hc). Then [Identifies the original source nuisanceSecond class with the mixed coefficient by genuine derivative uniqueness](goal). -/
lemma second_class {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (b₀ R : ℝ) (hb₀ : 0 < b₀) (hR : 0 < R)
    (hc : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧
      |A d z| ≤ R ∧ |B d z| ≤ R ∧ |A e z| ≤ R ∧ |B e z| ≤ R) :
    nuisanceSecond μ (ratioValue A B) p q d e = presentationL2 μ (ratioSecond A B p q d e) :=
  (mixed_regular μ A B p q d e hn hm had hbd hae hbe b₀ R hb₀ hR hc).2.deriv

/-- [The first coefficient is linear on the stated raw direction domain including only operations remaining in that domain](goal). -/
lemma first_linear {Z W : Type*} (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (S : Set (RawDirection Z W)) :
    LinearOnDomain S (ratioFirst A B p q) := by
  constructor
  · intro d _hd e _he _hde
    funext z
    simp only [ratioFirst,map_add,Pi.add_apply]
    ring
  · intro a d _hd _had
    funext z
    simp only [ratioFirst,map_smul,Pi.smul_apply,smul_eq_mul]
    ring

/-- [The mixed coefficient is linear in its second raw direction on every stated domain](goal). -/
lemma second_right_linear {Z W : Type*} (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) (S : Set (RawDirection Z W)) :
    LinearOnDomain S (fun e => ratioSecond A B p q d e) := by
  constructor
  · intro e _he f _hf _hef
    funext z
    simp only [ratioSecond,map_add,Pi.add_apply]
    ring
  · intro a e _he _hae
    funext z
    simp only [ratioSecond,map_smul,Pi.smul_apply,smul_eq_mul]
    ring

/-- [The mixed coefficient is linear in its first raw direction without requiring the rectangle relation to be symmetric](goal). -/
lemma second_left_linear {Z W : Type*} (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (e : RawDirection Z W) (S : Set (RawDirection Z W)) :
    LinearOnDomain S (fun d => ratioSecond A B p q d e) := by
  have hSwap : (fun d => ratioSecond A B p q d e) = (fun d => ratioSecond A B p q e d) := by
    funext d z
    unfold ratioSecond
    ring
  rw [hSwap]
  exact second_right_linear A B p q e S

/-- Assume [the quantified identities and implications `∀ d ∈ S, f d = g d`](hyp:heq), and [additivity and real homogeneity on the specified function domain (`LinearOnDomain S g`)](hyp:hg). Then [Equality on the stated domain transfers the original conditional linearity predicate](goal).

The conclusion in notation is `LinearOnDomain S f`. -/
lemma linear_on_congr {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (S : Set E) (f g : E → F) (heq : ∀ d ∈ S, f d = g d) (hg : LinearOnDomain S g) :
    LinearOnDomain S f := by
  constructor
  · intro d hd e he hde
    rw [heq d hd,heq e he,heq (d+e) hde]
    exact hg.1 d hd e he hde
  · intro a d hd had
    rw [heq d hd,heq (a • d) had]
    exact hg.2 a d hd had

/-- With [strict positivity of `b₀`](hyp:hb₀); [strict positivity of `R₀`](hyp:hR₀); [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [for almost every `z` under `μ`, the bound `b₀ ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ R₀` and the bound `|B (p, q) z| ≤ R₀`](hyp:hBase); [for every `d ∈ S`, existence of `R` such that strict positivity of `R` and measurability of `(A d)` and measurability of `(B d)` and for almost every `z` under `μ`, the bound `|A d z| ≤ R` and the bound `|B d z| ≤ R`](hyp:hS), [Derives the complete original RawC2At predicate from primitive base and direction coefficient bounds for any prescribed direction set and rectangle relation](goal). -/
lemma raw_ratio_C2 {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (b₀ R₀ : ℝ) (hb₀ : 0 < b₀) (hR₀ : 0 < R₀)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (hBase : ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R₀ ∧ |B (p,q) z| ≤ R₀)
    (S : Set (RawDirection Z W))
    (hS : ∀ d ∈ S, ∃ R : ℝ, 0 < R ∧ Measurable (A d) ∧ Measurable (B d) ∧
      ∀ᵐ z ∂μ, |A d z| ≤ R ∧ |B d z| ≤ R)
    (rel : RawDirection Z W → RawDirection Z W → Prop) :
    RawC2At μ (ratioValue A B) p q S rel := by
  have hOne (d : RawDirection Z W) (hd : d ∈ S) :
      ∃ R : ℝ, 0 < R ∧ Measurable (A d) ∧ Measurable (B d) ∧
        ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧ |A d z| ≤ R ∧ |B d z| ≤ R := by
    obtain ⟨Rd,hRd,ha,hb,hDir⟩ := hS d hd
    refine ⟨R₀+Rd,add_pos hR₀ hRd,ha,hb,?_⟩
    filter_upwards [hBase,hDir] with z hz hdz
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),
      hdz.1.trans (by linarith),hdz.2.trans (by linarith)⟩
  have hTwo (d : RawDirection Z W) (hd : d ∈ S) (e : RawDirection Z W) (he : e ∈ S) :
      ∃ R : ℝ, 0 < R ∧ Measurable (A d) ∧ Measurable (B d) ∧ Measurable (A e) ∧ Measurable (B e) ∧
        ∀ᵐ z ∂μ, b₀ ≤ B (p,q) z ∧ |A (p,q) z| ≤ R ∧ |B (p,q) z| ≤ R ∧
          |A d z| ≤ R ∧ |B d z| ≤ R ∧ |A e z| ≤ R ∧ |B e z| ≤ R := by
    obtain ⟨Rd,hRd,had,hbd,hCd⟩ := hOne d hd
    obtain ⟨Re,hRe,hae,hbe,hCe⟩ := hOne e he
    refine ⟨Rd+Re,add_pos hRd hRe,had,hbd,hae,hbe,?_⟩
    filter_upwards [hCd,hCe] with z hz hez
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.1.trans (by linarith),
      hz.2.2.2.1.trans (by linarith),hz.2.2.2.2.trans (by linarith),
      hez.2.2.2.1.trans (by linarith),hez.2.2.2.2.trans (by linarith)⟩
  have hFMem (d : RawDirection Z W) (hd : d ∈ S) : MemLp (ratioFirst A B p q d) 2 μ := by
    obtain ⟨R,hR,ha,hb,hc⟩ := hOne d hd
    exact first_memLp μ A B p q d hn hm ha hb b₀ R hb₀ hR hc
  have hSMem (d : RawDirection Z W) (hd : d ∈ S) (e : RawDirection Z W) (he : e ∈ S) :
      MemLp (ratioSecond A B p q d e) 2 μ := by
    obtain ⟨R,hR,had,hbd,hae,hbe,hc⟩ := hTwo d hd e he
    exact second_memLp μ A B p q d e hn hm had hbd hae hbe b₀ R hb₀ hR hc
  have hFClass (d : RawDirection Z W) (hd : d ∈ S) :
      nuisanceFirst μ (ratioValue A B) p q d = presentationL2 μ (ratioFirst A B p q d) := by
    obtain ⟨R,hR,ha,hb,hc⟩ := hOne d hd
    exact first_class μ A B p q d hn hm ha hb b₀ R hb₀ hR hc
  have hSClass (d : RawDirection Z W) (hd : d ∈ S) (e : RawDirection Z W) (he : e ∈ S) :
      nuisanceSecond μ (ratioValue A B) p q d e = presentationL2 μ (ratioSecond A B p q d e) := by
    obtain ⟨R,hR,had,hbd,hae,hbe,hc⟩ := hTwo d hd e he
    exact second_class μ A B p q d e hn hm had hbd hae hbe b₀ R hb₀ hR hc
  have hFirstLin : LinearOnDomain S (fun d => nuisanceFirst μ (ratioValue A B) p q d) := by
    apply linear_on_congr S _ _ hFClass
    exact AteRatioLinearityComponents.presentationL2_linearOnDomain μ S _ hFMem (first_linear A B p q S)
  refine ⟨?_,?_,?_,hFirstLin,?_,?_⟩
  · exact AteApplicationComponents.ratio_memLp μ _ _ hn hm b₀ R₀ hb₀
      (hBase.mono fun _ h => h.1) (hBase.mono fun _ h => h.2.1)
  · intro d hd
    obtain ⟨R,hR,ha,hb,hc⟩ := hOne d hd
    rw [hFClass d hd]
    exact first_regular μ A B p q d hn hm ha hb b₀ R hb₀ hR hc
  · intro d hd e he _hRel
    obtain ⟨R,hR,had,hbd,hae,hbe,hc⟩ := hTwo d hd e he
    rw [hSClass d hd e he]
    exact mixed_regular μ A B p q d e hn hm had hbd hae hbe b₀ R hb₀ hR hc
  · intro d hd
    apply linear_on_congr {e | e ∈ S ∧ rel d e} _ _ (fun e he => hSClass d hd e he.1)
    exact AteRatioLinearityComponents.presentationL2_linearOnDomain μ _ _ (fun e he => hSMem d hd e he.1)
      (second_right_linear A B p q d _)
  · intro e he
    apply linear_on_congr {d | d ∈ S ∧ rel d e} _ _ (fun d hd => hSClass d hd.1 e he)
    exact AteRatioLinearityComponents.presentationL2_linearOnDomain μ _ _ (fun d hd => hSMem d hd.1 e he)
      (second_left_linear A B p q e _)

end Papers.GeneralFunctional.LinearRatioRegularityComponents
