module

public import Papers.GeneralFunctional.AttNuisanceRegularityComponents
public import Papers.GeneralFunctional.AteFirstDerivativeChangeComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
open Papers.GeneralFunctional.LinearRatioRegularityComponents
namespace Papers.GeneralFunctional.LinearRatioUniformComponents

/-- Assume [`(A (p,q))` is measurable](hyp:hn); [`(B (p,q))` is measurable](hyp:hm); [`(A d)` is measurable](hyp:ha); [`(B d)` is measurable](hyp:hb); [`l` is positive](hyp:hl); [`C` is nonnegative](hyp:hC); [`D` is nonnegative](hyp:hD); [for almost every `z ∂μ`, `l` is at most `B (p,q) z` and `|A (p,q) z|` is at most `C` and `|B (p,q) z|` is at most `C`](hyp:hBase); [for almost every `z ∂μ`, `|A d z|` is at most `D` and `|B d z|` is at most `D`](hyp:hDir). Then [Identifies the actual first statistical representative almost everywhere after proving its rational coefficient is L2 with separate base and direction bounds](goal). -/
lemma first_representation {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D) :
    MemLp (ratioFirst A B p q d) 2 μ ∧
      l2First μ (ratioValue A B) p q d =ᵐ[μ] ratioFirst A B p q d := by
  have hR : 0 < 1+C+D := by positivity
  have hc : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ 1+C+D ∧ |B (p,q) z| ≤ 1+C+D ∧
      |A d z| ≤ 1+C+D ∧ |B d z| ≤ 1+C+D := by
    filter_upwards [hBase,hDir] with z hz hd
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),hd.1.trans (by linarith),hd.2.trans (by linarith)⟩
  have hMem := LinearRatioRegularityComponents.first_memLp μ A B p q d hn hm ha hb l (1+C+D) hl hR hc
  have hClass := LinearRatioRegularityComponents.first_class μ A B p q d hn hm ha hb l (1+C+D) hl hR hc
  refine ⟨hMem,?_⟩
  change (nuisanceFirst μ (ratioValue A B) p q d : Z → ℝ) =ᵐ[μ] ratioFirst A B p q d
  rw [hClass]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp μ _ hMem

/-- Assume [measurability of `(A (p,q))`](hyp:hn), and [measurability of `(B (p,q))`](hyp:hm), and [measurability of `(A d)`](hyp:had), and [measurability of `(B d)`](hyp:hbd), and [measurability of `(A e)`](hyp:hae), and [measurability of `(B e)`](hyp:hbe), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ D`](hyp:hD), and [nonnegativity `0 ≤ E`](hyp:hE), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C`](hyp:hBase), and [the almost-everywhere bounds `∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir), and [the almost-everywhere bounds `∀ᵐ z ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E`](hyp:hComp). Then [Identifies the actual mixed statistical representative almost everywhere with both homogeneous direction bounds and both numerator cross terms](goal).

The conclusion in notation is `MemLp (LinearRatioRegularityComponents.ratioSecond A B p q d e) 2 μ ∧ l2Second μ (LinearRatioRegularityComponents.ratioValue A B) p q d e =ᵐ[μ] LinearRatioRegularityComponents.ratioSecond A B p q d e`. -/
lemma second_representation {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E) :
    MemLp (ratioSecond A B p q d e) 2 μ ∧
      l2Second μ (ratioValue A B) p q d e =ᵐ[μ] ratioSecond A B p q d e := by
  have hR : 0 < 1+C+D+E := by positivity
  have hc : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ 1+C+D+E ∧ |B (p,q) z| ≤ 1+C+D+E ∧
      |A d z| ≤ 1+C+D+E ∧ |B d z| ≤ 1+C+D+E ∧ |A e z| ≤ 1+C+D+E ∧ |B e z| ≤ 1+C+D+E := by
    filter_upwards [hBase,hDir,hComp] with z hz hd he
    exact ⟨hz.1,hz.2.1.trans (by linarith),hz.2.2.trans (by linarith),hd.1.trans (by linarith),hd.2.trans (by linarith),
      he.1.trans (by linarith),he.2.trans (by linarith)⟩
  have hMem := LinearRatioRegularityComponents.second_memLp μ A B p q d e hn hm had hbd hae hbe l (1+C+D+E) hl hR hc
  have hClass := LinearRatioRegularityComponents.second_class μ A B p q d e hn hm had hbd hae hbe l (1+C+D+E) hl hR hc
  refine ⟨hMem,?_⟩
  change (nuisanceSecond μ (ratioValue A B) p q d e : Z → ℝ) =ᵐ[μ] ratioSecond A B p q d e
  rw [hClass]
  exact AteUniformBoundsComponents.presentationL2_ae_of_memLp μ _ hMem

/-- Assume [absolute continuity `ν ≪ μ`](hyp:hAC), and [measurability of `(A (p,q))`](hyp:hn), and [measurability of `(B (p,q))`](hyp:hm), and [measurability of `(A d)`](hyp:ha), and [measurability of `(B d)`](hyp:hb), and [positivity `0 < l`](hyp:hl), and [nonnegativity `0 ≤ C`](hyp:hC), and [nonnegativity `0 ≤ D`](hyp:hD), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C`](hyp:hBase), and [the almost-everywhere bounds `∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir). Then [Bounds the first derivative under any dominated measure using a base-only coefficient and one original direction-size factor](goal).

The conclusion in notation is `eLpNorm (l2First μ (LinearRatioRegularityComponents.ratioValue A B) p q d) ⊤ ν ≤ ENNReal.ofReal (2 * C / l ^ 2 * D)`. -/
lemma first_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D) :
    eLpNorm (l2First μ (ratioValue A B) p q d) ⊤ ν ≤ ENNReal.ofReal ((2*C/l^2)*D) := by
  have hRep := (first_representation μ A B p q d hn hm ha hb l C D hl hC hD hBase hDir).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,hDir.filter_mono hAC.ae_le] with z hrep hz hd
  rw [Real.norm_eq_abs,hrep]
  exact AteUniformBoundsComponents.first_ratio_homogeneous_bound _ _ _ _ C D l hl hz.1 hz.2.1 hz.2.2 hd.1 hd.2

/-- Assume [absolute continuity of the indicated measures (`ν.AbsolutelyContinuous μ`)](hyp:hAC); [measurability (`Measurable (A (p, q))`)](hyp:hn); [measurability (`Measurable (B (p, q))`)](hyp:hm); [measurability (`Measurable (A d)`)](hyp:had); [measurability (`Measurable (B d)`)](hyp:hbd); [measurability (`Measurable (A e)`)](hyp:hae); [measurability (`Measurable (B e)`)](hyp:hbe); [positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [nonnegativity of `E`](hyp:hE); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, l ≤ B (p, q) z ∧ |A (p, q) z| ≤ C ∧ |B (p, q) z| ≤ C`](hyp:hBase); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D`](hyp:hDir); [the almost-everywhere bounds `∀ᵐ (z : Z) ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E`](hyp:hComp). Then [Bounds the mixed derivative under any dominated measure with the product of both direction-size factors](goal).

In notation: `eLpNorm (l2Second μ (LinearRatioRegularityComponents.ratioValue A B) p q d e) ⊤ ν ≤ ENNReal.ofReal (4 * C / l ^ 3 * D * E)`. -/
lemma second_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E) :
    eLpNorm (l2Second μ (ratioValue A B) p q d e) ⊤ ν ≤ ENNReal.ofReal ((4*C/l^3)*D*E) := by
  have hRep := (second_representation μ A B p q d e hn hm had hbd hae hbe l C D E hl hC hD hE hBase hDir hComp).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,hDir.filter_mono hAC.ae_le,
    hComp.filter_mono hAC.ae_le] with z hrep hz hd he
  rw [Real.norm_eq_abs,hrep]
  exact AteUniformBoundsComponents.mixed_ratio_homogeneous_bound _ _ _ _ _ _ C D E l hl hz.1 hz.2.1 hz.2.2 hd.1 hd.2 he.1 he.2

/-- With [absolute continuity of `(↑ν)` with respect to `μ`](hyp:hAC); [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [measurability of `(A d)`](hyp:ha); [measurability of `(B d)`](hyp:hb); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:hD); [for almost every `z` under `μ`, the bound `l ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ C` and the bound `|B (p, q) z| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, the bound `|A d z| ≤ D` and the bound `|B d z| ≤ D`](hyp:hDir); [for almost every `z` under `μ`, the bound `l ≤ B (p, q) z + t * B d z`](hyp:hStep), [Bounds the L2 Taylor remainder under an actual dominated probability law for both time signs whenever the original endpoint denominator remains positive](goal). -/
lemma taylor_bound {Z W : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : ProbabilityMeasure Z) (hAC : (ν : Measure Z) ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q))) (ha : Measurable (A d)) (hb : Measurable (B d))
    (l C D t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (p,q) z+t*B d z) :
    eLpNorm (fun z => ratioValue A B (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z-
      ratioValue A B p q z-t*l2First μ (ratioValue A B) p q d z) 2 (ν : Measure Z) ≤
        ENNReal.ofReal ((4*C/l^3)*t^2*D^2) := by
  have hRep := (first_representation μ A B p q d hn hm ha hb l C D hl hC hD hBase hDir).2
  have hAbs : ∀ᵐ z ∂(ν : Measure Z), ‖ratioValue A B (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z-ratioValue A B p q z-t*l2First μ (ratioValue A B) p q d z‖ ≤
        (4*C/l^3)*t^2*D^2 := by
    filter_upwards [hRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,hDir.filter_mono hAC.ae_le,
      hStep.filter_mono hAC.ae_le] with z hrep hz hd ht
    rw [Real.norm_eq_abs,hrep,congrFun (LinearRatioRegularityComponents.affine_curve A B p q d t) z]
    exact AteUniformBoundsComponents.ratio_taylor_homogeneous_bound _ _ _ _ C D t l hl hz.1 ht hz.2.1 hz.2.2 hd.1 hd.2
  simpa using (eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAbs)

/-- [A fixed raw linear map agrees exactly with its affine density coefficients at every real time](goal). -/
lemma map_affine {Z W : Type*} (A : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) (t : ℝ) :
    A (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) =
      (fun z => A (p,q) z+t*A d z) := by
  have hPair : (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) = (p,q)+t • d := rfl
  rw [hPair,A.map_add,A.map_smul]
  rfl

/-- With [absolute continuity of `ν` with respect to `μ`](hyp:hAC); [measurability of `(A (p, q))`](hyp:hn); [measurability of `(B (p, q))`](hyp:hm); [measurability of `(A d)`](hyp:had); [measurability of `(B d)`](hyp:hbd); [measurability of `(A e)`](hyp:hae); [measurability of `(B e)`](hyp:hbe); [strict positivity of `l`](hyp:hl); [nonnegativity of `C`](hyp:hC); [nonnegativity of `D`](hyp:_hD); [nonnegativity of `E`](hyp:hE); [for almost every `z` under `μ`, the bound `l ≤ B (p, q) z` and the bound `|A (p, q) z| ≤ C` and the bound `|B (p, q) z| ≤ C`](hyp:hBase); [for almost every `z` under `μ`, the bound `|A d z| ≤ D` and the bound `|B d z| ≤ D`](hyp:hDir); [for almost every `z` under `μ`, the bound `|A e z| ≤ E` and the bound `|B e z| ≤ E`](hyp:hComp); [for almost every `z` under `μ`, the bound `l ≤ B (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z` and the bound `|A (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z| ≤ C` and the bound `|B (Definitions.affineDensity p d.1 t, Definitions.affineDensity q d.2 t) z| ≤ C`](hyp:hStep), [Bounds first-derivative changes under a dominated measure from both endpoint denominator bounds with the original time and two direction-size factors](goal). -/
lemma first_change_bound {Z W : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsFiniteMeasure μ] (hAC : ν ≪ μ)
    (A B : RawDirection Z W →ₗ[ℝ] (Z → ℝ))
    (p : Z × W → ℝ) (q : Z → ℝ) (d e : RawDirection Z W)
    (hn : Measurable (A (p,q))) (hm : Measurable (B (p,q)))
    (had : Measurable (A d)) (hbd : Measurable (B d)) (hae : Measurable (A e)) (hbe : Measurable (B e))
    (l C D E t : ℝ) (hl : 0 < l) (hC : 0 ≤ C) (_hD : 0 ≤ D) (hE : 0 ≤ E)
    (hBase : ∀ᵐ z ∂μ,l ≤ B (p,q) z ∧ |A (p,q) z| ≤ C ∧ |B (p,q) z| ≤ C)
    (hDir : ∀ᵐ z ∂μ, |A d z| ≤ D ∧ |B d z| ≤ D)
    (hComp : ∀ᵐ z ∂μ, |A e z| ≤ E ∧ |B e z| ≤ E)
    (hStep : ∀ᵐ z ∂μ,l ≤ B (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z ∧
      |A (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z| ≤ C ∧
      |B (Definitions.affineDensity p d.1 t,Definitions.affineDensity q d.2 t) z| ≤ C) :
    eLpNorm (fun z => l2First μ (ratioValue A B) (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) e z-l2First μ (ratioValue A B) p q e z) ⊤ ν ≤
        ENNReal.ofReal ((2/l^2+2*C^2/l^4)*E*(|t| * D)) := by
  let pt := Definitions.affineDensity p d.1 t
  let qt := Definitions.affineDensity q d.2 t
  have hnStep : Measurable (A (pt,qt)) := by
    rw [show A (pt,qt)=(fun z => A (p,q) z+t*A d z) from map_affine A p q d t]
    exact hn.add (had.const_mul t)
  have hmStep : Measurable (B (pt,qt)) := by
    rw [show B (pt,qt)=(fun z => B (p,q) z+t*B d z) from map_affine B p q d t]
    exact hm.add (hbd.const_mul t)
  have hRep := (first_representation μ A B p q e hn hm hae hbe l C E hl hC hE hBase hComp).2
  have hStepRep := (first_representation μ A B pt qt e hnStep hmStep hae hbe l C E hl hC hE hStep hComp).2
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hRep.filter_mono hAC.ae_le,hStepRep.filter_mono hAC.ae_le,hBase.filter_mono hAC.ae_le,
    hStep.filter_mono hAC.ae_le,hDir.filter_mono hAC.ae_le,hComp.filter_mono hAC.ae_le] with z hrep hstep hz ht hd he
  rw [Real.norm_eq_abs,hstep,hrep]
  have hNdiff : |A (pt,qt) z-A (p,q) z| ≤ |t| * D := by
    have hDelta : A (pt,qt) z-A (p,q) z=t*A d z := by
      rw [congrFun (map_affine A p q d t) z]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left hd.1 (abs_nonneg t)
  have hMdiff : |B (pt,qt) z-B (p,q) z| ≤ |t| * D := by
    have hDelta : B (pt,qt) z-B (p,q) z=t*B d z := by
      rw [congrFun (map_affine B p q d t) z]
      ring
    rw [hDelta,abs_mul]
    exact mul_le_mul_of_nonneg_left hd.2 (abs_nonneg t)
  exact AteFirstDerivativeChangeComponents.first_ratio_change_bound _ _ _ _ _ _ l C E (|t| * D)
    hl hz.1 ht.1 hz.2.1 hz.2.2 ht.2.2 he.1 he.2 hNdiff hMdiff

end Papers.GeneralFunctional.LinearRatioUniformComponents
