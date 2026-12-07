module
public import Papers.GeneralFunctional.AteTargetSliceComponents
public import Papers.GeneralFunctional.TargetSliceRegularityComponents
public import Papers.GeneralFunctional.AteUniformBoundsComponents
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Papers.GeneralFunctional.AteTargetRegularityComponents

/-- With [nonvanishing of `m + s * bd + t * be`](hyp:hm), [Computes the inner derivative of a two-parameter affine ratio at any point where its denominator is nonzero](goal). -/
lemma affine_ratio_partial (n m ad bd ae be s t : ℝ) (hm : m+s*bd+t*be ≠ 0) :
    HasDerivAt (fun v => (n+s*ad+v*ae)/(m+s*bd+v*be))
      ((ae*(m+s*bd+t*be)-(n+s*ad+t*ae)*be)/(m+s*bd+t*be)^2) t := by
  have hn : HasDerivAt (fun v => n+s*ad+v*ae) ae t :=
    (hasDerivAt_mul_const ae).const_add (n+s*ad)
  have hd : HasDerivAt (fun v => m+s*bd+v*be) be t :=
    (hasDerivAt_mul_const be).const_add (m+s*bd)
  exact hn.div hd hm

/-- Assume [nonvanishing or inequality `m+s*bd+t*be ≠ 0`](hyp:hm). Then [Computes the actual mixed derivative of a two-parameter affine ratio at any point where its denominator is nonzero](goal).

The conclusion in notation is `HasDerivAt (fun u => deriv (fun v => (n + u * ad + v * ae) / (m + u * bd + v * be)) t) ((2 * (n + s * ad + t * ae) * bd * be - ad * (m + s * bd + t * be) * be - ae * (m + s * bd + t * be) * bd) / (m + s * bd + t * be) ^ 3) s`. -/
lemma affine_ratio_mixed_partial (n m ad bd ae be s t : ℝ) (hm : m+s*bd+t*be ≠ 0) :
    HasDerivAt (fun u => deriv (fun v => (n+u*ad+v*ae)/(m+u*bd+v*be)) t)
      ((2*(n+s*ad+t*ae)*bd*be-ad*(m+s*bd+t*be)*be-ae*(m+s*bd+t*be)*bd)/
        (m+s*bd+t*be)^3) s := by
  have hn : HasDerivAt (fun u => n+u*ad+t*ae) ad s :=
    ((hasDerivAt_mul_const ad).const_add n).add_const (t*ae)
  have hd : HasDerivAt (fun u => m+u*bd+t*be) bd s :=
    ((hasDerivAt_mul_const bd).const_add m).add_const (t*be)
  have hC : HasDerivAt (fun u => ae*(m+u*bd+t*be)-(n+u*ad+t*ae)*be) (ae*bd-ad*be) s :=
    (hd.const_mul ae).sub (hn.mul_const be)
  have hQ := hC.div (hd.pow 2) (pow_ne_zero 2 hm)
  have hExplicit : HasDerivAt
      (fun u => (ae*(m+u*bd+t*be)-(n+u*ad+t*ae)*be)/(m+u*bd+t*be)^2)
      ((2*(n+s*ad+t*ae)*bd*be-ad*(m+s*bd+t*be)*be-ae*(m+s*bd+t*be)*bd)/
        (m+s*bd+t*be)^3) s := by
    apply hQ.congr_deriv
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hm]
    ring
  apply hExplicit.congr_of_eventuallyEq
  have hne : ∀ᶠ u in 𝓝 s, m+u*bd+t*be ≠ 0 := hd.continuousAt.eventually (eventually_ne_nhds hm)
  filter_upwards [hne] with u hu
  exact (affine_ratio_partial n m ad bd ae be u t hu).deriv


/-- Assume [nonvanishing `m + s * bd + t * be ≠ 0`](hyp:hm). Then [Computes the first derivative of an affine target mass times an affine ratio at a nonzero denominator](goal).

In notation: `HasDerivAt (fun v => (q + s * kd + v * ke) * ((n + s * ad + v * ae) / (m + s * bd + v * be))) (ke * ((n + s * ad + t * ae) / (m + s * bd + t * be)) + (q + s * kd + t * ke) * ((ae * (m + s * bd + t * be) - (n + s * ad + t * ae) * be) / (m + s * bd + t * be) ^ 2)) t`. -/
lemma weighted_affine_ratio_partial (n m ad bd ae be q kd ke s t : ℝ)
    (hm : m+s*bd+t*be ≠ 0) :
    HasDerivAt (fun v => (q+s*kd+v*ke)*((n+s*ad+v*ae)/(m+s*bd+v*be)))
      (ke*((n+s*ad+t*ae)/(m+s*bd+t*be))+
        (q+s*kd+t*ke)*((ae*(m+s*bd+t*be)-(n+s*ad+t*ae)*be)/(m+s*bd+t*be)^2)) t := by
  have hq : HasDerivAt (fun v => q+s*kd+v*ke) ke t :=
    (hasDerivAt_mul_const ke).const_add (q+s*kd)
  exact hq.mul (affine_ratio_partial n m ad bd ae be s t hm)

/-- Assume [`m+s*bd+t*be` differs from `0`](hyp:hm). Then [Computes the weighted mixed derivative, including both cross terms contributed by the changing target mass](goal). -/
lemma weighted_affine_ratio_mixed_partial (n m ad bd ae be q kd ke s t : ℝ)
    (hm : m+s*bd+t*be ≠ 0) :
    HasDerivAt (fun u => deriv (fun v =>
      (q+u*kd+v*ke)*((n+u*ad+v*ae)/(m+u*bd+v*be))) t)
      (kd*((ae*(m+s*bd+t*be)-(n+s*ad+t*ae)*be)/(m+s*bd+t*be)^2)+
        ke*((ad*(m+s*bd+t*be)-(n+s*ad+t*ae)*bd)/(m+s*bd+t*be)^2)+
        (q+s*kd+t*ke)*((2*(n+s*ad+t*ae)*bd*be-ad*(m+s*bd+t*be)*be-
          ae*(m+s*bd+t*be)*bd)/(m+s*bd+t*be)^3)) s := by
  have hn : HasDerivAt (fun u => n+u*ad+t*ae) ad s :=
    ((hasDerivAt_mul_const ad).const_add n).add_const (t*ae)
  have hd : HasDerivAt (fun u => m+u*bd+t*be) bd s :=
    ((hasDerivAt_mul_const bd).const_add m).add_const (t*be)
  have hq : HasDerivAt (fun u => q+u*kd+t*ke) kd s :=
    ((hasDerivAt_mul_const kd).const_add q).add_const (t*ke)
  have hrS := hn.div hd hm
  have hrT := affine_ratio_partial n m ad bd ae be s t hm
  have hrMixed := affine_ratio_mixed_partial n m ad bd ae be s t hm
  have houter : HasDerivAt
      (fun u => ke*((n+u*ad+t*ae)/(m+u*bd+t*be))+
        (q+u*kd+t*ke)*deriv (fun v => (n+u*ad+v*ae)/(m+u*bd+v*be)) t)
      (kd*((ae*(m+s*bd+t*be)-(n+s*ad+t*ae)*be)/(m+s*bd+t*be)^2)+
        ke*((ad*(m+s*bd+t*be)-(n+s*ad+t*ae)*bd)/(m+s*bd+t*be)^2)+
        (q+s*kd+t*ke)*((2*(n+s*ad+t*ae)*bd*be-ad*(m+s*bd+t*be)*be-
          ae*(m+s*bd+t*be)*bd)/(m+s*bd+t*be)^3)) s := by
    apply ((hrS.const_mul ke).add (hq.mul hrMixed)).congr_deriv
    rw [hrT.deriv]
    ring
  apply houter.congr_of_eventuallyEq
  have hne : ∀ᶠ u in 𝓝 s, m+u*bd+t*be ≠ 0 := hd.continuousAt.eventually (eventually_ne_nhds hm)
  filter_upwards [hne] with u hu
  rw [(affine_ratio_partial n m ad bd ae be u t hu).deriv]
  exact (weighted_affine_ratio_partial n m ad bd ae be q kd ke u t hu).deriv


/-- Assume [the pointwise nonvanishing `∀ b : Bool, m b+s*bd b+t*be b ≠ 0`](hyp:hm). Then [Computes the first and mixed derivatives of the weighted binary arm contrast when both arm denominators are nonzero](goal).

The conclusion in notation is `have W := fun b u v => (q + u * kd + v * ke) * ((n b + u * ad b + v * ae b) / (m b + u * bd b + v * be b)); have D1 := fun b => ke * ((n b + s * ad b + t * ae b) / (m b + s * bd b + t * be b)) + (q + s * kd + t * ke) * ((ae b * (m b + s * bd b + t * be b) - (n b + s * ad b + t * ae b) * be b) / (m b + s * bd b + t * be b) ^ 2); have D2 := fun b => kd * ((ae b * (m b + s * bd b + t * be b) - (n b + s * ad b + t * ae b) * be b) / (m b + s * bd b + t * be b) ^ 2) + ke * ((ad b * (m b + s * bd b + t * be b) - (n b + s * ad b + t * ae b) * bd b) / (m b + s * bd b + t * be b) ^ 2) + (q + s * kd + t * ke) * ((2 * (n b + s * ad b + t * ae b) * bd b * be b - ad b * (m b + s * bd b + t * be b) * be b - ae b * (m b + s * bd b + t * be b) * bd b) / (m b + s * bd b + t * be b) ^ 3); HasDerivAt (fun v => W true s v - W false s v) (D1 true - D1 false) t ∧ HasDerivAt (fun u => deriv (fun v => W true u v - W false u v) t) (D2 true - D2 false) s`. -/
lemma weighted_binary_ratio_partials (n m ad bd ae be : Bool → ℝ)
    (q kd ke s t : ℝ) (hm : ∀ b : Bool, m b+s*bd b+t*be b ≠ 0) :
    let W := fun (b : Bool) (u v : ℝ) =>
      (q+u*kd+v*ke)*((n b+u*ad b+v*ae b)/(m b+u*bd b+v*be b))
    let D1 := fun b : Bool => ke*((n b+s*ad b+t*ae b)/(m b+s*bd b+t*be b))+
      (q+s*kd+t*ke)*((ae b*(m b+s*bd b+t*be b)-(n b+s*ad b+t*ae b)*be b)/(m b+s*bd b+t*be b)^2)
    let D2 := fun b : Bool =>
      kd*((ae b*(m b+s*bd b+t*be b)-(n b+s*ad b+t*ae b)*be b)/(m b+s*bd b+t*be b)^2)+
      ke*((ad b*(m b+s*bd b+t*be b)-(n b+s*ad b+t*ae b)*bd b)/(m b+s*bd b+t*be b)^2)+
      (q+s*kd+t*ke)*((2*(n b+s*ad b+t*ae b)*bd b*be b-ad b*(m b+s*bd b+t*be b)*be b-
        ae b*(m b+s*bd b+t*be b)*bd b)/(m b+s*bd b+t*be b)^3)
    HasDerivAt (fun v => W true s v-W false s v) (D1 true-D1 false) t ∧
      HasDerivAt (fun u => deriv (fun v => W true u v-W false u v) t) (D2 true-D2 false) s := by
  dsimp only
  constructor
  · exact (weighted_affine_ratio_partial (n true) (m true) (ad true) (bd true) (ae true) (be true) q kd ke s t (hm true)).sub
      (weighted_affine_ratio_partial (n false) (m false) (ad false) (bd false) (ae false) (be false) q kd ke s t (hm false))
  · have hne (b : Bool) : ∀ᶠ u in 𝓝 s, m b+u*bd b+t*be b ≠ 0 := by
      have hd : HasDerivAt (fun u => m b+u*bd b+t*be b) (bd b) s :=
        ((hasDerivAt_mul_const (bd b)).const_add (m b)).add_const (t*be b)
      exact hd.continuousAt.eventually (eventually_ne_nhds (hm b))
    apply ((weighted_affine_ratio_mixed_partial (n true) (m true) (ad true) (bd true) (ae true) (be true) q kd ke s t (hm true)).sub
      (weighted_affine_ratio_mixed_partial (n false) (m false) (ad false) (bd false) (ae false) (be false) q kd ke s t (hm false))).congr_of_eventuallyEq
    filter_upwards [hne true,hne false] with u ht hf
    have hT := weighted_affine_ratio_partial (n true) (m true) (ad true) (bd true) (ae true) (be true) q kd ke u t ht
    have hF := weighted_affine_ratio_partial (n false) (m false) (ad false) (bd false) (ae false) (be false) q kd ke u t hf
    simp only [Pi.sub_apply]
    rw [hT.deriv,hF.deriv]
    exact (hT.sub hF).deriv

end Papers.GeneralFunctional.AteTargetRegularityComponents
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteTargetRegularityComponents
open AteUniformBoundsComponents

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ m`](hyp:hmLower), and [the quantitative bound `|n| ≤ R`](hyp:hn), and [the quantitative bound `|q| ≤ R`](hyp:hq). Then [Bounds a weighted ratio using a positive denominator lower bound and finite numerator and weight caps](goal).

The conclusion in notation is `|q * (n / m)| ≤ R ^ 2 / l`. -/
lemma weighted_ratio_value_bound (n m q R l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hn : |n| ≤ R) (hq : |q| ≤ R) :
    |q*(n/m)| ≤ R^2/l := by
  have hR : 0 ≤ R := (abs_nonneg n).trans hn
  have hmPos : 0 < m := hl.trans_le hmLower
  have hRatio : |n/m| ≤ R/l := by
    rw [abs_div,abs_of_pos hmPos]
    exact (div_le_div_of_nonneg_right hn hmPos.le).trans
      (div_le_div_of_nonneg_left hR hl hmLower)
  calc
    |q*(n/m)| = |q| * |n/m| := abs_mul _ _
    _ ≤ R*(R/l) := mul_le_mul hq hRatio (abs_nonneg _) hR
    _ = R^2/l := by ring

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hmLower); [`|n|` is at most `R`](hyp:hn); [`|m|` is at most `R`](hyp:hm); [`|ae|` is at most `R`](hyp:hae); [`|be|` is at most `R`](hyp:hbe); [`|q|` is at most `R`](hyp:hq); [`|ke|` is at most `R`](hyp:hke). Then [Bounds the weighted first derivative using the original homogeneous ratio bound and finite coefficient caps](goal). -/
lemma weighted_ratio_first_bound (n m ae be q ke R l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hn : |n| ≤ R) (hm : |m| ≤ R)
    (hae : |ae| ≤ R) (hbe : |be| ≤ R) (hq : |q| ≤ R) (hke : |ke| ≤ R) :
    |ke*(n/m)+q*((ae*m-n*be)/m^2)| ≤ R^2/l+2*R^3/l^2 := by
  have hR : 0 ≤ R := (abs_nonneg n).trans hn
  have hD := first_ratio_homogeneous_bound n m ae be R R l hl hmLower hn hm hae hbe
  have hV := weighted_ratio_value_bound n m ke R l hl hmLower hn hke
  have hW : |q*((ae*m-n*be)/m^2)| ≤ 2*R^3/l^2 := by
    calc
      _ = |q| * |(ae*m-n*be)/m^2| := abs_mul _ _
      _ ≤ R*((2*R/l^2)*R) := mul_le_mul hq hD (abs_nonneg _) hR
      _ = _ := by ring
  exact (abs_add_le _ _).trans (add_le_add hV hW)

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hmLower); [the numerical bounds `|n| ≤ R`](hyp:hn); [the numerical bounds `|m| ≤ R`](hyp:hm); [the numerical bounds `|ad| ≤ R`](hyp:had); [the numerical bounds `|bd| ≤ R`](hyp:hbd); [the numerical bounds `|ae| ≤ R`](hyp:hae); [the numerical bounds `|be| ≤ R`](hyp:hbe); [the numerical bounds `|q| ≤ R`](hyp:hq); [the numerical bounds `|kd| ≤ R`](hyp:hkd); [the numerical bounds `|ke| ≤ R`](hyp:hke). Then [Bounds the weighted mixed derivative, retaining both cross terms and reusing the original homogeneous ratio estimates](goal).

In notation: `|kd * ((ae * m - n * be) / m ^ 2) + ke * ((ad * m - n * bd) / m ^ 2) + q * ((2 * n * bd * be - ad * m * be - ae * m * bd) / m ^ 3)| ≤ 4 * R ^ 3 / l ^ 2 + 4 * R ^ 4 / l ^ 3`. -/
lemma weighted_ratio_mixed_bound (n m ad bd ae be q kd ke R l : ℝ) (hl : 0 < l)
    (hmLower : l ≤ m) (hn : |n| ≤ R) (hm : |m| ≤ R)
    (had : |ad| ≤ R) (hbd : |bd| ≤ R) (hae : |ae| ≤ R) (hbe : |be| ≤ R)
    (hq : |q| ≤ R) (hkd : |kd| ≤ R) (hke : |ke| ≤ R) :
    |kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)+
      q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| ≤ 4*R^3/l^2+4*R^4/l^3 := by
  have hR : 0 ≤ R := (abs_nonneg n).trans hn
  have hW (a b k : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) (hk : |k| ≤ R) :
      |k*((a*m-n*b)/m^2)| ≤ 2*R^3/l^2 := by
    have hD := first_ratio_homogeneous_bound n m a b R R l hl hmLower hn hm ha hb
    calc
      _ = |k| * |(a*m-n*b)/m^2| := abs_mul _ _
      _ ≤ R*((2*R/l^2)*R) := mul_le_mul hk hD (abs_nonneg _) hR
      _ = _ := by ring
  have hD := mixed_ratio_homogeneous_bound n m ad bd ae be R R R l hl hmLower hn hm had hbd hae hbe
  have hMixed : |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| ≤ 4*R^4/l^3 := by
    calc
      _ = |q| * |(2*n*bd*be-ad*m*be-ae*m*bd)/m^3| := abs_mul _ _
      _ ≤ R*((4*R/l^3)*R*R) := mul_le_mul hq hD (abs_nonneg _) hR
      _ = _ := by ring
  calc
    _ ≤ |kd*((ae*m-n*be)/m^2)+ke*((ad*m-n*bd)/m^2)|+
        |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| := abs_add_le _ _
    _ ≤ (|kd*((ae*m-n*be)/m^2)|+|ke*((ad*m-n*bd)/m^2)|)+
        |q*((2*n*bd*be-ad*m*be-ae*m*bd)/m^3)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (2*R^3/l^2+2*R^3/l^2)+4*R^4/l^3 :=
      add_le_add (add_le_add (hW ae be kd hae hbe hkd) (hW ad bd ke had hbd hke)) hMixed
    _ = _ := by ring


/-- Assume [`l` is positive](hyp:hl); [`R` is positive](hyp:hR); [`l` is at most `m`](hyp:hmLower); [`|n|` is at most `R`](hyp:hn); [`|m|` is at most `R`](hyp:hm); [`|q|` is at most `R`](hyp:hq); [`|ad|` is at most `R`](hyp:had); [`|bd|` is at most `R`](hyp:hbd); [`|ae|` is at most `R`](hyp:hae); [`|be|` is at most `R`](hyp:hbe); [`|kd|` is at most `R`](hyp:hkd); [`|ke|` is at most `R`](hyp:hke); [`|s|` is at most `min 1 (l/(4*R))`](hyp:hs); [`|t|` is at most `min 1 (l/(4*R))`](hyp:ht). Then [Gives one closed parameter rectangle on which affine coefficients remain bounded and the denominator stays above half its original lower bound](goal). -/
lemma affine_rectangle_coefficient_bounds (n m q ad bd ae be kd ke R l s t : ℝ)
    (hl : 0 < l) (hR : 0 < R) (hmLower : l ≤ m)
    (hn : |n| ≤ R) (hm : |m| ≤ R) (hq : |q| ≤ R)
    (had : |ad| ≤ R) (hbd : |bd| ≤ R) (hae : |ae| ≤ R) (hbe : |be| ≤ R)
    (hkd : |kd| ≤ R) (hke : |ke| ≤ R)
    (hs : |s| ≤ min 1 (l/(4*R))) (ht : |t| ≤ min 1 (l/(4*R))) :
    l/2 ≤ m+s*bd+t*be ∧ |n+s*ad+t*ae| ≤ 3*R ∧
      |m+s*bd+t*be| ≤ 3*R ∧ |q+s*kd+t*ke| ≤ 3*R := by
  have hsOne := hs.trans (min_le_left _ _)
  have htOne := ht.trans (min_le_left _ _)
  have hsCap := hs.trans (min_le_right _ _)
  have htCap := ht.trans (min_le_right _ _)
  have hStep (v w : ℝ) (hv : |v| ≤ l/(4*R)) (hw : |w| ≤ R) : |v*w| ≤ l/4 := by
    calc
      |v*w| = |v| * |w| := abs_mul _ _
      _ ≤ (l/(4*R))*R := mul_le_mul hv hw (abs_nonneg _) (by positivity)
      _ = l/4 := by field_simp
  have hAbs (v w z : ℝ) (hv : |v| ≤ R) (hw : |w| ≤ R) (hz : |z| ≤ R) :
      |v+s*w+t*z| ≤ 3*R := by
    calc
      _ ≤ |v+s*w|+|t*z| := abs_add_le _ _
      _ ≤ |v|+|s*w|+|t*z| := add_le_add (abs_add_le _ _) le_rfl
      _ = |v|+|s| * |w|+|t| * |z| := by rw [abs_mul,abs_mul]
      _ ≤ R+1*R+1*R := add_le_add
        (add_le_add hv (mul_le_mul hsOne hw (abs_nonneg _) zero_le_one))
        (mul_le_mul htOne hz (abs_nonneg _) zero_le_one)
      _ = 3*R := by ring
  have hsB := hStep s bd hsCap hbd
  have htB := hStep t be htCap hbe
  refine ⟨?_,hAbs n ad ae hn had hae,hAbs m bd be hm hbd hbe,hAbs q kd ke hq hkd hke⟩
  linarith [neg_abs_le (s*bd),neg_abs_le (t*be)]

end Papers.GeneralFunctional.AteTargetRegularityComponents

namespace Papers.GeneralFunctional.AteTargetRegularityComponents

/-- With [for every `(b : Bool)`, measurability of `(n b)`](hyp:hn); [for every `(b : Bool)`, measurability of `(m b)`](hyp:hm); [for every `(b : Bool)`, measurability of `(ad b)`](hyp:had); [for every `(b : Bool)`, measurability of `(bd b)`](hyp:hbd); [for every `(b : Bool)`, measurability of `(ae b)`](hyp:hae); [for every `(b : Bool)`, measurability of `(be b)`](hyp:hbe); [measurability of `w`](hyp:hw); [measurability of `kd`](hyp:hkd); [measurability of `ke`](hyp:hke); [strict positivity of `R`](hyp:hR); [strict positivity of `l`](hyp:hl); [for almost every `x` under `μ`, for every `(b : Bool)`, the bound `l ≤ m b x` and the bound `|n b x| ≤ R` and the bound `|m b x| ≤ R` and the bound `|w x| ≤ R` and the bound `|ad b x| ≤ R` and the bound `|bd b x| ≤ R` and the bound `|ae b x| ≤ R` and the bound `|be b x| ≤ R` and the bound `|kd x| ≤ R` and the bound `|ke x| ≤ R`](hyp:hCoeff), [Derives measurable actual derivatives and integrable envelopes on one closed rectangle, with a single parameter-independent full-measure set](goal). -/
lemma weighted_binary_rectangle_data {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (n m ad bd ae be : Bool → X → ℝ) (w kd ke : X → ℝ)
    (hn : ∀ b, Measurable (n b)) (hm : ∀ b, Measurable (m b))
    (had : ∀ b, Measurable (ad b)) (hbd : ∀ b, Measurable (bd b))
    (hae : ∀ b, Measurable (ae b)) (hbe : ∀ b, Measurable (be b))
    (hw : Measurable w) (hkd : Measurable kd) (hke : Measurable ke)
    (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hCoeff : ∀ᵐ x ∂μ, ∀ b : Bool,
      l ≤ m b x ∧ |n b x| ≤ R ∧ |m b x| ≤ R ∧ |w x| ≤ R ∧
      |ad b x| ≤ R ∧ |bd b x| ≤ R ∧ |ae b x| ≤ R ∧ |be b x| ≤ R ∧
      |kd x| ≤ R ∧ |ke x| ≤ R) :
    let F := fun s t x =>
      (w x+s*kd x+t*ke x)*((n true x+s*ad true x+t*ae true x)/(m true x+s*bd true x+t*be true x))-
      (w x+s*kd x+t*ke x)*((n false x+s*ad false x+t*ae false x)/(m false x+s*bd false x+t*be false x))
    ∃ δ : ℝ, 0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μ ∧ Integrable B₁ μ ∧ Integrable B₂ μ ∧
      (∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μ) ∧
      (∀ᵐ x ∂μ, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  dsimp only
  let N := fun (b : Bool) (s t : ℝ) (x : X) => n b x+s*ad b x+t*ae b x
  let M := fun (b : Bool) (s t : ℝ) (x : X) => m b x+s*bd b x+t*be b x
  let Q := fun (s t : ℝ) (x : X) => w x+s*kd x+t*ke x
  let W := fun (b : Bool) (s t : ℝ) (x : X) => Q s t x*(N b s t x/M b s t x)
  let F := fun (s t : ℝ) (x : X) => W true s t x-W false s t x
  let D1 := fun (b : Bool) (s t : ℝ) (x : X) =>
    ke x*(N b s t x/M b s t x)+Q s t x*((ae b x*M b s t x-N b s t x*be b x)/(M b s t x)^2)
  let D2 := fun (b : Bool) (s t : ℝ) (x : X) =>
    kd x*((ae b x*M b s t x-N b s t x*be b x)/(M b s t x)^2)+
    ke x*((ad b x*M b s t x-N b s t x*bd b x)/(M b s t x)^2)+
    Q s t x*((2*N b s t x*bd b x*be b x-ad b x*M b s t x*be b x-ae b x*M b s t x*bd b x)/(M b s t x)^3)
  let δ := min 1 (l/(4*R))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hl (by positivity))
  let C0 := (3*R)^2/(l/2)
  let C1 := (3*R)^2/(l/2)+2*(3*R)^3/(l/2)^2
  let C2 := 4*(3*R)^3/(l/2)^2+4*(3*R)^4/(l/2)^3
  have hR3 : R ≤ 3*R := by linarith
  have hNM (b : Bool) (s t : ℝ) : Measurable (N b s t) :=
    ((hn b).add ((had b).const_mul s)).add ((hae b).const_mul t)
  have hMM (b : Bool) (s t : ℝ) : Measurable (M b s t) :=
    ((hm b).add ((hbd b).const_mul s)).add ((hbe b).const_mul t)
  have hQM (s t : ℝ) : Measurable (Q s t) := (hw.add (hkd.const_mul s)).add (hke.const_mul t)
  have hWM (b : Bool) (s t : ℝ) : Measurable (W b s t) := (hQM s t).mul ((hNM b s t).div (hMM b s t))
  have hE1M (b : Bool) (s t : ℝ) :
      Measurable (fun x => (ae b x*M b s t x-N b s t x*be b x)/(M b s t x)^2) :=
    (((hae b).mul (hMM b s t)).sub ((hNM b s t).mul (hbe b))).div ((hMM b s t).pow_const 2)
  have hD1M (b : Bool) (s t : ℝ) : Measurable (D1 b s t) :=
    (hke.mul ((hNM b s t).div (hMM b s t))).add ((hQM s t).mul (hE1M b s t))
  have hA1M (b : Bool) (s t : ℝ) :
      Measurable (fun x => (ad b x*M b s t x-N b s t x*bd b x)/(M b s t x)^2) :=
    (((had b).mul (hMM b s t)).sub ((hNM b s t).mul (hbd b))).div ((hMM b s t).pow_const 2)
  have hE2M (b : Bool) (s t : ℝ) :
      Measurable (fun x => (2*N b s t x*bd b x*be b x-ad b x*M b s t x*be b x-ae b x*M b s t x*bd b x)/(M b s t x)^3) :=
    ((((((hNM b s t).const_mul 2).mul (hbd b)).mul (hbe b)).sub
      (((had b).mul (hMM b s t)).mul (hbe b))).sub
      (((hae b).mul (hMM b s t)).mul (hbd b))).div ((hMM b s t).pow_const 3)
  have hD2M (b : Bool) (s t : ℝ) : Measurable (D2 b s t) :=
    ((hkd.mul (hE1M b s t)).add (hke.mul (hA1M b s t))).add ((hQM s t).mul (hE2M b s t))
  have hPackets : ∀ᵐ x ∂μ, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
      HasDerivAt (fun v => F s v x) (D1 true s t x-D1 false s t x) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v x) t) (D2 true s t x-D2 false s t x) s ∧
      |F s t x| ≤ 2*C0 ∧ |D1 true s t x-D1 false s t x| ≤ 2*C1 ∧
      |D2 true s t x-D2 false s t x| ≤ 2*C2 := by
    filter_upwards [hCoeff] with x hx
    intro s t hs ht
    have hShift (b : Bool) : l/2 ≤ M b s t x ∧ |N b s t x| ≤ 3*R ∧
        |M b s t x| ≤ 3*R ∧ |Q s t x| ≤ 3*R := by
      obtain ⟨hmL,hnR,hmR,hwR,hadR,hbdR,haeR,hbeR,hkdR,hkeR⟩ := hx b
      exact affine_rectangle_coefficient_bounds _ _ _ _ _ _ _ _ _ R l s t
        hl hR hmL hnR hmR hwR hadR hbdR haeR hbeR hkdR hkeR hs ht
    have hNZ (b : Bool) : M b s t x ≠ 0 := ((half_pos hl).trans_le (hShift b).1).ne'
    have hD : HasDerivAt (fun v => F s v x) (D1 true s t x-D1 false s t x) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t) (D2 true s t x-D2 false s t x) s :=
      weighted_binary_ratio_partials (fun b => n b x) (fun b => m b x) (fun b => ad b x)
        (fun b => bd b x) (fun b => ae b x) (fun b => be b x) (w x) (kd x) (ke x) s t hNZ
    have hArm0 (b : Bool) : |W b s t x| ≤ C0 :=
      weighted_ratio_value_bound _ _ _ (3*R) (l/2) (half_pos hl)
        (hShift b).1 (hShift b).2.1 (hShift b).2.2.2
    have hArm1 (b : Bool) : |D1 b s t x| ≤ C1 := by
      obtain ⟨_hmL,_hnR,_hmR,_hwR,_hadR,_hbdR,haeR,hbeR,_hkdR,hkeR⟩ := hx b
      exact weighted_ratio_first_bound _ _ _ _ _ _ (3*R) (l/2) (half_pos hl)
        (hShift b).1 (hShift b).2.1 (hShift b).2.2.1 (haeR.trans hR3) (hbeR.trans hR3)
        (hShift b).2.2.2 (hkeR.trans hR3)
    have hArm2 (b : Bool) : |D2 b s t x| ≤ C2 := by
      obtain ⟨_hmL,_hnR,_hmR,_hwR,hadR,hbdR,haeR,hbeR,hkdR,hkeR⟩ := hx b
      exact weighted_ratio_mixed_bound _ _ _ _ _ _ _ _ _ (3*R) (l/2) (half_pos hl)
        (hShift b).1 (hShift b).2.1 (hShift b).2.2.1 (hadR.trans hR3) (hbdR.trans hR3)
        (haeR.trans hR3) (hbeR.trans hR3) (hShift b).2.2.2 (hkdR.trans hR3) (hkeR.trans hR3)
    refine ⟨hD.1,hD.2,?_,?_,?_⟩
    · exact (abs_sub _ _).trans ((add_le_add (hArm0 true) (hArm0 false)).trans_eq (by ring))
    · exact (abs_sub _ _).trans ((add_le_add (hArm1 true) (hArm1 false)).trans_eq (by ring))
    · exact (abs_sub _ _).trans ((add_le_add (hArm2 true) (hArm2 false)).trans_eq (by ring))
  refine ⟨δ,hδ,(fun _ => 2*C0),(fun _ => 2*C1),(fun _ => 2*C2),
    integrable_const _,integrable_const _,integrable_const _,?_,?_⟩
  · intro s t hs ht
    have he1 : (fun x => D1 true s t x-D1 false s t x) =ᵐ[μ]
        (fun x => deriv (fun v => F s v x) t) :=
      hPackets.mono fun x hx => (hx s t hs ht).1.deriv.symm
    have he2 : (fun x => D2 true s t x-D2 false s t x) =ᵐ[μ]
        (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) :=
      hPackets.mono fun x hx => (hx s t hs ht).2.1.deriv.symm
    exact ⟨((hWM true s t).sub (hWM false s t)).aestronglyMeasurable,
      (((hD1M true s t).sub (hD1M false s t)).aestronglyMeasurable.congr he1),
      (((hD2M true s t).sub (hD2M false s t)).aestronglyMeasurable.congr he2)⟩
  · filter_upwards [hPackets] with x hx
    intro s t hs ht
    obtain ⟨h1,h2,h0,hb1,hb2⟩ := hx s t hs ht
    refine ⟨h1.differentiableAt.hasDerivAt,h2.differentiableAt.hasDerivAt,h0,?_,?_⟩
    · rwa [h1.deriv]
    · rwa [h2.deriv]

end Papers.GeneralFunctional.AteTargetRegularityComponents
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteTargetRegularityComponents

/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift). Then [Identifies every admissible raw target density with the raw training marginal almost everywhere under the original no-shift coupling](goal).

In notation: `q =ᵐ[μX.prod Measure.count] marginalDensity Measure.count p`. -/
lemma binary_target_density_ae_marginal {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P) :
    q =ᵐ[μX.prod (Measure.count : Measure Bool)] marginalDensity (Measure.count : Measure Bool) p := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) P p hAd.2.1
  have hRep : RepresentsDensity (μX.prod (Measure.count : Measure Bool)) Q
      (marginalDensity (Measure.count : Measure Bool) p) := by
    rw [hNoShift]
    exact hMarg
  exact (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hAd.2.2.1).symm.trans
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q _ hRep)

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift). Then [Derives all binary joint and target cell bounds on one covariate full-measure set from the original admissible presentation](goal).

In notation: `∀ᵐ (x : X) ∂μX, (∀ (dy : Bool × Bool), l / 2 ≤ p ((x, dy.1), dy.2) ∧ p ((x, dy.1), dy.2) ≤ 2 * u) ∧ ∀ (d : Bool), l ≤ q (x, d) ∧ q (x, d) ≤ 4 * |u|`. -/
lemma binary_base_slice_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P) :
    ∀ᵐ x ∂μX,
      (∀ dy : Bool × Bool, l/2 ≤ p ((x,dy.1),dy.2) ∧ p ((x,dy.1),dy.2) ≤ 2*u) ∧
      (∀ d : Bool, l ≤ q (x,d) ∧ q (x,d) ≤ 4*|u|) := by
  have hEq := binary_target_density_ae_marginal μX l u model P Q p q hAd hNoShift
  have hBounds := AteRieszComponents.binary_candidate_marginal_bounds μX l u hl model P Q p q hAd
  have hQ : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), l ≤ q z ∧ q z ≤ 4*|u| := by
    filter_upwards [hEq,hBounds] with z hz hB
    rwa [hz]
  have hQx := (Measure.ae_ae_of_ae_prod hQ).mono fun _ h => Measure.ae_count_iff.mp h
  filter_upwards [hAd.2.2.2,hQx] with x hx hq
  exact ⟨fun dy => hx.1 dy,hq⟩

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd), [Bounds every training and target direction cell by the original finite direction norm on one covariate full-measure set](goal). -/
lemma finite_direction_cell_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d) :
    let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    ∀ᵐ x ∂μX,
      (∀ dy : Bool × Bool, |d.1 ((x,dy.1),dy.2)| ≤ N) ∧
      (∀ b : Bool, |d.2 (x,b)| ≤ N) := by
  dsimp only
  let N := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hBounds := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hJ := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 N hN hBounds.1
  have hJz := (Measure.ae_ae_of_ae_prod hJ).mono fun _ h => Measure.ae_count_iff.mp h
  have hJx := (Measure.ae_ae_of_ae_prod hJz).mono fun _ h => Measure.ae_count_iff.mp h
  have hKz := Case1FeasibilityComponents.ae_abs_of_top_bound
    (μX.prod (Measure.count : Measure Bool)) d.2 N hN hBounds.2
  have hKx := (Measure.ae_ae_of_ae_prod hKz).mono fun _ h => Measure.ae_count_iff.mp h
  filter_upwards [hJx,hKx] with x hj hk
  exact ⟨fun dy => hj dy.1 dy.2,hk⟩

end Papers.GeneralFunctional.AteTargetRegularityComponents

namespace Papers.GeneralFunctional.AteTargetRegularityComponents
open AteApplicationComponents AteTargetSliceComponents

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [`Q` equals `trainingMarginal P`](hyp:hNoShift); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he). Then [Bounds both arms and both finite directions on one fixed full-measure set without restricting candidate covariate marginals or raw versions](goal). -/
lemma binary_target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μX, ∀ b : Bool,
      let n := p ((x,b),true)
      let m := p ((x,b),false)+p ((x,b),true)
      let w := q (x,false)+q (x,true)
      let ad := d.1 ((x,b),true)
      let bd := d.1 ((x,b),false)+d.1 ((x,b),true)
      let ae := e.1 ((x,b),true)
      let be := e.1 ((x,b),false)+e.1 ((x,b),true)
      let kd := d.2 (x,false)+d.2 (x,true)
      let ke := e.2 (x,false)+e.2 (x,true)
      l ≤ m ∧ |n| ≤ R ∧ |m| ≤ R ∧ |w| ≤ R ∧ |ad| ≤ R ∧ |bd| ≤ R ∧
        |ae| ≤ R ∧ |be| ≤ R ∧ |kd| ≤ R ∧ |ke| ≤ R := by
  let D := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let E := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  let R := 1+8*|u|+4*D+4*E
  have hR : 0 < R := by dsimp only [R];positivity
  have hBase := binary_base_slice_bounds μX l u hl model P Q p q hAd hNoShift
  have hD : ∀ᵐ x ∂μX, (∀ dy : Bool × Bool, |d.1 ((x,dy.1),dy.2)| ≤ D) ∧
      (∀ b : Bool, |d.2 (x,b)| ≤ D) := finite_direction_cell_bounds μX normG normK hG hK d hd
  have hE : ∀ᵐ x ∂μX, (∀ dy : Bool × Bool, |e.1 ((x,dy.1),dy.2)| ≤ E) ∧
      (∀ b : Bool, |e.2 (x,b)| ≤ E) := finite_direction_cell_bounds μX normG normK hG hK e he
  refine ⟨R,hR,?_⟩
  filter_upwards [hBase,hD,hE] with x hx hdx hex
  intro b
  dsimp only
  have hp0 := hx.1 (b,false)
  have hp1 := hx.1 (b,true)
  have hq0 := hx.2 false
  have hq1 := hx.2 true
  have hU := le_abs_self u
  have hP0 : 0 ≤ p ((x,b),false) := by linarith
  have hP1 : 0 ≤ p ((x,b),true) := by linarith
  have hQ0 : 0 ≤ q (x,false) := hl.le.trans hq0.1
  have hQ1 : 0 ≤ q (x,true) := hl.le.trans hq1.1
  dsimp only [R]
  refine ⟨by linarith,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg hP1]
    linarith [abs_nonneg u]
  · rw [abs_of_nonneg (add_nonneg hP0 hP1)]
    linarith [abs_nonneg u]
  · rw [abs_of_nonneg (add_nonneg hQ0 hQ1)]
    linarith [abs_nonneg u]
  · linarith [hdx.1 (b,true),abs_nonneg u]
  · exact (abs_add_le _ _).trans (by linarith [hdx.1 (b,false),hdx.1 (b,true),abs_nonneg u])
  · linarith [hex.1 (b,true),abs_nonneg u]
  · exact (abs_add_le _ _).trans (by linarith [hex.1 (b,false),hex.1 (b,true),abs_nonneg u])
  · exact (abs_add_le _ _).trans (by linarith [hdx.2 false,hdx.2 true,abs_nonneg u])
  · exact (abs_add_le _ _).trans (by linarith [hex.2 false,hex.2 true,abs_nonneg u])

/-- [Expresses the original literal two-parameter binary slice target as the difference of the two correctly weighted affine ratios](goal). -/
lemma binary_target_slice_two_parameter_curve {X : Type*}
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (d e : RawDirection (X × Bool) Bool) (s t : ℝ) (x : X) :
    binaryTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 =
    let w := q (x,false)+q (x,true)+s*(d.2 (x,false)+d.2 (x,true))+t*(e.2 (x,false)+e.2 (x,true))
    let v := fun b : Bool => (p ((x,b),true)+s*d.1 ((x,b),true)+t*e.1 ((x,b),true))/
      ((p ((x,b),false)+p ((x,b),true))+s*(d.1 ((x,b),false)+d.1 ((x,b),true))+
        t*(e.1 ((x,b),false)+e.1 ((x,b),true)))
    w*v true-w*v false := by
  dsimp only
  change ((Definitions.twoParameterDensity q d.2 e.2 s t) (x,false)+
      (Definitions.twoParameterDensity q d.2 e.2 s t) (x,true))*
    (rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) (x,true)-
      rawGamma binaryGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) (x,false)) = _
  rw [binary_rawGamma_two_parameter_curve]
  dsimp only [Definitions.twoParameterDensity]
  ring

end Papers.GeneralFunctional.AteTargetRegularityComponents

namespace Papers.GeneralFunctional.AteTargetRegularityComponents
open AteTargetSliceComponents

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hNoShift); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he), [Derives the original binary slice target derivatives, measurability and common integrable envelopes for each admitted finite direction pair](goal). -/
lemma binary_slice_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q) (hNoShift : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d e : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    let F := fun s t x => binaryTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ, 0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μX ∧ Integrable B₁ μX ∧ Integrable B₂ μX ∧
      (∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  obtain ⟨R,hR,hCoeff⟩ := binary_target_coefficients μX l u hl model P Q p q hAd hNoShift normG normK hG hK d e hd he
  have hp : Measurable p := hAd.2.1.1
  have hq : Measurable q := hAd.2.2.1.1
  have hpc (b y : Bool) : Measurable (fun x : X => p ((x,b),y)) :=
    hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hdc (b y : Bool) : Measurable (fun x : X => d.1 ((x,b),y)) :=
    hd.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hec (b y : Bool) : Measurable (fun x : X => e.1 ((x,b),y)) :=
    he.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hqc (b : Bool) : Measurable (fun x : X => q (x,b)) :=
    hq.comp (measurable_id.prodMk measurable_const)
  have hkdc (b : Bool) : Measurable (fun x : X => d.2 (x,b)) :=
    hd.2.2.1.comp (measurable_id.prodMk measurable_const)
  have hkec (b : Bool) : Measurable (fun x : X => e.2 (x,b)) :=
    he.2.2.1.comp (measurable_id.prodMk measurable_const)
  dsimp only
  simp_rw [binary_target_slice_two_parameter_curve]
  exact weighted_binary_rectangle_data μX
    (fun b x => p ((x,b),true)) (fun b x => p ((x,b),false)+p ((x,b),true))
    (fun b x => d.1 ((x,b),true)) (fun b x => d.1 ((x,b),false)+d.1 ((x,b),true))
    (fun b x => e.1 ((x,b),true)) (fun b x => e.1 ((x,b),false)+e.1 ((x,b),true))
    (fun x => q (x,false)+q (x,true)) (fun x => d.2 (x,false)+d.2 (x,true))
    (fun x => e.2 (x,false)+e.2 (x,true))
    (fun b => hpc b true) (fun b => (hpc b false).add (hpc b true))
    (fun b => hdc b true) (fun b => (hdc b false).add (hdc b true))
    (fun b => hec b true) (fun b => (hec b false).add (hec b true))
    ((hqc false).add (hqc true)) ((hkdc false).add (hkdc true)) ((hkec false).add (hkec true))
    R l hR hl hCoeff

/-- Assume [positivity `0 < l`](hyp:hl), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [the quantified identities and implications `∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1`](hyp:hNoShift). Then [Proves the exact original binary dominated slice differentiation predicate on every prescribed regular base and feasible direction rectangle](goal).

The conclusion in notation is `Assumptions.SliceDifferentiationUnderIntegral μX Measure.count Measure.count (binarySliceClass l u) model phat qhat normG normK r AteTargetSliceComponents.binaryTargetSlice`. -/
lemma binary_slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (r : ℝ) (hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1) :
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r binaryTargetSlice := by
  intro P Q p q hbase d e hd he hrect
  obtain ⟨δ,hδ,B₀,B₁,B₂,hB₀,hB₁,hB₂,hmeas,hAE⟩ :=
    binary_slice_rectangle_data μX l u hl model P Q p q hbase.1 (hNoShift (P,Q) hbase.1.1)
      normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hrect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B₀,B₁,B₂,hB₀,hB₁,hB₂,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hmeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht =>
      hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

/-- Assume [the density representation `RepresentsDensity (binaryReference μX) Phat phat`](hyp:hp), and [positivity `0 < l`](hyp:hl), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK). Then [Proves the original slice differentiation and actual target twice differentiability predicates for the unchanged concrete binary model and selectors](goal).

The conclusion in notation is `have p := binaryPresentation μX Phat phat; have q := applicationDensity (μX.prod Measure.count) fun x => True; have model := noShiftLocalModel (binaryLocalLaws μX phat r l u); have γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P); have χ := Definitions.CsTargetFunctional armContrastMap γ; Assumptions.SliceDifferentiationUnderIntegral μX Measure.count Measure.count (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK r AteTargetSliceComponents.binaryTargetSlice ∧ Assumptions.TargetTwiceDifferentiable μX Measure.count Measure.count (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χ r`. -/
lemma concrete_binary_slice_and_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat) (l u r : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞)
    (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK r binaryTargetSlice ∧
    Assumptions.TargetTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model (p Phat) (q (trainingMarginal Phat)) normG normK χ r := by
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hNoShift : ∀ PQ ∈ model, PQ.2=trainingMarginal PQ.1 := by
    intro PQ hPQ
    exact hPQ.2
  have hDom := binary_slice_differentiation_under_integral μX l u hl model (p Phat) (q (trainingMarginal Phat)) normG normK hG hK r hNoShift
  have hRep := concrete_binary_target_slice_representation μX Phat phat hp l u r hl
  exact ⟨hDom,TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model
    (p Phat) (q (trainingMarginal Phat)) normG normK r armContrastMap
    (fun P => Definitions.selectedGamma binaryGammaSlice (p P)) binaryTargetSlice hRep hDom⟩

end Papers.GeneralFunctional.AteTargetRegularityComponents
