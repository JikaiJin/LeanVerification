module
public import Papers.GeneralFunctional.Helpers.EQDModel
public import Papers.GeneralFunctional.DensityPresentationComponents
public import Papers.GeneralFunctional.WeakDensityVersionComponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.EReal.Inv
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdFeasibilityComponents
/-- Assume [the weak interval derivative identity (`HasWeakIntervalDerivative f df`)](hyp:hf). Then [Scalar multiplication preserves the weak interval derivative identity](goal).

In notation: `HasWeakIntervalDerivative (fun t => a * f t) fun t => a * df t`. -/
lemma weak_scale {f df : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df) (a : ℝ) :
    HasWeakIntervalDerivative (fun t => a * f t) (fun t => a * df t) := by
  refine ⟨hf.1.const_mul a,hf.2.1.const_mul a,?_⟩
  intro φ hφ hc hs
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  rw [hf.2.2 φ hφ hc hs]
  ring
/-- With [`df` being a genuine weak derivative of `f` on the unit interval](hyp:hf); [`dg` being a genuine weak derivative of `g` on the unit interval](hyp:hg), [The conclusion gives `fun t => df t + dg t` being a genuine weak derivative of `(fun t => f t + g t)` on the unit interval](goal). -/
lemma weak_add {f g df dg : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df)
    (hg : HasWeakIntervalDerivative g dg) :
    HasWeakIntervalDerivative (fun t => f t + g t) (fun t => df t + dg t) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using
    WeakDensityVersionComponents.weak_sub hf (weak_scale hg (-1))
/-- Assume [`df` is a weak interval derivative of `f`](hyp:hf); [`dg` is a weak interval derivative of `g`](hyp:hg). Then [The same real linear combination of two weak interval derivative pairs is again a weak interval derivative pair](goal). -/
lemma weak_linear {f g df dg : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df)
    (hg : HasWeakIntervalDerivative g dg) (a b : ℝ) :
    HasWeakIntervalDerivative (fun t => a * f t + b * g t) (fun t => a * df t + b * dg t) :=
  weak_add (weak_scale hf a) (weak_scale hg b)
/-- Assume [genuine weak dose, outcome, and second outcome derivative identities for the raw density (`EqdWeakDerivatives μX p px py pyy`)](hyp:hp); [genuine weak dose, outcome, and second outcome derivative identities for the raw density (`EqdWeakDerivatives μX q qx qy qyy`)](hyp:hq). Then [Linear combinations of two EQD weak density jets preserve all three weak derivative identities with the same linear combinations of their derivative components](goal).

In notation: `EqdWeakDerivatives μX (fun o => a * p o + b * q o) (fun o => a * px o + b * qx o) (fun o => a * py o + b * qy o) fun o => a * pyy o + b * qyy o`. -/
lemma eqd_weak_linear {X : Type*} [MeasurableSpace X] (μX : Measure X)
    {p px py pyy q qx qy qyy : (X × ℝ) × ℝ → ℝ}
    (hp : EqdWeakDerivatives μX p px py pyy) (hq : EqdWeakDerivatives μX q qx qy qyy) (a b : ℝ) :
    EqdWeakDerivatives μX (fun o => a * p o + b * q o)
      (fun o => a * px o + b * qx o) (fun o => a * py o + b * qy o) (fun o => a * pyy o + b * qyy o) := by
  obtain ⟨hpx,hpy,hpyy,hpX,hpY⟩ := hp
  obtain ⟨hqx,hqy,hqyy,hqX,hqY⟩ := hq
  refine ⟨(measurable_const.mul hpx).add (measurable_const.mul hqx),
    (measurable_const.mul hpy).add (measurable_const.mul hqy),
    (measurable_const.mul hpyy).add (measurable_const.mul hqyy),?_,?_⟩
  · filter_upwards [hpX,hqX] with x hpx hqx
    filter_upwards [hpx,hqx] with y hp hq
    exact weak_linear hp hq a b
  · filter_upwards [hpY,hqY] with z hp hq
    exact ⟨weak_linear hp.1 hq.1 a b,weak_linear hp.2 hq.2 a b⟩
/-- Assume [the specified weak derivative witnesses and a positive exact essential infimum of the five density and derivative slacks (`Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ`)](hyp:hs). Then [The density and all three displayed derivatives retain the stated common slack almost everywhere](goal).

The conclusion in notation is `∀ᵐ (o : (X × ℝ) × ℝ) ∂(μX.prod intervalReference).prod intervalReference, Δ ≤ p o - l / 2 ∧ Δ ≤ 2 * u - p o ∧ Δ ≤ 2 * CX - |px o| ∧ Δ ≤ 2 * CY₁ - |py o| ∧ Δ ≤ 2 * CY₂ - |pyy o|`. -/
lemma slack_bounds {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (p px py pyy : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ Δ : ℝ)
    (hs : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ) :
    ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      Δ ≤ p o - l / 2 ∧ Δ ≤ 2 * u - p o ∧ Δ ≤ 2 * CX - |px o| ∧
      Δ ≤ 2 * CY₁ - |py o| ∧ Δ ≤ 2 * CY₂ - |pyy o| := by
  have h := ae_essInf_le (μ := (μX.prod intervalReference).prod intervalReference)
    (f := fun o => (min (p o - l / 2) (min (2 * u - p o)
      (min (2 * CX - |px o|) (min (2 * CY₁ - |py o|) (2 * CY₂ - |pyy o|)))) : EReal))
  rw [← hs.2.1] at h
  filter_upwards [h] with o ho
  rcases le_min_iff.mp ho with ⟨h1,hrest⟩
  rcases le_min_iff.mp hrest with ⟨h2,hrest⟩
  rcases le_min_iff.mp hrest with ⟨h3,hrest⟩
  rcases le_min_iff.mp hrest with ⟨h4,h5⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_sub,EReal.coe_mul,EReal.coe_div,show ((2 : ℝ) : EReal) = 2 from rfl] using h1
  · apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_sub,EReal.coe_mul,EReal.coe_div,show ((2 : ℝ) : EReal) = 2 from rfl] using h2
  · apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_sub,EReal.coe_mul,EReal.coe_div,show ((2 : ℝ) : EReal) = 2 from rfl] using h3
  · apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_sub,EReal.coe_mul,EReal.coe_div,show ((2 : ℝ) : EReal) = 2 from rfl] using h4
  · apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_sub,EReal.coe_mul,EReal.coe_div,show ((2 : ℝ) : EReal) = 2 from rfl] using h5
/-- Assume [`C` is nonnegative](hyp:hC); [`eLpNorm f ⊤ μ` is at most `ENNReal.ofReal C`](hyp:hb). Then [The essential-supremum bound yields the almost-everywhere absolute bound by `C`](goal). -/
lemma ae_abs_le_of_infty_bound {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : E → ℝ) (C : ℝ) (hC : 0 ≤ C) (hb : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂μ, |f x| ≤ C := by
  have hh : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ⊤ μ := by
    simpa only [eLpNorm_exponent_top] using (ae_le_eLpNormEssSup (f := f) (μ := μ))
  filter_upwards [hh] with x hx
  have h := ENNReal.toReal_mono (by simp : ENNReal.ofReal C ≠ ⊤) (hx.trans hb)
  simpa only [toReal_enorm,Real.norm_eq_abs,ENNReal.toReal_ofReal hC] using h
/-- With [the strict bound `eLpNorm f ⊤ μ < ⊤`](hyp:hf), [The conclusion gives for almost every `x` under `μ`, the bound `|f x| ≤ (eLpNorm f ⊤ μ).toReal`](goal). -/
lemma ae_abs_le_infty_toReal {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : E → ℝ) (hf : eLpNorm f ⊤ μ < ⊤) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  apply ae_abs_le_of_infty_bound μ f _ ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hf.ne]
/-- With [for almost every `x` under `μ`, the bound `|f x| ≤ C`](hyp:hb), [The bound `eLpNorm f ⊤ μ ≤ ENNReal.ofReal C` holds](goal). -/
lemma infty_bound_of_ae_abs {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (f : E → ℝ) (C : ℝ) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hb)
/-- Assume [positivity of `r`](hyp:hr); [the numerical bounds `|a| ≤ 2 * C`](hyp:ha); [the numerical bounds `|b| ≤ 2 * C`](hyp:hb). Then [The absolute inverse-radius-scaled difference is at most four times the inverse radius times the common bound](goal).

In notation: `|r⁻¹ * a + -r⁻¹ * b| ≤ 4 * r⁻¹ * C`. -/
lemma scaled_difference_bound (a b C r : ℝ) (hr : 0 < r) (ha : |a| ≤ 2 * C) (hb : |b| ≤ 2 * C) :
    |r⁻¹ * a + (-r⁻¹) * b| ≤ 4 * r⁻¹ * C := by
  rw [show r⁻¹ * a + (-r⁻¹) * b = r⁻¹ * (a - b) by ring,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  calc
    r⁻¹ * |a - b| ≤ r⁻¹ * (|a| + |b|) := mul_le_mul_of_nonneg_left (abs_sub a b) (inv_nonneg.mpr hr.le)
    _ ≤ r⁻¹ * (2 * C + 2 * C) := mul_le_mul_of_nonneg_left (add_le_add ha hb) (inv_nonneg.mpr hr.le)
    _ = 4 * r⁻¹ * C := by ring
/-- With [`r` is positive](hyp:hr); [measurable treatment, first-outcome and second-outcome derivatives satisfying the genuine distributional interval identities on the required almost-everywhere fibres](hyp:hP); [for almost every `o ∂(μX.prod intervalReference).prod intervalReference`, `|px o|` is at most `2 * CX` and `|py o|` is at most `2 * CY₁` and `|pyy o|` is at most `2 * CY₂`](hyp:hPB); [the same density bounds and genuine measurable weak treatment, first-outcome and second-outcome derivatives with their prescribed essential budgets](hyp:hR), [The direction h has measurable genuine weak treatment, first-outcome and second-outcome derivatives whose largest essential norm is at most the nonnegative embedding of 4/r times max(CX,CY₁,CY₂)](goal). -/
lemma direction_of_positive_endpoint {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (p px py pyy h : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ r : ℝ) (hr : 0 < r)
    (hP : EqdWeakDerivatives μX p px py pyy)
    (hPB : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      |px o| ≤ 2 * CX ∧ |py o| ≤ 2 * CY₁ ∧ |pyy o| ≤ 2 * CY₂)
    (hR : EqdWeakDomain μX l u CX CY₁ CY₂ (fun o => p o + r * h o)) :
    ∃ hx hy hyy, EqdWeakDerivatives μX h hx hy hyy ∧
      max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference))
        (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference))
          (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤
        ENNReal.ofReal (4 * r⁻¹ * max CX (max CY₁ CY₂)) := by
  obtain ⟨rx,ry,ryy,hRW,hRB⟩ := hR
  let hx := fun o => r⁻¹ * rx o + (-r⁻¹) * px o
  let hy := fun o => r⁻¹ * ry o + (-r⁻¹) * py o
  let hyy := fun o => r⁻¹ * ryy o + (-r⁻¹) * pyy o
  have hlin := eqd_weak_linear μX hRW hP r⁻¹ (-r⁻¹)
  have hfun : (fun o => r⁻¹ * (p o + r * h o) + (-r⁻¹) * p o) = h := by
    funext o
    field_simp
    ring
  rw [hfun] at hlin
  refine ⟨hx,hy,hyy,hlin,?_⟩
  let K := 4 * r⁻¹ * max CX (max CY₁ CY₂)
  have hb : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      |hx o| ≤ K ∧ |hy o| ≤ K ∧ |hyy o| ≤ K := by
    filter_upwards [hRB,hPB] with o hR hP
    have hbx := scaled_difference_bound (rx o) (px o) CX r hr hR.2.2.1 hP.1
    have hby := scaled_difference_bound (ry o) (py o) CY₁ r hr hR.2.2.2.1 hP.2.1
    have hbyy := scaled_difference_bound (ryy o) (pyy o) CY₂ r hr hR.2.2.2.2 hP.2.2
    have hfac : 0 ≤ 4 * r⁻¹ := by positivity
    exact ⟨hbx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hfac),
      hby.trans (mul_le_mul_of_nonneg_left ((le_max_left CY₁ CY₂).trans (le_max_right CX _)) hfac),
      hbyy.trans (mul_le_mul_of_nonneg_left ((le_max_right CY₁ CY₂).trans (le_max_right CX _)) hfac)⟩
  apply max_le
  · exact infty_bound_of_ae_abs _ hx K (hb.mono fun _ h => h.1)
  · exact max_le (infty_bound_of_ae_abs _ hy K (hb.mono fun _ h => h.2.1))
      (infty_bound_of_ae_abs _ hyy K (hb.mono fun _ h => h.2.2))
/-- Assume [`p` represents the density of `P` relative to `μ`](hyp:hp). Then [A real density representing a probability law has reference integral one](goal). -/
lemma represented_density_integral {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (P : ProbabilityMeasure E) (p : E → ℝ) (hp : RepresentsDensity μ P p) : ∫ o, p o ∂μ = 1 := by
  have hm : (∫⁻ o, ENNReal.ofReal (p o) ∂μ) = 1 := by
    have h := congrArg (fun ν : Measure E => ν Set.univ) hp.2.2
    simpa [withDensity_apply _ MeasurableSet.univ] using h
  rw [integral_eq_lintegral_of_nonneg_ae hp.2.1 hp.1.aestronglyMeasurable,hm]
  norm_num
/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp), and [measurability of `h`](hyp:hhm), and [integrability expressed by `Integrable h μ`](hyp:hhi), and [the identity `(∫ o, h o ∂μ) = 0`](hyp:hh0), and [the almost-everywhere bounds `∀ᵐ o ∂μ, 0 ≤ p o + t * h o`](hyp:hn). Then [The affine signed-density perturbation is represented by a probability measure with the displayed signed-measure identity and density representation](goal).

The conclusion in notation is `∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + t • μ.withDensityᵥ h ∧ RepresentsDensity μ R fun o => p o + t * h o`. -/
lemma affine_probability {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (P : ProbabilityMeasure E) (p h : E → ℝ) (hp : RepresentsDensity μ P p)
    (hhm : Measurable h) (hhi : Integrable h μ) (hh0 : (∫ o, h o ∂μ) = 0)
    (t : ℝ) (hn : ∀ᵐ o ∂μ, 0 ≤ p o + t * h o) :
    ∃ R : ProbabilityMeasure E,
      (R : Measure E).toSignedMeasure = (P : Measure E).toSignedMeasure + t • μ.withDensityᵥ h ∧
      RepresentsDensity μ R (fun o => p o + t * h o) := by
  let g := fun o => p o + t * h o
  have hpm := hp.1
  have hpi := DensityPresentationComponents.represented_density_integrable μ P p hp
  have hgm : Measurable g := hpm.add (measurable_const.mul hhm)
  have hgi : Integrable g μ := hpi.add (hhi.const_mul t)
  have hmass : (∫ o, g o ∂μ) = 1 := by
    rw [integral_add hpi (hhi.const_mul t),integral_const_mul,hh0,represented_density_integral μ P p hp]
    ring
  have hprob : IsProbabilityMeasure (μ.withDensity (fun o => ENNReal.ofReal (g o))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi hn,hmass]
    norm_num
  let R : ProbabilityMeasure E := ⟨μ.withDensity (fun o => ENNReal.ofReal (g o)),hprob⟩
  have hrep : RepresentsDensity μ R g := ⟨hgm,hn,rfl⟩
  refine ⟨R,?_,hrep⟩
  rw [← DensityPresentationComponents.represented_density_signed μ R g hrep]
  change μ.withDensityᵥ (p + (fun o => t * h o)) = _
  rw [withDensityᵥ_add hpi (hhi.const_mul t),DensityPresentationComponents.represented_density_signed μ P p hp]
  congr 1
  simpa only [smul_eq_mul] using withDensityᵥ_smul' (μ := μ) h t
/-- Assume [nonnegativity `0 ≤ LH`](hyp:hLH), and [the quantitative bound `eLpNorm h ⊤ μ < ⊤`](hyp:hfinite), and [the identity `ENNReal.ofReal LH = max (eLpNorm hx ⊤ μ) (max (eLpNorm hy ⊤ μ) (eLpNorm hyy ⊤ μ))`](hyp:hnorm). Then [Almost everywhere, the direction density and its three derivative versions are all bounded in absolute value by max(1,max(the real essential norm of h,LH))](goal).

The conclusion in notation is `have M := max 1 (max (eLpNorm h ⊤ μ).toReal LH); ∀ᵐ (o : E) ∂μ, |h o| ≤ M ∧ |hx o| ≤ M ∧ |hy o| ≤ M ∧ |hyy o| ≤ M`. -/
lemma direction_four_bounds {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (h hx hy hyy : E → ℝ) (LH : ℝ) (hLH : 0 ≤ LH) (hfinite : eLpNorm h ⊤ μ < ⊤)
    (hnorm : ENNReal.ofReal LH = max (eLpNorm hx ⊤ μ) (max (eLpNorm hy ⊤ μ) (eLpNorm hyy ⊤ μ))) :
    let M := max 1 (max (eLpNorm h ⊤ μ).toReal LH)
    ∀ᵐ o ∂μ, |h o| ≤ M ∧ |hx o| ≤ M ∧ |hy o| ≤ M ∧ |hyy o| ≤ M := by
  have hbx : eLpNorm hx ⊤ μ ≤ ENNReal.ofReal LH := by rw [hnorm]; exact le_max_left _ _
  have hby : eLpNorm hy ⊤ μ ≤ ENNReal.ofReal LH := by
    rw [hnorm]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hbyy : eLpNorm hyy ⊤ μ ≤ ENNReal.ofReal LH := by
    rw [hnorm]
    exact (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [ae_abs_le_infty_toReal μ h hfinite,ae_abs_le_of_infty_bound μ hx LH hLH hbx,
    ae_abs_le_of_infty_bound μ hy LH hLH hby,ae_abs_le_of_infty_bound μ hyy LH hLH hbyy] with o hh hx hy hyy
  have hm : (eLpNorm h ⊤ μ).toReal ≤ max 1 (max (eLpNorm h ⊤ μ).toReal LH) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hL : LH ≤ max 1 (max (eLpNorm h ⊤ μ).toReal LH) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hh.trans hm,hx.trans hL,hy.trans hL,hyy.trans hL⟩
/-- Assume [the numerical bounds `Δ ≤ p - l / 2 ∧ Δ ≤ 2 * u - p ∧ Δ ≤ 2 * CX - |px| ∧ Δ ≤ 2 * CY₁ - |py| ∧ Δ ≤ 2 * CY₂ - |pyy|`](hyp:hsl); [the numerical bounds `|h| ≤ M ∧ |hx| ≤ M ∧ |hy| ≤ M ∧ |hyy| ≤ M`](hyp:hb); [the numerical bounds `|t| * M ≤ Δ`](hyp:ht). Then [The affine endpoint satisfies the half lower density bound, doubled upper density bound, and all three doubled derivative budgets](goal).

In notation: `l / 2 ≤ p + t * h ∧ p + t * h ≤ 2 * u ∧ |px + t * hx| ≤ 2 * CX ∧ |py + t * hy| ≤ 2 * CY₁ ∧ |pyy + t * hyy| ≤ 2 * CY₂`. -/
lemma affine_five_bounds (p px py pyy h hx hy hyy l u CX CY₁ CY₂ Δ t M : ℝ)
    (hsl : Δ ≤ p - l / 2 ∧ Δ ≤ 2 * u - p ∧ Δ ≤ 2 * CX - |px| ∧
      Δ ≤ 2 * CY₁ - |py| ∧ Δ ≤ 2 * CY₂ - |pyy|)
    (hb : |h| ≤ M ∧ |hx| ≤ M ∧ |hy| ≤ M ∧ |hyy| ≤ M) (ht : |t| * M ≤ Δ) :
    l / 2 ≤ p + t * h ∧ p + t * h ≤ 2 * u ∧ |px + t * hx| ≤ 2 * CX ∧
      |py + t * hy| ≤ 2 * CY₁ ∧ |pyy + t * hyy| ≤ 2 * CY₂ := by
  have hmul (a : ℝ) (ha : |a| ≤ M) : |t * a| ≤ Δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg t)).trans ht
  have hh := abs_le.mp (hmul h hb.1)
  refine ⟨by linarith [hsl.1,hh.1],by linarith [hsl.2.1,hh.2],?_,?_,?_⟩
  · exact (abs_add_le px (t * hx)).trans (by linarith [hmul hx hb.2.1,hsl.2.2.1])
  · exact (abs_add_le py (t * hy)).trans (by linarith [hmul hy hb.2.2.1,hsl.2.2.2.1])
  · exact (abs_add_le pyy (t * hyy)).trans (by linarith [hmul hyy hb.2.2.2,hsl.2.2.2.2])
/-- Assume [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [the specified weak derivative witnesses and a positive exact essential infimum of the five density and derivative slacks (`Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ`)](hyp:hs), and [positivity `0 < l`](hyp:hl), and [a measurable integrable zero-mass density representing the signed direction, finite essential norm, the specified three weak derivatives, and a nonnegative budget equal in extended-real value to the maximum of their essential norms (`Assumptions.EqdDirectionDensity μX (((μX.prod intervalReference).prod intervalReference).withDensityᵥ h) h hx hy hyy LH`)](hyp:hDir). Then [With M equal to max(1,max(the real essential supremum of |h|,LH)), the radius Δ/M is positive; every signed time of absolute value at most that radius has a probability-law endpoint with exact signed path, represented density p+t h, and membership in the full weak EQD domain](goal).

The conclusion in notation is `have M := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH); 0 < Δ / M ∧ ∀ (t : ℝ), |t| ≤ Δ / M → ∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + t • ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h ∧ (RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R fun o => p o + t * h o) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ fun o => p o + t * h o`. -/
lemma forward_endpoint {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p px py pyy h hx hy hyy : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ Δ LH : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hs : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ)
    (hl : 0 < l)
    (hDir : Assumptions.EqdDirectionDensity μX (((μX.prod intervalReference).prod intervalReference).withDensityᵥ h) h hx hy hyy LH) :
    let M := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH)
    0 < Δ / M ∧ ∀ t : ℝ, |t| ≤ Δ / M →
      ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          t • ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h ∧
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R (fun o => p o + t * h o) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (fun o => p o + t * h o) := by
  obtain ⟨hhm,hhi,_hH,hh0,hfinite,hHW,hnorm,hLH⟩ := hDir
  let μ := (μX.prod intervalReference).prod intervalReference
  let M := max 1 (max (eLpNorm h ⊤ μ).toReal LH)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  refine ⟨div_pos hs.2.2 hM,?_⟩
  intro t ht
  have htM : |t| * M ≤ Δ := (le_div_iff₀ hM).mp ht
  have hBounds := direction_four_bounds μ h hx hy hyy LH hLH hfinite hnorm
  have hSlack := slack_bounds μX p px py pyy l u CX CY₁ CY₂ Δ hs
  have hAff : ∀ᵐ o ∂μ,
      l / 2 ≤ p o + t * h o ∧ p o + t * h o ≤ 2 * u ∧ |px o + t * hx o| ≤ 2 * CX ∧
      |py o + t * hy o| ≤ 2 * CY₁ ∧ |pyy o + t * hyy o| ≤ 2 * CY₂ := by
    filter_upwards [hBounds,hSlack] with o hb hsl
    exact affine_five_bounds _ _ _ _ _ _ _ _ l u CX CY₁ CY₂ Δ t M hsl hb htM
  have hnonneg : ∀ᵐ o ∂μ, 0 ≤ p o + t * h o := hAff.mono fun _ h => by linarith [h.1,hl]
  obtain ⟨R,hSigned,hRep⟩ := affine_probability μ P p h hp hhm hhi hh0 t hnonneg
  refine ⟨R,hSigned,hRep,fun o => px o + t * hx o,fun o => py o + t * hy o,fun o => pyy o + t * hyy o,?_,hAff⟩
  simpa only [one_mul] using eqd_weak_linear μX hs.1 hHW 1 t
end Papers.GeneralFunctional.EqdFeasibilityComponents
