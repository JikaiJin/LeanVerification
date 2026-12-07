module
public import Papers.GeneralFunctional.Helpers.ExampleTargets
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeakIntervalComponents
/-- Assume [`(fun z : X × Set.Icc (0 : ℝ) 1 => f (z.1, z.2))` is measurable](hyp:hf). Then [Measurability on the original interval product gives measurable zero extension without assumptions outside the interval](goal). -/
lemma zero_extension_measurable {X : Type*} [MeasurableSpace X] {f : X × ℝ → ℝ}
    (hf : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => f (z.1, z.2))) :
    Measurable (fun z : X × ℝ => (Set.Icc (0 : ℝ) 1).indicator (fun t => f (z.1, t)) z.2) := by
  classical
  let e : X × Set.Icc (0 : ℝ) 1 → X × ℝ := fun z => (z.1, z.2)
  have he : MeasurableEmbedding e := MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  let g : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => f (z.1, z.2)
  have hm : Measurable (Function.extend e g (fun _ => (0 : ℝ))) := he.measurable_extend hf measurable_const
  have hEq : (fun z : X × ℝ => (Set.Icc (0 : ℝ) 1).indicator (fun t => f (z.1, t)) z.2) =
      Function.extend e g (fun _ => (0 : ℝ)) := by
    funext z
    by_cases hz : z.2 ∈ Set.Icc (0 : ℝ) 1
    · have hh := he.injective.extend_apply g (fun _ => (0 : ℝ)) (z.1, ⟨z.2, hz⟩)
      simpa only [e, g, Set.indicator_of_mem hz] using hh.symm
    · have hn : ¬ ∃ a, e a = z := by
        rintro ⟨⟨x, t⟩, ht⟩
        have hv : (t : ℝ) = z.2 := congrArg Prod.snd ht
        exact hz (hv ▸ t.property)
      rw [Function.extend_apply' g (fun _ => (0 : ℝ)) z hn]
      exact Set.indicator_of_notMem hz _
  rw [hEq]
  exact hm

/-- Assume [measurability (`Measurable F`)](hyp:hF); [measurability (`Measurable a`)](hyp:ha); [measurability (`Measurable b`)](hyp:hb); [the quantified bounds `∀ (x : A), a x ≤ b x`](hyp:hab). Then [Jointly measurable functions have measurable integrals over ordered measurable moving interval endpoints](goal).

In notation: `Measurable fun x => ∫ (v : ℝ) in a x..b x, F (x, v)`. -/
lemma measurable_interval_integral {A : Type*} [MeasurableSpace A]
    (F : A × ℝ → ℝ) (hF : Measurable F) (a b : A → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hab : ∀ x, a x ≤ b x) :
    Measurable (fun x => ∫ v in a x..b x, F (x, v)) := by
  classical
  let S : Set (A × ℝ) := {z | a z.1 < z.2 ∧ z.2 ≤ b z.1}
  have hS : MeasurableSet S := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  let H := S.indicator F
  have hHM : Measurable H := hF.indicator hS
  have hInt : Measurable (fun x => ∫ v : ℝ, H (x, v)) := hHM.stronglyMeasurable.integral_prod_right'.measurable
  have hEq : (fun x => ∫ v in a x..b x, F (x, v)) = (fun x => ∫ v : ℝ, H (x, v)) := by
    funext x
    rw [intervalIntegral.integral_of_le (hab x), ← integral_indicator measurableSet_Ioc]
    congr 1
  rw [hEq]
  exact hInt

/-- Assume [`(fun z : X × Set.Icc (0 : ℝ) 1 => f (z.1, z.2))` is measurable](hyp:hf). Then [Each fixed countable weak-derivative approximation is jointly measurable on the original arbitrary parameter space](goal). -/
lemma measurable_approx {X : Type*} [MeasurableSpace X] {f : X × ℝ → ℝ}
    (hf : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => f (z.1, z.2))) (n : ℕ) :
    Measurable (fun z : X × ℝ => weakIntervalDerivativeApprox (fun t => f (z.1, t)) n z.2) := by
  let F : (X × ℝ) × ℝ → ℝ := fun z =>
    (Set.Icc (0 : ℝ) 1).indicator (fun v => f (z.1.1, v)) z.2
  have hFM : Measurable F := (zero_extension_measurable hf).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let h : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hh : 0 ≤ h := by dsimp only [h]; positivity
  have hr := measurable_interval_integral F hFM (fun z => z.2) (fun z => z.2 + h)
    measurable_snd (measurable_snd.add_const h) (fun _ => by linarith)
  have hl := measurable_interval_integral F hFM (fun z => z.2 - h) (fun z => z.2)
    (measurable_snd.sub_const h) measurable_snd (fun _ => by linarith)
  unfold weakIntervalDerivativeApprox
  exact measurable_const.mul (hr.sub hl)

/-- Assume [the weak interval derivative identity (`HasWeakIntervalDerivative f df`)](hyp:hf); [the weak interval derivative identity (`HasWeakIntervalDerivative f dg`)](hyp:hg). Then [The original weak test identity determines its integrable derivative uniquely on the interval reference](goal).

In notation: `df =ᵐ[intervalReference] dg`. -/
lemma weak_derivative_unique {f df dg : ℝ → ℝ}
    (hf : HasWeakIntervalDerivative f df) (hg : HasWeakIntervalDerivative f dg) :
    df =ᵐ[intervalReference] dg := by
  have hdiff : IntegrableOn (fun x => df x - dg x) (Set.Icc (0 : ℝ) 1) volume := hf.2.1.sub hg.2.1
  have hloc : LocallyIntegrableOn (fun x => df x - dg x) (Set.Ioo (0 : ℝ) 1) volume :=
    (hdiff.mono_set Set.Ioo_subset_Icc_self).locallyIntegrableOn
  have hz : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → df x - dg x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hcomp hsupport
    have hs : Function.support φ ⊆ Set.Ioo (0 : ℝ) 1 := subset_closure.trans hsupport
    have hweakf := hf.2.2 φ hφ hcomp hs
    have hweakg := hg.2.2 φ hφ hcomp hs
    have hdf : IntervalIntegrable df volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf.2.1
    have hdg : IntervalIntegrable dg volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hg.2.1
    have hpi := hdf.mul_continuousOn hφ.continuous.continuousOn
    have hpj := hdg.mul_continuousOn hφ.continuous.continuousOn
    have hEq : (fun x => (df x - dg x) * φ x) = (fun x => df x * φ x - dg x * φ x) := by
      funext x; ring
    have hi : (∫ x in (0 : ℝ)..1, (df x - dg x) * φ x) = 0 := by
      rw [hEq, intervalIntegral.integral_sub hpi hpj]
      linarith
    have hsProd : Function.support (fun x => φ x • (df x - dg x)) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro x hx
      have hφx : x ∈ Function.support φ := by
        intro hzero
        apply hx
        simp [hzero]
      exact Set.Ioo_subset_Ioc_self (hs hφx)
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsProd]
    simpa only [smul_eq_mul, mul_comm] using hi
  change df =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] dg
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hz] with x hx
  intro hxin
  linarith [hx hxin]

/-- Assume [continuous differentiability to the indicated order (`ContDiff ℝ (↑⊤) φ`)](hyp:hφ); [the set inclusion `Function.support φ ⊆ Set.Ioo 0 1`](hyp:hs); [the equality `∫ (x : ℝ), φ x = 0`](hyp:hz). Then [A smooth zero-mean interval test has a smooth compactly supported primitive with the same interval support](goal).

In notation: `∃ ψ, ContDiff ℝ (↑⊤) ψ ∧ HasCompactSupport ψ ∧ Function.support ψ ⊆ Set.Ioo 0 1 ∧ deriv ψ = φ`. -/
lemma zero_mean_test_primitive (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hs : Function.support φ ⊆ Set.Ioo (0 : ℝ) 1) (hz : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      Function.support ψ ⊆ Set.Ioo (0 : ℝ) 1 ∧ deriv ψ = φ := by
  let ψ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, φ u
  have hd (x : ℝ) : HasDerivAt ψ (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
      hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have hderiv : deriv ψ = φ := funext fun x => (hd x).deriv
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun x => (hd x).differentiableAt, by rw [hderiv]; exact hφ⟩
  have hleft (x : ℝ) (hx : x ≤ 0) : ψ x = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall fun u hu => by
      have hu' : u ∈ Set.Ioc x (0 : ℝ) := by simpa only [Set.uIoc_of_ge hx] using hu
      apply Function.notMem_support.mp
      intro hmem
      exact (not_lt_of_ge hu'.2) (hs hmem).1
  have hright (x : ℝ) (hx : 1 ≤ x) : ψ x = 0 := by
    have hs' : Function.support φ ⊆ Set.Ioc (0 : ℝ) x := fun u hu =>
      ⟨(hs hu).1, (hs hu).2.le.trans hx⟩
    exact (intervalIntegral.integral_eq_integral_of_support_subset hs').trans hz
  have hsupport : Function.support ψ ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    constructor
    · by_contra h
      exact hx (hleft x (le_of_not_gt h))
    · by_contra h
      exact hx (hright x (le_of_not_gt h))
  have hcompact : HasCompactSupport ψ := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
    exact closure_minimal (hsupport.trans Set.Ioo_subset_Icc_self) isClosed_Icc
  exact ⟨ψ, hsm, hcompact, hsupport, hderiv⟩

/-- [A fixed smooth test supported inside the interval has integral one](goal). -/
lemma unit_test_bump : ∃ η : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
    HasCompactSupport η ∧ Function.support η ⊆ Set.Ioo (0 : ℝ) 1 ∧ (∫ x, η x) = 1 := by
  let b : ContDiffBump ((1 / 2 : ℝ)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed (n := ⊤), b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.support_normed_eq]
  intro x hx
  have hh : |x - 1 / 2| < (1 / 4 : ℝ) := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
  constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]

/-- With [`fun x => 0` being a genuine weak derivative of `f` on the unit interval](hyp:hf), [An integrable function with weak derivative zero is constant almost everywhere on the original interval reference](goal). -/
lemma weak_zero_is_constant {f : ℝ → ℝ} (hf : HasWeakIntervalDerivative f (fun _ => 0)) :
    ∃ c : ℝ, f =ᵐ[intervalReference] (fun _ => c) := by
  obtain ⟨η, hη, hηcomp, hηsupp, hηint⟩ := unit_test_bump
  let c : ℝ := ∫ x in (0 : ℝ)..1, f x * η x
  have hfi : IntervalIntegrable f volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf.1
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hηcomp
  have hfinite : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  have hloc : LocallyIntegrableOn (fun x => f x - c) (Set.Ioo (0 : ℝ) 1) volume :=
    ((hf.1.sub (integrableOn_const hfinite)).mono_set Set.Ioo_subset_Icc_self).locallyIntegrableOn
  have hz : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → f x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hφ hφcomp hφsupp
    have hs : Function.support φ ⊆ Set.Ioo (0 : ℝ) 1 := subset_closure.trans hφsupp
    let a : ℝ := ∫ x, φ x
    let θ : ℝ → ℝ := fun x => φ x - a * η x
    have hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ := hφ.sub (contDiff_const.mul hη)
    have hθsupp : Function.support θ ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      by_contra hn
      have hφ0 : φ x = 0 := Function.notMem_support.mp (fun hh => hn (hs hh))
      have hη0 : η x = 0 := Function.notMem_support.mp (fun hh => hn (hηsupp hh))
      exact hx (by simp [θ, hφ0, hη0])
    have hθcomp : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ)
      (closure_minimal (hθsupp.trans Set.Ioo_subset_Icc_self) isClosed_Icc)
    have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφcomp
    have hθzero : (∫ x, θ x) = 0 := by
      change (∫ x, φ x - a * η x) = 0
      rw [integral_sub hφi (hηi.const_mul a), integral_const_mul, hηint]
      dsimp only [a]
      ring
    obtain ⟨ψ, hψ, hψcomp, hψsupp, hψder⟩ := zero_mean_test_primitive θ hθ hθsupp hθzero
    have hweak := hf.2.2 ψ hψ hψcomp hψsupp
    simp only [hψder, zero_mul, intervalIntegral.integral_zero, neg_zero] at hweak
    have hexpand : (fun x => f x * θ x) = (fun x => f x * φ x - a * (f x * η x)) := by
      funext x; dsimp only [θ]; ring
    rw [hexpand, intervalIntegral.integral_sub (hfi.mul_continuousOn hφ.continuous.continuousOn)
      ((hfi.mul_continuousOn hη.continuous.continuousOn).const_mul a), intervalIntegral.integral_const_mul] at hweak
    have htest : (∫ x in (0 : ℝ)..1, f x * φ x) = a * c := by
      change (∫ x in (0 : ℝ)..1, f x * φ x) - a * c = 0 at hweak
      linarith
    have hφinterval : (∫ x in (0 : ℝ)..1, φ x) = a :=
      intervalIntegral.integral_eq_integral_of_support_subset (hs.trans Set.Ioo_subset_Ioc_self)
    have hsProd : Function.support (fun x => φ x • (f x - c)) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro x hx
      apply Set.Ioo_subset_Ioc_self
      apply hs
      intro hzero
      exact hx (by simp [hzero])
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsProd]
    have heq : (fun x => φ x • (f x - c)) = (fun x => f x * φ x - c * φ x) := by
      funext x; simp only [smul_eq_mul]; ring
    rw [heq, intervalIntegral.integral_sub (hfi.mul_continuousOn hφ.continuous.continuousOn)
      (hφ.continuous.intervalIntegrable (0 : ℝ) 1 |>.const_mul c), intervalIntegral.integral_const_mul,
      htest, hφinterval]
    ring
  refine ⟨c, ?_⟩
  change f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ => c)
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hz] with x hx
  intro hxin
  linarith [hx hxin]

/-- Assume [integrability expressed by `IntegrableOn df (Set.Icc (0 : ℝ) 1) volume`](hyp:hdf). Then [The integral primitive of the supplied integrable derivative has that weak derivative without boundary conditions](goal).

The conclusion in notation is `HasWeakIntervalDerivative (fun x => ∫ (u : ℝ) in 0..x, df u) df`. -/
lemma primitive_has_weak_derivative {df : ℝ → ℝ}
    (hdf : IntegrableOn df (Set.Icc (0 : ℝ) 1) volume) :
    HasWeakIntervalDerivative (fun x => ∫ u in (0 : ℝ)..x, df u) df := by
  let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, df u
  have hi : IntervalIntegrable df volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hdf
  have hAC : AbsolutelyContinuousOnInterval F 0 1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hCont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hAC.continuousOn
  have hDer : ∀ᵐ x ∂volume, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt F (df x) x := by
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx
    exact fun hxin => hx hxin 0 (by simp)
  refine ⟨hCont.integrableOn_Icc, hdf, ?_⟩
  intro φ hφ _hcomp hs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφAC : AbsolutelyContinuousOnInterval φ 0 1 := hφ1.contDiffOn.absolutelyContinuousOnInterval
  have hφ0 : φ 0 = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    exact (lt_irrefl (0 : ℝ)) (hs hmem).1
  have hφend : φ 1 = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    exact (lt_irrefl (1 : ℝ)) (hs hmem).2
  have hEq : (∫ x in (0 : ℝ)..1, deriv F x * φ x) = ∫ x in (0 : ℝ)..1, df x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hDer] with x hx
    intro hxin
    rw [(hx (Set.uIoc_subset_uIcc hxin)).deriv]
  have hparts := hAC.integral_mul_deriv_eq_deriv_mul hφAC
  change (∫ x in (0 : ℝ)..1, F x * deriv φ x) = _
  simpa only [hφ0, hφend, mul_zero, sub_zero, zero_sub, hEq] using hparts

/-- Assume [the interval weak-derivative relation between the function and its derivative (`HasWeakIntervalDerivative f df`)](hyp:hf). Then [The original weak hypothesis derives an absolutely continuous representative and its actual almost-everywhere derivative](goal).

The conclusion in notation is `∃ v, f =ᵐ[intervalReference] v ∧ AbsolutelyContinuousOnInterval v 0 1 ∧ ∀ᵐ (x : ℝ), x ∈ Set.uIcc 0 1 → HasDerivAt v (df x) x`. -/
lemma weak_has_AC_representative {f df : ℝ → ℝ} (hf : HasWeakIntervalDerivative f df) :
    ∃ v : ℝ → ℝ, f =ᵐ[intervalReference] v ∧ AbsolutelyContinuousOnInterval v 0 1 ∧
      ∀ᵐ x ∂volume, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt v (df x) x := by
  let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, df u
  have hF := primitive_has_weak_derivative hf.2.1
  have hfi : IntervalIntegrable f volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf.1
  have hFi : IntervalIntegrable F volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hF.1
  have hzero : HasWeakIntervalDerivative (fun x => f x - F x) (fun _ => 0) := by
    have hfinite : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
    refine ⟨hf.1.sub hF.1, integrableOn_const hfinite, ?_⟩
    intro φ hφ hcomp hs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hderCont : Continuous (deriv φ) := hφ1.continuous_deriv (by norm_num)
    have heq : (fun x => (f x - F x) * deriv φ x) = (fun x => f x * deriv φ x - F x * deriv φ x) := by
      funext x; ring
    rw [heq, intervalIntegral.integral_sub (hfi.mul_continuousOn hderCont.continuousOn)
      (hFi.mul_continuousOn hderCont.continuousOn)]
    simp only [zero_mul, intervalIntegral.integral_zero, neg_zero]
    have h1 := hf.2.2 φ hφ hcomp hs
    have h2 := hF.2.2 φ hφ hcomp hs
    linarith
  obtain ⟨c, hc⟩ := weak_zero_is_constant hzero
  have hi : IntervalIntegrable df volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hf.2.1
  have hAC : AbsolutelyContinuousOnInterval F 0 1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  refine ⟨fun x => c + F x, ?_, ?_, ?_⟩
  · filter_upwards [hc] with x hx
    linarith
  · have hcAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
      (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval
    exact hcAC.fun_add hAC
  · filter_upwards [hi.ae_hasDerivAt_integral] with x hx
    intro hxin
    exact (hx hxin 0 (by simp)).const_add c

/-- [The affine first-order part has its exact interval integral](goal). -/
lemma affine_integral (a b t d y : ℝ) :
    (∫ u in a..b, y + (u - t) * d) = d * ((b ^ 2 - a ^ 2) / 2) + (b - a) * (y - t * d) := by
  have heq : (fun u : ℝ => y + (u - t) * d) = (fun u => d * u + (y - t * d)) := by funext u; ring
  have hterm : IntervalIntegrable (fun u : ℝ => d * u) volume a b := (continuous_const.mul continuous_id).intervalIntegrable a b
  have hconst : IntervalIntegrable (fun _ : ℝ => y - t * d) volume a b := intervalIntegrable_const
  rw [heq, intervalIntegral.integral_add hterm hconst,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]

/-- With [strict positivity of `h`](hyp:hh); [absolute integrability over the indicated interval of `f volume t (t + h)`](hyp:hiR); [absolute integrability over the indicated interval of `f volume (t - h) t`](hyp:hiL); [for every `u ∈ Icc (t - h) (t + h)`, the bound `|f u - f t - (u - t) * d| ≤ ε * h`](hyp:hb), [The original symmetric average error is bounded by the integrated first-order remainder](goal). -/
lemma symmetric_average_error (f : ℝ → ℝ) (t d h ε : ℝ) (hh : 0 < h)
    (hiR : IntervalIntegrable f volume t (t + h)) (hiL : IntervalIntegrable f volume (t - h) t)
    (hb : ∀ u ∈ Set.Icc (t - h) (t + h), |f u - f t - (u - t) * d| ≤ ε * h) :
    |h⁻¹ ^ 2 * ((∫ u in t..t + h, f u) - (∫ u in t - h..t, f u)) - d| ≤ 2 * ε := by
  let L : ℝ → ℝ := fun u => f t + (u - t) * d
  let R : ℝ → ℝ := fun u => f u - f t - (u - t) * d
  have hli (a b : ℝ) : IntervalIntegrable L volume a b := (by fun_prop : Continuous L).intervalIntegrable a b
  have heqR : R = (fun u => f u - L u) := by funext u; dsimp only [R, L]; ring
  have hRint : (∫ u in t..t + h, R u) = (∫ u in t..t + h, f u) - ∫ u in t..t + h, L u := by
    rw [heqR, intervalIntegral.integral_sub hiR (hli _ _)]
  have hLint : (∫ u in t - h..t, R u) = (∫ u in t - h..t, f u) - ∫ u in t - h..t, L u := by
    rw [heqR, intervalIntegral.integral_sub hiL (hli _ _)]
  have hlinear : (∫ u in t..t + h, L u) - (∫ u in t - h..t, L u) = h ^ 2 * d := by
    rw [affine_integral, affine_integral]
    ring
  have hDiff : (∫ u in t..t + h, f u) - (∫ u in t - h..t, f u) - h ^ 2 * d =
      (∫ u in t..t + h, R u) - ∫ u in t - h..t, R u := by
    rw [hRint, hLint]
    linarith
  have hRbound : |∫ u in t..t + h, R u| ≤ ε * h ^ 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (f := R) (C := ε * h) (fun u hu => by
        have hu' : u ∈ Set.Ioc t (t + h) := by simpa only [Set.uIoc_of_le (by linarith : t ≤ t + h)] using hu
        simpa only [Real.norm_eq_abs] using hb u ⟨by linarith [hu'.1], hu'.2⟩)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh, mul_assoc, ← pow_two] using hnorm
  have hLbound : |∫ u in t - h..t, R u| ≤ ε * h ^ 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - h) (b := t)
      (f := R) (C := ε * h) (fun u hu => by
        have hu' : u ∈ Set.Ioc (t - h) t := by simpa only [Set.uIoc_of_le (by linarith : t - h ≤ t)] using hu
        simpa only [Real.norm_eq_abs] using hb u ⟨hu'.1.le, by linarith [hu'.2]⟩)
    have hab : |t - (t - h)| = h := by rw [sub_sub_cancel]; exact abs_of_pos hh
    simpa only [Real.norm_eq_abs, hab, mul_assoc, ← pow_two] using hnorm
  have hscale : h⁻¹ ^ 2 * ((∫ u in t..t + h, f u) - (∫ u in t - h..t, f u)) - d =
      h⁻¹ ^ 2 * ((∫ u in t..t + h, R u) - ∫ u in t - h..t, R u) := by
    rw [← hDiff]
    field_simp
  rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    h⁻¹ ^ 2 * |(∫ u in t..t + h, R u) - ∫ u in t - h..t, R u| ≤
        h⁻¹ ^ 2 * (|∫ u in t..t + h, R u| + |∫ u in t - h..t, R u|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
    _ ≤ h⁻¹ ^ 2 * (ε * h ^ 2 + ε * h ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hRbound hLbound) (sq_nonneg _)
    _ = 2 * ε := by field_simp; ring

/-- Assume [`f` is integrable under `volume`](hyp:hf); [`f` has derivative `d` at `t`](hyp:hd). Then [The exact countable symmetric averages converge at every differentiability point of an integrable representative](goal). -/
lemma symmetric_average_tendsto (f : ℝ → ℝ) (hf : Integrable f volume) (t d : ℝ)
    (hd : HasDerivAt f d t) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 *
      ((∫ u in t..t + (((n + 1 : ℕ) : ℝ))⁻¹, f u) -
       (∫ u in t - (((n + 1 : ℕ) : ℝ))⁻¹..t, f u))) atTop (𝓝 d) := by
  let r : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrpos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbound : ∀ᶠ u in 𝓝 t, |f u - f t - (u - t) * d| ≤ (ε / 4) * |u - t| := by
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hd.isLittleO.bound (show 0 < ε / 4 by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hbound
  have hevent : ∀ᶠ n in atTop, r n < δ := (tendsto_order.mp hr).2 δ hδ
  filter_upwards [hevent] with n hn
  have hb : ∀ u ∈ Set.Icc (t - r n) (t + r n), |f u - f t - (u - t) * d| ≤ (ε / 4) * r n := by
    intro u hu
    have hdist : |u - t| ≤ r n := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmem : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist.trans_lt hn
    exact (hball hmem).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hest := symmetric_average_error f t d (r n) (ε / 4) (hrpos n)
    hf.intervalIntegrable hf.intervalIntegrable hb
  have hinv : (r n)⁻¹ ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by simp only [r, inv_inv]
  rw [hinv] at hest
  rw [Real.dist_eq]
  exact hest.trans_lt (by linarith)

end Papers.GeneralFunctional.WeakIntervalComponents
