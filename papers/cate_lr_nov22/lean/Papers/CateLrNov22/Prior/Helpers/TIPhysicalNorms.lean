module
public import Papers.CateLrNov22.Prior.Helpers.TIBumpEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Design-density comparison and physical norm identities for restricted TI bumps.
The old TI physical-integral proofs are adapted to null-measurable domains. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

/-- If [the domain is bounded and measurable up to null sets, has nonempty
interior and null boundary, and the design law has measurable density p bounded
between positive m and M on that domain](hyp:hD), [the design law equals
Lebesgue measure restricted to the domain and weighted by p](goal). -/
lemma ti_design_density_eq {d : ℕ} {PX : Measure (Euclid d)}
    {Omega : Set (Euclid d)} {p : Euclid d → ℝ} {m M : ℝ}
    (hD : assumption_ti_packet_domain d PX Omega p m M) :
    PX = (volume.restrict Omega).withDensity (fun x => ENNReal.ofReal (p x)) := by
  apply Measure.ext
  intro A hA
  rw [hD.2.2.2.2.2.2.2.2 A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA]

/-- Under [the bounded-domain assumptions with nonempty interior, null boundary,
and a measurable design density between positive m and M](hyp:hD),
[restricting the design law to points viewed as elements of the domain and then
mapping them back into Euclidean space recovers the original design law](goal). -/
lemma ti_design_subtype_map {d : ℕ} {PX : Measure (Euclid d)}
    {Omega : Set (Euclid d)} {p : Euclid d → ℝ} {m M : ℝ}
    (hD : assumption_ti_packet_domain d PX Omega p m M) :
    (PX.comap ((↑) : Omega → Euclid d)).map Subtype.val = PX := by
  have hEq := ti_design_density_eq hD
  have hac : PX ≪ (volume : Measure (Euclid d)) := by
    rw [hEq]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  obtain ⟨A, hA, hAE⟩ := hD.2.1
  have hOmega : NullMeasurableSet Omega PX := ⟨A, hA, hac hAE⟩
  have hfull : ∀ᵐ x ∂PX, x ∈ Omega := by
    rw [hEq]
    exact (withDensity_absolutelyContinuous _ _) (ae_restrict_mem₀ hD.2.1)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    Measure.comap_preimage _ _ Subtype.val_injective measurable_subtype_coe
      (fun s hs => Measure.MeasurableSet.nullMeasurableSet_subtype_coe hOmega hs) hA,
    Subtype.range_coe_subtype]
  exact measure_congr (by filter_upwards [hfull] with x hx; exact propext ⟨And.left, fun h => ⟨h, hx⟩⟩)

/-- Under [the bounded-domain assumptions with nonempty interior, null boundary,
and a measurable design density between positive m and M](hyp:hD), for
[a continuous real function](hyp:hf) and [a norm exponent q](hyp:q), [its population Lq norm on the domain
with the induced design measure equals its Lq norm under the original design law](goal). -/
lemma ti_restricted_eLpNorm {d : ℕ} {PX : Measure (Euclid d)}
    {Omega : Set (Euclid d)} {p : Euclid d → ℝ} {m M : ℝ}
    (hD : assumption_ti_packet_domain d PX Omega p m M)
    (f : Euclid d → ℝ) (hf : Continuous f) (q : ℝ≥0∞) :
    eLpNorm (fun x : Omega => f x.1) q (PX.comap Subtype.val) = eLpNorm f q PX := by
  have h := eLpNorm_map_measure (p := q)
    (hf.aestronglyMeasurable (μ := (PX.comap ((↑) : Omega → Euclid d)).map Subtype.val))
    (measurable_subtype_coe.aemeasurable (μ := PX.comap ((↑) : Omega → Euclid d)))
  rw [ti_design_subtype_map hD] at h
  exact h.symm

/-- Suppose [the domain is Lebesgue measurable up to null sets](hyp:hΩ) and
[satisfies the bounded-domain assumptions with nonempty interior, null boundary,
and a measurable design density p between positive m and M](hyp:hD).
For a real function [that is continuous](hyp:hf), [has compact support](hyp:hs),
[is nonnegative](hyp:hn), and [vanishes outside the domain](hyp:hSupp),
[its design integral lies between m and M times its Lebesgue integral](goal). -/
lemma ti_design_integral_comparison {d : ℕ} (Ω : Set (Euclid d)) (hΩ : NullMeasurableSet Ω volume)
    (PX : Measure (Euclid d)) (p : Euclid d → ℝ) (m M : ℝ)
    (hD : assumption_ti_packet_domain d PX Ω p m M) (f : Euclid d → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hSupp : Function.support f ⊆ Ω) :
    m*(∫ x, f x) ≤ ∫ x, f x ∂PX ∧ (∫ x, f x ∂PX) ≤ M*(∫ x, f x) := by
  have hPX := ti_design_density_eq hD
  have hp := hD.2.2.2.2.2.2.1
  have hm := hD.2.2.2.2.1
  have hBound := hD.2.2.2.2.2.2.2.1
  let ν := (volume : Measure (Euclid d)).restrict Ω
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hs
  have hν : Integrable f ν := hi.restrict
  have hpf : Integrable (fun x => p x*f x) ν := by
    apply (hν.norm.const_mul |M|).mono' (hp.mul hf.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem₀ hΩ] with x hx
    have hpx : 0 ≤ p x := hm.le.trans (hBound x hx).1
    change ‖p x*f x‖ ≤ |M| * ‖f x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpx,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hBound x hx).2.trans (le_abs_self M)) (abs_nonneg _)
  have he : (∫ x, f x ∂PX)=∫ x, p x*f x ∂ν := by
    rw [hPX,integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (ae_of_all _ (fun x => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem₀ hΩ] with x hx
    rw [ENNReal.toReal_ofReal (hm.le.trans (hBound x hx).1),smul_eq_mul]
  have hind : Ω.indicator f=f := by
    funext x
    by_cases hx : x∈Ω
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      have hz : f x=0 := by
        by_contra hne
        exact hx (hSupp (show x∈Function.support f from hne))
      exact hz.symm
  have hRes : (∫ x, f x ∂ν)=∫ x, f x := by
    change (∫ x in Ω, f x ∂volume)=_
    rw [← integral_indicator₀ hΩ,hind]
  have hlo : (∫ x, m*f x ∂ν) ≤ ∫ x, p x*f x ∂ν := by
    apply integral_mono_ae (hν.const_mul m) hpf
    filter_upwards [ae_restrict_mem₀ hΩ] with x hx
    exact mul_le_mul_of_nonneg_right (hBound x hx).1 (hn x)
  have hup : (∫ x, p x*f x ∂ν) ≤ ∫ x, M*f x ∂ν := by
    apply integral_mono_ae hpf (hν.const_mul M)
    filter_upwards [ae_restrict_mem₀ hΩ] with x hx
    exact mul_le_mul_of_nonneg_right (hBound x hx).2 (hn x)
  rw [integral_const_mul,hRes,← he] at hlo hup
  exact ⟨hlo,hup⟩

/-- For a real function [with finite L1 norm under the given measure](hyp:hf)
and [nonnegative values everywhere](hyp:hn), [its L1 norm equals its integral](goal). -/
lemma ti_l1_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : MemLp f 1 μ) (hn : ∀ x, 0 ≤ f x) :
    (eLpNorm f 1 μ).toReal=∫ x, f x ∂μ := by
  have hi : Integrable f μ := memLp_one_iff_integrable.mp hf
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hp : (∫⁻ x, ‖f x‖ₑ ∂μ)=∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_congr (fun x => Real.enorm_eq_ofReal (hn x))
  rw [hp,← he,ENNReal.toReal_ofReal (integral_nonneg hn)]
/-- For a real-valued function with [finite L2 norm under the given measure](hyp:hf),
[the squared L2 norm equals the integral of its square](goal). -/
lemma ti_l2_square_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : MemLp f 2 μ) :
    ((eLpNorm f 2 μ).toReal)^2=∫ x, (f x)^2 ∂μ := by
  let F := hf.toLp f
  have he : ((eLpNorm f 2 μ).toReal)^2=⟪F,F⟫_ℝ := by rw [real_inner_self_eq_norm_sq,Lp.norm_toLp]
  rw [he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  change F x=f x at hx
  simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,hx]
  ring

/-- For [a positive scale a](hyp:ha), [the Lebesgue integral of a real profile
translated to any centre and dilated by a equals a to the dimension times
the original profile's integral](goal). -/
lemma ti_physical_dilation {d : ℕ} (f : Euclid d → ℝ) (x0 : Euclid d) (a : ℝ) (ha : 0 < a) :
    (∫ x, f (a⁻¹ • (x-x0)))=a^d*(∫ x, f x) := by
  have ht := integral_sub_right_eq_self (μ:=(volume : Measure (Euclid d))) (fun x : Euclid d => f (a⁻¹ • x)) x0
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Euclid d)) f ha.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at hs
  exact ht.trans hs
/-- For a [positive dilation scale a](hyp:ha), [the Lebesgue integral of the square
of a translated, dilated real profile equals a to the power d times the integral
of the original profile squared](goal). -/
lemma ti_physical_square_dilation {d : ℕ} (f : Euclid d → ℝ) (x0 : Euclid d) (a : ℝ) (ha : 0 < a) :
    (∫ x, (f (a⁻¹ • (x-x0)))^2)=a^d*(∫ x, (f x)^2) := ti_physical_dilation (fun x => (f x)^2) x0 a ha

/-- Suppose [the domain is Lebesgue measurable up to null sets](hyp:hΩ) and
[satisfies the bounded-domain assumptions with nonempty interior, null boundary,
and design density between positive m and M](hyp:hD). For a profile
[that is continuous](hyp:hφ), [has compact support](hyp:hcφ), and
[takes values between zero and one](hyp:hφb), with [positive scale a](hyp:ha),
[nonnegative amplitude](hyp:hamp), and [translated, dilated support contained
in the domain](hyp:hSupp), [the resulting function has finite design L1, L2,
and essential supremum norms; its L1 norm lies between m and M times amplitude
times a to the dimension times the profile's integral, its squared L2 norm
lies between m and M times squared amplitude times a to the dimension times
the integral of the profile's square, and its essential supremum is at most the amplitude](goal). -/
lemma ti_physical_norm_bounds {d : ℕ} (Ω : Set (Euclid d)) (hΩ : NullMeasurableSet Ω volume)
    (PX : Measure (Euclid d)) (p : Euclid d → ℝ) (m M : ℝ)
    (hD : assumption_ti_packet_domain d PX Ω p m M) [IsProbabilityMeasure PX] (φ : Euclid d → ℝ)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (x0 : Euclid d) (a amp : ℝ) (ha : 0 < a) (hamp : 0 ≤ amp)
    (hSupp : Function.support (fun x => amp*φ (a⁻¹ • (x-x0))) ⊆ Ω) :
    let f := fun x => amp*φ (a⁻¹ • (x-x0))
    MemLp f 1 PX ∧ MemLp f 2 PX ∧ MemLp f ⊤ PX ∧
    m*amp*a^d*(∫ x, φ x) ≤ (eLpNorm f 1 PX).toReal ∧
    (eLpNorm f 1 PX).toReal ≤ M*amp*a^d*(∫ x, φ x) ∧
    m*amp^2*a^d*(∫ x, (φ x)^2) ≤ ((eLpNorm f 2 PX).toReal)^2 ∧
    ((eLpNorm f 2 PX).toReal)^2 ≤ M*amp^2*a^d*(∫ x, (φ x)^2) ∧
    eLpNorm f ⊤ PX ≤ ENNReal.ofReal amp := by
  let f := fun x => amp*φ (a⁻¹ • (x-x0))
  let e : Euclid d ≃ₜ Euclid d := (Homeomorph.subRight x0).trans
    (Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero (ne_of_gt ha))))
  have hf : Continuous f := continuous_const.mul (hφ.comp (by fun_prop))
  have hcf : HasCompactSupport f := by
    have h := (hcφ.comp_homeomorph e).mul_left (f:=fun _ => amp)
    change HasCompactSupport (fun x => amp*φ (e x)) at h
    have he : (fun x => amp*φ (e x))=f := by funext x;rfl
    exact he ▸ h
  have hfn (x : Euclid d) : 0 ≤ f x := mul_nonneg hamp (hφb _).1
  have hfb (x : Euclid d) : ‖f x‖ ≤ amp := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]
    exact (mul_le_mul_of_nonneg_left (hφb _).2 hamp).trans_eq (mul_one amp)
  have hmem (q : ℝ≥0∞) : MemLp f q PX := MemLp.of_bound hf.measurable.aestronglyMeasurable amp (ae_of_all _ hfb)
  have hlo := ti_design_integral_comparison Ω hΩ PX p m M hD f hf hcf hfn hSupp
  have hcf2 : HasCompactSupport (fun x => (f x)^2) := by simpa only [pow_two,Pi.mul_def] using hcf.mul_left (f:=f)
  have hs2 : Function.support (fun x => (f x)^2) ⊆ Ω := by
    intro x hx
    apply hSupp
    intro hz
    change f x=0 at hz
    exact hx (by simp only [hz,zero_pow (by norm_num : (2:ℕ)≠0)])
  have hhi := ti_design_integral_comparison Ω hΩ PX p m M hD (fun x => (f x)^2)
    (hf.pow 2) hcf2 (fun x => sq_nonneg _) hs2
  have hI1 : (∫ x, f x)=amp*a^d*(∫ x, φ x) := by
    change (∫ x, amp*φ (a⁻¹ • (x-x0)))=_
    rw [integral_const_mul,ti_physical_dilation φ x0 a ha]
    ring
  have hI2 : (∫ x, (f x)^2)=amp^2*a^d*(∫ x, (φ x)^2) := by
    change (∫ x, (amp*φ (a⁻¹ • (x-x0)))^2)=_
    simp_rw [mul_pow]
    rw [integral_const_mul,ti_physical_square_dilation φ x0 a ha]
    ring
  rw [hI1,← ti_l1_integral PX f (hmem 1) hfn] at hlo
  rw [hI2,← ti_l2_square_integral PX f (hmem 2)] at hhi
  have ht : eLpNorm f ⊤ PX ≤ ENNReal.ofReal amp := by
    simpa using (eLpNorm_le_of_ae_bound (p:=⊤) (μ:=PX) (ae_of_all _ hfb))
  exact ⟨hmem 1,hmem 2,hmem ⊤,by nlinarith [hlo.1],by nlinarith [hlo.2],by nlinarith [hhi.1],by nlinarith [hhi.2],ht⟩

end
end Papers.CateLrNov22.Prior
