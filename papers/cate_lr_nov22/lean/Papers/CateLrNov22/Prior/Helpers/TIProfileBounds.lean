module
public import Papers.CateLrNov22.Prior.Helpers.TIPhysicalNorms
public import Papers.CateLrNov22.Prior.Helpers.TINormalizedBump

/-! A compact TI profile and its uniformly normalized physical norm bounds. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- [In every dimension there exists a real Schwartz profile taking values
between zero and one, with compact support contained in the open quarter-radius
ball about zero, and with strictly positive integrals of both the profile and
its square](goal). -/
lemma ti_packet_profile_exists (d : ℕ) :
    ∃ f : SchwartzMap (Euclid d) ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      tsupport f ⊆ Metric.ball 0 (1/4) ∧ HasCompactSupport (f : Euclid d → ℝ) ∧
      0 < ∫ x, f x ∧ 0 < ∫ x, (f x)^2 := by
  let b : ContDiffBump (0 : Euclid d) := ⟨1/16, 1/8, by norm_num, by norm_num⟩
  let f : SchwartzMap (Euclid d) ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  have h0 : f 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hcompact : HasCompactSupport (f : Euclid d → ℝ) := b.hasCompactSupport
  have hnonneg (x) : 0 ≤ f x := b.nonneg
  refine ⟨f, fun x => ⟨b.nonneg, b.le_one⟩, ?_, hcompact, ?_, ?_⟩
  · change tsupport (fun x => b x) ⊆ _
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ ≤ (1/8:ℝ) at hx
    linarith
  · exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcompact hnonneg (x := 0) (by rw [h0]; norm_num)
  · have hc2 : HasCompactSupport (fun x => (f x)^2) := by
      simpa only [pow_two, Pi.mul_def] using hcompact.mul_left (f := f)
    exact (f.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hc2 (fun x => sq_nonneg _) (x := 0) (by rw [h0]; norm_num)

/-- For [positive a](hyp:ha), [multiplying c times b times a raised to alpha
minus half the dimension by a to the dimension gives c times b times a raised
to alpha plus half the dimension](goal). -/
lemma ti_packet_l1_power (a b c alpha : ℝ) (d : ℕ) (ha : 0 < a) :
    c*(b*a^(alpha-(d:ℝ)/2))*a^d=(c*b)*a^(alpha+(d:ℝ)/2) := by
  rw [← Real.rpow_natCast a d]
  calc
    _ = (c*b)*(a^(alpha-(d:ℝ)/2)*a^(d:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add ha]; congr 2; ring

/-- For [positive a](hyp:ha), [c times the square of b times a raised to alpha
minus half the dimension, multiplied by a to the dimension, equals c times
b squared times the square of a raised to alpha](goal). -/
lemma ti_packet_l2_power (a b c alpha : ℝ) (d : ℕ) (ha : 0 < a) :
    c*(b*a^(alpha-(d:ℝ)/2))^2*a^d=(c*b^2)*(a^alpha)^2 := by
  have hp : (a^(alpha-(d:ℝ)/2))^2*a^d=(a^alpha)^2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast a d, ← Real.rpow_add ha,
      ← Real.rpow_two, ← Real.rpow_mul ha.le]
    congr 1
    ring
  calc
    _ = (c*b^2)*((a^(alpha-(d:ℝ)/2))^2*a^d) := by ring
    _ = _ := by rw [hp]

/-- For [positive a](hyp:ha) and [positive alpha](hyp:halpha),
[raising a to alpha and then to one plus the dimension divided by twice alpha
equals a raised to alpha plus half the dimension](goal). -/
lemma ti_packet_ratio_power (a alpha : ℝ) (d : ℕ) (ha : 0 < a) (halpha : 0 < alpha) :
    (a^alpha)^(1+(d:ℝ)/(2*alpha))=a^(alpha+(d:ℝ)/2) := by
  rw [← Real.rpow_mul ha.le]
  congr 1
  field_simp

/-- Suppose [the domain satisfies the bounded-domain assumptions with nonempty
interior, null boundary, and design density between positive m and M](hyp:hD).
For a profile [that is continuous](hyp:hf), [has compact support](hyp:hc), and
[takes values between zero and one](hyp:hfb), let [a be positive](hyp:ha),
[b be positive](hyp:hb), [B be positive](hyp:hB), and [the amplitude be positive](hyp:hamp),
with [amplitude at least b times a raised to alpha minus half the dimension](hyp:hlo)
and [at most B times the same power](hyp:hup), and [the translated dilation
supported in the domain](hyp:hSupp). [The resulting function has finite design
L1, L2, and essential supremum norms; writing I1 and I2 for the integrals of the
profile and its square, its L2 norm lies between the square roots of m times
b squared times I2 and M times B squared times I2, multiplied by a to alpha;
its L1 norm lies between m times b times I1 and M times B times I1, multiplied
by a to alpha plus half the dimension; and its essential supremum is at most
B times a to alpha minus half the dimension](goal). -/
lemma ti_normalized_physical_bounds {d : ℕ}
    (Omega : Set (Euclid d)) (PX : Measure (Euclid d)) [IsProbabilityMeasure PX]
    (p : Euclid d → ℝ) (m M : ℝ)
    (hD : assumption_ti_packet_domain d PX Omega p m M)
    (f : Euclid d → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x0 : Euclid d) (a b B alpha amp : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (hamp : 0 < amp)
    (hlo : b*a^(alpha-(d:ℝ)/2) ≤ amp) (hup : amp ≤ B*a^(alpha-(d:ℝ)/2))
    (hSupp : Function.support (fun x => amp*f (a⁻¹ • (x-x0))) ⊆ Omega) :
    let I1 := ∫ x, f x
    let I2 := ∫ x, (f x)^2
    let g := fun x => amp*f (a⁻¹ • (x-x0))
    MemLp g 1 PX ∧ MemLp g 2 PX ∧ MemLp g ⊤ PX ∧
    Real.sqrt (m*b^2*I2)*a^alpha ≤ populationNorm PX 2 g ∧
    populationNorm PX 2 g ≤ Real.sqrt (M*B^2*I2)*a^alpha ∧
    (m*b*I1)*a^(alpha+(d:ℝ)/2) ≤ populationNorm PX 1 g ∧
    populationNorm PX 1 g ≤ (M*B*I1)*a^(alpha+(d:ℝ)/2) ∧
    normBound PX ⊤ g (B*a^(alpha-(d:ℝ)/2)) := by
  dsimp only
  let I1 := ∫ x, f x
  let I2 := ∫ x, (f x)^2
  let g := fun x => amp*f (a⁻¹ • (x-x0))
  have hm : 0 ≤ m := hD.2.2.2.2.1.le
  have hM : 0 ≤ M := hm.trans hD.2.2.2.2.2.1
  have hI1 : 0 ≤ I1 := integral_nonneg (fun x => (hfb x).1)
  have hI2 : 0 ≤ I2 := integral_nonneg (fun x => sq_nonneg _)
  have hbase := ti_physical_norm_bounds Omega hD.2.1 PX p m M hD f hf hc hfb
    x0 a amp ha hamp.le hSupp
  dsimp only at hbase
  rcases hbase with ⟨h1, h2, ht, hl1, hu1, hl2, hu2, hinf⟩
  have he1 (c t : ℝ) : c*(t*a^(alpha-(d:ℝ)/2))*a^d*I1 =
      (c*t*I1)*a^(alpha+(d:ℝ)/2) := by
    calc
      _ = (c*I1)*(t*a^(alpha-(d:ℝ)/2))*a^d := by ring
      _ = _ := by rw [ti_packet_l1_power a t (c*I1) alpha d ha]; ring
  have he2 (c t : ℝ) : c*(t*a^(alpha-(d:ℝ)/2))^2*a^d*I2 =
      (c*t^2*I2)*(a^alpha)^2 := by
    calc
      _ = (c*I2)*(t*a^(alpha-(d:ℝ)/2))^2*a^d := by ring
      _ = _ := by rw [ti_packet_l2_power a t (c*I2) alpha d ha]; ring
  have hl1' : (m*b*I1)*a^(alpha+(d:ℝ)/2) ≤ populationNorm PX 1 g := by
    rw [← he1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hm)
        (pow_nonneg ha.le d)) hI1).trans hl1
  have hu1' : populationNorm PX 1 g ≤ (M*B*I1)*a^(alpha+(d:ℝ)/2) := by
    rw [← he1]
    exact hu1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hM)
        (pow_nonneg ha.le d)) hI1)
  have hl2' : (m*b^2*I2)*(a^alpha)^2 ≤ (populationNorm PX 2 g)^2 := by
    rw [← he2]
    apply le_trans ?_ hl2
    gcongr
  have hu2' : (populationNorm PX 2 g)^2 ≤ (M*B^2*I2)*(a^alpha)^2 := by
    rw [← he2]
    apply le_trans hu2
    gcongr
  have hloSq : (Real.sqrt (m*b^2*I2)*a^alpha)^2 ≤ (populationNorm PX 2 g)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hl2'
  have hupSq : (populationNorm PX 2 g)^2 ≤ (Real.sqrt (M*B^2*I2)*a^alpha)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hu2'
  refine ⟨h1, h2, ht, ?_, ?_, hl1', hu1', ?_⟩
  · exact (sq_le_sq₀ (by positivity) ENNReal.toReal_nonneg).mp hloSq
  · exact (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp hupSq
  · exact hinf.trans (ENNReal.ofReal_le_ofReal hup)

end
end Papers.CateLrNov22.Prior
