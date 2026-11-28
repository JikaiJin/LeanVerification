module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Papers.CateLrNov22.Prior.Helpers.TiledPacketEnergy
public import Papers.CateLrNov22.Prior.Helpers.TIPhysicalNorms

/-! Disjoint packet identities used in sampling-family case (b). -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- For [a finite family of RKHS functions](hyp:h), any real coefficients and any
evaluation point, [evaluating the weighted sum gives the weighted sum of the function
values](goal). -/
lemma tiled_sampling_eval_sum {J : ℕ} (h : Fin J → H) (b : Fin J → ℝ) (x : X) :
    (∑ j, b j • h j) x = ∑ j, b j * h j x := by
  change (RKHS.coeCLM ℝ (∑ j, b j • h j)) x = _
  rw [map_sum]
  simp

/-- For [a finite family of RKHS functions](hyp:h), if [the set where any two distinct
members are both nonzero has measure zero](hyp:hd), then [almost everywhere, simultaneously
for every pair of distinct members, at least one of their values is zero](goal). -/
lemma tiled_sampling_disjoint_ae (PX : Measure X) {J : ℕ} (h : Fin J → H)
    (hd : assumption_pin_17 PX h) :
    ∀ᵐ x ∂PX, ∀ i j, i ≠ j → h i x = 0 ∨ h j x = 0 := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ (by simp [hij])
  · have hh : ∀ᵐ x ∂PX, h i x = 0 ∨ h j x = 0 := by
      apply ae_iff.2
      simpa only [not_or, Set.setOf_and] using hd i j hij
    filter_upwards [hh] with x hx
    exact fun _ => hx

/-- For [a finite family of RKHS functions](hyp:h), if [each member is square
integrable](hyp:hm) and [distinct members have overlapping nonzero values only on a null
set](hyp:hd), then [every weighted sum is square integrable and its squared L2 norm equals
the sum of the individual squared L2 norms weighted by the squared coefficients](goal). -/
lemma tiled_sampling_l2_square (PX : Measure X) {J : ℕ} (h : Fin J → H)
    (hm : ∀ j, MemLp (fun x => h j x) 2 PX) (hd : assumption_pin_17 PX h)
    (b : Fin J → ℝ) :
    MemLp (fun x => (∑ j, b j • h j) x) 2 PX ∧
      kernelNorm PX 2 (∑ j, b j • h j)^2 =
        ∑ j, b j^2 * kernelNorm PX 2 (h j)^2 := by
  have heval : (fun x => (∑ j, b j • h j) x) = fun x => ∑ j, b j * h j x := by
    ext x
    exact tiled_sampling_eval_sum h b x
  have hsum : MemLp (fun x => ∑ j, b j * h j x) 2 PX := by
    exact memLp_finsetSum _ (fun j _ => (hm j).const_mul (b j))
  refine ⟨heval ▸ hsum, ?_⟩
  change ((eLpNorm _ 2 PX).toReal)^2 = _
  rw [heval, ti_l2_square_integral PX _ hsum]
  rw [tiled_disjoint_square_integral PX (fun j x => h j x) hm]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← ti_l2_square_integral PX _ (hm j)]
    rfl
  · intro i j hij
    filter_upwards [tiled_sampling_disjoint_ae PX h hd] with x hx
    exact hx i j hij

/-- For [a finite family of RKHS functions](hyp:h), if [distinct members have overlapping
nonzero values only on a null set](hyp:hd), [B is nonnegative](hyp:hB), and [each member
has essential supremum at most B](hyp:hb), then [every signed sum has essential supremum
at most B](goal). -/
lemma tiled_sampling_signed_bound (PX : Measure X) {J : ℕ} (h : Fin J → H)
    (hd : assumption_pin_17 PX h) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, normBound PX ⊤ (fun x => h j x) B) (omega : Fin J → Bool) :
    normBound PX ⊤ (fun x => (∑ j, sign (omega j) • h j) x) B := by
  have hpoint : ∀ᵐ x ∂PX, ∀ j, ‖h j x‖ ≤ B := by
    apply ae_all_iff.2
    intro j
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => h j x) (μ := PX)] with x hx
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp (by
      simpa only [← Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] using hx.trans (hb j))
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [tiled_sampling_disjoint_ae PX h hd, hpoint] with x hx hnorm
  by_cases hzero : ∀ j, h j x = 0
  · simpa only [tiled_sampling_eval_sum, hzero, mul_zero, Finset.sum_const_zero, norm_zero] using hB
  · obtain ⟨j, hj⟩ := not_forall.mp hzero
    have hsum : (∑ k, sign (omega k) • h k) x = sign (omega j) * h j x := by
      rw [tiled_sampling_eval_sum]
      apply Finset.sum_eq_single j
      · intro k _ hkj
        have hk := (hx k j hkj).resolve_right hj
        simp [hk]
      · simp
    rw [hsum, norm_mul]
    have hs : ‖sign (omega j)‖ = 1 := by cases omega j <;> norm_num [sign]
    simpa only [hs, one_mul] using hnorm j

/-- Consider [a finite family of RKHS packets](hyp:h) under a probability measure.
Suppose [the scale tau is positive](hyp:htau), [the family-size constant cN is
positive](hyp:hcN), [the L2 comparison constants c2 and C2 are positive](hyp:hc2,hC2), and
[the supremum constant Ci is positive](hyp:hCi). If [the family size is at least cN times
tau to power minus twice p](hyp:hcount), [distinct packets overlap only on null
sets](hyp:hd), [each packet satisfies the Hilbert norm, measurability, L2, L1, and
supremum bounds at scale tau](hyp:hp), and [every weighted sum has squared Hilbert norm
at most CH times the sum of squared coefficients](hyp:henergy), then [dividing each
packet by tau yields a flat family with squared L2 comparison constants c2 squared and
C2 squared, signed-sum supremum constant Ci divided by the square root of cN, and
Hilbert energy constant CH divided by tau squared](goal). -/
lemma tiled_sampling_flat (PX : Measure X) [IsProbabilityMeasure PX] {J : ℕ}
    (h : Fin J → H) (p tau cN CH c2 C2 c1 C1 Ci : ℝ)
    (htau : 0 < tau) (hcN : 0 < cN) (hc2 : 0 < c2) (hC2 : 0 < C2) (hCi : 0 < Ci)
    (hcount : cN*tau^(-2*p) ≤ (J : ℝ))
    (hd : assumption_pin_17 PX h)
    (hp : ∀ j, packetBounds PX p tau c2 C2 c1 C1 Ci (h j))
    (henergy : ∀ b : Fin J → ℝ, ‖∑ j, b j • h j‖^2 ≤ CH*∑ j, b j^2) :
    flat_family PX ⊤ J (fun j => tau⁻¹ • h j) (c2^2) (C2^2)
      (Ci/Real.sqrt cN) (CH/tau^2) := by
  classical
  have hm (j : Fin J) : MemLp (fun x => h j x) 2 PX :=
    ⟨(hp j).2.1, normBound_finite PX 2 _ _ (hp j).2.2.2.1⟩
  have heq (b : Fin J → ℝ) :
      ∑ j, b j • (tau⁻¹ • h j) = ∑ j, (b j/tau) • h j := by
    simp only [smul_smul, div_eq_mul_inv]
  have hsign (omega : Fin J → Bool) (j : Fin J) : sign (omega j)^2 = 1 := by
    cases omega j <;> norm_num [sign]
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [heq]
    obtain ⟨hmem, hsq⟩ := tiled_sampling_l2_square PX h hm hd (fun j => b j/tau)
    refine ⟨hmem.eLpNorm_lt_top, ?_, ?_⟩
    · rw [hsq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hlo := (hp j).2.2.1
      have hn : 0 ≤ kernelNorm PX 2 (h j) := ENNReal.toReal_nonneg
      have hsqlo : (c2*tau)^2 ≤ kernelNorm PX 2 (h j)^2 := by
        exact pow_le_pow_left₀ (by positivity) hlo 2
      calc
        c2^2*b j^2 = (b j/tau)^2*(c2*tau)^2 := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsqlo (sq_nonneg _)
    · rw [hsq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hup := (normBound_toReal_iff PX 2 _ (C2*tau) (by positivity)).1
        (hp j).2.2.2.1
      have hsqhi : kernelNorm PX 2 (h j)^2 ≤ (C2*tau)^2 := by
        have hn : 0 ≤ kernelNorm PX 2 (h j) := ENNReal.toReal_nonneg
        change _ ∧ kernelNorm PX 2 (h j) ≤ C2*tau at hup
        nlinarith [hup.2]
      calc
        (b j/tau)^2*kernelNorm PX 2 (h j)^2 ≤ (b j/tau)^2*(C2*tau)^2 :=
          mul_le_mul_of_nonneg_left hsqhi (sq_nonneg _)
        _ = C2^2*b j^2 := by field_simp <;> ring
  · intro omega
    refine ⟨by positivity, ?_⟩
    have hraw := tiled_sampling_signed_bound PX h hd (Ci*tau^(1-p))
      (by positivity) (fun j => (hp j).2.2.2.2.2.2) omega
    have hscaled : normBound PX ⊤
        (fun x => (∑ j, sign (omega j) • (tau⁻¹ • h j)) x)
        (tau⁻¹*(Ci*tau^(1-p))) := by
      have he : ∑ j, sign (omega j) • (tau⁻¹ • h j) =
          tau⁻¹ • ∑ j, sign (omega j) • h j := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_comm]
      simp only [he, RKHS.coe_smul]
      unfold normBound at *
      rw [eLpNorm_const_smul]
      have hn : ‖tau⁻¹‖ₑ = ENNReal.ofReal tau⁻¹ := by
        rw [Real.enorm_eq_ofReal (by positivity)]
      rw [hn, ENNReal.ofReal_mul (by positivity)]
      gcongr
    apply hscaled.trans
    apply ENNReal.ofReal_le_ofReal
    have hpow : tau^(1-p) = tau*tau^(-p) := by
      rw [show 1-p = (1:ℝ)+(-p) by ring, Real.rpow_add htau, Real.rpow_one]
    have hroot : Real.sqrt cN*tau^(-p) ≤ Real.sqrt J := by
      have hs := Real.sqrt_le_sqrt hcount
      rw [Real.sqrt_mul hcN.le] at hs
      have hh : Real.sqrt (tau^(-2*p)) = tau^(-p) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul htau.le]
        congr 1
        ring
      rwa [hh] at hs
    have hr : 0 < Real.sqrt cN := Real.sqrt_pos.2 hcN
    have hbound := mul_le_mul_of_nonneg_left hroot (le_of_lt (div_pos hCi hr))
    rw [hpow]
    convert hbound using 1 <;> first | rfl | (field_simp [ne_of_gt htau, ne_of_gt hr] <;> ring)
  · intro omega
    rw [heq]
    have hs : (∑ j, (sign (omega j)/tau)^2) = (J : ℝ)/tau^2 := by
      simp only [div_pow, hsign, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    calc
      ‖∑ j, (sign (omega j)/tau) • h j‖^2 ≤ CH*∑ j, (sign (omega j)/tau)^2 := henergy _
      _ = (CH/tau^2)*J := by rw [hs]; ring

/-- For [a finite family of Hilbert-space elements](hyp:h), if [the selection map is
injective](hyp:he) and [every weighted sum of the full family has squared norm at most CH
times the sum of squared coefficients](hyp:henergy), then [every weighted sum of the
selected family satisfies the same bound with its own coefficients](goal). -/
lemma tiled_sampling_subfamily_energy {N J : ℕ} (h : Fin N → H)
    (e : Fin J → Fin N) (he : Function.Injective e) (CH : ℝ)
    (henergy : ∀ b : Fin N → ℝ, ‖∑ j, b j • h j‖^2 ≤ CH*∑ j, b j^2)
    (b : Fin J → ℝ) : ‖∑ j, b j • h (e j)‖^2 ≤ CH*∑ j, b j^2 := by
  classical
  let b' := Function.extend e b (fun _ => (0 : ℝ))
  have hout (i : Fin N) (hi : i ∉ Set.range e) : b' i = 0 := by
    exact Function.extend_apply' _ _ _ hi
  have hin (j : Fin J) : b' (e j) = b j := he.extend_apply _ _ _
  have hsum : ∑ j, b j • h (e j) = ∑ i, b' i • h i := by
    apply Fintype.sum_of_injective e he
    · intro i hi
      simp only [hout i hi, zero_smul]
    · intro j
      rw [hin]
  have hsq : ∑ j, b j^2 = ∑ i, b' i^2 := by
    apply Fintype.sum_of_injective e he
    · intro i hi
      simp only [hout i hi, zero_pow (by decide : 2 ≠ 0)]
    · intro j
      rw [hin]
  rw [hsum, hsq]
  exact henergy b'

end Papers.CateLrNov22.Prior
