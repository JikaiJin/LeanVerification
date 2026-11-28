module
public import Papers.CateLrNov22.Prior.Helpers.SquareRootLower

/-! Interpolation of localized packets at every index between one and two. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- If [the localization scale is positive](hyp:htau), [the L2 lower
constant is positive](hyp:hc2), [the essential-supremum constant is positive](hyp:hCi),
and [the norm exponent is positive](hyp:ht), then [the lower interpolation expression,
the squared L2 lower bound divided by the essential-supremum bound to the power
two minus the norm exponent, all raised to the reciprocal norm exponent, equals
its constant factor times the localization scale to the power one minus the
spectral exponent plus twice the spectral exponent divided by the norm exponent](goal). -/
lemma localized_packet_lower_power (tau p c2 Ci t : ℝ) (htau : 0 < tau)
    (hc2 : 0 < c2) (hCi : 0 < Ci) (ht : 0 < t) :
    ((c2*tau)^2 / (Ci*tau^(1-p))^(2-t))^(1/t) =
      (c2^2 / Ci^(2-t))^(1/t) * tau^(1-p+2*p/t) := by
  rw [mul_pow, Real.mul_rpow hCi.le (by positivity),
    ← Real.rpow_mul htau.le]
  rw [mul_div_mul_comm, ← Real.rpow_two tau, ← Real.rpow_sub htau,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul htau.le]
  congr 1
  field_simp
  <;> ring

/-- If [the localization scale is positive](hyp:htau), [the L1 upper
constant is positive](hyp:hC1), [the L2 upper constant is positive](hyp:hC2),
and [the norm exponent is positive](hyp:ht), then [the L1 upper bound raised to
two minus the norm exponent divided by that exponent, times the L2 upper bound
raised to twice the norm exponent minus two divided by that exponent, equals
the corresponding product of constant powers times the localization scale to
the power one minus the spectral exponent plus twice the spectral exponent
divided by the norm exponent](goal). -/
lemma localized_packet_upper_power (tau p C1 C2 t : ℝ) (htau : 0 < tau)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (ht : 0 < t) :
    (C1*tau^(1+p))^((2-t)/t) * (C2*tau)^(2*(t-1)/t) =
      (C1^((2-t)/t)*C2^(2*(t-1)/t)) * tau^(1-p+2*p/t) := by
  rw [Real.mul_rpow hC1.le (by positivity), Real.mul_rpow hC2.le htau.le,
    ← Real.rpow_mul htau.le]
  calc
    _ = (C1^((2-t)/t)*C2^(2*(t-1)/t)) *
        (tau^((1+p)*((2-t)/t))*tau^(2*(t-1)/t)) := by ring
    _ = _ := by
      rw [← Real.rpow_add htau]
      congr 2
      field_simp
      <;> ring

/-- Under [the RKHS setup assumption](hyp:hk), if [the localization scale is
positive](hyp:htau), [the L2 lower constant](hyp:hc2), [the L2 upper constant](hyp:hC2),
[the L1 upper constant](hyp:hC1), and [the essential-supremum constant](hyp:hCi)
are positive, [the norm exponent is at least one](hyp:ht1) and [at most two](hyp:ht2),
and [an RKHS function](hyp:h) [satisfies the packet bounds](hyp:hpacket), then
[its population norm at exponent $t$ lies between
$(c_2^2/C_i^{2-t})^{1/t}\tau^{1-p+2p/t}$ and
$C_1^{(2-t)/t}C_2^{2(t-1)/t}\tau^{1-p+2p/t}$](goal), where $\tau$ is the localization
scale and $p$ is the spectral exponent. -/
lemma localized_packet_intermediate_norm (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (p tau c2 C2 c1 C1 Ci t : ℝ) (htau : 0 < tau)
    (hc2 : 0 < c2) (hC2 : 0 < C2) (hC1 : 0 < C1) (hCi : 0 < Ci)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (h : H)
    (hpacket : packetBounds (cubeMeasure d) p tau c2 C2 c1 C1 Ci h) :
    (c2^2 / Ci^(2-t))^(1/t) * tau^(1-p+2*p/t) ≤
        kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h ∧
    kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h ≤
        (C1^((2-t)/t)*C2^(2*(t-1)/t)) * tau^(1-p+2*p/t) := by
  have ht : 0 < t := by linarith
  have htlo : 0 ≤ t-1 := by linarith
  have hthi : 0 ≤ 2-t := by linarith
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk h ⊤
  obtain ⟨hH, haes, h2lo, h2hi, h1lo, h1hi, hihi⟩ := hpacket
  have h2upper : kernelNorm (cubeMeasure d) 2 h ≤ C2*tau :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h2hi
  have h1upper : kernelNorm (cubeMeasure d) 1 h ≤ C1*tau^(1+p) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h1hi
  have hiupper : kernelNorm (cubeMeasure d) ⊤ h ≤ Ci*tau^(1-p) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hihi
  have h2i : kernelNorm (cubeMeasure d) 2 h ≤ kernelNorm (cubeMeasure d) ⊤ h :=
    ENNReal.toReal_mono hfinite.ne
      (eLpNorm_le_eLpNorm_of_exponent_le le_top haes)
  have hipos : 0 < kernelNorm (cubeMeasure d) ⊤ h :=
    (mul_pos hc2 htau).trans_le (h2lo.trans h2i)
  have hnorm := lt_sandwich_bound (cubeMeasure d) (fun x => h x) hmeas hfinite t ht1 ht2
  constructor
  · rw [← localized_packet_lower_power tau p c2 Ci t htau hc2 hCi ht]
    apply le_trans _ hnorm.1
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply div_le_div₀ (sq_nonneg _) _ (by positivity)
      (Real.rpow_le_rpow hipos.le hiupper (by linarith))
    exact pow_le_pow_left₀ (by positivity) h2lo 2
  · rw [← localized_packet_upper_power tau p C1 C2 t htau hC1 hC2 ht]
    apply hnorm.2.trans
    exact mul_le_mul
      (Real.rpow_le_rpow ENNReal.toReal_nonneg h1upper (by positivity))
      (Real.rpow_le_rpow ENNReal.toReal_nonneg h2upper (by positivity))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity)

/-- If [the localization scale is positive](hyp:htau), [the intermediate-norm
lower constant is positive](hyp:hL), and [the essential-supremum constant is
positive](hyp:hCi), then [the square root of the essential-supremum scale divided
by the intermediate-norm scale equals the square root of their constant ratio
times the localization scale to minus the spectral exponent divided by the
norm exponent](goal). -/
lemma localized_packet_sqrt_power (tau p L Ci t : ℝ) (htau : 0 < tau)
    (hL : 0 < L) (hCi : 0 < Ci) :
    Real.sqrt ((Ci*tau^(1-p))/(L*tau^(1-p+2*p/t))) =
      Real.sqrt (Ci/L)*tau^(-p/t) := by
  rw [mul_div_mul_comm, ← Real.rpow_sub htau,
    show (1-p)-(1-p+2*p/t) = (-p/t)*2 by ring,
    Real.rpow_mul htau.le, Real.rpow_two,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- If [the localization scale is positive](hyp:htau), then [dividing it by its
power one minus the spectral exponent plus twice the spectral exponent divided
by the norm exponent gives the localization scale to minus the spectral exponent
times two divided by the norm exponent minus one](goal). -/
lemma localized_packet_signal_power (tau p t : ℝ) (htau : 0 < tau) :
    tau / tau^(1-p+2*p/t) = tau^(-p*(2/t-1)) := by
  conv_lhs => lhs; rw [← Real.rpow_one tau]
  rw [← Real.rpow_sub htau]
  congr 1
  ring

/-- If [the covariate dimension is positive](hyp:hd), [the norm exponent is at
least one](hyp:ht1) and [at most two](hyp:ht2), [the RKHS radius is positive](hyp:hR),
[the overlap constant is positive](hyp:hc) and [below one quarter](hyp:hc1),
[the risk probability is positive](hyp:hg) and [below one half](hyp:hg1),
[the RKHS setup holds](hyp:hk), and [localized packets exist](hyp:hpackets), then
[there exist a positive scale cutoff and positive constants for the RKHS budget,
overlap bound, and risk separation, chosen before the nuisance error radii and
sample size, such that at every positive scale $\tau$ at most the cutoff and every pair
of nonnegative error radii $e_g,e_m$ satisfying
$C_S\max(e_g,e_m)\tau^{-p/t}\leq c/8$ and
$C_H e_g e_m\tau^{-(1-p+2p/t)}\leq R$,
the local minimax risk at twice the norm exponent, for the constant nuisance pair
and projection onto the RKHS ball, is at least the separation constant times the
product of the error radii times the scale to minus the spectral exponent times
two divided by the norm exponent minus one, for every sample size at least one](goal). -/
lemma localized_packet_minimax_profile (hd : 1 ≤ d) (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (R c gamma kappa p : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (hpackets : assumption_localized_packet (cubeMeasure d) H p) :
    ∃ tau0 CH CS Csep : ℝ, 0 < tau0 ∧ 0 < CH ∧ 0 < CS ∧ 0 < Csep ∧
      ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
      ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em →
      CS * max eg em * tau^(-p/t) ≤ c/8 →
      CH * (eg*em) * tau^(-(1-p+2*p/t)) ≤ R →
      ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (Csep*(eg*em)*tau^(-p*(2/t-1))) ≤
        local_minimax_risk n gamma (ENNReal.ofReal (2*t)) c eg em
          (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  have ht : 0 < t := by linarith
  obtain ⟨tau0, c2, C2, c1, C1, Ci, htau0, hc2, hC2, hc1', hC1, hCi, hpkt⟩ := hpackets
  let L := (c2^2 / Ci^(2-t))^(1/t)
  let U := C1^((2-t)/t)*C2^(2*(t-1)/t)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨tau0, 1/(2*L), Real.sqrt (Ci/L)/2, c2/(8*U),
    htau0, by positivity, by positivity, by positivity, ?_⟩
  intro tau htau htau0' eg em heg hem hcap hbudget n hn
  obtain ⟨h, hpacket⟩ := hpkt tau htau htau0'
  have hnorm := localized_packet_intermediate_norm kappa hk
    p tau c2 C2 c1 C1 Ci t htau hc2 hC2 hC1 hCi ht1 ht2 h hpacket
  have hnormlo : L*tau^(1-p+2*p/t) ≤ kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h := hnorm.1
  have hnormhi : kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h ≤ U*tau^(1-p+2*p/t) := hnorm.2
  have hN : 0 < kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h :=
    (mul_pos hL (Real.rpow_pos_of_pos htau _)).trans_le hnormlo
  have hI : kernelNorm (cubeMeasure d) ⊤ h ≤ Ci*tau^(1-p) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hpacket.2.2.2.2.2.2
  have hratio : Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
      kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) ≤
      Real.sqrt (Ci/L)*tau^(-p/t) := by
    rw [← localized_packet_sqrt_power tau p L Ci t htau hL hCi]
    apply Real.sqrt_le_sqrt
    exact div_le_div₀ (by positivity) hI (by positivity) hnormlo
  have hcaps (e : ℝ) (he : 0 ≤ e) (hemax : e ≤ max eg em) :
      (e/2)*Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
        kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) ≤ c/8 := by
    calc
      _ ≤ (e/2)*(Real.sqrt (Ci/L)*tau^(-p/t)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (Real.sqrt (Ci/L)/2)*e*tau^(-p/t) := by ring
      _ ≤ (Real.sqrt (Ci/L)/2)*max eg em*tau^(-p/t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hemax (by positivity)) (by positivity)
      _ ≤ _ := hcap
  have hq : 0 ≤ eg*em := mul_nonneg heg hem
  have hN2 : 0 < kernelNorm (cubeMeasure d) 2 h :=
    (mul_pos hc2 htau).trans_le hpacket.2.2.1
  have hbudget' : eg*em/(2*kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h)*‖h‖ ≤ R := by
    calc
      _ ≤ eg*em/(2*kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) := by
        exact mul_le_of_le_one_right (by positivity) hpacket.1
      _ ≤ eg*em/(2*(L*tau^(1-p+2*p/t))) :=
        div_le_div₀ hq le_rfl (by positivity) (by gcongr)
      _ = (1/(2*L))*(eg*em)*tau^(-(1-p+2*p/t)) := by
        rw [Real.rpow_neg htau.le]
        ring
      _ ≤ _ := hbudget
  have hsignal : (c2/(8*U))*(eg*em)*tau^(-p*(2/t-1)) ≤
      eg*em*kernelNorm (cubeMeasure d) 2 h /
        (8*kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) := by
    calc
      _ = eg*em*(c2*tau)/(8*(U*tau^(1-p+2*p/t))) := by
        rw [show eg*em*(c2*tau)/(8*(U*tau^(1-p+2*p/t))) =
          (c2/(8*U))*(eg*em)*(tau/tau^(1-p+2*p/t)) by ring,
          localized_packet_signal_power tau p t htau]
      _ ≤ _ := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hpacket.2.2.1 hq) (by positivity) (by gcongr)
  have hr : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2*t) := by
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ 2*t by linarith)
  have hdiv : ENNReal.ofReal (2*t)/2 = ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [mul_comm, ENNReal.ofReal_ofNat] using
      (ENNReal.mul_div_cancel_right (a := ENNReal.ofReal t) (b := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num))
  apply (ENNReal.ofReal_le_ofReal hsignal).trans
  rw [← hdiv]
  apply sqrt_factorization_minimax_lower hd (ENNReal.ofReal (2*t)) hr
    R c gamma kappa eg em hR hc hc1 hg hg1 heg hem hk h
  · rw [hdiv]
    exact (ENNReal.toReal_pos_iff.mp hN).1
  · simpa only [hdiv] using (hcaps em hem (le_max_right _ _)).trans (by linarith : c/8 ≤ c/4)
  · simpa only [hdiv] using hcaps eg heg (le_max_left _ _)
  · simpa only [hdiv] using hbudget'
  · exact hn

end
end Papers.CateLrNov22.Prior
