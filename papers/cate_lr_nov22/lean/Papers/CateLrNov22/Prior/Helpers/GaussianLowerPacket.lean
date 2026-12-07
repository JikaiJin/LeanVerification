module
public import Papers.CateLrNov22.Prior.Helpers.SquareRootLower
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.GaussianPacket

/-! Intermediate Gaussian packet norms and their square-root minimax separation. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Under [H is separable with a continuous kernel and nonnegative κ equal to the
supremum of its square-root diagonal kernel values](hyp:hk),
assume [the scale x is positive](hyp:hx), [the constants c₂, C₂, and C₁ are positive](hyp:hc2,hC2,hC1),
and [1 ≤ t ≤ 2](hyp:ht1,ht2). For [a member h of H](hyp:h), if [h has population L² norm at least c₂x⁻ᴰ](hyp:h2lo)
and [at most C₂x⁻ᴰ](hyp:h2hi), [population L¹ norm at most C₁x⁻²ᴰ](hyp:h1hi),
and [population essential supremum at most one](hyp:hihi), then
[its population Lᵗ norm lies between c₂ raised to 2/t times x raised to −2D/t
and C₁ raised to (2−t)/t times C₂ raised to 2(t−1)/t times x raised to −2D/t](goal). -/
lemma gaussian_packet_intermediate_norm (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (x D c2 C2 C1 t : ℝ) (hx : 0 < x) (hc2 : 0 < c2)
    (hC2 : 0 < C2) (hC1 : 0 < C1) (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (h : H)
    (h2lo : c2*x^(-D) ≤ kernelNorm (cubeMeasure d) 2 h)
    (h2hi : kernelNorm (cubeMeasure d) 2 h ≤ C2*x^(-D))
    (h1hi : kernelNorm (cubeMeasure d) 1 h ≤ C1*x^(-2*D))
    (hihi : kernelNorm (cubeMeasure d) ⊤ h ≤ 1) :
    c2^(2/t)*x^(-2*D/t) ≤ kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h ∧
    kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h ≤
      (C1^((2-t)/t)*C2^(2*(t-1)/t))*x^(-2*D/t) := by
  have ht : 0 < t := by linarith
  obtain ⟨hm, hf⟩ := kernel_measurable_memLp H kappa hk h ⊤
  have hs := lt_sandwich_bound (cubeMeasure d) (fun x => h x) hm hf t ht1 ht2
  have hNi : 0 < kernelNorm (cubeMeasure d) ⊤ h := by
    apply (mul_pos hc2 (Real.rpow_pos_of_pos hx _)).trans_le
    exact h2lo.trans (ENNReal.toReal_mono hf.ne
      (eLpNorm_le_eLpNorm_of_exponent_le le_top hm.aestronglyMeasurable))
  constructor
  · have hb : (c2*x^(-D))^2 ≤ (kernelNorm (cubeMeasure d) 2 h)^2 :=
      pow_le_pow_left₀ (by positivity) h2lo 2
    have hi : (kernelNorm (cubeMeasure d) ⊤ h)^(2-t) ≤ 1 := by
      simpa using Real.rpow_le_rpow hNi.le hihi (by linarith : 0 ≤ 2-t)
    have hd : (c2*x^(-D))^2 / 1 ≤ (kernelNorm (cubeMeasure d) 2 h)^2 /
        (kernelNorm (cubeMeasure d) ⊤ h)^(2-t) :=
      div_le_div₀ (sq_nonneg _) hb (Real.rpow_pos_of_pos hNi (2-t)) hi
    have hp := Real.rpow_le_rpow (by positivity) hd (by positivity : 0 ≤ 1/t)
    have heq : ((c2*x^(-D))^2 / 1)^(1/t) = c2^(2/t)*x^(-2*D/t) := by
      rw [div_one, mul_pow, ← Real.rpow_two, ← Real.rpow_two,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc2.le,
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
      congr 1 <;> ring
    rw [heq] at hp
    exact hp.trans hs.1
  · apply hs.2.trans
    have hb := mul_le_mul
      (Real.rpow_le_rpow ENNReal.toReal_nonneg h1hi (by positivity : 0 ≤ (2-t)/t))
      (Real.rpow_le_rpow ENNReal.toReal_nonneg h2hi (by positivity : 0 ≤ 2*(t-1)/t))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by positivity)
    apply hb.trans
    apply le_of_eq
    rw [Real.mul_rpow hC1.le (by positivity), Real.mul_rpow hC2.le (by positivity),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
    calc
      _ = (C1^((2-t)/t)*C2^(2*(t-1)/t))*
          (x^((-2*D)*((2-t)/t))*x^((-D)*(2*(t-1)/t))) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 2 <;> field_simp <;> ring

/-- If [σ is positive and H is linearly isometric, preserving evaluations, to the
Gaussian reproducing kernel Hilbert space of bandwidth σ](hyp:hcase), then
[there are positive constants C, c₂, C₂, and C₁ such that every integer m ≥ 2
admits an h in H with Hilbert norm at most exp(Cm log(e+m)), population L² norm
between c₂m⁻ᵈ and C₂m⁻ᵈ, population L¹ norm at most C₁m⁻²ᵈ, and population
essential supremum at most one](goal). -/
lemma gaussian_lower_packet_bounds (sigma : ℝ)
    (hcase : assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    ∃ C c2 C2 C1 : ℝ, 0 < C ∧ 0 < c2 ∧ 0 < C2 ∧ 0 < C1 ∧
      ∀ m : ℕ, 2 ≤ m → ∃ h : H,
        ‖h‖ ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) ∧
        c2*(m : ℝ)^(-(d : ℝ)) ≤ kernelNorm (cubeMeasure d) 2 h ∧
        kernelNorm (cubeMeasure d) 2 h ≤ C2*(m : ℝ)^(-(d : ℝ)) ∧
        kernelNorm (cubeMeasure d) 1 h ≤ C1*(m : ℝ)^(-2*(d : ℝ)) ∧
        kernelNorm (cubeMeasure d) ⊤ h ≤ 1 := by
  obtain ⟨hsigma, e, he⟩ := hcase
  letI : Fact (0 < sigma) := ⟨hsigma⟩
  obtain ⟨a, ha, b, hb, ci, hci, C, hC, hp⟩ := GaussianPacket.gaussian_packet d sigma
  refine ⟨C, Real.sqrt a, Real.sqrt b, b, hC, Real.sqrt_pos.mpr ha,
    Real.sqrt_pos.mpr hb, hb, ?_⟩
  intro m hm
  obtain ⟨hn, hmem, h1lo, h1hi, h2lo, h2hi, hilo, hihi, hnorm, rest⟩ := hp m hm
  let F := GaussianPacket.packetMember d sigma m
  have heq : (fun x => (e.symm F) x) = (fun x => F x) := by
    funext x
    exact (he (e.symm F) x).symm.trans (by simp)
  have hnq (q : ℝ≥0∞) : kernelNorm (cubeMeasure d) q (e.symm F) =
      GaussianPacket.packetNorm d sigma m q := by
    simp only [kernelNorm, populationNorm, heq, GaussianPacket.packetNorm, F]
  have hp1 : (m : ℝ)^(-2*(d : ℝ)) = ((m : ℝ)^(2*d))⁻¹ := by
    rw [show -2*(d : ℝ) = -((2*d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  have hp2 : (m : ℝ)^(-(d : ℝ)) = ((m : ℝ)^d)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_natCast]
  refine ⟨e.symm F, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map, F] using hnorm
  · simpa only [hnq, hp2, div_eq_mul_inv] using h2lo
  · simpa only [hnq, hp2, div_eq_mul_inv] using h2hi
  · simpa only [hnq, hp1, div_eq_mul_inv] using h1hi
  · simpa only [hnq] using hihi

/-- Assume [d ≥ 1](hyp:hd), [1 ≤ t ≤ 2](hyp:ht1,ht2), [R > 0](hyp:hR),
[0 < c < 1/4](hyp:hc,hc1), [0 < γ < 1/2](hyp:hg,hg1),
[H is separable with a continuous kernel and nonnegative κ equal to the
supremum of its square-root diagonal kernel values](hyp:hk), and
[σ is positive and H is linearly isometric to the Gaussian Hilbert space
at bandwidth σ through a map preserving function values](hyp:hcase). Then
[there are positive constants C, C_H, C_S, and C_sep such that, for every integer
m ≥ 2 and nonnegative nuisance radii ε_g and ε_m satisfying
C_S max(ε_g,ε_m)m^(d/t) ≤ c/8 and
C_H ε_g ε_m m^(2d/t) exp(Cm log(e+m)) ≤ R, the local minimax risk for the
constant nuisance pair and the radius-R ball projection in H, at exponent 2t
and confidence parameter γ, is at least C_sep ε_g ε_m m^(d(2/t−1))
for every sample size n ≥ 1](goal). -/
lemma gaussian_packet_minimax_profile (hd : 1 ≤ d) (t : ℝ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2)
    (R c gamma kappa sigma : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (hcase : assumption_lr_minimax_gaussian_case d sigma (H := H)) :
    ∃ C CH CS Csep : ℝ, 0 < C ∧ 0 < CH ∧ 0 < CS ∧ 0 < Csep ∧
      ∀ m : ℕ, 2 ≤ m → ∀ eg em : ℝ, 0 ≤ eg → 0 ≤ em →
      CS*max eg em*(m : ℝ)^((d : ℝ)/t) ≤ c/8 →
      CH*(eg*em)*(m : ℝ)^(2*(d : ℝ)/t)*
        Real.exp (C*m*Real.log (Real.exp 1+m)) ≤ R →
      ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (Csep*(eg*em)*(m : ℝ)^((d : ℝ)*(2/t-1))) ≤
        local_minimax_risk n gamma (ENNReal.ofReal (2*t)) c eg em
          (constantPair (Cube d)) (ballProjection H kappa R hk hR) := by
  have ht : 0 < t := by linarith
  obtain ⟨C, c2, C2, C1, hC, hc2, hC2, hC1, hp⟩ := gaussian_lower_packet_bounds sigma hcase
  let L := c2^(2/t)
  let U := C1^((2-t)/t)*C2^(2*(t-1)/t)
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨C, 1/(2*L), Real.sqrt (1/L)/2, c2/(8*U),
    hC, by positivity, by positivity, by positivity, ?_⟩
  intro m hm eg em heg hem hcap hbudget n hn
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨h, hH, h2lo, h2hi, h1hi, hihi⟩ := hp m hm
  have hnorm := gaussian_packet_intermediate_norm kappa hk (m : ℝ) (d : ℝ)
    c2 C2 C1 t hmpos hc2 hC2 hC1 ht1 ht2 h h2lo h2hi h1hi hihi
  have hN : 0 < kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h :=
    (mul_pos hL (Real.rpow_pos_of_pos hmpos _)).trans_le hnorm.1
  have hinverse : 1/(L*(m : ℝ)^(-2*(d : ℝ)/t)) =
      (1/L)*(m : ℝ)^(2*(d : ℝ)/t) := by
    rw [show -2*(d : ℝ)/t = -(2*(d : ℝ)/t) by ring, Real.rpow_neg hmpos.le]
    field_simp
  have hratio : Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
      kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) ≤
      Real.sqrt (1/L)*(m : ℝ)^((d : ℝ)/t) := by
    have hi := div_le_div₀ zero_le_one
      hihi (by positivity : 0 < L*(m : ℝ)^(-2*(d : ℝ)/t)) hnorm.1
    apply (Real.sqrt_le_sqrt hi).trans_eq
    rw [hinverse, show 2*(d : ℝ)/t = ((d : ℝ)/t)*2 by ring,
      Real.rpow_mul hmpos.le, Real.rpow_two, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hcaps (e : ℝ) (he : 0 ≤ e) (hemax : e ≤ max eg em) :
      (e/2)*Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
        kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) ≤ c/8 := by
    calc
      _ ≤ (e/2)*(Real.sqrt (1/L)*(m : ℝ)^((d : ℝ)/t)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (Real.sqrt (1/L)/2)*e*(m : ℝ)^((d : ℝ)/t) := by ring
      _ ≤ (Real.sqrt (1/L)/2)*max eg em*(m : ℝ)^((d : ℝ)/t) := by gcongr
      _ ≤ _ := hcap
  have hq : 0 ≤ eg*em := mul_nonneg heg hem
  have hbudget' : eg*em/(2*kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h)*‖h‖ ≤ R := by
    calc
      _ ≤ eg*em/(2*(L*(m : ℝ)^(-2*(d : ℝ)/t)))*
          Real.exp (C*m*Real.log (Real.exp 1+m)) := by
        apply mul_le_mul _ hH (norm_nonneg _) (by positivity)
        exact div_le_div₀ hq le_rfl (by positivity) (by gcongr; exact hnorm.1)
      _ = (1/(2*L))*(eg*em)*(m : ℝ)^(2*(d : ℝ)/t)*
          Real.exp (C*m*Real.log (Real.exp 1+m)) := by
        have hi := hinverse
        field_simp at hi ⊢
        nlinarith [hi]
      _ ≤ _ := hbudget
  have hsignal : (c2/(8*U))*(eg*em)*(m : ℝ)^((d : ℝ)*(2/t-1)) ≤
      eg*em*kernelNorm (cubeMeasure d) 2 h /
        (8*kernelNorm (cubeMeasure d) (ENNReal.ofReal t) h) := by
    calc
      _ = eg*em*(c2*(m : ℝ)^(-(d : ℝ)))/(8*(U*(m : ℝ)^(-2*(d : ℝ)/t))) := by
        rw [show eg*em*(c2*(m : ℝ)^(-(d : ℝ)))/(8*(U*(m : ℝ)^(-2*(d : ℝ)/t))) =
          (c2/(8*U))*(eg*em)*((m : ℝ)^(-(d : ℝ))/(m : ℝ)^(-2*(d : ℝ)/t)) by ring,
          ← Real.rpow_sub hmpos]
        congr 2 <;> ring
      _ ≤ _ := div_le_div₀ (mul_nonneg hq ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_left h2lo hq) (by positivity) (by gcongr; exact hnorm.2)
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
