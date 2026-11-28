module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitRadius
public import Papers.CateLrNov22.Prior.Helpers.LocalLossProcess
public import Papers.CateLrNov22.Prior.Helpers.RKHSMeasurability

/-! Fixed-joint-law loss concentration at the master confidence radius.
The actual shifted ball supplies its star-shapedness, common envelope and
canonical process measurability; no concentration conclusion is assumed.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators ENNReal

/-- [Restricting a function class twice to the same population L2 radius gives
exactly the class obtained by restricting it once](goal). -/
lemma localizedClass_idempotent {X : Type*} [MeasurableSpace X]
    (PX : Measure X) (V : Set (X → ℝ)) (rho : ℝ) :
    localizedClass PX (localizedClass PX V rho) rho = localizedClass PX V rho := by
  ext f
  exact ⟨fun hf => hf.1, fun hf => ⟨hf, hf.2⟩⟩

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk) and [a positive
ball radius](hyp:hR), [the class of differences between ball members and a fixed
center in the ball contains zero, consists of measurable functions, is
star-shaped, and has common almost-sure absolute bound $2\kappa R$ with a
nonnegative envelope](goal). -/
lemma master_shifted_ball_class (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa)
    (hR : 0 < R) (center : rkhs_ball H R) :
    localLossClassWithZero (cubeMeasure d)
      {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x}
      (2*kappa*R) := by
  have hp : ‖center.element.1‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using center.element.2
  have heval (f : H) (x : Cube d) : |f x| ≤ kappa*‖f‖ := by
    have heq : ‖kernelFun H x‖ = Real.sqrt (scalarKernel H x x) := by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (norm_apply_le f x).trans
      (mul_le_mul_of_nonneg_right (heq ▸ hk.2.2.2.1 x) (norm_nonneg f))
  refine ⟨by positivity [hk.2.2.1], ?_, ?_, ?_, ?_⟩
  · exact ⟨center.element.1, hp, by funext x; simp⟩
  · rintro f ⟨theta, htheta, rfl⟩
    have hm (theta : H) := (kernel_measurable_memLp H kappa hk theta 2).1
    exact (hm theta).sub (hm center.element.1)
  · rintro f ⟨theta, htheta, rfl⟩ t ht ht1
    refine ⟨t • theta + (1-t) • center.element.1, ?_, ?_⟩
    · calc
        _ ≤ ‖t • theta‖ + ‖(1-t) • center.element.1‖ := norm_add_le _ _
        _ = t*‖theta‖ + (1-t)*‖center.element.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht, abs_of_nonneg (by linarith)]
        _ ≤ t*R + (1-t)*R := add_le_add
          (mul_le_mul_of_nonneg_left htheta ht)
          (mul_le_mul_of_nonneg_left hp (by linarith))
        _ = R := by ring
    · funext x
      simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · apply Filter.Eventually.of_forall
    rintro x f ⟨theta, htheta, rfl⟩
    calc
      _ ≤ |theta x| + |center.element.1 x| := abs_sub _ _
      _ ≤ kappa*‖theta‖ + kappa*‖center.element.1‖ :=
        add_le_add (heval theta x) (heval center.element.1 x)
      _ ≤ kappa*R + kappa*R := add_le_add
        (mul_le_mul_of_nonneg_left htheta hk.2.2.1)
        (mul_le_mul_of_nonneg_left hp hk.2.2.1)
      _ = _ := by ring

/-- Assume [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), [a positive ball radius](hyp:hR), [a
positive localization radius](hyp:hrho), [a joint probability law whose covariate
marginal is uniform on the cube](hyp:hmarginal), and [a nonnegative almost-sure
bound on the residual coordinate](hyp:hnoise). Then [the localized linear,
quadratic, and residual-multiplied classes obtained by shifting the ball about
its center have measurable canonical full-sample, leave-one-out, signed, and
ghost processes at the specified sample size](goal). -/
lemma master_shifted_ball_canonical (kappa R A rho : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 < R) (hrho : 0 < rho)
    (center : rkhs_ball H R) (P : Measure (Cube d × ℝ)) [IsProbabilityMeasure P]
    (hmarginal : P.map Prod.fst = cubeMeasure d)
    (hnoise : assumption_local_loss_process_3 P A) (N : ℕ) :
    assumption_local_loss_process_5 P (cubeMeasure d)
      {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x} rho N := by
  have hm : Measurable (Prod.snd : Cube d × ℝ → ℝ) := by fun_prop
  obtain ⟨V0, hcount, hsub, hproc, hrad, hupper, hsigned, hghost, hcanonical⟩ :=
    measurability (cubeMeasure d) P hmarginal kappa R A rho hk
      ⟨hm, hnoise⟩ hR hrho center
  have heq : processClasses (cubeMeasure d)
      (ballRademacherLocalization (cubeMeasure d) R center rho hrho) rho =
      processClasses (cubeMeasure d)
        {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x} rho := by
    unfold processClasses ballRademacherLocalization
    rw [localizedClass_idempotent]
  simpa only [assumption_local_loss_process_5, heq] using hcanonical N

/-- For [a nonnegative kernel bound](hyp:hkappa), [a positive RKHS ball
radius](hyp:hR), and [a nonnegative residual envelope](hyp:hA), [there are
positive constants, chosen before the RKHS, Mercer system, center, sample size,
confidence, and joint law, such that every evaluation fold has a uniform loss
deviation bound with probability at least $1-\delta/L$](goal). For balanced
folds with $n\geq 2L$, $0<\delta<1$, a uniform cube covariate marginal, and
residual bounded by the envelope, the absolute population-minus-empirical
quadratic loss increment over the shifted RKHS ball is at most one quarter of
its squared population L2 norm plus a constant times the squared confidence
critical radius. -/
lemma master_fixed_joint_loss (kappa R A : ℝ) (hkappa : 0 ≤ kappa)
    (hR : 0 < R) (hA : 0 ≤ A) (L : ℕ) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : assumption_rkhs_setup H kappa),
    ∀ (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
      (center : rkhs_ball H R) (n : ℕ) (fold : Fin L → Finset (Fin n)),
      balancedFolds fold → 2*L ≤ n →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ k : Fin L,
    ∀ (P : Measure (Cube d × ℝ)) [IsProbabilityMeasure P],
      P.map Prod.fst = cubeMeasure d → assumption_local_loss_process_3 P A →
      ENNReal.ofReal (1-delta/(L : ℝ)) ≤ sampleLaw P (fold k).card {s |
        ∀ f ∈ {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x},
          |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) -
            empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤
          1/4*populationNorm (cubeMeasure d) 2 f^2 +
            C*(critical_radius eigen.1.1 R C0 L n delta).2^2} := by
  obtain ⟨cAB, CAB, hcAB, hCAB, hconcentration⟩ := local_loss_process A (2*kappa*R)
    hA (by positivity)
  obtain ⟨C0, hC0, hcalibration⟩ := master_calibrated_fold_radii R cAB CAB hR hcAB hCAB.le L
  refine ⟨C0, CAB, hC0, hCAB, ?_⟩
  intro d H _ _ _ _ hk eigen center n fold hfold hn delta hd hd1 k P _ hmarginal hnoise
  have hL : 0 < (L : ℝ) := by exact_mod_cast (by have := hfold.1; omega : 0 < L)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by have := hfold.1; omega : 0 < n)
  have hm : 1 ≤ (fold k).card := by
    have hpos := (div_pos hnR (by positivity : (0 : ℝ) < 2*L)).trans_le
      (balancedFolds_card_lower fold hfold hn k)
    exact_mod_cast hpos
  have hdelta : 0 < delta/(L : ℝ) := div_pos hd hL
  have hdelta1 : delta/(L : ℝ) < 1 := by
    apply (div_lt_one hL).mpr
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by have := hfold.1; omega : 1 ≤ L)
    linarith
  have hcal := hcalibration d H kappa hk eigen center n fold hfold hn delta hd hd1 k
  have hclass := master_shifted_ball_class kappa R hk hR center
  have hcanonical := master_shifted_ball_canonical kappa R A _ hk hR hcal.1
    center P hmarginal hnoise (fold k).card
  have hprob := hconcentration (Cube d) P
    {f | ∃ theta : H, ‖theta‖ ≤ R ∧ f = fun x => theta x-center.element.1 x}
    (fold k).card hm _ (delta/(L : ℝ)) hcal.1 hdelta hdelta1
  rw [hmarginal] at hprob
  exact hprob (local_loss_class_with_zero_source hclass) hnoise hcanonical hcal.2

end Papers.CateLrNov22.Prior
