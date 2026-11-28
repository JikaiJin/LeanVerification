module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitFixedLoss
public import Papers.CateLrNov22.Prior.Helpers.CrossFitJointLoss
public import Papers.CateLrNov22.Prior.Helpers.CrossFitBasicInequality

/-! Exact transfer of the master concentration bound to observation laws.
The fixed training parameter enters through a jointly measurable score.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators ENNReal
noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [a separable RKHS with continuous kernel and bounded square-root
diagonal of supremum $\kappa$](hyp:hk), [the population L2 distance between the
images of two RKHS functions equals the population L2 norm of their pointwise
difference under the uniform cube measure](goal). -/
lemma kernelL2_sub_populationNorm (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (theta p : H) :
    ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖ =
      populationNorm (cubeMeasure d) 2 (fun x => theta x-p x) := by
  have hm (f : H) : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨(kernel_measurable_memLp H kappa hk f 2).1.aestronglyMeasurable,
      (kernel_measurable_memLp H kappa hk f 2).2⟩
  simp only [kernelL2, dif_pos (hm theta), dif_pos (hm p)]
  rw [← (hm theta).toLp_sub (hm p)]
  exact Lp.norm_toLp _ _

/-- For [a nonnegative kernel bound](hyp:hkappa), [a positive RKHS ball
radius](hyp:hR), and [a nonnegative pseudo-outcome envelope](hyp:hM), [there are
positive constants, chosen before the RKHS, Mercer system, center, sample size,
confidence, observation law, covariate map, and pseudo-outcome, such that each
evaluation fold has a uniform loss deviation bound with probability at least
$1-\delta/L$](goal). For balanced folds with $n\geq 2L$, $0<\delta<1$, a
measurable covariate map with uniform cube marginal, and a measurable
pseudo-outcome bounded almost surely by the envelope, every candidate in the
ball has absolute population-minus-empirical loss increment at most one quarter
of its squared population L2 distance to the center plus a constant times the
squared confidence critical radius. -/
lemma master_fixed_observation_loss (kappa R M : ℝ) (hkappa : 0 ≤ kappa)
    (hR : 0 < R) (hM : 0 ≤ M) (L : ℕ) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : assumption_rkhs_setup H kappa),
    ∀ (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
      (center : rkhs_ball H R) (n : ℕ) (fold : Fin L → Finset (Fin n)),
      balancedFolds fold → 2*L ≤ n →
    ∀ delta : ℝ, 0 < delta → delta < 1 → ∀ k : Fin L,
    ∀ (Z : Type*) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      (X : Z → Cube d), Measurable X → μ.map X = cubeMeasure d →
    ∀ S : Z → ℝ, Measurable S → (∀ᵐ z ∂μ, |S z| ≤ M) →
      ENNReal.ofReal (1-delta/(L : ℝ)) ≤ sampleLaw μ (fold k).card {s |
        ∀ theta : H, ‖theta‖ ≤ R →
          |(∫ z, CrossFitJointLoss.score X center.element.1 (fun _ : Unit => S) theta ((),z) ∂μ) -
            ((fold k).card : ℝ)⁻¹ * ∑ i,
              CrossFitJointLoss.score X center.element.1 (fun _ : Unit => S) theta ((),s i)| ≤
            ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) center.element.1‖^2/4 +
              C*(critical_radius eigen.1.1 R C0 L n delta).2^2} := by
  have hA : 0 ≤ kappa*R+M := by positivity
  obtain ⟨C0, C, hC0, hC, hconcentration⟩ :=
    master_fixed_joint_loss kappa R (kappa*R+M) hkappa hR hA L
  refine ⟨C0, C, hC0, hC, ?_⟩
  intro d H _ _ _ _ hk eigen center n fold hfold hn delta hd hd1 k Z _ μ _ X hX hPX S hS hbound
  let p := center.element.1
  let j : Z → Cube d × ℝ := fun z => (X z,p (X z)-S z)
  have hp : Measurable (fun x => p x) := (kernel_measurable_memLp H kappa hk p 2).1
  have hj : Measurable j := by fun_prop
  let Q := μ.map j
  let : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hj.aemeasurable
  have hQX : Q.map Prod.fst = cubeMeasure d := by
    rw [show Q = μ.map j from rfl, Measure.map_map measurable_fst hj]
    exact hPX
  have hcenter : ‖p‖ ≤ R := by
    simpa only [p, Metric.mem_closedBall, dist_zero_right] using center.element.2
  have hnoise : assumption_local_loss_process_3 Q (kappa*R+M) := by
    refine ⟨hA, ?_⟩
    apply (ae_map_iff hj.aemeasurable (measurableSet_le measurable_snd.abs measurable_const)).mpr
    filter_upwards [hbound] with z hz
    have heval : |p (X z)| ≤ kappa*R := by
      have heq : ‖kernelFun H (X z)‖ = Real.sqrt (scalarKernel H (X z) (X z)) := by
        rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      exact (norm_apply_le p (X z)).trans
        ((mul_le_mul_of_nonneg_right (heq ▸ hk.2.2.2.1 (X z)) (norm_nonneg p)).trans
          (mul_le_mul_of_nonneg_left hcenter hkappa))
    exact (abs_sub _ _).trans (add_le_add heval hz)
  have hprob := hconcentration d H hk eigen center n fold hfold hn delta hd hd1 k Q hQX hnoise
  have hjp : MeasurePreserving j μ Q := ⟨hj, rfl⟩
  have hsample : MeasurePreserving (fun s i => j (s i))
      (sampleLaw μ (fold k).card) (sampleLaw Q (fold k).card) :=
    measurePreserving_pi (fun _ => μ) (fun _ => Q) (fun _ => hjp)
  let S0 : Cube d × ℝ → ℝ := fun z => p z.1-z.2
  have hS0 : Measurable S0 := by fun_prop
  have hS0bound : ∀ᵐ z ∂Q, |S0 z| ≤ M := by
    apply (ae_map_iff hj.aemeasurable
      (measurableSet_le hS0.abs measurable_const)).mpr
    simpa [S0, j] using hbound
  let E := CrossFitJointLoss.goodEvent Q Prod.fst p (fun _ : Unit => S0) R
    (fold k).card (C*(critical_radius eigen.1.1 R C0 L n delta).2^2)
  have hE : MeasurableSet E := CrossFitJointLoss.measurableSet_goodEvent
    kappa hk Q Prod.fst measurable_fst p (fun _ : Unit => S0) (by fun_prop)
    R M hR.le hM hcenter (fun _ => hS0bound) (fold k).card _
  have hsource : ENNReal.ofReal (1-delta/(L : ℝ)) ≤
      sampleLaw Q (fold k).card (Prod.mk () ⁻¹' E) := by
    apply hprob.trans (measure_mono ?_)
    intro s hs theta htheta
    have hb := hs (fun x => theta x-p x) ⟨theta,htheta,rfl⟩
    rw [← kernelL2_sub_populationNorm kappa hk theta p] at hb
    simpa [E, CrossFitJointLoss.goodEvent, CrossFitJointLoss.deviation,
      CrossFitJointLoss.score, S0, empiricalMean, div_eq_mul_inv, mul_comm, mul_left_comm] using hb
  have htransfer := hsample.measure_preimage (s := Prod.mk () ⁻¹' E)
    (hE.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  have hincl : (fun (s : Fin (fold k).card → Z) i => j (s i)) ⁻¹' (Prod.mk () ⁻¹' E) ⊆
      {s | ∀ theta : H, ‖theta‖ ≤ R →
          |(∫ z, CrossFitJointLoss.score X p (fun _ : Unit => S) theta ((),z) ∂μ) -
            ((fold k).card : ℝ)⁻¹ * ∑ i,
              CrossFitJointLoss.score X p (fun _ : Unit => S) theta ((),s i)| ≤
            ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖^2/4 +
              C*(critical_radius eigen.1.1 R C0 L n delta).2^2} := by
    intro s hs theta htheta
    have hi := integral_map_of_stronglyMeasurable (μ := μ) hj
      (show StronglyMeasurable (fun z : Cube d × ℝ =>
        (theta z.1-p z.1)^2+2*z.2*(theta z.1-p z.1)) from by
          have ht := (kernel_measurable_memLp H kappa hk theta 2).1
          fun_prop)
    have hb := hs theta htheta
    change |(∫ z, CrossFitJointLoss.score Prod.fst p (fun _ : Unit => S0) theta ((),z) ∂Q) -
      ((fold k).card : ℝ)⁻¹ * ∑ i,
        CrossFitJointLoss.score Prod.fst p (fun _ : Unit => S0) theta ((),j (s i))| ≤ _ at hb
    simp only [CrossFitJointLoss.score, S0, sub_sub_cancel] at hb
    rw [hi] at hb
    simpa [CrossFitJointLoss.score, j] using hb
  rw [← htransfer] at hsource
  exact hsource.trans (measure_mono hincl)

/-- For [a nonnegative kernel bound](hyp:hkappa), [a positive RKHS ball
radius](hyp:hR), [a nonnegative pseudo-outcome envelope](hyp:hM), and [a positive
number of folds](hyp:hL), [there are positive constants, chosen before the RKHS,
Mercer system, center, sample size, confidence, observation law, and training
rules, giving simultaneous loss concentration over all folds and candidates in
the ball with probability at least $1-\delta$](goal). For balanced folds with
$n\geq 2L$, $0<\delta<1$, a measurable covariate map with uniform cube marginal,
and jointly measurable outside-fold pseudo-outcomes bounded almost surely by
the envelope, the absolute population-minus-fold-average loss increment is at
most one quarter of the squared population L2 distance from the center plus a
constant times the squared confidence critical radius. -/
lemma master_all_folds_observation_loss (kappa R M : ℝ) (hkappa : 0 ≤ kappa)
    (hR : 0 < R) (hM : 0 ≤ M) (L : ℕ) (hL : 0 < L) :
    ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧
    ∀ (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : assumption_rkhs_setup H kappa),
    ∀ (eigen : {data : (ℕ → ℝ) × (ℕ → H) // orderedMercer (cubeMeasure d) data})
      (center : rkhs_ball H R) (n : ℕ) (fold : Fin L → Finset (Fin n)),
      balancedFolds fold → 2*L ≤ n →
    ∀ delta : ℝ, 0 < delta → delta < 1 →
    ∀ (Z : Type*) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      (X : Z → Cube d), Measurable X → μ.map X = cubeMeasure d →
    ∀ S : ∀ k, CrossFitProductLaw.Outside (Z := Z) (fold k) → Z → ℝ,
      (∀ k, Measurable (Function.uncurry (S k))) →
      (∀ k t, ∀ᵐ z ∂μ, |S k t z| ≤ M) →
      ENNReal.ofReal (1-delta) ≤ sampleLaw μ n {s | ∀ k theta, ‖theta‖ ≤ R →
        |(∫ z, CrossFitJointLoss.score X center.element.1 (S k) theta
            ((fun i => s i.1),z) ∂μ) -
          ((fold k).card : ℝ)⁻¹ * ∑ i ∈ fold k,
            CrossFitJointLoss.score X center.element.1 (S k) theta
              ((fun j => s j.1),s i)| ≤
          ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) center.element.1‖^2/4 +
            C*(critical_radius eigen.1.1 R C0 L n delta).2^2} := by
  obtain ⟨C0,C,hC0,hC,hfixed⟩ := master_fixed_observation_loss kappa R M hkappa hR hM L
  refine ⟨C0,C,hC0,hC,?_⟩
  intro d H _ _ _ _ hk eigen center n fold hfold hn delta hd hd1 Z _ μ _ X hX hPX S hSm hb
  have hp : ‖center.element.1‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using center.element.2
  apply CrossFitJointLoss.all_folds_good_probability hL kappa hk μ X hX fold
    center.element.1 S hSm R M hR.le hM hp hb _ delta hd.le
  intro k t
  have hsection : Measurable (S k t) := by
    first | fun_prop | exact (hSm k).comp (measurable_const.prodMk measurable_id)
  exact hfixed d H hk eigen center n fold hfold hn delta hd hd1 k Z μ X hX hPX
    (S k t) hsection (hb k t)

end

end Papers.CateLrNov22.Prior
