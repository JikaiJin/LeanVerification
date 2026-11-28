module
public import Papers.CateLrNov22.Prior.Helpers.CrossFitDRLoss
public import Papers.CateLrNov22.Prior.Helpers.ObservationBias

/-! Population loss identities for the actual clipped DR learner. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped ENNReal BigOperators
noncomputable section

/-- If [the conditioning information is contained in the ambient information](hyp:hG),
[the signal is integrable](hyp:hS), [the weight is measurable with respect to the
conditioning information](hyp:hF), and [its absolute value is almost surely bounded
by B](hyp:hB), then [the expected signal times the weight equals the expected
conditional mean of the signal times the same weight](goal). -/
lemma master_integral_weighted_condExp {Ω : Type*} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : G ≤ mΩ) (S F : Ω → ℝ) (hS : Integrable S μ)
    (hF : StronglyMeasurable[G] F) (B : ℝ) (hB : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ B) :
    (∫ ω, S ω * F ω ∂μ) = ∫ ω, μ[S | G] ω * F ω ∂μ := by
  let : IsFiniteMeasure (μ.trim hG) := isFiniteMeasure_trim hG
  have hSF := hS.mul_bdd (hF.measurable.mono hG le_rfl).aestronglyMeasurable hB
  have hp := condExp_mul_of_stronglyMeasurable_right hF hSF hS
  calc
    _ = ∫ ω, μ[fun ω => S ω * F ω | G] ω ∂μ := (integral_condExp hG).symm
    _ = _ := integral_congr_ae hp

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- If [the RKHS is separable with continuous kernel and square-root diagonal
supremum kappa](hyp:hk), [the square-integrable
representation of any RKHS function agrees almost everywhere with its pointwise
values under the uniform cube law](goal). -/
lemma master_kernelL2_coe (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (f : H) :
    kernelL2 (cubeMeasure d) f =ᵐ[cubeMeasure d] fun x => f x := by
  have hm : MemLp (fun x => f x) 2 (cubeMeasure d) :=
    ⟨(kernel_measurable_memLp H kappa hk f 2).1.aestronglyMeasurable,
      (kernel_measurable_memLp H kappa hk f 2).2⟩
  simp only [kernelL2, dif_pos hm]
  exact hm.coeFn_toLp

/-- If [the RKHS is separable with continuous kernel and square-root diagonal
supremum kappa](hyp:hk), [the population inner
product of a square-integrable function with an RKHS function's square-integrable
representation equals the integral of their pointwise product](goal). -/
lemma master_kernelL2_inner (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (u : L2 (cubeMeasure d)) (f : H) :
    inner ℝ u (kernelL2 (cubeMeasure d) f) = ∫ x, u x*f x ∂cubeMeasure d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [master_kernelL2_coe kappa hk f] with x hx
  simp [hx, mul_comm]

/-- If [the RKHS is separable with continuous kernel and square-root diagonal
supremum kappa](hyp:hk), [the integral of an
RKHS function's square under the uniform cube law equals the squared norm of its
square-integrable representation](goal). -/
lemma master_kernelL2_square (kappa : ℝ) (hk : assumption_rkhs_setup H kappa) (f : H) :
    (∫ x, f x^2 ∂cubeMeasure d) = ‖kernelL2 (cubeMeasure d) f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, master_kernelL2_inner kappa hk]
  apply integral_congr_ae
  filter_upwards [master_kernelL2_coe kappa hk f] with x hx
  simp [hx, pow_two]

/-- Suppose [the conditioning information is contained in the ambient information](hyp:hG),
[the covariates are measurable with respect to that information](hyp:hXG), and
[their law is uniform on the cube](hyp:hmap). If [the RKHS is separable with
continuous kernel and square-root diagonal supremum kappa](hyp:hk), with
[positive ball radius](hyp:hR), assume [the signal and bias are integrable](hyp:hS,hB),
[their sum has conditional mean equal to the square-integrable target evaluated at
the covariates](hyp:hmean), [both candidate functions lie in the ball](hyp:htheta,hp),
and [p represents the target's projection onto that ball in population L2](hyp:hproj);
then [the expected quadratic loss difference is at least the squared population L2
distance between theta and p minus twice the absolute expected product of the bias
and their difference](goal). -/
lemma master_projected_population_lower {Ω : Type*} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hG : G ≤ mΩ) (X : Ω → Cube d) (hXG : Measurable[G] X)
    (hmap : μ.map X = cubeMeasure d)
    (kappa R : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (u : L2 (cubeMeasure d)) (S B : Ω → ℝ)
    (hS : Integrable S μ) (hB : Integrable B μ)
    (hmean : μ[fun w => S w+B w | G] =ᵐ[μ] fun w => u (X w))
    (theta p : H) (htheta : ‖theta‖ ≤ R) (hp : ‖p‖ ≤ R)
    (hproj : kernelL2 (cubeMeasure d) p = ballProjection H kappa R hk hR u) :
    ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖^2 -
        2*|∫ w, B w*(theta (X w)-p (X w)) ∂μ| ≤
      ∫ w, (theta (X w)-p (X w))^2 +
        2*(p (X w)-S w)*(theta (X w)-p (X w)) ∂μ := by
  let f : H := theta-p
  let F : Ω → ℝ := fun w => f (X w)
  have hX := hXG.mono hG le_rfl
  have hmp : MeasurePreserving X μ (cubeMeasure d) := ⟨hX,hmap⟩
  have hm (g : H) : MemLp (fun x => g x) 2 (cubeMeasure d) :=
    ⟨(kernel_measurable_memLp H kappa hk g 2).1.aestronglyMeasurable,
      (kernel_measurable_memLp H kappa hk g 2).2⟩
  have hFm : StronglyMeasurable[G] F := by
    first | fun_prop | exact ((kernel_measurable_memLp H kappa hk f 2).1.comp hXG).stronglyMeasurable
  have hFb : ∀ᵐ w ∂μ, ‖F w‖ ≤ kappa*‖f‖ := by
    apply Filter.Eventually.of_forall
    intro w
    have heq : ‖kernelFun H (X w)‖ = Real.sqrt (scalarKernel H (X w) (X w)) := by
      rw [scalarKernel_eq_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (norm_apply_le f (X w)).trans
      (mul_le_mul_of_nonneg_right (heq ▸ hk.2.2.2.1 (X w)) (norm_nonneg f))
  have hf2 : MemLp F 2 μ := (hm f).comp_measurePreserving hmp
  have hp2 := (hm p).comp_measurePreserving hmp
  have hff : Integrable (fun w => F w^2) μ := by
    simpa only [pow_two, Pi.mul_def, Function.comp_def] using hf2.integrable_mul hf2
  have hpf : Integrable (fun w => p (X w)*F w) μ := by
    simpa only [Pi.mul_def, Function.comp_def] using hp2.integrable_mul hf2
  have hsf := hS.mul_bdd (hFm.mono hG).aestronglyMeasurable hFb
  have hbf := hB.mul_bdd (hFm.mono hG).aestronglyMeasurable hFb
  have hint : (∫ w, S w*F w ∂μ)+(∫ w, B w*F w ∂μ) =
      inner ℝ u (kernelL2 (cubeMeasure d) f) := by
    calc
      _ = ∫ w, (S w+B w)*F w ∂μ := by
        simp_rw [add_mul]; exact (integral_add hsf hbf).symm
      _ = ∫ w, μ[fun w => S w+B w | G] w*F w ∂μ :=
        master_integral_weighted_condExp G μ hG _ F (hS.add hB) hFm _ hFb
      _ = ∫ w, u (X w)*f (X w) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hmean] with w hw
        rw [hw]
      _ = _ := by
        rw [master_kernelL2_inner kappa hk]
        have hi := integral_map hX.aemeasurable
          (show AEStronglyMeasurable (fun x => u x*f x) (μ.map X) from by
            rw [hmap]; exact (Lp.memLp u).aestronglyMeasurable.mul (hm f).aestronglyMeasurable)
        rw [hmap] at hi
        exact hi.symm
  have hsq : (∫ w, F w^2 ∂μ) = ‖kernelL2 (cubeMeasure d) f‖^2 := by
    rw [← master_kernelL2_square kappa hk f]
    have hi := integral_map hX.aemeasurable
      (show AEStronglyMeasurable (fun x => f x^2) (μ.map X) from by
        rw [hmap]; exact (hm f).aestronglyMeasurable.pow 2)
    rw [hmap] at hi
    exact hi.symm
  have hpi : (∫ w, p (X w)*F w ∂μ) =
      inner ℝ (kernelL2 (cubeMeasure d) p) (kernelL2 (cubeMeasure d) f) := by
    rw [master_kernelL2_inner kappa hk]
    have hi := integral_map hX.aemeasurable
      (show AEStronglyMeasurable (fun x => p x*f x) (μ.map X) from by
        rw [hmap]; exact (hm p).aestronglyMeasurable.mul (hm f).aestronglyMeasurable)
    rw [hmap] at hi
    rw [← hi]
    apply integral_congr_ae
    filter_upwards [master_kernelL2_coe kappa hk p] with x hx
    rw [hx]
  have he : (∫ w, F w^2+2*(p (X w)-S w)*F w ∂μ) =
      ‖kernelL2 (cubeMeasure d) f‖^2 +
        2*((∫ w, p (X w)*F w ∂μ)-(∫ w, S w*F w ∂μ)) := by
    calc
      _ = ∫ w, F w^2+2*(p (X w)*F w-S w*F w) ∂μ := by
        congr 1; funext w; ring
      _ = _ := by
        have hh : Integrable (fun w => 2*(p (X w)*F w-S w*F w)) μ := by
          simpa only [Pi.sub_def] using (hpf.sub hsf).const_mul 2
        rw [integral_add hff hh, integral_const_mul, integral_sub hpf hsf, hsq]
  let hlin := (kernelL2_linear H kappa hk).mk' (kernelL2 (cubeMeasure d))
  have hf : kernelL2 (cubeMeasure d) f =
      kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p := by
        simpa only [hlin, IsLinearMap.mk'_apply, f] using hlin.map_sub theta p
  have hv := projection_variational (cubeMeasure d) _
    (ballImage_nonempty H R hR) (ballImage_closed H kappa R hk hR)
    (ballImage_convex H kappa R hk hR) u (kernelL2 (cubeMeasure d) theta)
    ⟨theta,htheta,rfl⟩
  change inner ℝ (u-ballProjection H kappa R hk hR u)
    (kernelL2 (cubeMeasure d) theta-ballProjection H kappa R hk hR u) ≤ 0 at hv
  rw [← hproj, ← hf, inner_sub_left] at hv
  have hfinal : ‖kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p‖^2 -
      2*|∫ w, B w*F w ∂μ| ≤ ∫ w, F w^2+2*(p (X w)-S w)*F w ∂μ := by
    rw [← hf, he, hpi]
    linarith [neg_abs_le (∫ w, B w*F w ∂μ)]
  simpa only [F, f, RKHS.coe_sub, Pi.sub_apply] using hfinal

/-- Suppose [the design law is uniform on the cube](hyp:hPX), [the RKHS is
separable with continuous kernel and square-root diagonal supremum kappa](hyp:hk),
[the ball radius is positive](hyp:hR), [co lies strictly between zero and one half
and the propensity lies almost surely between co and one minus co](hyp:ho),
[the observed outcome almost surely equals the potential outcome for the observed
treatment](hyp:hc,hpin), [treatment assignment is conditionally independent of the
potential outcomes given the covariates](hyp:hi), and [outcomes lie between Ymin and Ymax with bound
Ymax minus Ymin](hyp:hy). For [measurable fixed nuisance functions with propensity
values between co and one minus co and regression values between Ymin and Ymax](hyp:hfixed),
[theta and p in the RKHS ball](hyp:htheta,hp), and
[p representing the population L2 projection of the true target](hyp:hproj),
[the expected doubly robust quadratic loss difference is at least the squared
population L2 distance between theta and p minus twice the absolute integral of
their difference times the product of the weight error and regression error](goal). -/
lemma master_observation_population_lower {P : Causalean.PO.POSystem.{0,0,0}}
    (S : ObservationSystem (P := P) (X := Cube d))
    (hPX : designLaw S = cubeMeasure d)
    (kappa R co Ymin Ymax : ℝ) (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (ho : overlapAt S co) (hc : assumption_unconfoundedness_consistency S)
    (hi : assumption_unconfoundedness_independence S) (hpin : assumption_pin_7 S)
    (hy : intervalOutcome S Ymin Ymax (Ymax-Ymin))
    (g : Bool → Cube d → ℝ) (m : Cube d → ℝ)
    (hfixed : assumption_mixed_bias_fixed g m co Ymin Ymax)
    (theta p : H) (htheta : ‖theta‖ ≤ R) (hp : ‖p‖ ≤ R)
    (hproj : kernelL2 (cubeMeasure d) p = ballProjection H kappa R hk hR
      (candidateTarget (propensity S,outcomeRegression S))) :
    let f := kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p
    ‖f‖^2-2*|∫ dx,
      (inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2)*
      (g dx.1 dx.2-outcomeRegression S dx.1 dx.2)*f dx.2 ∂treatmentDesignLaw S| ≤
      ∫ z, (theta z.1-p z.1)^2+
        2*(p z.1-dr_pseudo_outcome z g (inducedWeight m))*(theta z.1-p z.1) ∂S.P_Z := by
  let X := observedX S
  let D := observedD S
  let V := fun w => dr_pseudo_outcome (observation S w) g (inducedWeight m)
  let b := fun dx : Bool × Cube d =>
    (inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2)*
      (g dx.1 dx.2-outcomeRegression S dx.1 dx.2)
  let B := fun w => b (D w,X w)
  let f := kernelL2 (cubeMeasure d) theta-kernelL2 (cubeMeasure d) p
  have hX : Measurable X := by
    dsimp only [X]; fun_prop [observedX]
  have hD : Measurable D := by
    dsimp only [D]; fun_prop [observedD]
  have hZ : Measurable (observation S) := by fun_prop [observation, ObservationSystem.factualZ]
  have hDX : Measurable (fun w => (D w,X w)) := by fun_prop
  have hmap : P.μ.map X = cubeMeasure d := hPX
  have hg : Measurable (fun dx : Bool × Cube d => g dx.1 dx.2) :=
    measurable_from_prod_countable_right hfixed.1
  have hq : Measurable (fun dx : Bool × Cube d => outcomeRegression S dx.1 dx.2) :=
    measurable_from_prod_countable_right S.2.1
  have hmm : Measurable m := hfixed.2.1
  have hgm (a) : Measurable (g a) := hfixed.1 a
  have hpm : Measurable (propensity S) := S.2.2.1
  have ha : Measurable (fun dx : Bool × Cube d => inducedWeight m dx.1 dx.2-trueWeight S dx.1 dx.2) := by
    apply measurable_from_prod_countable_right
    intro a
    cases a <;> simp only [inducedWeight, trueWeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hb : Measurable b := ha.mul (hg.sub hq)
  have hav : Measurable (fun dx : Bool × Cube d => inducedWeight m dx.1 dx.2) := by
    apply measurable_from_prod_countable_right
    intro a
    cases a <;> simp only [inducedWeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hVm : Measurable V := by
    dsimp [V, dr_pseudo_outcome]
    fun_prop
  have hVb : ∀ᵐ w ∂P.μ, ‖V w‖ ≤ (Ymax-Ymin)*(1+1/co) := by
    filter_upwards [hy.2.2] with w hw
    exact dr_pseudo_outcome_interval_bound g m co Ymin Ymax ho.1
      hfixed.2.2.1 hfixed.2.2.2 (observation S w) hw
  have hV : Integrable V P.μ := Integrable.of_bound hVm.aestronglyMeasurable _ hVb
  have hpr : ∀ᵐ w ∂P.μ, co ≤ propensity S (X w) ∧ propensity S (X w) ≤ 1-co :=
    ae_of_ae_map hX.aemeasurable ho.2.2
  have hqr (a : Bool) := observation_regression_range S co Ymin Ymax ho hy a
  have hBb : ∀ᵐ w ∂P.μ, ‖B w‖ ≤ (2/co)*(Ymax-Ymin) := by
    filter_upwards [hpr,hqr false,hqr true] with w hw h0 h1
    have hqr : Ymin ≤ outcomeRegression S (D w) (X w) ∧
        outcomeRegression S (D w) (X w) ≤ Ymax := by cases D w <;> assumption
    have hat := inducedWeight_bound m co ho.1 hfixed.2.2.1 (D w) (X w)
    have htrue := inducedWeight_bound (fun _ : Unit => propensity S (X w)) co ho.1
      (fun _ => hw) (D w) ()
    have habs : ‖g (D w) (X w)-outcomeRegression S (D w) (X w)‖ ≤ Ymax-Ymin := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hfixed.2.2.2 (D w) (X w)).1, (hfixed.2.2.2 (D w) (X w)).2]
    change ‖(inducedWeight m (D w) (X w)-trueWeight S (D w) (X w))*
      (g (D w) (X w)-outcomeRegression S (D w) (X w))‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ habs (norm_nonneg _) (div_nonneg (by norm_num) ho.1.le)
    have := (norm_sub_le (inducedWeight m (D w) (X w)) (trueWeight S (D w) (X w))).trans
      (add_le_add hat htrue)
    exact this.trans_eq (by ring)
  have hB : Integrable B P.μ := Integrable.of_bound (hb.comp hDX).aestronglyMeasurable _ hBb
  have hcatem : Measurable (cate S) := (S.2.1 true).sub (S.2.1 false)
  have hcateb : ∀ᵐ x ∂cubeMeasure d, ‖cate S x‖ ≤ Ymax-Ymin := by
    rw [← hmap]
    apply (ae_map_iff hX.aemeasurable (measurableSet_le hcatem.norm measurable_const)).mpr
    filter_upwards [hqr false,hqr true] with w h0 h1
    dsimp [cate]
    rw [abs_le]
    constructor <;> linarith
  have hcate : MemLp (cate S) 2 (cubeMeasure d) :=
    MemLp.of_bound hcatem.aestronglyMeasurable _ hcateb
  have htarget : candidateTarget (propensity S,outcomeRegression S) =ᵐ[cubeMeasure d] cate S := by
    change MemLp (fun x => outcomeRegression S true x-outcomeRegression S false x) 2 (cubeMeasure d) at hcate
    simp only [candidateTarget,candidateTargetGeneral,dif_pos hcate]
    exact hcate.coeFn_toLp
  have htargetX := ae_of_ae_map hX.aemeasurable (by rw [hmap]; exact htarget)
  have hmean : P.μ[fun w => V w+B w | S.toPOBackdoorSystem.sigmaX] =ᵐ[P.μ]
      fun w => candidateTarget (propensity S,outcomeRegression S) (X w) := by
    have hm := (mixed_bias S g m co Ymin Ymax hfixed ho hc hi hpin hy).1
    filter_upwards [condExp_add hV hB S.toPOBackdoorSystem.sigmaX,hm,htargetX]
      with w hs hm ht
    change P.μ[fun w => V w+B w | S.toPOBackdoorSystem.sigmaX] w = _ at hs ⊢
    change P.μ[V | S.toPOBackdoorSystem.sigmaX] w - cate S (X w) =
      -P.μ[B | S.toPOBackdoorSystem.sigmaX] w at hm
    simp only [Pi.add_apply] at hs
    rw [hs,ht]
    linarith
  have hlower := master_projected_population_lower S.toPOBackdoorSystem.sigmaX P.μ
    S.toPOBackdoorSystem.sigmaX_le X (comap_measurable _) hmap kappa R hk hR
    (candidateTarget (propensity S,outcomeRegression S)) V B hV hB hmean theta p htheta hp hproj
  have hthetaM := (kernel_measurable_memLp H kappa hk theta 2).1
  have hpM := (kernel_measurable_memLp H kappa hk p 2).1
  have hscore : (∫ z, (theta z.1-p z.1)^2+
        2*(p z.1-dr_pseudo_outcome z g (inducedWeight m))*(theta z.1-p z.1) ∂S.P_Z) =
      ∫ w, (theta (X w)-p (X w))^2+2*(p (X w)-V w)*(theta (X w)-p (X w)) ∂P.μ := by
    apply integral_map_of_stronglyMeasurable hZ
    have hv : Measurable (fun z : Observation (Cube d) => dr_pseudo_outcome z g (inducedWeight m)) := by
      dsimp [dr_pseudo_outcome]
      fun_prop
    fun_prop
  have hrep : f =ᵐ[cubeMeasure d] fun x => theta x-p x := by
    filter_upwards [Lp.coeFn_sub (kernelL2 (cubeMeasure d) theta) (kernelL2 (cubeMeasure d) p),
      master_kernelL2_coe kappa hk theta,master_kernelL2_coe kappa hk p] with x hx ht hp
    exact hx.trans (congrArg₂ (·-·) ht hp)
  have hDXm : (treatmentDesignLaw S).map Prod.snd = cubeMeasure d := by
    rw [treatmentDesignLaw,Measure.map_map measurable_snd hDX]
    exact hmap
  have hrepDX := ae_of_ae_map measurable_snd.aemeasurable (by rw [hDXm]; exact hrep)
  have hbias : (∫ dx, b dx*f dx.2 ∂treatmentDesignLaw S) =
      ∫ w, B w*(theta (X w)-p (X w)) ∂P.μ := by
    calc
      _ = ∫ dx, b dx*(theta dx.2-p dx.2) ∂treatmentDesignLaw S := by
        apply integral_congr_ae
        filter_upwards [hrepDX] with dx hx
        rw [hx]
      _ = _ := integral_map_of_stronglyMeasurable hDX
        ((hb.mul ((hthetaM.comp measurable_snd).sub (hpM.comp measurable_snd))).stronglyMeasurable)
  dsimp only
  rw [← hscore] at hlower
  rw [← hbias] at hlower
  exact hlower

end
end Papers.CateLrNov22.Prior
