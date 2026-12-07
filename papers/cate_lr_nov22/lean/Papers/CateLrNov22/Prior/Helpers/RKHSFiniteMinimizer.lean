module
public import Papers.CateLrNov22.Prior.Helpers.KernelCases
public import Papers.CateLrNov22.Prior.Helpers.BLPLearners
public import Papers.CateLrNov22.Prior.Helpers.ConvexBallPenalty
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite sample representers and measurable ball-constrained least-squares selection.
The sample span preserves all fitted values under orthogonal projection. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory StatLean.NonparametricStatistics
open scoped BigOperators
noncomputable section
variable {d n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- For [an observed sample](hyp:s) and [a vector of coefficients](hyp:a),
[the sample representer](goal) is the sum of the kernel sections at the sample covariates,
weighted by those coefficients. -/
def sampleRepresenter (s : Sample (Cube d) n) (a : Euclid n) : H :=
  ∑ i, a i • kernelFun H (s i).1

/-- [The empirical squared loss against the clipped reference score is nonnegative
for every RKHS function and every sample](goal). -/
lemma referenceLoss_nonneg (c : ℝ) (ref : Candidate (Cube d))
    (s : Sample (Cube d) n) (f : H) :
    0 ≤ referenceLoss c ref s (fun x => f x) := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- [For a fixed reference pair and sample, the empirical squared loss against the
clipped reference score is continuous in the RKHS function](goal). -/
@[fun_prop] lemma referenceLoss_continuous (c : ℝ) (ref : Candidate (Cube d))
    (s : Sample (Cube d) n) :
    Continuous (fun f : H => referenceLoss c ref s (fun x => f x)) := by
  unfold referenceLoss
  exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_const.sub (RKHS.continuous_eval (s i).1)).pow 2)

/-- [For every reference pair and sample, the empirical squared loss against the
clipped reference score is convex on the entire RKHS](goal). -/
lemma referenceLoss_convex (c : ℝ) (ref : Candidate (Cube d))
    (s : Sample (Cube d) n) :
    ConvexOn ℝ Set.univ (fun f : H => referenceLoss c ref s (fun x => f x)) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  simp only [referenceLoss, RKHS.coe_add, RKHS.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i, (clippedReferenceScore c ref (s i)-(a*f (s i).1+b*g (s i).1))^2) ≤
      ∑ i, (a*(clippedReferenceScore c ref (s i)-f (s i).1)^2 +
        b*(clippedReferenceScore c ref (s i)-g (s i).1)^2) := by
    apply Finset.sum_le_sum
    intro i _
    have hid (u v z : ℝ) :
        a*(z-u)^2+b*(z-v)^2-(z-(a*u+b*v))^2 = a*b*(u-v)^2 := by
      have hb' : b = 1-a := by linarith
      rw [hb']
      ring
    have hpos := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (f (s i).1-g (s i).1))
    linarith [hid (f (s i).1) (g (s i).1) (clippedReferenceScore c ref (s i))]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i, (a*(clippedReferenceScore c ref (s i)-f (s i).1)^2 +
        b*(clippedReferenceScore c ref (s i)-g (s i).1)^2) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- If [the RKHS ball radius is positive](hyp:hR), then [there is a linear combination
of sample kernel sections inside that ball whose empirical reference loss is no greater
than the loss of any RKHS function in the ball](goal). -/
lemma referenceLoss_ball_attains (R c : ℝ) (hR : 0 < R)
    (ref : Candidate (Cube d)) (s : Sample (Cube d) n) :
    ∃ a : Euclid n, ‖sampleRepresenter (H := H) s a‖ ≤ R ∧
      ∀ f : H, ‖f‖ ≤ R →
        referenceLoss c ref s (fun x => sampleRepresenter (H := H) s a x) ≤
          referenceLoss c ref s (fun x => f x) := by
  classical
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range (fun i : Fin n => kernelFun H (s i).1))
  let : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨v, hv, hmin⟩ := (isCompact_closedBall (0 : K) R).exists_isMinOn
    (show (Metric.closedBall (0 : K) R).Nonempty from ⟨0, by simpa using hR.le⟩)
    ((referenceLoss_continuous (H := H) c ref s).comp continuous_subtype_val).continuousOn
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp v.property
  have hav : sampleRepresenter (H := H) s (WithLp.toLp 2 a) = v := ha
  refine ⟨WithLp.toLp 2 a, ?_, ?_⟩
  · rw [hav]
    exact (show ‖v‖ ≤ R from by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
  · intro f hf
    have hp : K.orthogonalProjectionOnto f ∈ Metric.closedBall (0 : K) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (K.norm_orthogonalProjectionOnto_apply_le f).trans hf
    have hval (i : Fin n) : (K.orthogonalProjectionOnto f : H) (s i).1 = f (s i).1 := by
      let u : K := ⟨kernelFun H (s i).1, Submodule.subset_span (Set.mem_range_self i)⟩
      have he := K.inner_orthogonalProjectionOnto_eq_of_mem_left u f
      change inner ℝ (kernelFun H (s i).1) (K.orthogonalProjectionOnto f : H) =
        inner ℝ (kernelFun H (s i).1) f at he
      simpa only [inner_kernelFun] using he
    rw [hav]
    have hm := hmin hp
    change referenceLoss c ref s (fun x => (v : H) x) ≤
      referenceLoss c ref s (fun x => (K.orthogonalProjectionOnto f : H) x) at hm
    simpa only [referenceLoss, hval] using hm

/-- Under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
[the sample representer is jointly continuous in the observations and its coefficient vector](goal). -/
@[fun_prop] lemma sampleRepresenter_continuous (kappa : ℝ)
    (hk : assumption_rkhs_setup H kappa) :
    Continuous (fun p : Sample (Cube d) n × Euclid n => sampleRepresenter (H := H) p.1 p.2) := by
  have hker := continuous_kernelFun H hk.2.1
  unfold sampleRepresenter
  fun_prop

/-- Under [the separable RKHS setup with continuous kernel and its exact diagonal bound](hyp:hk),
with [a positive ball radius](hyp:hR) and [a measurable reference propensity and outcome regression pair](hyp:href),
[there exists a measurable RKHS-valued function of the sample that lies in the ball
and minimizes empirical reference loss over the whole ball for every sample](goal). -/
lemma referenceLoss_measurable_selection (kappa R c : ℝ)
    (hk : assumption_rkhs_setup H kappa) (hR : 0 < R)
    (ref : Candidate (Cube d)) (href : measurablePair ref) :
    ∃ T : Sample (Cube d) n → H,
      @Measurable _ _ inferInstance (borel H) T ∧
      ∀ s, ‖T s‖ ≤ R ∧ ∀ f : H, ‖f‖ ≤ R →
        referenceLoss c ref s (fun x => T s x) ≤ referenceLoss c ref s (fun x => f x) := by
  classical
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : TopologicalSpace.SeparableSpace H := hk.1.some
  let : PolishSpace unitInterval := isClosed_Icc.polishSpace
  let F (s : Sample (Cube d) n) (f : H) := referenceLoss c ref s (fun x => f x)
  let G : Sample (Cube d) n × Euclid n → ℝ := fun p =>
    convexBallPenalty (F p.1) R (sampleRepresenter (H := H) p.1 p.2)
  have hrep : Measurable (fun p : Sample (Cube d) n × Euclid n =>
      sampleRepresenter (H := H) p.1 p.2) := (sampleRepresenter_continuous kappa hk).measurable
  have hker : Measurable (fun x : Cube d => kernelFun H x) :=
    (continuous_kernelFun H hk.2.1).measurable
  have heval (i : Fin n) : Measurable (fun p : Sample (Cube d) n × Euclid n =>
      sampleRepresenter (H := H) p.1 p.2 (p.1 i).1) := by
    simp_rw [← inner_kernelFun]
    fun_prop
  have hscore : Measurable (clippedReferenceScore c ref) :=
    clippedReferenceScore_measurable c ref href
  have hG : Measurable G := by
    unfold G convexBallPenalty F referenceLoss
    simp only [RKHS.coe_zero, Pi.zero_apply, sub_zero]
    fun_prop
  have hGc (s : Sample (Cube d) n) : Continuous (fun a => G (s, a)) := by
    have hrepr : Continuous (fun a : Euclid n => sampleRepresenter (H := H) s a) :=
      (sampleRepresenter_continuous kappa hk).comp (continuous_const.prodMk continuous_id)
    have hloss := (referenceLoss_continuous (H := H) c ref s).comp hrepr
    dsimp only [G, convexBallPenalty, F]
    exact hloss.add (continuous_const.mul
      (continuous_const.max (hrepr.norm.sub continuous_const)))
  have hGa (s : Sample (Cube d) n) : ∃ a : Euclid n, ∀ b, G (s, a) ≤ G (s, b) := by
    obtain ⟨a, ha, hmin⟩ := referenceLoss_ball_attains (H := H) R c hR ref s
    refine ⟨a, fun b => ?_⟩
    exact ball_minimizer_is_convexBallPenalty_minimizer (F s) R (sampleRepresenter s a)
      (referenceLoss_convex c ref s) (referenceLoss_nonneg c ref s) hR ha hmin _
  obtain ⟨A, hAm, hA⟩ := blp_measurable_global_minimizer G hG hGc hGa
  refine ⟨fun s => sampleRepresenter s (A s), hrep.comp (measurable_id.prodMk hAm), ?_⟩
  intro s
  obtain ⟨a, ha, hmin⟩ := referenceLoss_ball_attains (H := H) R c hR ref s
  have hglobal : ∀ f : H, convexBallPenalty (F s) R (sampleRepresenter s (A s)) ≤
      convexBallPenalty (F s) R f := by
    intro f
    exact (hA s a).trans (ball_minimizer_is_convexBallPenalty_minimizer (F s) R
      (sampleRepresenter s a) (referenceLoss_convex c ref s)
      (referenceLoss_nonneg c ref s) hR ha hmin f)
  exact convexBallPenalty_minimizer_is_ball_minimizer (F s) R _
    (referenceLoss_convex c ref s) (referenceLoss_nonneg c ref s) hR hglobal

end
end Papers.CateLrNov22.Prior
