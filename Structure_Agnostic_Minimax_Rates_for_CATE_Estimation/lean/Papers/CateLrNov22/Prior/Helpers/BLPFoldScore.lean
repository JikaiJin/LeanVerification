module
public import Papers.CateLrNov22.Prior.Helpers.BLPFixedFitScore
public import Papers.CateLrNov22.Prior.Helpers.CrossFitProbability

/-! Jointly measurable fold-score events and their actual outside/held-out product law. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- If [the features are measurable](hyp:hW) and [the response is jointly measurable in the training input and observation](hyp:hY),
then [the regression score at a fixed coefficient vector is jointly measurable in those two arguments](goal). -/
@[fun_prop] lemma blp_score_family_measurable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : T → Z → ℝ)
    (hY : Measurable (Function.uncurry Y)) (β : EuclideanSpace ℝ (Fin q)) :
    Measurable (fun p : T × Z => blp_score W (Y p.1) β p.2) := by
  first | fun_prop | skip
  exact (hY.sub (hW.comp measurable_snd).inner_const).smul (hW.comp measurable_snd)
/-- If [the feature vector is measurable](hyp:hW) and [the response is jointly measurable
in the training input and observation](hyp:hY), then [the population mean of the score
at a fixed coefficient is measurable as a function of the training input](goal). -/
@[fun_prop] lemma blp_mean_family_measurable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] (Q : Measure Z) [SFinite Q] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : T → Z → ℝ)
    (hY : Measurable (Function.uncurry Y)) (β : EuclideanSpace ℝ (Fin q)) :
    Measurable (fun t => ∫ z, blp_score W (Y t) β z ∂Q) :=
  (blp_score_family_measurable W hW Y hY β).stronglyMeasurable.integral_prod_right'.measurable
/-- If [the feature vector is measurable](hyp:hW) and [the response is jointly measurable
in the training input and observation](hyp:hY), then [the score minus its population
mean is jointly measurable in the training input and observation](goal). -/
@[fun_prop] lemma blp_centered_family_measurable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] (Q : Measure Z) [SFinite Q] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : T → Z → ℝ)
    (hY : Measurable (Function.uncurry Y)) (β : EuclideanSpace ℝ (Fin q)) :
    Measurable (fun p : T × Z => blp_centeredScore Q W (Y p.1) β p.2) :=
  (blp_score_family_measurable W hW Y hY β).sub ((blp_mean_family_measurable Q W hW Y hY β).comp measurable_fst)
/-- If [the feature vector is measurable](hyp:hW) and [the response is jointly measurable
in the training input and observation](hyp:hY), then [the sample average of the centered
scores is jointly measurable in the training input and the test sample](goal). -/
@[fun_prop] lemma blp_test_average_measurable {T Z : Type*} [MeasurableSpace T] [MeasurableSpace Z] (Q : Measure Z) [SFinite Q] {q N : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : T → Z → ℝ)
    (hY : Measurable (Function.uncurry Y)) (β : EuclideanSpace ℝ (Fin q)) :
    Measurable (fun p : T × (Fin N → Z) => (N:ℝ)⁻¹ • ∑ i, blp_centeredScore Q W (Y p.1) β (p.2 i)) := by
  have he (i : Fin N) : Measurable (fun p : T × (Fin N → Z) => blp_centeredScore Q W (Y p.1) β (p.2 i)) :=
    (blp_centered_family_measurable Q W hW Y hY β).comp
      (show Measurable (fun p : T × (Fin N → Z) => (p.1,p.2 i)) from by fun_prop)
  exact (show Measurable (fun _p : T × (Fin N → Z) => (N:ℝ)⁻¹) from measurable_const).smul
    (Finset.measurable_sum Finset.univ (fun i _ => he i))

/-- Suppose [W is measurable](hyp:hW), [K](hyp:hK) and [M](hyp:hM) are positive,
[W has sub-Gaussian vector norm at most K](hyp:hNorm), [β has norm at most R](hyp:hβ),
[there is at least one fold](hyp:hL), and [every fold is nonempty](hyp:hcard).
For [responses indexed by the fold and its outside sample](hyp:response) that are
[jointly measurable](hyp:hresponse) and [bounded in absolute value by M almost surely for every outside sample](hyp:hbound),
if [δ is positive](hyp:hδ) and [less than one](hyp:hδ1), then [the event bounding every fold's average centered score is measurable
and has probability at least 1 − δ; each bound is 32B times the sum of the square-root and linear terms
in (k + log(2L/δ)) divided by the fold size, where B = A + 2A/log 2 and A = K(M/√(log 2) + KR)](goal). -/
lemma blp_all_fold_score_probability {Z : Type} [MeasurableSpace Z]
    (Q : Measure Z) [IsProbabilityMeasure Q] {n L k : ℕ}
    (W : Z → Euclid k) (hW : Measurable W) (β : Euclid k)
    (K M R : ℝ) (hK : 0 < K) (hM : 0 < M)
    (hNorm : subGaussianVecNorm W Q ≤ ENNReal.ofReal K) (hβ : ‖β‖ ≤ R)
    (fold : Fin L → Finset (Fin n)) (hL : 0 < L)
    (hcard : ∀ j, 0 < (fold j).card)
    (response : ∀ j, CrossFitProductLaw.Outside (Z := Z) (fold j) → Z → ℝ)
    (hresponse : ∀ j, Measurable (Function.uncurry (response j)))
    (hbound : ∀ j t, ∀ᵐ z ∂Q, |response j t z| ≤ M)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let A := K*(M/Real.sqrt (Real.log 2)+K*R)
    let B := A+2*A/Real.log 2
    let E := {s : Fin n → Z | ∀ j,
      ‖((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j,
        blp_centeredScore Q W (response j (fun a => s a.1)) β (s i)‖ ≤
        32*B*(Real.sqrt ((k+Real.log (2/(δ/L)))/(fold j).card)+
          (k+Real.log (2/(δ/L)))/(fold j).card)}
    MeasurableSet E ∧ ENNReal.ofReal (1-δ) ≤ sampleLaw Q n E := by
  classical
  let A := K*(M/Real.sqrt (Real.log 2)+K*R)
  let B := A+2*A/Real.log 2
  let radius := fun j => 32*B*(Real.sqrt ((k+Real.log (2/(δ/L)))/(fold j).card)+
    (k+Real.log (2/(δ/L)))/(fold j).card)
  let E := fun j => {p : CrossFitProductLaw.Outside (Z := Z) (fold j) ×
      (Fin (fold j).card → Z) |
    ‖((fold j).card : ℝ)⁻¹ • ∑ i,
      blp_centeredScore Q W (response j p.1) β (p.2 i)‖ ≤ radius j}
  have hE (j) : MeasurableSet (E j) :=
    measurableSet_le (blp_test_average_measurable Q W hW (response j)
      (hresponse j) β).norm measurable_const
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < δ/(L : ℝ) := div_pos hδ (by positivity)
  have hd1 : δ/(L : ℝ) < 1 := (div_le_self hδ.le hLR).trans_lt hδ1
  have hp (j) (t : CrossFitProductLaw.Outside (Z := Z) (fold j)) :
      ENNReal.ofReal (1-δ/(L : ℝ)) ≤
        sampleLaw Q (fold j).card (Prod.mk t ⁻¹' E j) := by
    letI : IsProbabilityMeasure (sampleLaw Q (fold j).card) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (fold j).card => Q)))
    have hrt : Measurable (response j t) :=
      (hresponse j).comp (measurable_const.prodMk measurable_id)
    have h := blp_fixed_fit_vector_bernstein (sampleLaw Q (fold j).card) Q
      (fun i s => s i) (fun i => measurable_pi_apply i)
      (iIndepFun_pi (fun _ => aemeasurable_id))
      (fun i => (measurePreserving_eval (fun _ : Fin (fold j).card => Q) i).map_eq)
      (hcard j) W hW (response j t) hrt K M R hK hM (hbound j t) hNorm β hβ
      (δ/(L : ℝ)) hd hd1
    simpa only [ENNReal.ofReal_sub 1 hd.le, ENNReal.ofReal_one, E, radius, A, B,
      Set.preimage_setOf_eq] using h
  have h := crossFit_all_folds_probability_of_sections hL Q fold E hE δ hδ.le hp
  have heq : {s : Fin n → Z | ∀ j, CrossFitProductLaw.split (fold j) s ∈ E j} =
      {s : Fin n → Z | ∀ j,
        ‖((fold j).card : ℝ)⁻¹ • ∑ i ∈ fold j,
          blp_centeredScore Q W (response j (fun a => s a.1)) β (s i)‖ ≤ radius j} := by
    ext s
    apply forall_congr'
    intro j
    simp only [E, Set.mem_setOf_eq]
    have hout : (CrossFitProductLaw.split (fold j) s).1 = (fun a => s a.1) := by
      funext a
      exact CrossFitProductLaw.split_outside_apply (fold j) s a
    rw [hout]
    simp_rw [CrossFitProductLaw.split_test_apply]
    have hs := (fold j).equivFin.symm.sum_comp (fun i : fold j =>
      blp_centeredScore Q W (response j (fun a => s a.1)) β (s i.1))
    rw [hs, Finset.univ_eq_attach]
    rw [Finset.sum_attach (fold j) (fun i =>
      blp_centeredScore Q W (response j (fun a => s a.1)) β (s i))]
  rw [heq] at h
  exact h

end
end Papers.CateLrNov22.Prior
