module
public import Papers.CateLrNov22.Prior.Helpers.BLPScoreOrlicz
public import Papers.CateLrNov22.Prior.Helpers.VectorBernstein

/-! Fixed-fit score centering and vector Bernstein bounds under actual sampling laws. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory StatLean.ConcentrationInequalities
open scoped ENNReal NNReal BigOperators InnerProductSpace
noncomputable section

/-- If [f is measurable](hyp:hf) and [carries μ to ν](hyp:hLaw), [the Orlicz function ψ is measurable](hyp:hψ),
and [g is measurable](hyp:hg), then [the Orlicz norm of g composed with f under μ equals that of g under ν](goal). -/
lemma blp_orliczNorm_pullback {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (f : Ω → X) (hf : Measurable f) (hLaw : μ.map f=ν)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (g : X → ℝ) (hg : Measurable g) :
    orliczNorm ψ (fun ω => g (f ω)) μ=orliczNorm ψ g ν := by
  have hi (K : ℝ≥0) : (∫⁻ ω, ENNReal.ofReal (ψ (|g (f ω)|/(K:ℝ))) ∂μ)=
      (∫⁻ x, ENNReal.ofReal (ψ (|g x|/(K:ℝ))) ∂ν) := by
    rw [← hLaw]
    exact (lintegral_map (f := fun x => ENNReal.ofReal (ψ (|g x|/(K:ℝ)))) (g := f) (by fun_prop) hf).symm
  have hs : orliczSet ψ (fun ω => g (f ω)) μ=orliczSet ψ g ν := by
    ext K
    simp only [orliczSet,Set.mem_setOf_eq,hi]
  unfold orliczNorm
  rw [hs]
/-- If [f is measurable](hyp:hf) and [maps the law μ to ν](hyp:hLaw), and [g is measurable](hyp:hg), [the sub-Gaussian norm of g composed with f under μ equals the sub-Gaussian norm of g under ν](goal). -/
lemma blp_subGaussianNorm_pullback {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (f : Ω → X) (hf : Measurable f) (hLaw : μ.map f=ν)
    (g : X → ℝ) (hg : Measurable g) :
    subGaussianNorm (fun ω => g (f ω)) μ=subGaussianNorm g ν :=
  blp_orliczNorm_pullback μ ν f hf hLaw psiTwo psiTwo_measurable g hg
/-- If [f is measurable](hyp:hf) and [maps the law μ to ν](hyp:hLaw), and [the feature vector W is measurable](hyp:hW), [the vector sub-Gaussian norm of W composed with f under μ equals that of W under ν](goal). -/
lemma blp_subGaussianVecNorm_pullback {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) (f : Ω → X) (hf : Measurable f) (hLaw : μ.map f=ν)
    {q : ℕ} (W : X → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) :
    subGaussianVecNorm (fun ω => W (f ω)) μ=subGaussianVecNorm W ν := by
  unfold subGaussianVecNorm
  exact iSup_congr (fun v => iSup_congr (fun _ =>
    blp_subGaussianNorm_pullback μ ν f hf hLaw (fun x => ⟪W x,v⟫_ℝ) (hW.inner measurable_const)))
/-- For [features W](hyp:W), [response Y](hyp:Y), [coefficient vector β](hyp:β), and
[observation z](hyp:z), the [regression score](goal) is the response minus its linear prediction, multiplied by the feature vector. -/
noncomputable def blp_score {Z : Type*} {q : ℕ} (W : Z → EuclideanSpace ℝ (Fin q))
    (Y : Z → ℝ) (β : EuclideanSpace ℝ (Fin q)) (z : Z) : EuclideanSpace ℝ (Fin q) :=
  (Y z-⟪W z,β⟫_ℝ) • W z
/-- For [reference measure Q](hyp:Q), [features W](hyp:W), [response Y](hyp:Y),
[coefficients β](hyp:β), and [observation z](hyp:z), the [centered regression blp_score](goal)
is the blp_score at z minus its integral under Q. -/
noncomputable def blp_centeredScore {Z : Type*} [MeasurableSpace Z] {q : ℕ} (Q : Measure Z)
    (W : Z → EuclideanSpace ℝ (Fin q)) (Y : Z → ℝ) (β : EuclideanSpace ℝ (Fin q)) (z : Z) : EuclideanSpace ℝ (Fin q) :=
  blp_score W Y β z-(∫ y, blp_score W Y β y ∂Q)
/-- If [the features W are measurable](hyp:hW) and [the response Y is measurable](hyp:hY),
then [the regression blp_score for any fixed coefficient vector β is measurable](goal). -/
@[fun_prop] lemma blp_score_measurable {Z : Type*} [MeasurableSpace Z] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (β : EuclideanSpace ℝ (Fin q)) : Measurable (blp_score W Y β) := by unfold blp_score;fun_prop
/-- If [W is measurable](hyp:hW), [Y is measurable](hyp:hY), [K is positive](hyp:hK),
[M is positive](hyp:hM), [the absolute response is at most M almost surely](hyp:hBound),
[the sub-Gaussian vector norm of W is at most K](hyp:hNorm), and
[β has norm at most R](hyp:hβ), then [the regression blp_score is integrable under the probability law Q](goal). -/
lemma blp_score_integrable {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (K M R : ℝ) (hK : 0<K) (hM : 0<M) (hBound : ∀ᵐ z ∂Q, |Y z|≤M)
    (hNorm : subGaussianVecNorm W Q ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R) :
    Integrable (blp_score W Y β) Q := by
  classical
  have hR : 0≤R := (norm_nonneg β).trans hβ
  have hl : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  apply integrable_piLp_iff.mpr
  intro i
  let u := EuclideanSpace.basisFun (Fin q) ℝ i
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.basisFun_apply,PiLp.norm_single]
  have hn := blp_raw_score_direction Q W hW Y hY.aemeasurable K M R hK.le hM hBound hNorm β hβ u hu
  have hi := (blp_integrable_and_mean_bound Q _
    (show AEMeasurable (fun z => ⟪u,blp_score W Y β z⟫_ℝ) Q from ((blp_score_measurable W hW Y hY β).const_inner).aemeasurable)
    _ (by positivity) hn).1
  simpa only [u,EuclideanSpace.basisFun_inner] using hi
/-- If [W is measurable](hyp:hW) and [Y is measurable](hyp:hY), then
[the regression blp_score centered using Q is measurable for every fixed β](goal). -/
@[fun_prop] lemma blp_centeredScore_measurable {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (β : EuclideanSpace ℝ (Fin q)) : Measurable (blp_centeredScore Q W Y β) :=
  (blp_score_measurable W hW Y hY β).sub measurable_const
/-- If [W is measurable](hyp:hW), [Y is measurable](hyp:hY), [K is positive](hyp:hK),
[M is positive](hyp:hM), [the absolute response is at most M almost surely](hyp:hBound),
[W has sub-Gaussian vector norm at most K](hyp:hNorm), and [β has norm at most R](hyp:hβ),
then [the centered regression blp_score is integrable and has mean zero under Q](goal). -/
lemma blp_centeredScore_integrable_mean {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (K M R : ℝ) (hK : 0<K) (hM : 0<M) (hBound : ∀ᵐ z ∂Q, |Y z|≤M)
    (hNorm : subGaussianVecNorm W Q ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R) :
    Integrable (blp_centeredScore Q W Y β) Q ∧ (∫ z, blp_centeredScore Q W Y β z ∂Q)=0 := by
  have hi := blp_score_integrable Q W hW Y hY K M R hK hM hBound hNorm β hβ
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold blp_centeredScore
  rw [integral_sub hi (integrable_const _)]
  simp
/-- Suppose [W is measurable](hyp:hW), [Y is measurable](hyp:hY), [K is positive](hyp:hK),
[M is positive](hyp:hM), [the absolute response is at most M almost surely](hyp:hBound),
[W has sub-Gaussian vector norm at most K](hyp:hNorm), [β has norm at most R](hyp:hβ),
and [u is a unit vector](hyp:hu). Then [the projection of the centered blp_score onto u has
sub-exponential norm at most A + 2A/log 2, where A = K(M/√(log 2) + KR)](goal). -/
lemma blp_centeredScore_direction_bound {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q] {q : ℕ}
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (K M R : ℝ) (hK : 0<K) (hM : 0<M) (hBound : ∀ᵐ z ∂Q, |Y z|≤M)
    (hNorm : subGaussianVecNorm W Q ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R)
    (u : EuclideanSpace ℝ (Fin q)) (hu : ‖u‖=1) :
    let A := K*(M/Real.sqrt (Real.log 2)+K*R)
    subExponentialNorm (fun z => ⟪u,blp_centeredScore Q W Y β z⟫_ℝ) Q ≤ ENNReal.ofReal (A+2*A/Real.log 2) := by
  have hi := blp_score_integrable Q W hW Y hY K M R hK hM hBound hNorm β hβ
  have hf : (fun z => ⟪u,blp_centeredScore Q W Y β z⟫_ℝ)=
      (fun z => ⟪u,blp_score W Y β z⟫_ℝ-(∫ y, ⟪u,blp_score W Y β y⟫_ℝ ∂Q)) := by
    funext z
    rw [blp_centeredScore,inner_sub_right,integral_inner hi u]
  rw [hf]
  exact blp_centered_score_direction Q W hW Y hY.aemeasurable K M R hK hM hBound hNorm β hβ u hu
/-- Suppose [the observations are measurable](hyp:hT), [independent](hyp:hInd),
[each has law Q](hyp:hLaw), and [N is positive](hyp:hN). If [W is measurable](hyp:hW),
[Y is measurable](hyp:hY), [K is positive](hyp:hK), [M is positive](hyp:hM),
[the absolute response is at most M almost surely](hyp:hBound),
[W has sub-Gaussian vector norm at most K](hyp:hNorm), [β has norm at most R](hyp:hβ),
and [δ is positive](hyp:hδ) and [less than one](hyp:hδ1), then
[with probability at least 1 − δ the norm of the average centered blp_score is at most
32B times the sum of √((q + log(2/δ))/N) and (q + log(2/δ))/N,
where A = K(M/√(log 2) + KR) and B = A + 2A/log 2](goal). -/
lemma blp_fixed_fit_vector_bernstein {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : Measure Z) [IsProbabilityMeasure Q] {N q : ℕ}
    (T : Fin N → Ω → Z) (hT : ∀ i, Measurable (T i)) (hInd : iIndepFun T μ)
    (hLaw : ∀ i, μ.map (T i)=Q) (hN : 0<N)
    (W : Z → EuclideanSpace ℝ (Fin q)) (hW : Measurable W) (Y : Z → ℝ) (hY : Measurable Y)
    (K M R : ℝ) (hK : 0<K) (hM : 0<M) (hBound : ∀ᵐ z ∂Q, |Y z|≤M)
    (hNorm : subGaussianVecNorm W Q ≤ ENNReal.ofReal K) (β : EuclideanSpace ℝ (Fin q)) (hβ : ‖β‖≤R)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) :
    let A := K*(M/Real.sqrt (Real.log 2)+K*R)
    let B := A+2*A/Real.log 2
    1-ENNReal.ofReal δ ≤ μ {ω | ‖(N:ℝ)⁻¹ • ∑ i, blp_centeredScore Q W Y β (T i ω)‖ ≤
      32*B*(Real.sqrt (((q:ℝ)+Real.log (2/δ))/N)+((q:ℝ)+Real.log (2/δ))/N)} := by
  let A := K*(M/Real.sqrt (Real.log 2)+K*R)
  let B := A+2*A/Real.log 2
  have hR : 0≤R := (norm_nonneg β).trans hβ
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hs : 0<Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hl
  have hA : 0<A := by dsimp [A];positivity
  have hB : 0≤B := by dsimp [B];positivity
  let V : Fin N → Ω → EuclideanSpace ℝ (Fin q) := fun i ω => blp_centeredScore Q W Y β (T i ω)
  have hC := blp_centeredScore_measurable Q W hW Y hY β
  have hCi := blp_centeredScore_integrable_mean Q W hW Y hY K M R hK hM hBound hNorm β hβ
  have hm (i : Fin N) : MeasurePreserving (T i) μ Q := ⟨hT i,hLaw i⟩
  have hVm : ∀ i, Measurable (V i) := fun i => hC.comp (hT i)
  have hVi : ∀ i, Integrable (V i) μ := fun i => (hm i).integrable_comp_of_integrable hCi.1
  have hVmean : ∀ i, (∫ ω, V i ω ∂μ)=0 := by
    intro i
    have he := integral_map (μ := μ) (hT i).aemeasurable hC.aestronglyMeasurable
    rw [hLaw i] at he
    exact he.symm.trans hCi.2
  have hVInd : iIndepFun V μ := hInd.comp (fun _ z => blp_centeredScore Q W Y β z) (fun _ => hC)
  have hVnorm : ∀ i u, ‖u‖=1 → subExponentialNorm (fun ω => ⟪u,V i ω⟫_ℝ) μ ≤ ENNReal.ofReal B := by
    intro i u hu
    change orliczNorm psiOne (fun ω => ⟪u,blp_centeredScore Q W Y β (T i ω)⟫_ℝ) μ ≤ ENNReal.ofReal B
    rw [blp_orliczNorm_pullback μ Q (T i) (hT i) (hLaw i) psiOne psiOne_measurable
      (fun z => ⟪u,blp_centeredScore Q W Y β z⟫_ℝ) hC.const_inner]
    exact blp_centeredScore_direction_bound Q W hW Y hY K M R hK hM hBound hNorm β hβ u hu
  exact VectorBernstein.vector_bernstein_bound V μ hN hVm hVInd hVi hVmean B δ hB hδ hδ1 hVnorm
end
end Papers.CateLrNov22.Prior
