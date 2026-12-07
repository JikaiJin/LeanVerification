module
public import Papers.CateLrNov22.Prior.Helpers.FlatHypercubeLower

/-! The actual treated-arm sampling submodel and its projected population loss. -/

@[expose] public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Given [a reference propensity score and pair of response functions](hyp:ref) on
[the cube of the specified dimension](hyp:d) and [a perturbation in the RKHS](hyp:f,H),
[the perturbed candidate](goal) retains the propensity score and adds the perturbation
only to the treated response. -/
def samplingPair (ref : Candidate (Cube d)) (f : H) : Candidate (Cube d) :=
  (ref.1, fun a x => ref.2 a x + if a then f x else 0)

/-- If [the reference propensity score and response functions are measurable](hyp:href)
and [the perturbation is measurable](hyp:hf), then [the candidate obtained by perturbing
only the treated response is measurable](goal). -/
lemma samplingPair_measurable (ref : Candidate (Cube d))
    (href : measurablePair ref) (f : H) (hf : Measurable (fun x => f x)) :
    measurablePair (samplingPair ref f) := by
  refine ⟨href.1, fun a => ?_⟩
  have ha := href.2 a
  cases a <;> dsimp [samplingPair] <;> fun_prop

/-- For [a population norm exponent r](hyp:r), suppose [the norm exponent is at least two](hyp:hr), [both nuisance radii are
nonnegative](hyp:heg,hem), [the RKHS satisfies the setup assumptions with the specified
kernel bound](hyp:hk), [the reference candidate is measurable](hyp:href), and [its propensity
score and response probabilities satisfy the reference margin bounds](hyp:hmarg).
If [the perturbation belongs to the auxiliary class with half the RKHS radius, half the
margin as its essential cap, and the specified response nuisance radius](hyp:hf), then
[the candidate obtained by adding it to the treated response belongs to the local set](goal). -/
lemma samplingPair_local (r : ℝ≥0∞) (hr : 2 ≤ r) (c eg em rhoH kappa : ℝ)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (hk : assumption_rkhs_setup H kappa)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (hmarg : assumption_estimator_bounded (cubeMeasure d) c ref)
    (f : H) (hf : f ∈ auxiliaryClass (cubeMeasure d) r (rhoH/2) (c/2) eg) :
    ∃ z : local_set_2 r c eg em ref, z.pair.1 = samplingPair ref f := by
  have hcap : ∀ᵐ x ∂cubeMeasure d, |f x| ≤ c/2 := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x) (μ := cubeMeasure d)] with x hx
    apply (ENNReal.ofReal_le_ofReal_iff (by linarith [hmarg.1] : 0 ≤ c/2)).mp
    rw [← Real.enorm_eq_ofReal_abs]
    exact hx.trans hf.2.2
  refine ⟨⟨⟨samplingPair ref f, lt_of_lt_of_le (by norm_num) hr,
    hmarg.1, hmarg.2.1, heg, hem,
    samplingPair_measurable ref href f (kernel_measurable_memLp H kappa hk f r).1,
    ?_, ?_, ?_, ?_⟩⟩, rfl⟩
  · intro a
    cases a
    · simpa [samplingPair, normBound] using heg
    · simpa [samplingPair] using hf.2.1
  · simpa [samplingPair, normBound] using hem
  · filter_upwards [hmarg.2.2.1] with x hx
    dsimp [samplingPair]
    constructor <;> linarith [hmarg.1]
  · intro a
    filter_upwards [hmarg.2.2.2 a, hcap] with x hx hfx
    rcases abs_le.mp hfx with ⟨hlo, hhi⟩
    cases a <;> dsimp [samplingPair] <;> constructor <;> linarith [hmarg.1]

/-- Under [the RKHS setup assumptions with the specified kernel bound](hyp:hk), if
[a baseline RKHS function](hyp:h) [equals the reference treatment effect almost everywhere](hyp:heq),
then [the target of the candidate with a treated-response perturbation is the population
L2 embedding of the baseline function plus that perturbation](goal). -/
lemma samplingPair_target (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (ref : Candidate (Cube d)) (h f : H)
    (heq : (fun x => h x) =ᵐ[cubeMeasure d]
      (fun x => ref.2 true x-ref.2 false x)) :
    candidateTarget (samplingPair ref f) = kernelL2 (cubeMeasure d) (h+f) := by
  have hmem : MemLp (fun x => (h+f) x) 2 (cubeMeasure d) :=
    packing_kernel_memLp _ kappa (fun g => (kernel_measurable_memLp H kappa hk g 2).1)
      hk.2.2.2.1 _
  have heq' : (fun x => (samplingPair ref f).2 true x -
      (samplingPair ref f).2 false x) =ᵐ[cubeMeasure d] (fun x => (h+f) x) := by
    filter_upwards [heq] with x hx
    simp only [samplingPair, if_true, Bool.false_eq_true, if_false, add_zero, RKHS.coe_add]
    dsimp at hx ⊢
    linarith
  have hm := (memLp_congr_ae heq').mpr hmem
  simp only [candidateTarget, candidateTargetGeneral, dif_pos hm, kernelL2, dif_pos hmem]
  exact hm.toLp_congr hmem heq'

/-- Suppose [the projection radius is positive](hyp:hR), [the RKHS satisfies the setup
assumptions with the specified kernel bound](hyp:hk), [a baseline RKHS function](hyp:h)
[equals the reference treatment effect almost everywhere](hyp:heq), [its norm is at most
the projection radius minus the interior radius](hyp:hh), [the perturbation norm is at
most half the interior radius](hyp:hf), and [the interior radius is nonnegative](hyp:hrho).
Then [the distance between the projected estimate and projected perturbed target equals
the distance from the projected estimate, centered by the baseline treatment effect,
to the perturbation in population L2](goal). -/
lemma samplingPair_projected_loss (R rhoH kappa : ℝ) (hR : 0 < R)
    (hk : assumption_rkhs_setup H kappa) (ref : Candidate (Cube d)) (h f : H)
    (heq : (fun x => h x) =ᵐ[cubeMeasure d]
      (fun x => ref.2 true x-ref.2 false x))
    (hh : ‖h‖ ≤ R-rhoH) (hf : ‖f‖ ≤ rhoH/2) (hrho : 0 ≤ rhoH)
    (T : L2 (cubeMeasure d)) :
    ‖ballProjection H kappa R hk hR T -
      ballProjection H kappa R hk hR (candidateTarget (samplingPair ref f))‖ =
    ‖(ballProjection H kappa R hk hR T-kernelL2 (cubeMeasure d) h) -
      kernelL2 (cubeMeasure d) f‖ := by
  rw [samplingPair_target kappa hk ref h f heq,
    ballProjection_kernelL2 kappa R hk hR (h+f) (by
      exact (norm_add_le h f).trans (by linarith))]
  rw [(kernelL2_linear H kappa hk).map_add]
  congr 1
  abel

/-- For [a population norm exponent r](hyp:r), suppose [the norm exponent is at least two](hyp:hr), [the projection radius is positive](hyp:hR),
[the interior radius is nonnegative](hyp:hrho), [both nuisance radii are nonnegative](hyp:heg,hem),
[the RKHS satisfies the setup assumptions with the specified kernel bound](hyp:hk),
[the reference candidate is measurable](hyp:href), and [its propensity score and response
probabilities satisfy the reference margin bounds](hyp:hmarg). If [a baseline RKHS function](hyp:h)
[equals the reference treatment effect almost everywhere](hyp:heq) and [has norm at most
the projection radius minus the interior radius](hyp:hh), then [the minimax error quantile
for estimating perturbations in the treated-response submodel over the auxiliary class
is at most the projected local minimax risk](goal). -/
lemma sampling_minimax_transfer (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R rhoH c eg em gamma kappa : ℝ) (hR : 0 < R) (hrho : 0 ≤ rhoH)
    (heg : 0 ≤ eg) (hem : 0 ≤ em) (hk : assumption_rkhs_setup H kappa)
    (ref : Candidate (Cube d)) (href : measurablePair ref)
    (hmarg : assumption_estimator_bounded (cubeMeasure d) c ref)
    (h : H) (heq : (fun x => h x) =ᵐ[cubeMeasure d]
      (fun x => ref.2 true x-ref.2 false x)) (hh : ‖h‖ ≤ R-rhoH) (n : ℕ) :
    (⨅ T : Procedure d n, ⨆ f ∈ auxiliaryClass (cubeMeasure d) r (rhoH/2) (c/2) eg,
      nonnegativeQuantile (sampleLaw (observationLaw (cubeMeasure d) (samplingPair (H := H) ref f)) n)
        (1-gamma) (fun s => ‖T.1 s-kernelL2 (cubeMeasure d) f‖)) ≤
    local_minimax_risk n gamma r c eg em ref (ballProjection H kappa R hk hR) := by
  classical
  apply le_iInf
  intro T
  let T' : Procedure d n := ⟨fun s =>
    ballProjection H kappa R hk hR (T.1 s)-kernelL2 (cubeMeasure d) h, by
      first | fun_prop | exact ((metricProjection_measurable _).comp T.2).sub_const _⟩
  refine (iInf_le _ T').trans ?_
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  obtain ⟨z, hz⟩ := samplingPair_local r hr c eg em rhoH kappa heg hem hk ref href hmarg f hf
  apply le_trans _ (le_iSup _ z)
  apply le_of_eq
  simp only [hz]
  congr 1
  funext s
  exact (samplingPair_projected_loss R rhoH kappa hR hk ref h f heq hh hf.1 hrho (T.1 s)).symm

end
end Papers.CateLrNov22.Prior
