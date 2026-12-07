module
public import Papers.CateLrNov22.Prior.Helpers.BinaryLatentObservation
public import Papers.CateLrNov22.Prior.Helpers.ObservationTransport

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
/-- In [dimension at least one](hyp:hd), for a [population Lr exponent](hyp:r) and an
overlap constant that [is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[every candidate in the specified local set admits a potential-outcome system on a standard Borel
sample space whose observable law is the candidate's binary observation law, whose covariate law
is uniform on the cube, and whose outcome regressions and propensity agree almost everywhere
with the candidate; the system satisfies consistency, conditional independence, overlap at that
constant, and observed-outcome bounds from zero to one with bound parameter one](goal). -/
lemma binary_causal_realization {d : ℕ} (hd : 1 ≤ d) (r : ℝ≥0∞) (c eg em : ℝ)
    (hc : 0 < c) (hc1 : c < 1/4) (ref : Candidate (Cube d)) (z : local_set_2 r c eg em ref) :
    ∃ P : Causalean.PO.POSystem.{0,0,0}, ∃ hstd : StandardBorelSpace P.Ω,
      ∃ S : @ObservationSystem P (Cube d) inferInstance,
        S.P_Z = observationLaw (cubeMeasure d) z.pair.1 ∧ designLaw S = cubeMeasure d ∧
        (∀ a, outcomeRegression S a =ᵐ[cubeMeasure d] z.pair.1.2 a) ∧
        propensity S =ᵐ[cubeMeasure d] z.pair.1.1 ∧
        assumption_unconfoundedness_consistency S ∧ assumption_unconfoundedness_independence S ∧
        overlapAt S c ∧ intervalOutcome S 0 1 1 := by
  classical
  let raw := z.pair.1
  have hraw : measurablePair raw := z.pair.2.2.2.2.2.2.1
  have hmraw := hraw.1
  have hgraw := hraw.2
  have hmarg : ∀ᵐ x ∂cubeMeasure d, c ≤ raw.1 x ∧ raw.1 x ≤ 1-c :=
    z.pair.2.2.2.2.2.2.2.2.2.1
  have hgarg : ∀ a, ∀ᵐ x ∂cubeMeasure d, c ≤ raw.2 a x ∧ raw.2 a x ≤ 1-c :=
    z.pair.2.2.2.2.2.2.2.2.2.2
  have hclip (t : ℝ) : 0 ≤ clipProbability t ∧ clipProbability t ≤ 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  let m : Cube d → unitInterval := fun x => ⟨clipProbability (raw.1 x), hclip _⟩
  let g : Bool → Cube d → unitInterval := fun a x => ⟨clipProbability (raw.2 a x), hclip _⟩
  have hm : Measurable m := by
    dsimp [m, clipProbability]
    fun_prop
  have hg : ∀ a, Measurable (g a) := by
    intro a
    dsimp [g, clipProbability]
    fun_prop
  have heq (f : Cube d → ℝ)
      (hf : ∀ᵐ x ∂cubeMeasure d, c ≤ f x ∧ f x ≤ 1-c) :
      (fun x => clipProbability (f x)) =ᵐ[cubeMeasure d] f := by
    filter_upwards [hf] with x hx
    simp only [clipProbability, max_eq_left (hc.le.trans hx.1),
      min_eq_left (by linarith : f x ≤ 1)]
  have hmeq : (fun x => (m x : ℝ)) =ᵐ[cubeMeasure d] raw.1 := heq _ hmarg
  have hgeq : ∀ a, (fun x => (g a x : ℝ)) =ᵐ[cubeMeasure d] raw.2 a :=
    fun a => heq _ (hgarg a)
  let mu := BinaryLatent.latentLaw (cubeMeasure d) m g hm hg
  let data := observationPOData mu (fun w => w.1) BinaryLatent.treatment
    BinaryLatent.factual BinaryLatent.potential measurable_fst
    BinaryLatent.measurable_treatment BinaryLatent.measurable_factual
    BinaryLatent.measurable_potential
  let P : Causalean.PO.POSystem.{0,0,0} := data.1
  let B : Causalean.PO.POBackdoorSystem P (Cube d) := data.2
  have hi : Integrable (BinaryLatent.factual (X := Cube d)) mu := by
    apply Integrable.of_bound BinaryLatent.measurable_factual.aestronglyMeasurable 1
    filter_upwards [] with w
    have hbound (a : Bool) : ‖BinaryLatent.potential a w‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (BinaryLatent.potential_bounds a w).1]
      exact (BinaryLatent.potential_bounds a w).2
    unfold BinaryLatent.factual
    split_ifs <;> exact hbound _
  let S : @ObservationSystem P (Cube d) inferInstance :=
    ⟨(B, (fun a x => (g a x : ℝ)), (fun x => (m x : ℝ))),
      (fun a => by fun_prop), (by fun_prop), (fun x => (m x).property),
      BinaryLatent.factual_condExp (cubeMeasure d) m g hm hg,
      BinaryLatent.treatment_condExp (cubeMeasure d) m g hm hg, hi⟩
  have hdesign : designLaw S = cubeMeasure d :=
    BinaryLatent.latentLaw_covariate (cubeMeasure d) m g hm hg
  refine ⟨P, (show StandardBorelSpace (BinaryLatent.Latent (Cube d)) by infer_instance),
    S, ?_, hdesign, hgeq, hmeq, ?_, ?_, ?_, ?_⟩
  · exact (BinaryLatent.latent_observationLaw (cubeMeasure d) m g hm hg).trans
      (observationLaw_congr_ae (cubeMeasure d) _ raw
        ⟨by fun_prop, fun a => by fun_prop⟩ hraw hmeq hgeq)
  · exact Filter.Eventually.of_forall (fun w => by
      change BinaryLatent.factual w = _
      cases h : BinaryLatent.treatment w <;> rfl)
  · exact BinaryLatent.latent_conditionalFactorization (cubeMeasure d) m g hm hg
  · refine ⟨hc, by linarith, ?_⟩
    change ∀ᵐ x ∂designLaw S, c ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ 1-c
    rw [hdesign]
    filter_upwards [hmarg, hmeq] with x hx he
    simpa only [he] using hx
  · refine ⟨by norm_num, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro w
    change 0 ≤ BinaryLatent.factual w ∧ BinaryLatent.factual w ≤ 1
    unfold BinaryLatent.factual
    split_ifs <;> exact BinaryLatent.potential_bounds _ w
end Papers.CateLrNov22.Prior
