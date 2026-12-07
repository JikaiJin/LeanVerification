module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.Definitions
public import Papers.CateLrNov22.Helpers.Kernel
public import Papers.CateLrNov22.Prior.Helpers.RKHSMeasurability

/-! Current paper statements over the preserved Prior development. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open StatLean.NonparametricStatistics
open scoped ENNReal BigOperators Topology
noncomputable section

/-- For [a ball radius](hyp:R) and [an RKHS element](hyp:theta) [whose distance from zero is at most that radius](hyp:h), the [center in the RKHS ball](goal) is that same element bundled with its radius bound. -/
def measurableClassCenter {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (theta : H) (h : Assumptions.measurabilityTarget R theta) : rkhsBall H R :=
  ⟨⟨theta, (dist_zero_right theta).le.trans h⟩⟩

-- PRIOR: Papers.CateLrNov22.Prior.measurability
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for a joint probability law [whose covariate marginal is the cube measure](hyp:hmarg), with [positive ball radius](hyp:hR), [positive localization radius](hyp:hrho), [a center in the ball](hyp:hcenter), and [a measurable noise coordinate bounded almost surely by a nonnegative constant](hyp:hnoise), [one countable subset of the localized difference class determines, on every finite sample, both the centered process supremum and every absolute signed supremum for the squared-function and noise-product classes, and all these suprema are measurable](goal). -/
lemma rkhsCoordinateProcessesMeasurable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : Assumptions.rkhsSetup H)
    (P : Measure (Cube d × ℝ)) [IsProbabilityMeasure P] (hmarg : P.map Prod.fst = cubeMeasure d)
    (R A rho : ℝ) (hR : 0 < R) (hrho : 0 < rho) (center : H)
    (hcenter : Assumptions.measurabilityTarget R center)
    (hnoise : Prior.assumption_measurability_noise P Prod.snd A) :
    let V := Prior.ballRademacherLocalization (cubeMeasure d) R (measurableClassCenter R center hcenter) rho hrho
    ∃ D : Set (Cube d → ℝ), D.Countable ∧ D ⊆ V ∧
      ∀ N : ℕ, ∀ j : Fin 2,
        let F := {g : Cube d × ℝ → ℝ | ∃ f ∈ V,
          g = fun z => if j = 0 then (f z.1)^2 else z.2*f z.1}
        let Fd := {g : Cube d × ℝ → ℝ | ∃ f ∈ D,
          g = fun z => if j = 0 then (f z.1)^2 else z.2*f z.1}
        (∀ s : Fin N → Cube d × ℝ, Prior.processSup P F s = Prior.processSup P Fd s) ∧
        (Measurable fun s : Fin N → Cube d × ℝ => Prior.processSup P F s) ∧
        (∀ eps : Fin N → Bool,
          (∀ s : Fin N → Cube d × ℝ, Prior.signedSupremum F s eps = Prior.signedSupremum Fd s eps) ∧
          Measurable (fun s : Fin N → Cube d × ℝ => Prior.signedSupremum F s eps)) := by
  classical
  let V := Prior.ballRademacherLocalization (cubeMeasure d) R
    (measurableClassCenter R center hcenter) rho hrho
  obtain ⟨D, hD, hDV, _, hsigned, hprocess, _, _, hmeas⟩ :=
    Prior.measurability (cubeMeasure d) P hmarg (kernelBound H) R A rho
      (priorKernelSetup H hk)
        hnoise hR hrho (measurableClassCenter R center hcenter)
  have hloc (W : Set (Cube d → ℝ)) (hW : W ⊆ V) :
      Prior.localizedClass (cubeMeasure d) W rho = W := by
    ext f
    constructor
    · exact And.left
    · intro hf
      exact ⟨hf, (hW hf).2⟩
  have hclasses (W : Set (Cube d → ℝ)) (hW : W ⊆ V) (j : Fin 2) :
      Prior.processClasses (cubeMeasure d) W rho ⟨j.val + 1, by omega⟩ =
        {g : Cube d × ℝ → ℝ | ∃ f ∈ W,
          g = fun z => if j = 0 then (f z.1)^2 else z.2*f z.1} := by
    rw [Prior.processClasses, hloc W hW]
    fin_cases j <;> simp
  refine ⟨D, hD, hDV, ?_⟩
  intro N j
  have hVclass := hclasses V (fun _ h => h) j
  dsimp only [V] at hVclass
  have hDclass := hclasses D hDV j
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simpa [hVclass, hDclass] using hprocess N ⟨j.val + 1, by omega⟩ true s
  · simpa [hVclass] using
      (hmeas N ⟨j.val + 1, by omega⟩).1 true |>.1
  · intro eps
    refine ⟨?_, ?_⟩
    · intro s
      simpa only [hVclass, hDclass] using hsigned N ⟨j.val + 1, by omega⟩ s eps
    · have hm := (hmeas N ⟨j.val + 1, by omega⟩).2.2.1
      simpa [hVclass, Function.comp_def] using hm.comp (measurable_id.prodMk (measurable_const (a := eps)))

-- PRIOR: Papers.CateLrNov22.Prior.measurability
-- @node: lem:measurability
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for a joint probability law [whose covariate marginal is the cube measure](hyp:hmarg), with [positive ball radius](hyp:hR), [positive localization radius](hyp:hrho), [a center in the ball](hyp:hcenter), and [a measurable observation function bounded everywhere by a nonnegative constant](hyp:hnoise), [one countable subset of the localized difference class determines, on every finite sample, the centered process supremum and every absolute signed supremum for both the squared-function class and the class multiplied by that observation function, and these suprema are measurable](goal). -/
lemma Results.measurability {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ] (hk : Assumptions.rkhsSetup H)
    (P : Measure (Cube d × ℝ)) [IsProbabilityMeasure P] (hmarg : P.map Prod.fst = cubeMeasure d)
    (R A rho : ℝ) (hR : 0 < R) (hrho : 0 < rho) (center : H)
    (hcenter : Assumptions.measurabilityTarget R center)
    (xi : Cube d × ℝ → ℝ) -- @realizes \xi(measurable bounded function of the observation)
    (hnoise : Assumptions.measurabilityNoise P xi A) :
    let V := Prior.ballRademacherLocalization (cubeMeasure d) R (measurableClassCenter R center hcenter) rho hrho
    ∃ D : Set (Cube d → ℝ), D.Countable ∧ D ⊆ V ∧
      ∀ N : ℕ, ∀ j : Fin 2,
        let F := {g : Cube d × ℝ → ℝ | ∃ f ∈ V,
          g = fun z => if j = 0 then (f z.1)^2 else xi z*f z.1}
        let Fd := {g : Cube d × ℝ → ℝ | ∃ f ∈ D,
          g = fun z => if j = 0 then (f z.1)^2 else xi z*f z.1}
        (∀ s : Fin N → Cube d × ℝ, Prior.processSup P F s = Prior.processSup P Fd s) ∧
        (Measurable fun s : Fin N → Cube d × ℝ => Prior.processSup P F s) ∧
        (∀ eps : Fin N → Bool,
          (∀ s : Fin N → Cube d × ℝ, Prior.signedSupremum F s eps = Prior.signedSupremum Fd s eps) ∧
          Measurable (fun s : Fin N → Cube d × ℝ => Prior.signedSupremum F s eps)) := by
  classical
  let T : Cube d × ℝ → Cube d × ℝ := fun z => (z.1, xi z)
  have hT : Measurable T := measurable_fst.prodMk hnoise.1
  let Q := P.map T
  let : IsProbabilityMeasure Q := P.isProbabilityMeasure_map hT.aemeasurable
  have hmargQ : Q.map Prod.fst = cubeMeasure d := by
    simpa only [Q, Measure.map_map measurable_fst hT, Function.comp_def] using hmarg
  have hnoiseQ : Prior.assumption_measurability_noise Q Prod.snd A := by
    refine ⟨measurable_snd, hnoise.2.1, ?_⟩
    exact (ae_map_iff hT.aemeasurable
      (measurableSet_le measurable_snd.abs measurable_const)).mpr
      (Filter.Eventually.of_forall hnoise.2.2)
  let V := Prior.ballRademacherLocalization (cubeMeasure d) R
    (measurableClassCenter R center hcenter) rho hrho
  obtain ⟨D, hD, hDV, hsup⟩ :=
    rkhsCoordinateProcessesMeasurable hk Q hmargQ R A rho hR hrho center hcenter hnoiseQ
  have hfm (W : Set (Cube d → ℝ)) (hW : W ⊆ V) (f : W) : Measurable f.1 := by
    obtain ⟨⟨theta, _, heq⟩, _⟩ := hW f.2
    rw [heq]
    exact ((continuous_coe_of_continuous_scalarKernel hk.2.1 theta).sub
      (continuous_coe_of_continuous_scalarKernel hk.2.1 center)).measurable
  let G (W : Set (Cube d → ℝ)) (j : Fin 2) (f : W) (z : Cube d × ℝ) : ℝ :=
    if j = 0 then (f.1 z.1)^2 else z.2*f.1 z.1
  have hclass (W : Set (Cube d → ℝ)) (j : Fin 2) :
      {g : Cube d × ℝ → ℝ | ∃ f ∈ W,
        g = fun z => if j = 0 then (f z.1)^2 else z.2*f z.1} = Set.range (G W j) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, G]
    exact ⟨fun ⟨f, hf, hg⟩ => ⟨f, hf, hg.symm⟩,
      fun ⟨f, hf, hg⟩ => ⟨f, hf, hg.symm⟩⟩
  have hclassXi (W : Set (Cube d → ℝ)) (j : Fin 2) :
      {g : Cube d × ℝ → ℝ | ∃ f ∈ W,
        g = fun z => if j = 0 then (f z.1)^2 else xi z*f z.1} =
        Set.range (fun f : W => G W j f ∘ T) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, G, T, Function.comp_def]
    exact ⟨fun ⟨f, hf, hg⟩ => ⟨f, hf, hg.symm⟩,
      fun ⟨f, hf, hg⟩ => ⟨f, hf, hg.symm⟩⟩
  have hprocess (W : Set (Cube d → ℝ)) (hW : W ⊆ V) (j : Fin 2)
      {N : ℕ} (s : Fin N → Cube d × ℝ) :
      Prior.processSup P (Set.range (fun f : W => G W j f ∘ T)) s =
        Prior.processSup Q (Set.range (G W j)) (fun i => T (s i)) := by
    have hvalue (f : W) :
        (((∫ z, (G W j f ∘ T) z ∂P) - Prior.empiricalMean (G W j f ∘ T) s : ℝ) : EReal) =
        (((∫ z, G W j f z ∂Q) - Prior.empiricalMean (G W j f) (fun i => T (s i)) : ℝ) : EReal) := by
      have hm : Measurable (G W j f) := by
        have hf := hfm W hW f
        dsimp [G]
        split_ifs <;> fun_prop
      rw [integral_map hT.aemeasurable hm.aestronglyMeasurable]
      rfl
    unfold Prior.processSup
    apply le_antisymm
    · apply iSup_le
      rintro ⟨g, ⟨f, rfl⟩⟩
      exact le_iSup_of_le ⟨G W j f, ⟨f, rfl⟩⟩ (hvalue f).le
    · apply iSup_le
      rintro ⟨g, ⟨f, rfl⟩⟩
      exact le_iSup_of_le ⟨G W j f ∘ T, ⟨f, rfl⟩⟩ (hvalue f).symm.le
  have hsigned (W : Set (Cube d → ℝ)) (j : Fin 2) {N : ℕ}
      (s : Fin N → Cube d × ℝ) (eps : Fin N → Bool) :
      Prior.signedSupremum (Set.range (fun f : W => G W j f ∘ T)) s eps =
        Prior.signedSupremum (Set.range (G W j)) (fun i => T (s i)) eps := by
    unfold Prior.signedSupremum
    apply le_antisymm
    · apply iSup_le
      rintro ⟨g, ⟨f, rfl⟩⟩
      exact le_iSup_of_le ⟨G W j f, ⟨f, rfl⟩⟩ le_rfl
    · apply iSup_le
      rintro ⟨g, ⟨f, rfl⟩⟩
      exact le_iSup_of_le ⟨G W j f ∘ T, ⟨f, rfl⟩⟩ le_rfl
  refine ⟨D, hD, hDV, ?_⟩
  intro N j
  obtain ⟨hp, hpm, hs⟩ := hsup N j
  rw [hclass V j, hclass D j] at hp hs
  rw [hclass V j] at hpm
  dsimp only
  rw [hclassXi V j, hclassXi D j]
  have hsample : Measurable (fun s : Fin N → Cube d × ℝ => fun i => T (s i)) :=
    measurable_pi_lambda _ (fun i => hT.comp (measurable_pi_apply i))
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [hprocess V (fun _ h => h), hprocess D hDV]
    exact hp _
  · convert hpm.comp hsample using 1
    funext s
    exact hprocess V (fun _ h => h) j s
  · intro eps
    refine ⟨?_, ?_⟩
    · intro s
      rw [hsigned, hsigned]
      exact (hs eps).1 _
    · convert (hs eps).2.comp hsample using 1
      funext s
      exact hsigned V j s eps

-- PRIOR: Papers.CateLrNov22.Prior.measurability
-- keep: Shows that the auxiliary-suprema side condition of the local-loss lemmas (ass:bk-owner-3, ass:bk-owner-4) holds for the RKHS classes, so the RKHS upper bounds need no extra hypothesis.
/-- Under [the RKHS kernel setup assumptions](hyp:hk), for a joint probability law [whose covariate marginal is the cube measure](hyp:hmarg), with [positive ball radius](hyp:hR), [positive localization radius](hyp:hrho), [a center in the ball](hyp:hcenter), and [a measurable noise coordinate bounded almost surely by a nonnegative constant](hyp:hnoise), [the localized RKHS difference class satisfies both auxiliary process-measurability conditions at every sample size](goal). -/
lemma rkhsAuxiliarySupremaMeasurable {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]
    (hk : Assumptions.rkhsSetup H)
    (P : Measure (Cube d × ℝ)) [IsProbabilityMeasure P]
    (hmarg : P.map Prod.fst = cubeMeasure d)
    (R A rho : ℝ) (hR : 0 < R) (hrho : 0 < rho) (center : H)
    (hcenter : Assumptions.measurabilityTarget R center)
    (hnoise : Prior.assumption_measurability_noise P Prod.snd A) :
    let V := Prior.ballRademacherLocalization (cubeMeasure d) R
      (measurableClassCenter R center hcenter) rho hrho
    ∀ N : ℕ, Assumptions.bkOwner3 P V rho N ∧ Assumptions.bkOwner4 P V rho N := by
  obtain ⟨_, _, _, _, _, _, _, _, hmeas⟩ :=
    Prior.measurability (cubeMeasure d) P hmarg (kernelBound H) R A rho
      (priorKernelSetup H hk)
        hnoise hR hrho (measurableClassCenter R center hcenter)
  dsimp only
  intro N
  have howner : Prior.assumption_local_loss_process_5 P (P.map Prod.fst)
      (Prior.ballRademacherLocalization (cubeMeasure d) R
        (measurableClassCenter R center hcenter) rho hrho) rho N := by
    simpa only [hmarg] using hmeas N
  exact ⟨howner, howner⟩

end
end Papers.CateLrNov22
