module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Mathlib.Topology.Order.IsLUB

/-! Dense countable reductions for the paper's canonical process suprema. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal Topology

/-- [The supremum of a score over a parameterized function family together with its negatives equals the least common upper bound of the supremum over the original family and the supremum over its negatives](goal). -/
lemma iSup_signedClosure_range {T Z E : Type*} [CompleteLattice E]
    (F : T → Z → ℝ) (Q : (Z → ℝ) → E) :
    (⨆ f : signedClosure (Set.range F), Q f.1) =
      (⨆ t, Q (F t)) ⊔ (⨆ t, Q (fun z => -F t z)) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨f, hf⟩
    rcases hf with ⟨t, rfl⟩ | ⟨g, ⟨t, rfl⟩, rfl⟩
    · exact (le_iSup (fun t => Q (F t)) t).trans le_sup_left
    · exact (le_iSup (fun t => Q (fun z => -F t z)) t).trans le_sup_right
  · apply sup_le
    · exact iSup_le fun t => le_iSup_of_le ⟨F t, Or.inl ⟨t, rfl⟩⟩ le_rfl
    · exact iSup_le fun t =>
        le_iSup_of_le ⟨(fun z => -F t z), Or.inr ⟨F t, ⟨t, rfl⟩, rfl⟩⟩ le_rfl

/-- If [a subset of the parameter space is dense](hyp:hD) and [the score of the parameterized object is continuous in the parameter](hyp:hc), then [the supremum of the score over the full family equals its supremum over the family restricted to that subset](goal). -/
lemma iSup_range_dense {T W E : Type*} [TopologicalSpace T]
    [CompleteLattice E] [TopologicalSpace E] [ClosedIicTopology E]
    (F : T → W) (D : Set T) (hD : Dense D) (Q : W → E)
    (hc : Continuous (fun t => Q (F t))) :
    (⨆ f : Set.range F, Q f.1) =
      ⨆ f : Set.range (fun t : D => F t.1), Q f.1 := by
  rw [iSup_range', iSup_range']
  exact (hD.ciSup hc (OrderTop.bddAbove _)).symm

/-- If [a parameter subset is countable](hyp:hDc) and [dense](hyp:hD), [each parameter's score is measurable in the observation](hyp:hm), and [each observation's score is continuous in the parameter](hyp:hc), then [the supremum of the scores over the full parameterized family is measurable in the observation](goal). -/
@[fun_prop] lemma measurable_iSup_range_dense {T W Y E : Type*} [TopologicalSpace T]
    [MeasurableSpace Y] [CompleteLinearOrder E] [TopologicalSpace E]
    [ClosedIicTopology E] [MeasurableSpace E] [OrderClosedTopology E]
    [BorelSpace E] [SecondCountableTopology E] [OrderTopology E]
    (F : T → W) (D : Set T) (hDc : D.Countable) (hD : Dense D)
    (Q : Y → W → E) (hm : ∀ t, Measurable (fun y => Q y (F t)))
    (hc : ∀ y, Continuous (fun t => Q y (F t))) :
    Measurable (fun y => ⨆ f : Set.range F, Q y f.1) := by
  let : Countable D := hDc.to_subtype
  simp_rw [iSup_range_dense F D hD _ (hc _), iSup_range']
  exact Measurable.iSup (fun t : D => hm t.1)

/-- If [a parameter subset is dense](hyp:hD) and [the score of the original functions is continuous in the parameter](hyp:hc) and [the score of their negatives is continuous in the parameter](hyp:hn), then [the supremum over the full family together with its negatives equals the supremum over the restricted family together with its negatives](goal). -/
lemma iSup_signedClosure_range_dense {T Z E : Type*} [TopologicalSpace T]
    [CompleteLattice E] [TopologicalSpace E] [ClosedIicTopology E]
    (F : T → Z → ℝ) (D : Set T) (hD : Dense D) (Q : (Z → ℝ) → E)
    (hc : Continuous (fun t => Q (F t)))
    (hn : Continuous (fun t => Q (fun z => -F t z))) :
    (⨆ f : signedClosure (Set.range F), Q f.1) =
      ⨆ f : signedClosure (Set.range (fun t : D => F t.1)), Q f.1 := by
  rw [iSup_signedClosure_range, iSup_signedClosure_range]
  rw [← hD.ciSup hc (OrderTop.bddAbove _), ← hD.ciSup hn (OrderTop.bddAbove _)]

/-- If [a parameter subset is countable](hyp:hDc) and [dense](hyp:hD), [each original function's score is measurable in the observation](hyp:hm), [each negative function's score is measurable in the observation](hyp:hnm), [the original functions' scores are continuous in the parameter](hyp:hc), and [their negatives' scores are continuous in the parameter](hyp:hnc), then [the supremum of the scores over the full family together with its negatives is measurable in the observation](goal). -/
@[fun_prop] lemma measurable_iSup_signedClosure_range_dense
    {T Z Y E : Type*} [TopologicalSpace T] [MeasurableSpace Y]
    [CompleteLinearOrder E] [TopologicalSpace E] [OrderTopology E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : T → Z → ℝ) (D : Set T) (hDc : D.Countable) (hD : Dense D)
    (Q : Y → (Z → ℝ) → E)
    (hm : ∀ t, Measurable (fun y => Q y (F t)))
    (hnm : ∀ t, Measurable (fun y => Q y (fun z => -F t z)))
    (hc : ∀ y, Continuous (fun t => Q y (F t)))
    (hnc : ∀ y, Continuous (fun t => Q y (fun z => -F t z))) :
    Measurable (fun y => ⨆ f : signedClosure (Set.range F), Q y f.1) := by
  simp_rw [iSup_signedClosure_range]
  simpa only [iSup_range'] using
    (measurable_iSup_range_dense F D hDc hD Q hm hc).max
      (measurable_iSup_range_dense (fun t z => -F t z) D hDc hD Q hnm hnc)

/-- If [every function in a parameterized family has population L² norm at most the nonnegative part of the localization radius](hyp:hb), then [each of the three localized process classes is exactly the range of the corresponding parameterized observation score: the function value, its square, or its product with the noise coordinate](goal). -/
lemma processClasses_range {T X : Type*} [MeasurableSpace X]
    (PX : Measure X) (rho : ℝ) (F : T → X → ℝ)
    (hb : ∀ t, normBound PX 2 (F t) rho) (j : Fin 3) :
    processClasses PX (Set.range F) rho j = Set.range (fun t =>
      if j = 0 then (fun z : X × ℝ => F t z.1)
      else if j = 1 then (fun z : X × ℝ => (F t z.1)^2)
      else (fun z : X × ℝ => z.2 * F t z.1)) := by
  ext g
  constructor
  · rintro ⟨f, ⟨⟨t, rfl⟩, _⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨F t, ⟨⟨t, rfl⟩, hb t⟩, rfl⟩

/-- [Applying a fixed sign choice to every member of a parameterized function family gives exactly the range of the parameterization with that sign choice applied pointwise](goal). -/
lemma upperFamily_range {T Z : Type*} (F : T → Z → ℝ) (upper : Bool) :
    {g | ∃ f ∈ Set.range F, g = fun z => if upper then f z else -f z} =
      Set.range (fun t z => if upper then F t z else -F t z) := by
  ext g
  constructor
  · rintro ⟨f, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨F t, ⟨t, rfl⟩, rfl⟩

/-- For a family indexed by a separable parameter space, if [every function has population L² norm at most the nonnegative part of the localization radius](hyp:hb), [each function is measurable](hyp:hm), [its value at each covariate is continuous in the parameter](hyp:hc), and [the population integrals of the function value, its square, and its product with the noise coordinate are continuous in the parameter](hyp:hp), then [one countable subclass preserves the centered, Rademacher, and ghost suprema for all three classes, including both signs, at every sample size; the original centered, Rademacher, ghost, and leave-one-out suprema are measurable](goal). -/
lemma pin36_range_of_continuous {T X : Type*} [TopologicalSpace T]
    [SeparableSpace T] [MeasurableSpace X]
    (P : Measure (X × ℝ)) (PX : Measure X) (rho : ℝ) (F : T → X → ℝ)
    (hb : ∀ t, normBound PX 2 (F t) rho)
    (hm : ∀ t, Measurable (F t))
    (hc : ∀ x, Continuous (fun t => F t x))
    (hp : ∀ j : Fin 3, Continuous (fun t => ∫ z : X × ℝ,
      (if j = 0 then F t z.1 else if j = 1 then (F t z.1)^2
        else z.2 * F t z.1) ∂P)) :
    assumption_pin_36 P PX (Set.range F) rho := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense T
  let F0 : D → X → ℝ := fun t => F t.1
  let G (j : Fin 3) (t : T) (z : X × ℝ) : ℝ :=
    if j = 0 then F t z.1 else if j = 1 then (F t z.1)^2 else z.2 * F t z.1
  have hGm (j : Fin 3) (t : T) : Measurable (G j t) := by
    dsimp [G]
    split_ifs <;> fun_prop
  have hGc (j : Fin 3) (z : X × ℝ) : Continuous (fun t => G j t z) := by
    dsimp [G]
    split_ifs <;> fun_prop
  have hGp (j : Fin 3) : Continuous (fun t => ∫ z, G j t z ∂P) := hp j
  have hclass (j : Fin 3) : processClasses PX (Set.range F) rho j = Set.range (G j) := by
    by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
      simpa [G, h0, h1] using processClasses_range PX rho F hb j
  have hclass0 (j : Fin 3) : processClasses PX (Set.range F0) rho j =
      Set.range (fun t : D => G j t.1) := by
    by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
      simpa [G, F0, h0, h1] using processClasses_range PX rho F0 (fun t => hb t.1) j
  refine ⟨Set.range F0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : Set.range F0 = F '' D := by
      ext f
      simp only [F0, Set.mem_range, Set.mem_image, Subtype.exists, exists_prop]
    rw [heq]
    exact hDc.image F
  · rintro f ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩
  · intro N j s
    rw [hclass, hclass0]
    simp only [processSup, empiricalMean]
    apply iSup_signedClosure_range_dense (G j) D hD
      (fun f => (((∫ z, f z ∂P) - (N : ℝ)⁻¹ * ∑ i, f (s i) : ℝ) : EReal))
    · exact continuous_coe_real_ereal.comp
        ((hGp j).sub ((continuous_finsetSum _ fun i _ => hGc j (s i)).const_mul _))
    · apply continuous_coe_real_ereal.comp
      simp_rw [integral_neg]
      exact (hGp j).neg.sub
        ((continuous_finsetSum _ fun i _ => (hGc j (s i)).neg).const_mul _)
  · intro N j s eps
    rw [hclass, hclass0]
    simp only [signedSupremum]
    apply iSup_range_dense (G j) D hD
      (fun f => ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (eps i) * f (s i)|)
    apply ENNReal.continuous_ofReal.comp
    exact (((continuous_finsetSum _ fun i _ =>
      (hGc j (s i)).const_mul (sign (eps i))).const_mul _).abs)
  · intro N j upper s
    rw [hclass, hclass0, upperFamily_range, upperFamily_range]
    simp only [processSup, empiricalMean]
    apply iSup_range_dense (fun t z => if upper then G j t z else -G j t z) D hD
      (fun f => (((∫ z, f z ∂P) - (N : ℝ)⁻¹ * ∑ i, f (s i) : ℝ) : EReal))
    cases upper <;> dsimp
    · apply continuous_coe_real_ereal.comp
      simp_rw [integral_neg]
      exact (hGp j).neg.sub
        ((continuous_finsetSum _ fun i _ => (hGc j (s i)).neg).const_mul _)
    · exact continuous_coe_real_ereal.comp
        ((hGp j).sub ((continuous_finsetSum _ fun i _ => hGc j (s i)).const_mul _))
  · intro N j upper s eps
    rw [hclass, hclass0, upperFamily_range, upperFamily_range]
    simp only [signedRademacherSupremum]
    apply iSup_range_dense (fun t z => if upper then G j t z else -G j t z) D hD
      (fun f => (((N : ℝ)⁻¹ * ∑ i, sign (eps i) * f (s i) : ℝ) : EReal))
    cases upper <;> dsimp <;> apply continuous_coe_real_ereal.comp <;>
      apply Continuous.const_mul <;> apply continuous_finsetSum <;>
      intro i hi <;> fun_prop
  · intro N j s t eps
    rw [hclass, hclass0]
    simp only [ghostSupremum]
    apply iSup_signedClosure_range_dense (G j) D hD
      (fun f => ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (eps i) * (f (s i) - f (t i))|) <;>
      apply ENNReal.continuous_ofReal.comp <;> apply Continuous.abs <;>
      apply Continuous.const_mul <;> apply continuous_finsetSum <;>
      intro i hi <;> fun_prop
  · intro N j
    rw [hclass]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro upper
      rw [upperFamily_range]
      constructor
      · simp only [processSup, empiricalMean]
        apply measurable_iSup_range_dense (E := EReal)
          (fun t z => if upper then G j t z else -G j t z) D hDc hD
          (fun (s : Fin N → X × ℝ) (f : X × ℝ → ℝ) =>
          (((∫ z, f z ∂P) - (N : ℝ)⁻¹ * ∑ i, f (s i) : ℝ) : EReal))
        · intro t
          cases upper <;> dsimp [processSup, empiricalMean] <;> fun_prop
        · intro s
          cases upper <;> dsimp [processSup, empiricalMean]
          · apply continuous_coe_real_ereal.comp
            simp_rw [integral_neg]
            fun_prop
          · apply continuous_coe_real_ereal.comp
            fun_prop
      · simp only [signedRademacherSupremum]
        apply measurable_iSup_range_dense (E := EReal)
          (fun t z => if upper then G j t z else -G j t z) D hDc hD
          (fun (s : (Fin N → X × ℝ) × (Fin N → Bool)) (f : X × ℝ → ℝ) =>
          (((N : ℝ)⁻¹ * ∑ i, sign (s.2 i) * f (s.1 i) : ℝ) : EReal))
        · intro t
          cases upper <;> dsimp [signedRademacherSupremum] <;> fun_prop
        · intro s
          cases upper <;> dsimp [signedRademacherSupremum] <;>
            apply continuous_coe_real_ereal.comp <;> fun_prop
    · simp only [processSup, empiricalMean]
      apply measurable_iSup_signedClosure_range_dense (E := EReal) (G j) D hDc hD
        (fun (s : Fin N → X × ℝ) (f : X × ℝ → ℝ) =>
          (((∫ z, f z ∂P) - (N : ℝ)⁻¹ * ∑ i, f (s i) : ℝ) : EReal))
      · intro t
        dsimp [processSup, empiricalMean]
        fun_prop
      · intro t
        dsimp [processSup, empiricalMean]
        fun_prop
      · intro s
        apply continuous_coe_real_ereal.comp
        fun_prop
      · intro s
        apply continuous_coe_real_ereal.comp
        simp_rw [integral_neg]
        fun_prop
    · simp only [signedSupremum]
      apply measurable_iSup_range_dense (G j) D hDc hD
        (fun (s : (Fin N → X × ℝ) × (Fin N → Bool)) (f : X × ℝ → ℝ) =>
          ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (s.2 i) * f (s.1 i)|)
      · intro t
        fun_prop
      · intro s
        apply ENNReal.continuous_ofReal.comp
        fun_prop
    · simp only [ghostSupremum]
      apply measurable_iSup_signedClosure_range_dense (G j) D hDc hD
        (fun (s : (Fin N → X × ℝ) × (Fin N → X × ℝ) × (Fin N → Bool)) (f : X × ℝ → ℝ) =>
          ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, sign (s.2.2 i) *
            (f (s.1 i) - f (s.2.1 i))|)
      all_goals intros
      all_goals first | (apply ENNReal.continuous_ofReal.comp; fun_prop) | fun_prop
    · intro upper i
      rw [upperFamily_range]
      simp only [maskedProcessSup]
      apply measurable_iSup_range_dense (E := EReal)
          (fun t z => if upper then G j t z else -G j t z) D hDc hD
        (fun (s : Fin N → X × ℝ) (f : X × ℝ → ℝ) =>
          (((N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
            ((∫ z, f z ∂P) - f (s k)) : ℝ) : EReal))
      · intro t
        cases upper <;> dsimp [maskedProcessSup] <;> fun_prop
      · intro s
        cases upper <;> dsimp [maskedProcessSup] <;>
          apply continuous_coe_real_ereal.comp
        · simp_rw [integral_neg]
          fun_prop
        · fun_prop
    · intro upper
      rw [upperFamily_range]
      simp only [oneSidedGhostSupremum]
      apply measurable_iSup_range_dense (E := EReal)
          (fun t z => if upper then G j t z else -G j t z) D hDc hD
        (fun (s : (Fin N → X × ℝ) × (Fin N → X × ℝ)) (f : X × ℝ → ℝ) =>
          (((N : ℝ)⁻¹ * ∑ i, (f (s.2 i) - f (s.1 i)) : ℝ) : EReal))
      · intro t
        cases upper <;> dsimp [oneSidedGhostSupremum] <;> fun_prop
      · intro s
        cases upper <;> dsimp [oneSidedGhostSupremum] <;>
          apply continuous_coe_real_ereal.comp <;> fun_prop

end Papers.CateLrNov22.Prior
