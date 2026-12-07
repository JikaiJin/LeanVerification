module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Toolkit.Foundations.Probability.Concentration.EmpiricalProcess
public import Mathlib.MeasureTheory.Measure.Restrict

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- If [a nonempty family of real numbers is bounded above](hyp:hu),
[its supremum after embedding into the extended reals equals the embedding
of its real supremum](goal). -/
lemma bounded_real_iSup_coe {I : Type*} [Nonempty I] (u : I → ℝ)
    (hu : BddAbove (Set.range u)) :
    (⨆ i, (u i : EReal)) = ((⨆ i, u i : ℝ) : EReal) := by
  change (⨆ i, ((u i : WithTop ℝ) : WithBot (WithTop ℝ))) = _
  rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithTop.coe_iSup _ hu]
  rfl

/-- [The supremum of any function over the image of a function class under
a fixed choice of sign equals the supremum obtained by applying that sign
to each original class member before evaluating the function](goal). -/
lemma signed_class_iSup_reindex {Z T : Type*} [SupSet T]
    (F : Set (Z → ℝ)) (positive : Bool) (u : (Z → ℝ) → T) :
    (⨆ g : {g | ∃ f ∈ F, g = fun z => if positive then f z else -f z}, u g.1) =
      ⨆ f : F, u (fun z => if positive then f.1 z else -f.1 z) := by
  change sSup _ = sSup _
  congr 1
  ext y
  constructor
  · rintro ⟨⟨g, f, hf, rfl⟩, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨⟨_, f.1, f.2, rfl⟩, rfl⟩

/-- If [each retained value has absolute value at most C](hyp:hu), [the absolute
value of their sum divided by the original sample size is at most the absolute
reciprocal of that size times the number retained times C](goal). -/
lemma masked_mean_abs_le {N : ℕ} (J : Finset (Fin N)) (u : Fin N → ℝ)
    (C : ℝ) (hu : ∀ i ∈ J, |u i| ≤ C) :
    |(N : ℝ)⁻¹ * ∑ i ∈ J, u i| ≤ |(N : ℝ)⁻¹| * (J.card*C) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    |∑ i ∈ J, u i| ≤ ∑ i ∈ J, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ J, C := Finset.sum_le_sum hu
    _ = _ := by simp

/-- If [the function class contains zero, is measurable and closed under scaling
by factors between zero and one, and has a common nonnegative almost-sure
envelope B](hyp:hclass), and [the noise is almost surely bounded in absolute
value by a nonnegative A](hyp:hnoise), [there is a measurable set of full
probability on which the noise bound and all class bounds hold simultaneously](goal). -/
lemma local_loss_process_good_set {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) :
    ∃ G : Set (X × ℝ), MeasurableSet G ∧ P Gᶜ = 0 ∧
      ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B := by
  classical
  have hcommonJoint : ∀ᵐ z ∂P, ∀ f ∈ V, |f z.1| ≤ B :=
    ae_of_ae_map measurable_fst.aemeasurable hclass.2.2.2.2
  let bad : Set (X × ℝ) := {z | ¬ (|z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)}
  have hbad : P bad = 0 := ae_iff.mp (hnoise.2.and hcommonJoint)
  obtain ⟨N, hbadN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
  refine ⟨Nᶜ, hNmeas.compl, ?_, ?_⟩
  · simpa only [compl_compl] using hNzero
  · intro z hz
    by_contra hbadz
    exact hz (hbadN hbadz)

/-- If [G is measurable](hyp:hG) and [its complement has probability zero](hyp:hnull),
[the law induced on G is a probability measure and inclusion of G into the
observation space preserves the original law](goal). -/
lemma local_loss_process_good_law {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0) :
    IsProbabilityMeasure (P.comap (Subtype.val : G → X × ℝ)) ∧
      MeasurePreserving (Subtype.val : G → X × ℝ)
        (P.comap (Subtype.val : G → X × ℝ)) P := by
  have hAE : ∀ᵐ z ∂P, z ∈ G := mem_ae_iff.mpr hnull
  have hprob : IsProbabilityMeasure (P.comap (Subtype.val : G → X × ℝ)) :=
    (MeasurableEmbedding.subtype_coe hG).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hAE)
  refine ⟨hprob, ⟨measurable_subtype_coe, ?_⟩⟩
  rw [map_comap_subtype_coe hG P, Measure.restrict_eq_self_of_ae_mem hAE]

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise), and
[both bounds hold simultaneously at every point of G](hyp:hgood).
[On G, the localized square class is measurable with values between zero and
B², and the localized noise-product class is measurable with values between
−AB and AB; the selected interval has ordered endpoints](goal). -/
lemma local_loss_process_good_bounds {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A)
    (G : Set (X × ℝ))
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B) (j : Fin 2) :
    let F := processClasses (P.map Prod.fst) V rho j.succ
    let a := if j = 0 then 0 else -A*B
    let b := if j = 0 then B^2 else A*B
    a ≤ b ∧ (∀ f : F, Measurable (fun z : G => f.1 z.1)) ∧
      ∀ (f : F) (z : G), f.1 z.1 ∈ Set.Icc a b := by
  have hAB : 0 ≤ A*B := mul_nonneg hnoise.1 hclass.1
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, ↓reduceIte]
    refine ⟨sq_nonneg B, ?_, ?_⟩
    · rintro ⟨g, f, hf, rfl⟩
      have hfmeas := hclass.2.2.1 f hf.1
      simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      fun_prop
    · rintro ⟨g, f, hf, rfl⟩ z
      simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      refine ⟨sq_nonneg _, ?_⟩
      have hb := (hgood z.1 z.2).2 f hf.1
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  · simp only [Fin.mk_one, Fin.isValue, Fin.succ_one_eq_two, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    refine ⟨by linarith, ?_, ?_⟩
    · rintro ⟨g, f, hf, rfl⟩
      have hfmeas := hclass.2.2.1 f hf.1
      simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      fun_prop
    · rintro ⟨g, f, hf, rfl⟩ z
      simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      have hb := (hgood z.1 z.2).2 f hf.1
      have ha := (hgood z.1 z.2).1
      have hprod : |z.1.2*f z.1.1| ≤ A*B := by
        rw [abs_mul]
        exact mul_le_mul ha hb (abs_nonneg _) hnoise.1
      simpa only [neg_mul, Set.mem_Icc] using abs_le.mp hprod

/-- If [rho is nonnegative](hyp:hrho), [f is measurable](hyp:hf), and
[the L2 norm of f under Q is at most rho](hyp:hbound), [the integral of f
squared under Q is at most rho squared](goal). -/
lemma integral_sq_le_of_normBound {Z : Type*} [MeasurableSpace Z]
    (Q : Measure Z) (f : Z → ℝ) (rho : ℝ) (hrho : 0 ≤ rho)
    (hf : Measurable f) (hbound : normBound Q 2 f rho) :
    (∫ z, (f z)^2 ∂Q) ≤ rho^2 := by
  have hm : MemLp f 2 Q := ⟨hf.aestronglyMeasurable, normBound_finite Q 2 f rho hbound⟩
  have hinner := real_inner_self_eq_norm_sq (hm.toLp f)
  rw [L2.inner_def, Lp.norm_toLp] at hinner
  have heq : (∫ z, (f z)^2 ∂Q) = (eLpNorm f 2 Q).toReal^2 := by
    calc
      _ = ∫ z, (hm.toLp f z)^2 ∂Q :=
        integral_congr_ae (hm.coeFn_toLp.fun_comp (fun t : ℝ => t^2)).symm
      _ = _ := by simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using hinner
  rw [heq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal hrho hbound) 2

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [G is measurable](hyp:hG), [its complement is
null](hyp:hnull), and [both envelope bounds hold everywhere on G](hyp:hgood).
[Under the induced law on G, each localized square or noise-product function,
with either sign, is square integrable with integrable square, and its second
moment and variance are at most B² rho² for squares and A² rho² for products](goal). -/
lemma local_loss_process_good_moments {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (j : Fin 2) (positive : Bool) :
    let Q := P.comap (Subtype.val : G → X × ℝ)
    let F := processClasses (P.map Prod.fst) V rho j.succ
    let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
    ∀ f : F, let g := fun z : G => if positive then f.1 z.1 else -f.1 z.1
      MemLp g 2 Q ∧ Integrable (fun z => (g z)^2) Q ∧
        (∫ z, (g z)^2 ∂Q) ≤ variance ∧
        ProbabilityTheory.variance g Q ≤ variance := by
  dsimp only
  let Q := P.comap (Subtype.val : G → X × ℝ)
  obtain ⟨hprob, hpres⟩ := local_loss_process_good_law P G hG hnull
  let : IsProbabilityMeasure Q := hprob
  have hAB := mul_nonneg hnoise.1 hclass.1
  obtain ⟨hab, hmeas, hbnd⟩ := local_loss_process_good_bounds P V A B rho hclass hnoise G hgood j
  intro f
  let g : G → ℝ := fun z => if positive then f.1 z.1 else -f.1 z.1
  have hg : Measurable g := by
    dsimp only [g]
    first | fun_prop | (split <;> first | exact hmeas f | exact (hmeas f).neg)
  have henv : ∀ z : G, |g z| ≤ B^2+A*B := by
    intro z
    have hz := hbnd f z
    dsimp only [g]
    have habs : |f.1 z.1| ≤ B^2+A*B := by
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at hz
        rw [abs_of_nonneg hz.1]
        exact hz.2.trans (le_add_of_nonneg_right hAB)
      · have ha : |f.1 z.1| ≤ A*B := by
          apply abs_le.mpr
          simpa only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, neg_mul, Set.mem_Icc] using hz
        exact ha.trans (le_add_of_nonneg_left (sq_nonneg B))
    split <;> simpa only [abs_neg] using habs
  have hmem : MemLp g 2 Q := MemLp.of_bound hg.aestronglyMeasurable
    (B^2+A*B) (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using henv z)
  have hint : Integrable (fun z => (g z)^2) Q :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hmem
  have hmoment : (∫ z, (g z)^2 ∂Q) ≤
      (if j = 0 then B^2*rho^2 else A^2*rho^2) := by
    obtain ⟨u, hu, hfu⟩ := f.2
    have huMeas : Measurable u := hclass.2.2.1 u hu.1
    have hp : MeasurePreserving (fun z : G => z.1.1) Q (P.map Prod.fst) :=
      (show MeasurePreserving Prod.fst P (P.map Prod.fst) from ⟨measurable_fst, rfl⟩).comp hpres
    have huLift : Measurable (fun z : G => u z.1.1) := by fun_prop
    have huBound : normBound Q 2 (fun z : G => u z.1.1) rho := by
      unfold normBound
      rw [show (fun z : G => u z.1.1) = u ∘ (fun z : G => z.1.1) from rfl,
        eLpNorm_comp_measurePreserving huMeas.aestronglyMeasurable hp]
      exact hu.2
    have huMem : MemLp (fun z : G => u z.1.1) 2 Q :=
      ⟨huLift.aestronglyMeasurable, normBound_finite Q 2 _ rho huBound⟩
    have huInt := (memLp_two_iff_integrable_sq huLift.aestronglyMeasurable).mp huMem
    have huMoment := integral_sq_le_of_normBound Q _ rho hrho.le huLift huBound
    have hgSquare (z : G) : (g z)^2 = (f.1 z.1)^2 := by
      dsimp only [g]
      split <;> simp only [neg_sq]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      calc
        _ ≤ ∫ z : G, B^2*(u z.1.1)^2 ∂Q := by
          apply integral_mono_ae hint (huInt.const_mul _)
          apply Filter.Eventually.of_forall
          intro z
          dsimp only
          rw [hgSquare, hfu]
          change ((u z.1.1)^2)^2 ≤ B^2*(u z.1.1)^2
          have hz := (hgood z.1 z.2).2 u hu.1
          have hs : (u z.1.1)^2 ≤ B^2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hs (sq_nonneg (u z.1.1))
        _ = B^2 * ∫ z : G, (u z.1.1)^2 ∂Q := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left huMoment (sq_nonneg B)
    · calc
        _ ≤ ∫ z : G, A^2*(u z.1.1)^2 ∂Q := by
          apply integral_mono_ae hint (huInt.const_mul _)
          apply Filter.Eventually.of_forall
          intro z
          dsimp only
          rw [hgSquare, hfu]
          change (z.1.2*u z.1.1)^2 ≤ A^2*(u z.1.1)^2
          rw [mul_pow]
          have hz := (hgood z.1 z.2).1
          have hs : z.1.2^2 ≤ A^2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
          exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = A^2 * ∫ z : G, (u z.1.1)^2 ∂Q := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left huMoment (sq_nonneg A)
  refine ⟨hmem, hint, hmoment, ?_⟩
  exact (ProbabilityTheory.variance_le_expectation_sq hg.aestronglyMeasurable).trans hmoment

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise), and
[both bounds hold simultaneously on G](hyp:hgood). [Every localized original,
square or noise-product function has absolute value at most B + B² + AB
at every point of G](goal). -/
lemma local_loss_process_good_envelope {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A)
    (G : Set (X × ℝ))
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (j : Fin 3) (f : processClasses (P.map Prod.fst) V rho j) (z : G) :
    |f.1 z.1| ≤ B+B^2+A*B := by
  obtain ⟨u, hu, hfu⟩ := f.2
  have hb := (hgood z.1 z.2).2 u hu.1
  have hs : (u z.1.1)^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hp : |z.1.2*u z.1.1| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul (hgood z.1 z.2).1 hb (abs_nonneg _) hnoise.1
  rw [hfu]
  split_ifs
  · exact hb.trans (by nlinarith [hclass.1, mul_nonneg hnoise.1 hclass.1])
  · rw [abs_pow, sq_abs]
    exact hs.trans (by nlinarith [hclass.1, mul_nonneg hnoise.1 hclass.1])
  · exact hp.trans (by nlinarith [hclass.1, sq_nonneg B])

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [G is measurable](hyp:hG), [its complement is
null](hyp:hnull), [both bounds hold everywhere on G](hyp:hgood), and
[the sample size is at least one](hyp:hN). [For any of the three localized
classes and either sign, the masked centered, full centered and one-sided ghost
suprema on samples in G equal the corresponding real suprema under the
induced law, embedded into the extended reals](goal). -/
lemma local_loss_process_good_suprema {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (N : ℕ) (hN : 1 ≤ N) (j : Fin 3) (positive : Bool) :
    let Q := P.comap (Subtype.val : G → X × ℝ)
    let F := {g | ∃ f ∈ processClasses (P.map Prod.fst) V rho j,
      g = fun z => if positive then f z else -f z}
    let restricted := fun (f : F) (z : G) => f.1 z.1
    (∀ (s : Fin N → G) (J : Finset (Fin N)),
      maskedProcessSup P F J (fun i => (s i).1) =
        (Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum
          Q restricted N false J s : EReal)) ∧
    (∀ s : Fin N → G,
      processSup P F (fun i => (s i).1) =
        (Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
          Q restricted N false s : EReal)) ∧
    (∀ s t : Fin N → G,
      oneSidedGhostSupremum F (fun i => (s i).1) (fun i => (t i).1) =
        (Toolkit.Foundations.Probability.Concentration.ghostSupremum
          restricted N (s,t) : EReal)) := by
  dsimp only
  let Q := P.comap (Subtype.val : G → X × ℝ)
  let F := {g | ∃ f ∈ processClasses (P.map Prod.fst) V rho j,
    g = fun z => if positive then f z else -f z}
  obtain ⟨hprob, hpres⟩ := local_loss_process_good_law P G hG hnull
  let : IsProbabilityMeasure Q := hprob
  have hz := processClasses_zero (P.map Prod.fst) V B rho hclass hrho.le j
  let : Nonempty F := ⟨⟨fun _ => 0, fun _ => 0, hz, by cases positive <;> simp⟩⟩
  let C := B+B^2+A*B
  have hbound (f : F) (z : G) : |f.1 z.1| ≤ C := by
    obtain ⟨u, hu, hfu⟩ := f.2
    have hvbound : |u z.1| ≤ C :=
      local_loss_process_good_envelope P V A B rho hclass hnoise G hgood j ⟨u, hu⟩ z
    rw [hfu]
    cases positive <;> simpa only [Bool.false_eq_true, ite_false, ite_true, abs_neg] using hvbound
  have hi (f : F) : (∫ z : G, f.1 z.1 ∂Q) = ∫ z, f.1 z ∂P :=
    hpres.integral_comp (MeasurableEmbedding.subtype_coe hG) f.1
  have hpop (f : F) : |∫ z : G, f.1 z.1 ∂Q| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := Q)
      (Filter.Eventually.of_forall fun z : G => show ‖f.1 z.1‖ ≤ C from hbound f z)
    simpa [Real.norm_eq_abs, Measure.real] using h
  have hmasked (s : Fin N → G) (J : Finset (Fin N)) :
      maskedProcessSup P F J (fun i => (s i).1) =
        ((⨆ f : F, -((N : ℝ)⁻¹ * ∑ i ∈ J,
          (f.1 (s i).1 - ∫ z : G, f.1 z.1 ∂Q)) : ℝ) : EReal) := by
    have hb : BddAbove (Set.range (fun f : F => -((N : ℝ)⁻¹ * ∑ i ∈ J,
        (f.1 (s i).1 - ∫ z : G, f.1 z.1 ∂Q)))) := by
      refine ⟨|(N : ℝ)⁻¹| *(J.card*(C+C)), ?_⟩
      rintro _ ⟨f, rfl⟩
      apply (neg_le_abs _).trans
      apply masked_mean_abs_le
      intro i _
      exact (abs_sub _ _).trans (add_le_add (hbound f _) (hpop f))
    rw [← bounded_real_iSup_coe _ hb]
    unfold maskedProcessSup
    apply iSup_congr
    intro f
    congr 1
    simp_rw [hi]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 2
    funext i
    ring
  refine ⟨hmasked, ?_, ?_⟩
  · intro s
    rw [← Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum_univ
      Q (fun (f : F) (z : G) => f.1 z.1) (by omega : 0 < N) false s]
    change processSup P F (fun i => (s i).1) =
      ((⨆ f : F, -((N : ℝ)⁻¹ * ∑ i,
        (f.1 (s i).1 - ∫ z : G, f.1 z.1 ∂Q)) : ℝ) : EReal)
    rw [← hmasked s Finset.univ]
    unfold processSup maskedProcessSup
    apply iSup_congr
    intro f
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, empiricalMean]
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  · intro s t
    unfold oneSidedGhostSupremum Toolkit.Foundations.Probability.Concentration.ghostSupremum
    apply bounded_real_iSup_coe
    refine ⟨|(N : ℝ)⁻¹| *((Finset.univ : Finset (Fin N)).card*(C+C)), ?_⟩
    rintro _ ⟨f, rfl⟩
    apply (le_abs_self _).trans
    apply masked_mean_abs_le
    intro i _
    exact (abs_sub _ _).trans (add_le_add (hbound f _) (hbound f _))

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [G is measurable](hyp:hG), [its complement is
null](hyp:hnull), [both bounds hold everywhere on G](hyp:hgood),
[the sample size is at least one](hyp:hN), and [the original full, masked,
signed and ghost suprema satisfy the canonical measurability assumptions](hyp:hcanonical).
[Each localized class restricted to G satisfies canonical measurability of
its real empirical, masked, sign and ghost suprema under the induced law,
in either selected direction](goal). -/
lemma local_loss_process_good_canonical {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N)
    (j : Fin 3) (upper : Bool) :
    Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable
      (P.comap (Subtype.val : G → X × ℝ))
      (fun (f : processClasses (P.map Prod.fst) V rho j) (z : G) => f.1 z.1)
      N upper := by
  classical
  let Q := P.comap (Subtype.val : G → X × ℝ)
  let F := processClasses (P.map Prod.fst) V rho j
  let R := fun (f : F) (z : G) => f.1 z.1
  let inc := fun (s : Fin N → G) i => (s i).1
  have hinc : Measurable inc := by fun_prop
  have hpair : Measurable (fun st : (Fin N → G) × (Fin N → G) =>
      (inc st.1, inc st.2)) := by fun_prop
  have hid : {g | ∃ f ∈ F, g = fun z => if true then f z else -f z} = F := by
    ext g
    simp
  dsimp only [F] at hid
  have hmask (positive : Bool) (J : Finset (Fin N)) (s : Fin N → G) :
      Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum Q
        (fun (f : {g | ∃ f ∈ F, g = fun z => if positive then f z else -f z}) (z : G) => f.1 z.1)
        N false J s =
      Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum Q R N (!positive) J s := by
    unfold Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum
    rw [signed_class_iSup_reindex F positive
      (fun f => if false then (N : ℝ)⁻¹ * ∑ i ∈ J, (f (s i).1 - ∫ z : G, f z.1 ∂Q)
        else -((N : ℝ)⁻¹ * ∑ i ∈ J, (f (s i).1 - ∫ z : G, f z.1 ∂Q)))]
    cases positive <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, integral_neg, R]
    congr 1
    funext f
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hfull (s : Fin N → G) :
      processSup P {g | ∃ f ∈ F, g = fun z => if !upper then f z else -f z} (inc s) =
        (Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum Q R N upper Finset.univ s : EReal) := by
    rw [(local_loss_process_good_suprema P V A B rho hclass hnoise hrho G hG hnull hgood N hN j (!upper)).2.1]
    rw [← Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum_univ Q
      (fun (f : {g | ∃ f ∈ F, g = fun z => if !upper then f z else -f z}) (z : G) => f.1 z.1)
      (by omega : 0 < N) false s, hmask]
    simp
  have hleave (i : Fin N) (s : Fin N → G) :
      maskedProcessSup P {g | ∃ f ∈ F, g = fun z => if !upper then f z else -f z}
        (Finset.univ.erase i) (inc s) =
        (Toolkit.Foundations.Probability.Concentration.maskedEmpiricalSupremum Q R N upper (Finset.univ.erase i) s : EReal) := by
    rw [(local_loss_process_good_suprema P V A B rho hclass hnoise hrho G hG hnull hgood N hN j (!upper)).1]
    rw [hmask]
    simp
  have hghost (s t : Fin N → G) : oneSidedGhostSupremum F (inc s) (inc t) =
      (Toolkit.Foundations.Probability.Concentration.ghostSupremum R N (s,t) : EReal) := by
    have h := (local_loss_process_good_suprema P V A B rho hclass hnoise hrho G hG hnull hgood N hN j true).2.2 s t
    rw [hid] at h
    exact h
  dsimp only [F] at hfull hleave hghost
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hm := (((hcanonical j).1 (!upper)).1.comp hinc).ereal_toReal
    simpa only [Function.comp_def, hfull, EReal.toReal_coe] using hm
  · intro i
    have hm := (((hcanonical j).2.2.2.2.1 (!upper) i).comp hinc).ereal_toReal
    simpa only [Function.comp_def, hleave, EReal.toReal_coe] using hm
  · intro sigma
    let eps : Fin N → Bool := fun i => decide ((sigma i : ℤ) = 1)
    have hsign (i : Fin N) : sign (eps i) = (sigma i : ℝ) := by
      have hi := (sigma i).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi <;> simp [eps, sign, hi]
    have hz := processClasses_zero (P.map Prod.fst) V B rho hclass hrho.le j
    let : Nonempty F := ⟨⟨fun _ => 0, hz⟩⟩
    have hbound := local_loss_process_good_envelope P V A B rho hclass hnoise G hgood j
    have heq (s : Fin N → G) : signedRademacherSupremum F (inc s) eps =
        (Toolkit.Foundations.Probability.Concentration.rademacherSupremum R N s sigma : EReal) := by
      unfold signedRademacherSupremum Toolkit.Foundations.Probability.Concentration.rademacherSupremum
      simp_rw [hsign]
      apply bounded_real_iSup_coe
      refine ⟨|(N : ℝ)⁻¹| *((Finset.univ : Finset (Fin N)).card*(B+B^2+A*B)), ?_⟩
      rintro _ ⟨f, rfl⟩
      apply (le_abs_self _).trans
      apply masked_mean_abs_le
      intro i _
      simpa only [abs_mul, Signs.apply_abs', one_mul] using hbound f (s i)
    have hm : Measurable (fun s : Fin N → X × ℝ => signedRademacherSupremum F s eps) := by
      have h := ((hcanonical j).1 true).2
      have hm := h.comp (measurable_id.prodMk (measurable_const (a := eps)))
      rw [hid] at hm
      exact hm
    have hm' := (hm.comp hinc).ereal_toReal
    simpa only [Function.comp_def, heq, EReal.toReal_coe] using hm'
  · have hm := (((hcanonical j).2.2.2.2.2 true).comp hpair).ereal_toReal
    rw [hid] at hm
    simpa only [Function.comp_def, hghost, EReal.toReal_coe] using hm

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [G is measurable](hyp:hG), [its complement is
null](hyp:hnull), [both bounds hold everywhere on G](hyp:hgood),
[the sample size is at least one](hyp:hN), and [the original full, masked,
signed and ghost suprema satisfy the canonical measurability assumptions](hyp:hcanonical).
[For each localized original, square or noise-product class, the expected
Rademacher supremum without absolute values under the law on G equals the
signed Rademacher average under the original observation law](goal). -/
lemma local_loss_process_good_rademacher {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N)
    (j : Fin 3) :
    let Q := P.comap (Subtype.val : G → X × ℝ)
    let F := processClasses (P.map Prod.fst) V rho j
    (∫ s, empiricalRademacherComplexity_without_abs N
      (fun (f : F) (z : G) => f.1 z.1) s ∂sampleLaw Q N) =
        signedRademacherAverage P N F := by
  classical
  let Q := P.comap (Subtype.val : G → X × ℝ)
  let F := processClasses (P.map Prod.fst) V rho j
  let inc := fun (s : Fin N → G) i => (s i).1
  have hinc : Measurable inc := by fun_prop
  have hpres : MeasurePreserving inc (sampleLaw Q N) (sampleLaw P N) :=
    measurePreserving_pi (fun _ => Q) (fun _ => P)
      (fun _ => (local_loss_process_good_law P G hG hnull).2)
  let e : (Fin N → Bool) ≃ Signs N :=
    Equiv.piCongrRight (fun _ =>
      { toFun := fun b => ⟨if b then 1 else -1, by cases b <;> simp⟩
        invFun := fun a => decide (a.1 = 1)
        left_inv := by intro b; cases b <;> decide
        right_inv := by
          intro a
          apply Subtype.ext
          have ha := a.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha | ha <;> simp [ha] })
  have hsign (eps : Fin N → Bool) (i : Fin N) :
      (e eps i : ℝ) = sign (eps i) := by
    change ((if eps i then 1 else -1 : ℤ) : ℝ) = _
    cases eps i <;> norm_num [sign]
  have hz := processClasses_zero (P.map Prod.fst) V B rho hclass hrho.le j
  let : Nonempty F := ⟨⟨fun _ => 0, hz⟩⟩
  have hbound := local_loss_process_good_envelope P V A B rho hclass hnoise G hgood j
  have hsup (s : Fin N → G) (eps : Fin N → Bool) :
      (signedRademacherSupremum F (inc s) eps).toReal =
        Toolkit.Foundations.Probability.Concentration.rademacherSupremum
          (fun (f : F) (z : G) => f.1 z.1) N s (e eps) := by
    have heq : signedRademacherSupremum F (inc s) eps =
        (Toolkit.Foundations.Probability.Concentration.rademacherSupremum
          (fun (f : F) (z : G) => f.1 z.1) N s (e eps) : EReal) := by
      unfold signedRademacherSupremum Toolkit.Foundations.Probability.Concentration.rademacherSupremum
      simp_rw [hsign]
      apply bounded_real_iSup_coe
      refine ⟨|(N : ℝ)⁻¹| *((Finset.univ : Finset (Fin N)).card*(B+B^2+A*B)), ?_⟩
      rintro _ ⟨f, rfl⟩
      apply (le_abs_self _).trans
      apply masked_mean_abs_le
      intro i _
      simpa only [abs_mul, ← hsign eps i, Signs.apply_abs', one_mul] using hbound f (s i)
    rw [heq, EReal.toReal_coe]
  let rad := fun s : Fin N → X × ℝ => (2 : ℝ)^(-(N : ℤ)) *
    ∑ eps : Fin N → Bool, (signedRademacherSupremum F s eps).toReal
  have hid : {g | ∃ f ∈ F, g = fun z => if true then f z else -f z} = F := by
    ext g
    simp
  have hmeas : Measurable rad := by
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro eps _
    have hm := ((hcanonical j).1 true).2.comp
      (measurable_id.prodMk (measurable_const (a := eps)))
    rw [hid] at hm
    exact hm.ereal_toReal
  have hpoint (s : Fin N → G) :
      empiricalRademacherComplexity_without_abs N
        (fun (f : F) (z : G) => f.1 z.1) s = rad (inc s) := by
    dsimp only [rad]
    simp_rw [hsup]
    unfold empiricalRademacherComplexity_without_abs
    rw [Signs.card]
    simp only [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
    congr 1
    exact (e.sum_comp (fun sigma =>
      Toolkit.Foundations.Probability.Concentration.rademacherSupremum
        (fun (f : F) (z : G) => f.1 z.1) N s sigma)).symm
  change (∫ s, empiricalRademacherComplexity_without_abs N
    (fun (f : F) (z : G) => f.1 z.1) s ∂sampleLaw Q N) = ∫ s, rad s ∂sampleLaw P N
  simp_rw [hpoint]
  rw [← hpres.map_eq]
  exact (integral_map hinc.aemeasurable hmeas.aestronglyMeasurable).symm

end
end Papers.CateLrNov22.Prior
