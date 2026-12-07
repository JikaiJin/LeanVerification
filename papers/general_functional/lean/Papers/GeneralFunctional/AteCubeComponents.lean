module
public import Papers.GeneralFunctional.Helpers.ATEPartitions
public import Papers.GeneralFunctional.T19
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Papers.GeneralFunctional.AteCubeComponents

/-- [Restricted Lebesgue measure on the unit interval has total mass one](goal). -/
lemma unit_interval_probability : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  constructor
  simp

/-- [Embedding the cube into the coordinate product preserves its actual reference measure](goal). -/
lemma reference_embedding (K : ℕ) :
    MeasurePreserving (Subtype.val : AteCube K → Fin K → ℝ) (ateCubeReference K)
      (Measure.pi (fun _ : Fin K => volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := unit_interval_probability
  let μ : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K => volume.restrict (Set.Icc (0 : ℝ) 1))
  have hmeas : MeasurableSet {x : Fin K → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    have heq : {x : Fin K → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
        ⋂ i : Fin K, {x : Fin K → ℝ | x i ∈ Set.Icc (0 : ℝ) 1} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)
  have hsupport : ∀ᵐ x ∂μ, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin K => volume.restrict (Set.Icc (0 : ℝ) 1)) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  refine ⟨measurable_subtype_coe, ?_⟩
  change (μ.comap (Subtype.val : AteCube K → Fin K → ℝ)).map Subtype.val = μ
  have hmap : (μ.comap (Subtype.val : AteCube K → Fin K → ℝ)).map Subtype.val =
      μ.restrict {x : Fin K → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    map_comap_subtype_coe hmeas μ
  exact hmap.trans (Measure.restrict_eq_self_of_ae_mem hsupport)

/-- [The defined cube reference is a probability measure, including the zero-coordinate product](goal). -/
lemma reference_probability (K : ℕ) : IsProbabilityMeasure (ateCubeReference K) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := unit_interval_probability
  constructor
  have h := congrArg (fun ν : Measure (Fin K → ℝ) => ν Set.univ) (reference_embedding K).map_eq
  simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, measure_univ] using h

/-- With [the equality `↑PX = ateCubeReference K`](hyp:hU), [Each coordinate of the actual uniform cube law has the restricted uniform interval law](goal). -/
lemma coordinate_preserving (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K) (i : Fin K) :
    MeasurePreserving (fun x : AteCube K => x.val i) (PX : Measure (AteCube K))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := unit_interval_probability
  rw [hU]
  exact (measurePreserving_eval (fun _ : Fin K => volume.restrict (Set.Icc (0 : ℝ) 1)) i).comp
    (reference_embedding K)

/-- Assume [the equality `↑PX = ateCubeReference K`](hyp:hU); [nonvanishing `p ≠ 0`](hyp:hp). Then [A nonzero coordinate polynomial vanishes on a null set under the actual cube law](goal).

In notation: `↑PX {x | Polynomial.eval (↑x i) p = 0} = 0`. -/
lemma polynomial_coordinate_zero (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K) (i : Fin K)
    (p : Polynomial ℝ) (hp : p ≠ 0) :
    (PX : Measure (AteCube K)) {x | p.eval (x.val i) = 0} = 0 := by
  have hf : Set.Finite {t : ℝ | p.eval t = 0} := Polynomial.finite_setOfPred_isRoot hp
  have h := (coordinate_preserving K PX hU i).measure_preimage hf.measurableSet.nullMeasurableSet
  exact h.trans (hf.measure_zero _)

/-- Assume [the identity `(PX : Measure (AteCube K)) = ateCubeReference K`](hyp:hU). Then [Three bounded coordinate monomials supply the nondegenerate family needed for two balancing weights](goal).

The conclusion in notation is `∃ f, Assumptions.HamSandwichFunctionFamily (↑PX) 2 f`. -/
lemma polynomial_family (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K) (i : Fin K) :
    ∃ f : Fin 3 → AteCube K → ℝ,
      Assumptions.HamSandwichFunctionFamily (PX : Measure (AteCube K)) 2 f := by
  classical
  let f : Fin 3 → AteCube K → ℝ := fun j x => (x.val i) ^ j.val
  refine ⟨f, ?_, ?_⟩
  · intro j
    refine ⟨((measurable_pi_apply i).comp measurable_subtype_coe).pow_const j.val, 1, ?_⟩
    intro x
    change |(x.val i) ^ j.val| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (x.property i).1 _)]
    exact pow_le_one₀ (x.property i).1 (x.property i).2
  · intro a ha
    let p : Polynomial ℝ := Polynomial.C (a 0) + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2) * Polynomial.X ^ 2
    have hp : p ≠ 0 := by
      intro h
      have h₀ := congrArg (fun q : Polynomial ℝ => q.coeff 0) h
      have h₁ := congrArg (fun q : Polynomial ℝ => q.coeff 1) h
      have h₂ := congrArg (fun q : Polynomial ℝ => q.coeff 2) h
      simp [p] at h₀ h₁ h₂
      apply ha
      funext j
      fin_cases j
      · simpa using h₀
      · simpa using h₁
      · simpa using h₂
    have heval (x : AteCube K) : p.eval (x.val i) = ∑ j : Fin 3, a j * f j x := by
      simp [p, f, Fin.sum_univ_succ]
      ring
    have hset : {x : AteCube K | ∑ j : Fin 3, a j * f j x = 0} =
        {x : AteCube K | p.eval (x.val i) = 0} := by
      ext x
      change (∑ j : Fin 3, a j * f j x = 0) ↔ p.eval (x.val i) = 0
      rw [heval x]
    rw [hset]
    exact polynomial_coordinate_zero K PX hU i p hp

/-- With [strict positivity of `K`](hyp:hK); [the equality `↑PX = ateCubeReference K`](hyp:hU); [measurability of `mhat`](hyp:hm); [for every `(x : AteCube K)`, nonnegativity of `mhat x` and the bound `mhat x ≤ 1`](hyp:hrange); [strict positivity of `r`](hyp:hr), [The actual cube law admits paired cells balancing the constant and propensity weights](goal). -/
lemma selected_partition_exists (K : ℕ) (hK : 0 < K) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure (AteCube K)) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (hm : Measurable mhat)
    (hrange : ∀ x, 0 ≤ mhat x ∧ mhat x ≤ 1) (r : ℕ) (hr : 0 < r) :
    ∃ B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K),
      Definitions.IsPairedPartition B ∧ Assumptions.AteSelectedPartition (PX : Measure (AteCube K)) mhat r B := by
  classical
  obtain ⟨f, hf⟩ := polynomial_family K PX hU ⟨0, hK⟩
  let w : Fin 2 → AteCube K → ℝ := ![fun _ => 1, fun x => 2 * mhat x - 1]
  have hw : Assumptions.HamSandwichIntegrableWeights (PX : Measure (AteCube K)) 2 w := by
    intro j
    fin_cases j
    · exact integrable_const 1
    · apply (integrable_const (1 : ℝ)).mono'
        ((measurable_const.mul hm).sub measurable_const).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        change |2 * mhat x - 1| ≤ 1
        exact abs_le.mpr ⟨by linarith [(hrange x).1], by linarith [(hrange x).2]⟩
  obtain ⟨B₀, hmB, hdB, hcB, hbB⟩ := CorHamSandwichImplication
    (PX : Measure (AteCube K)) 2 f w hf hw r hr
  have hpow : 2 * 2 ^ (r - 1) = 2 ^ r := by
    rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)]
  have hcard : Fintype.card (Fin (2 ^ (r - 1)) × Bool) = Fintype.card (Fin (2 ^ r)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] using hpow
  let e := Fintype.equivOfCardEq hcard
  let B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K) := fun u => B₀ (e u)
  have hB : Definitions.IsPairedPartition B := by
    refine ⟨fun u => hmB (e u), fun u v huv => hdB (e u) (e v) (fun h => huv (e.injective h)), ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ j, B₀ j := by rw [hcB]; trivial
    obtain ⟨j, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨e.symm j, by simpa only [B, Equiv.apply_symm_apply] using hx⟩
  refine ⟨B, hB, hr, inferInstance, hB, ?_⟩
  intro weight hweight
  have hzero := hbB
  rcases hweight with hweight | hweight
  · subst weight
    refine ⟨integrable_const 1, ?_⟩
    intro u
    simpa only [B, w, Matrix.cons_val_zero, one_div, hpow] using hzero (e u) 0
  · have heq : weight = fun x => 2 * mhat x - 1 := Set.mem_singleton_iff.mp hweight
    subst weight
    refine ⟨hw 1, ?_⟩
    intro u
    simpa only [B, w, Matrix.cons_val_one, Matrix.cons_val_zero, one_div, hpow] using hzero (e u) 1

/-- Assume [`n` is positive](hyp:hn); [`c` is positive](hyp:hc); [`δ` is positive](hyp:hδ). Then [A positive power-of-two exponent meets the original finite partition-size condition](goal). -/
lemma partition_size_exists (n : ℕ) (hn : 0 < n) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ := by
  let bound : ℝ := max (n : ℝ) (2 * (Real.exp (2 * c⁻¹ ^ 2) / 2) * (n : ℝ) ^ 2 / (c ^ 4 * δ))
  have hgrowth : Filter.Tendsto (fun r : ℕ => (2 : ℝ) ^ r) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbound : ∀ᶠ r : ℕ in Filter.atTop, bound ≤ (2 : ℝ) ^ r :=
    hgrowth.eventually (Filter.eventually_ge_atTop bound)
  obtain ⟨r, hr, hpow⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and hbound).exists
  refine ⟨r, hr, hδ, hc, hn, ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow

end Papers.GeneralFunctional.AteCubeComponents
