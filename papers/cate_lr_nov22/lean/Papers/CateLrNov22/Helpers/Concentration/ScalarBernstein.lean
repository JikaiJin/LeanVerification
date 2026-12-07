module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.Definitions

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.vector_bernstein_iid
-- @node: lem:scalar-bernstein
/-- [There is a universal positive constant such that, for any nonempty independent family of measurable, integrable, mean-zero random vectors of positive dimension with directional subexponential norms bounded by a nonnegative scale, the probability that the absolute sample mean in any fixed unit direction exceeds the constant times that scale times the sum of the square root of a positive tail parameter divided by sample size and that ratio itself is at most twice the exponential of minus the tail parameter](goal).

Martin J. Wainwright (2019), High-Dimensional Statistics, Section 2.1.3, Proposition 2.9 and equation (2.18); cite:wainwright2019high. Source: https://doi.org/10.1017/9781108627771.002 -/
lemma Results.scalarBernstein : ∃ C : ℝ, 0 < C ∧ -- @realizes C(strictly positive numerical constant preceding all vector laws dimensions and sample parameters)
    ∀ (Ω : Type) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
      (N k : ℕ) (W : Fin N → Ω → Euclid k) (A : ℝ),
      Assumptions.vectorIndependent mu W → Assumptions.vectorTails mu W A →
    ∀ (u : Euclid k), ‖u‖ = 1 → ∀ t : ℝ, 0 < t → -- @realizes u(deterministic Euclidean unit direction)
      mu {w | |(N : ℝ)⁻¹ * ∑ i, inner ℝ u (W i w)| >
        C*A*(Real.sqrt (t/N)+t/N)} ≤ ENNReal.ofReal (2*Real.exp (-t)) := by
  classical
  refine ⟨32, by norm_num, ?_⟩
  intro Ω _ mu _ N k W A hW hA u hu t ht
  obtain ⟨hN, hk, hdata, hind⟩ := hW
  obtain ⟨hAnonneg, hnorm⟩ := hA
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  by_cases hA0 : A = 0
  · have hzero : ∀ i, (fun w => inner ℝ u (W i w)) =ᵐ[mu] 0 := by
      intro i
      apply Prior.VectorBernstein.subExponential_zero_ae mu
      · exact Prior.VectorBernstein.directional_measurable W (fun j => (hdata j).1) u i
      · exact le_antisymm (by simpa [hA0] using hnorm i u hu) (by positivity)
    have hsum : (fun w => ∑ i, inner ℝ u (W i w)) =ᵐ[mu] 0 := by
      filter_upwards [ae_all_iff.mpr hzero] with w hw
      simp [hw]
    have hnull : mu {w | |(N : ℝ)⁻¹ * ∑ i, inner ℝ u (W i w)| >
        32*A*(Real.sqrt (t/N)+t/N)} = 0 := by
      apply measure_mono_null (t := {w | (∑ i, inner ℝ u (W i w)) ≠ 0})
      · intro w hw
        by_contra hz
        simp only [Set.mem_ofPred_eq, not_not] at hz
        simp [hz, hA0] at hw
      · exact (ae_iff.mp hsum)
    rw [hnull]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hAnonneg (Ne.symm hA0)
  let T : ℝ := 4*A*(Real.sqrt ((N : ℝ)*(4*t))+4*t)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hthreshold := Prior.VectorBernstein.mean_threshold (N : ℝ) A t hNr hAnonneg ht.le
  have hsubset : {w | |(N : ℝ)⁻¹ * ∑ i, inner ℝ u (W i w)| >
      32*A*(Real.sqrt (t/N)+t/N)} ⊆
      {w | T ≤ |∑ i, inner ℝ u (W i w)|} := by
    intro w hw
    change 32*A*(Real.sqrt (t/N)+t/N) <
      |(N : ℝ)⁻¹ * ∑ i, inner ℝ u (W i w)| at hw
    change T ≤ |∑ i, inner ℝ u (W i w)|
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNr)] at hw
    by_contra! hsmall
    have hmean := mul_le_mul_of_nonneg_left hsmall.le (inv_nonneg.mpr hNr.le)
    change (N : ℝ)⁻¹ * (2*T) ≤ _ at hthreshold
    have hdouble : (N : ℝ)⁻¹*T ≤ (N : ℝ)⁻¹*(2*T) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hNr.le)
    exact (not_lt_of_ge (hmean.trans (hdouble.trans hthreshold))) hw
  calc
    _ ≤ mu {w | T ≤ |∑ i, inner ℝ u (W i w)|} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (2*Real.exp (-(min (T^2/(16*(N : ℝ)*A^2)) (T/(4*A))))) :=
      Prior.VectorBernstein.scalar_direction_bernstein W mu hNpos
        (fun i => (hdata i).1) hind (fun i => (hdata i).2.1)
        (fun i => (hdata i).2.2) u A hApos (fun i => hnorm i u hu) T hT
    _ ≤ ENNReal.ofReal (2*Real.exp (-t)) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact (by linarith : t ≤ 4*t).trans
        (Prior.VectorBernstein.scalar_threshold_min (N : ℝ) A (4*t) hNr hApos (by positivity))

end
end Papers.CateLrNov22
