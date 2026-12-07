module
public import Causalean.Stat.Minimax.SharpHellinger
public import Papers.GeneralFunctional.HellingerMomentComponents
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HellingerDensityBridge
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assume [`r` is nonnegative](hyp:hr). Then [The normalized square-root expression equals `(1 - sqrt r) ^ 2`](goal). -/
lemma normalized_sqrt_identity (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) * (Real.sqrt (1 / (1 + r)) - Real.sqrt (r / (1 + r))) ^ 2 =
      (1 - Real.sqrt r) ^ 2 := by
  have hd : 0 < 1 + r := by positivity
  rw [Real.sqrt_div zero_le_one, Real.sqrt_div hr, Real.sqrt_one,
    ← sub_div, div_pow, Real.sq_sqrt hd.le]
  field_simp [ne_of_gt hd]

/-- Assume [measurability of `r`](hyp:hr), and [the quantified bounds and implications `∀ x, 0 ≤ r x`](hyp:hr0), and [the identity `(Q : Measure Ω) = (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x))`](hyp:hQ). Then [The canonical measure Hellinger discrepancy agrees with the likelihood
integral under the baseline probability measure](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure ↑P ↑Q = Causalean.Stat.hellingerSqDensity (↑P) (fun x => 1) r`. -/
theorem hellinger_measure_eq_likelihood_density
    (P Q : ProbabilityMeasure Ω) (r : Ω → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x)
    (hQ : (Q : Measure Ω) = (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x))) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure Ω) (Q : Measure Ω) =
      Causalean.Stat.hellingerSqDensity (P : Measure Ω) (fun _ => 1) r := by
  let g : Ω → ℝ≥0∞ := fun x => 1 + ENNReal.ofReal (r x)
  let M : Measure Ω := (P : Measure Ω) + (Q : Measure Ω)
  have hg : Measurable g := measurable_const.add hr.ennreal_ofReal
  have hg0 (x : Ω) : g x ≠ 0 := by simp [g]
  have hgtop (x : Ω) : g x < ∞ := by simp [g]
  have hgreal (x : Ω) : (g x).toReal = 1 + r x := by
    simp [g, ENNReal.toReal_add, hr0 x]
  have hM : M = (P : Measure Ω).withDensity g := by
    dsimp [M, g]
    rw [hQ]
    change (P : Measure Ω) + (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x)) =
      (P : Measure Ω).withDensity ((1 : Ω → ℝ≥0∞) + (fun x => ENNReal.ofReal (r x)))
    rw [withDensity_add_left measurable_one, withDensity_one]
  have hac : M ≪ (P : Measure Ω) := by
    rw [hM]
    exact withDensity_absolutelyContinuous _ _
  have hRP : (P : Measure Ω).rnDeriv M =ᵐ[(P : Measure Ω)] fun x => (g x)⁻¹ := by
    have hd := Measure.rnDeriv_withDensity_right (P : Measure Ω) (P : Measure Ω)
      hg.aemeasurable (Filter.Eventually.of_forall hg0)
      (Filter.Eventually.of_forall fun x => ne_of_lt (hgtop x))
    filter_upwards [hd, (P : Measure Ω).rnDeriv_self] with x hx hs
    rw [hM, hx, hs, mul_one]
  have hRQP : (Q : Measure Ω).rnDeriv (P : Measure Ω) =ᵐ[(P : Measure Ω)]
      fun x => ENNReal.ofReal (r x) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hr.ennreal_ofReal
  have hRQ : (Q : Measure Ω).rnDeriv M =ᵐ[(P : Measure Ω)]
      fun x => (g x)⁻¹ * ENNReal.ofReal (r x) := by
    have hd := Measure.rnDeriv_withDensity_right (Q : Measure Ω) (P : Measure Ω)
      hg.aemeasurable (Filter.Eventually.of_forall hg0)
      (Filter.Eventually.of_forall fun x => ne_of_lt (hgtop x))
    filter_upwards [hd, hRQP] with x hx hs
    rw [hM, hx, hs]
  let f : Ω → ℝ := fun x =>
    (Real.sqrt (1 / (1 + r x)) - Real.sqrt (r x / (1 + r x))) ^ 2
  unfold Causalean.Stat.Minimax.hellingerSqMeasure Causalean.Stat.hellingerSqDensity
  change (∫ x, (Real.sqrt (((P : Measure Ω).rnDeriv M x).toReal) -
    Real.sqrt (((Q : Measure Ω).rnDeriv M x).toReal)) ^ 2 ∂M) =
      ∫ x, (Real.sqrt (1 : ℝ) - Real.sqrt (r x)) ^ 2 ∂(P : Measure Ω)
  calc
    _ = ∫ x, f x ∂M := by
      apply integral_congr_ae
      filter_upwards [hac.ae_le hRP, hac.ae_le hRQ] with x hx hy
      rw [hx, hy]
      dsimp [f]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, hgreal,
        ENNReal.toReal_ofReal (hr0 x), div_eq_mul_inv, one_mul, mul_comm]
    _ = ∫ x, (g x).toReal * f x ∂(P : Measure Ω) := by
      rw [hM, integral_withDensity_eq_integral_toReal_smul hg
        (Filter.Eventually.of_forall hgtop)]
      simp only [smul_eq_mul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [hgreal]
        simpa only [f, Real.sqrt_one] using normalized_sqrt_identity (r x) (hr0 x)

/-- With [measurability of `r`](hyp:hr); [for every `(x : Ω)`, nonnegativity of `r x`](hyp:hr0); [absolute integrability of `r` under `↑P`](hyp:hi); [absolute integrability of `(fun x => r x ^ 2)` under `↑P`](hyp:hi2); [the equality `∫ (x : Ω), r x ∂↑P = 1`](hyp:hmean); [the equality `↑Q = (↑P).withDensity fun x => ENNReal.ofReal (r x)`](hyp:hQ); [the bound `∫ (x : Ω), r x ^ 2 ∂↑P ≤ Real.exp B`](hyp:hsecond), [A normalized likelihood second-moment bound controls the canonical
measure discrepancy, with the unhalved Hellinger convention](goal). -/
theorem hellinger_measure_le_of_second_moment_exp
    (P Q : ProbabilityMeasure Ω) (r : Ω → ℝ) (hr : Measurable r)
    (hr0 : ∀ x, 0 ≤ r x)
    (hi : Integrable r (P : Measure Ω))
    (hi2 : Integrable (fun x => r x ^ 2) (P : Measure Ω))
    (hmean : (∫ x, r x ∂(P : Measure Ω)) = 1)
    (hQ : (Q : Measure Ω) = (P : Measure Ω).withDensity (fun x => ENNReal.ofReal (r x)))
    (B : ℝ) (hsecond : (∫ x, r x ^ 2 ∂(P : Measure Ω)) ≤ Real.exp B) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure Ω) (Q : Measure Ω) ≤ B := by
  rw [hellinger_measure_eq_likelihood_density P Q r hr hr0 hQ]
  exact HellingerMomentComponents.hellinger_density_le_of_second_moment_exp
    P r hr hr0 hi hi2 hmean B hsecond

end Papers.GeneralFunctional.HellingerDensityBridge
