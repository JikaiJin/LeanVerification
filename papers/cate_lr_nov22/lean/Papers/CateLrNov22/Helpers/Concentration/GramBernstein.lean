module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.LinearWhitening
public import Papers.CateLrNov22.Prior.Helpers.CitedBernstein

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

-- PRIOR: Papers.CateLrNov22.Prior.lr_blp_bernstein
-- @node: lem:blp-bernstein
/-- [There is a universal positive constant such that, for any measurable feature map with a positive-definite population moment matrix, the assumed sub-Gaussian tails and Orlicz identity, any unit direction, any positive tail parameter, and any positive independent sample size, with probability at least one minus twice the exponential of minus the tail parameter, the absolute directional whitened Gram deviation equals the absolute sample mean of squared directional whitened features minus one and is at most the constant times the squared tail bound times the sum of the square root of the tail parameter divided by sample size and that ratio itself](goal).

Martin J. Wainwright (2019), High-Dimensional Statistics, Section 2.1.3, Proposition 2.9 and equation (2.18); cite:wainwright2019high. Source: https://doi.org/10.1017/9781108627771.002 -/
lemma Results.blpBernstein : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (P : Measure (Observation X)) [IsProbabilityMeasure P]
      (k : ℕ) (eta : X → Euclid k) (K2 : ℝ),
      let PX := P.map Prod.fst
      Measurable eta → Assumptions.linearMomentMatrix PX eta → Assumptions.etaTails PX eta K2 →
      (∀ u : Euclid k, Assumptions.pin16 PX ⟨2,Or.inr rfl⟩
        (fun x => inner ℝ u (whitenedFeature PX eta x))) →
    ∀ (omega : Euclid k) (tau : ℝ), ‖omega‖ = 1 → 0 < tau →
    ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (1-2*Real.exp (-tau)) ≤
      sampleLaw P n {s |
        |∑ a, ∑ b, omega a * whitenedMatrixDeviation PX eta s a b * omega b| =
          |(n : ℝ)⁻¹ * ∑ i, ((inner ℝ omega (whitenedFeature PX eta (s i).1))^2-1)| ∧
        |(n : ℝ)⁻¹ * ∑ i, ((inner ℝ omega (whitenedFeature PX eta (s i).1))^2-1)| ≤
          C*K2^2*(Real.sqrt (tau/n)+tau/n)} := by
  classical
  obtain ⟨C, hC, hbernstein⟩ := Prior.lr_blp_bernstein
  refine ⟨C, hC, ?_⟩
  intro X _ P _ k eta K2 PX heta hmom htail hpin16 omega tau homega htau n hn
  let : IsProbabilityMeasure PX := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hiso := linearClass_whitened_isotropy PX eta ⟨hmom⟩
  have hpin : Prior.assumption_pin_16 PX eta := by
    intro u hu
    simpa [Assumptions.pin16, orliczNorms, whitenedFeature, sq_abs] using (hpin16 u).2
  have hprob := hbernstein X PX k eta K2 heta hiso htail hpin omega tau homega htau n hn
  let E : Set (Fin n → X) := {s | |(n : ℝ)⁻¹ * ∑ i,
    ((inner ℝ omega (Prior.whitenedFeature PX eta (s i)))^2-1)| ≤
      C*K2^2*(Real.sqrt (tau/n)+tau/n)}
  have hE : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    unfold Prior.whitenedFeature
    fun_prop
  have hmap : (sampleLaw P n).map (fun s i => (s i).1) = sampleLaw PX n := by
    unfold sampleLaw Prior.sampleLaw
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
  have htransfer : sampleLaw PX n E =
      sampleLaw P n {s | |(n : ℝ)⁻¹ * ∑ i,
        ((inner ℝ omega (whitenedFeature PX eta (s i).1))^2-1)| ≤
          C*K2^2*(Real.sqrt (tau/n)+tau/n)} := by
    rw [← hmap, Measure.map_apply (by fun_prop) hE]
    rfl
  apply le_trans hprob
  rw [htransfer]
  apply measure_mono
  intro s hs
  refine ⟨?_, hs⟩
  congr 1
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hu : ∑ a, omega a ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, homega, one_pow]
  change (∑ a, ∑ b, omega a *
    ((n : ℝ)⁻¹ * ∑ i, Prior.whitenedFeature PX eta (s i).1 a *
      Prior.whitenedFeature PX eta (s i).1 b - (1 : Matrix (Fin k) (Fin k) ℝ) a b) * omega b) = _
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hid : (∑ a, ∑ b, omega a * (1 : Matrix (Fin k) (Fin k) ℝ) a b * omega b) = 1 := by
    simpa [Matrix.one_apply, pow_two] using hu
  rw [hid]
  have hsum : (∑ a, ∑ b, omega a * ((n : ℝ)⁻¹ *
      ∑ i, Prior.whitenedFeature PX eta (s i).1 a *
        Prior.whitenedFeature PX eta (s i).1 b) * omega b) =
      (n : ℝ)⁻¹ * ∑ i, (inner ℝ omega (whitenedFeature PX eta (s i).1))^2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two,
      Finset.sum_mul, Finset.mul_sum, whitenedFeature]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  field_simp


end
end Papers.CateLrNov22
