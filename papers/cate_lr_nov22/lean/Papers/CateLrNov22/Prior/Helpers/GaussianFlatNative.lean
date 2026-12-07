module
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Papers.CateLrNov22.Prior.Helpers.GaussianFeatures
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatSupremum
public import Papers.CateLrNov22.Prior.Helpers.GaussianFlatPolynomial
public import Papers.CateLrNov22.Prior.Helpers.GaussianInterpolation
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators Topology
noncomputable section
variable (d : ℕ) (hd : 1 ≤ d) (sigma : ℝ) (hsigma : 0 < sigma)
include hd hsigma

/-- For a dimension d of at least one and a positive Gaussian
bandwidth, [there exist a separation of at least two, a cutoff
threshold at least both seven and twice that separation, and positive lower
and upper Riesz constants, a positive supremum bound constant, and a positive
growth constant C, all fixed before the cutoff is chosen, such that every
cutoff m at or above the threshold admits a family of J Gaussian native-space
functions, where J is floor(m divided by the separation) to the power d and
is at least (m divided by twice the separation) to the power d: all linear
combinations have squared population L2 norms between the Riesz constants
times the sum of squared coefficients, all signed sums have essential
supremum at most the supremum bound constant times √J, and all signed sums
have squared native norm at most ΛJ for a positive budget Λ satisfying
JΛ ≤ exp(Cm log(e+m))](goal). -/
theorem gaussian_flat_family_native :
    ∃ A1 : ℝ, 2 ≤ A1 ∧ ∃ m0 : ℕ, (max 7 (2*A1) ≤ m0) ∧
    ∃ cR CR Gamma C : ℝ, 0 < cR ∧ 0 < CR ∧ 0 < Gamma ∧ 0 < C ∧
    ∀ m : ℕ, m0 ≤ m →
      let J1 := ⌊(m : ℝ)/A1⌋₊
      let J := J1^d
      ((m : ℝ)/(2*A1))^d ≤ J ∧
      ∃ psi : Fin J → GaussianH d sigma, ∃ Lambda : ℝ, 0 < Lambda ∧
        flat_family (cubeMeasure d) ⊤ J psi cR CR Gamma Lambda ∧
        (J : ℝ)*Lambda ≤ Real.exp (C*m*Real.log (Real.exp 1+m)) := by
  classical
  letI : Fact (0 < sigma) := ⟨hsigma⟩
  obtain ⟨A, hA, m0, hm0, cR, CR, Gamma, hcR, hCR, hGamma, hphysical⟩ :=
    GaussianFlatScalar.scalarPacket_uniform_tensor_physical_bounds sigma d
  obtain ⟨C0, hC0, hnative⟩ :=
    GaussianFlatPolynomial.flatMember_uniform_norm_bound d sigma
  refine ⟨A, hA, m0, hm0, cR, CR, Gamma, C0+2*d+1,
    hcR, hCR, hGamma, by positivity, ?_⟩
  intro m hm
  dsimp only
  let J1 := ⌊(m : ℝ)/A⌋₊
  let J := J1^d
  obtain ⟨hcount, hriesz, hpoint⟩ := hphysical m hm
  have hm7 : 7 ≤ m := by
    have hmm : (m0 : ℝ) ≤ m := by exact_mod_cast hm
    have h := (le_max_left (7 : ℝ) (2*A)).trans (hm0.trans hmm)
    exact_mod_cast h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hApos : 0 < A := by linarith
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (pow_pos (div_pos hmpos (by positivity : 0 < 2*A)) d) hcount
  have hJA : (J1 : ℝ)*A ≤ m :=
    (le_div_iff₀ hApos).mp (Nat.floor_le (by positivity : 0 ≤ (m : ℝ)/A))
  have hJ1m : (J1 : ℝ) ≤ m :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ A)).trans hJA
  have hJm : (J : ℝ) ≤ (m : ℝ)^d := by
    simpa only [J, Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg J1) hJ1m d
  let e : Fin J ≃ (Fin d → Fin J1) := Fintype.equivOfCardEq (by simp [J])
  let psi : Fin J → GaussianH d sigma := fun k =>
    GaussianFlatPolynomial.flatMember d m sigma
      (fun j => GaussianFlatScalar.gridCenter J1 (e k j))
  let E := Real.exp (C0*m*Real.log (Real.exp 1+m))
  have hE : 0 < E := Real.exp_pos _
  have hpsi (k : Fin J) : ‖psi k‖^2 ≤ E := hnative m (by omega) _
  have hsum (b : Fin J → ℝ) (x : Cube d) :
      (∑ k, b k • psi k) x = ∑ k : Fin d → Fin J1, b (e.symm k) *
        GaussianFlatGram.tensorFunction
          (fun j : Fin J1 => GaussianFlatScalar.scalarPacket m sigma
            (GaussianFlatScalar.gridCenter J1 j)) d k x := by
    change (RKHS.coeCLM ℝ (∑ k, b k • psi k)) x = _
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    change (∑ k, b k * GaussianFlatPolynomial.flatMember d m sigma
      (fun j => GaussianFlatScalar.gridCenter J1 (e k j)) x) = _
    simp_rw [GaussianFlatPolynomial.flatMember_apply d m (by omega)]
    change (∑ k, b k * GaussianFlatGram.tensorFunction
      (fun j : Fin J1 => GaussianFlatScalar.scalarPacket m sigma
        (GaussianFlatScalar.gridCenter J1 j)) d (e k) x) = _
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun k => b (e.symm k) *
      GaussianFlatGram.tensorFunction (fun j : Fin J1 => GaussianFlatScalar.scalarPacket
        m sigma (GaussianFlatScalar.gridCenter J1 j)) d k x)
  have hb (b : Fin J → ℝ) : (∑ k, b k^2) = ∑ k, b (e.symm k)^2 := by
    simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun k => b (e.symm k)^2)
  refine ⟨hcount, psi, (J : ℝ)*E, mul_pos hJpos hE, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro b
      have heq : kernelNorm (cubeMeasure d) 2 (∑ k, b k • psi k)^2 =
          ∫ x, (∑ k : Fin d → Fin J1, b (e.symm k) *
            GaussianFlatGram.tensorFunction
              (fun j : Fin J1 => GaussianFlatScalar.scalarPacket m sigma
                (GaussianFlatScalar.gridCenter J1 j)) d k x)^2 ∂cubeMeasure d := by
        rw [← gaussian_kernelL2_norm d sigma hsigma, gaussian_population_norm_sq d sigma hsigma]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => congrArg (fun t : ℝ => t^2) (hsum b x)
      refine ⟨(gaussian_kernel_memLp d sigma hsigma _).eLpNorm_lt_top, ?_, ?_⟩
      · rw [heq, hb]
        exact (hriesz (fun k => b (e.symm k))).1
      · rw [heq, hb]
        exact (hriesz (fun k => b (e.symm k))).2
    · intro omega
      refine ⟨by positivity, ?_⟩
      unfold normBound
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_bound
      apply Filter.Eventually.of_forall
      intro x
      rw [hsum]
      exact hpoint (fun k => sign (omega (e.symm k))) (by
        intro k; cases omega (e.symm k) <;> norm_num [sign]) x
    · intro omega
      have hv (k : Fin J) : ‖sign (omega k) • psi k‖^2 ≤ E := by
        cases omega k <;> simpa [sign] using hpsi k
      have htriangle := pow_le_pow_left₀ (norm_nonneg (∑ k, sign (omega k) • psi k))
        (norm_sum_le Finset.univ (fun k => sign (omega k) • psi k)) 2
      have hcs : (∑ k, ‖sign (omega k) • psi k‖)^2 ≤
          (J : ℝ) * ∑ k, ‖sign (omega k) • psi k‖^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _k : Fin J => (1 : ℝ)) (fun k => ‖sign (omega k) • psi k‖)
      have hs : (∑ k, ‖sign (omega k) • psi k‖^2) ≤ (J : ℝ)*E := by
        simpa using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hv k)
      exact (htriangle.trans hcs).trans (by
        have h := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg J)
        nlinarith)
  · let L := Real.log (Real.exp 1+(m : ℝ))
    have hL : 1 ≤ L := GaussianPolynomialGrowth.one_le_log_input hmpos.le
    have hlm : Real.log (m : ℝ) ≤ L :=
      Real.log_le_log hmpos (by linarith [Real.exp_pos 1])
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmL : Real.log (m : ℝ) ≤ (m : ℝ)*L := hlm.trans (by nlinarith)
    have hpower : (m : ℝ)^(2*d) ≤ Real.exp ((2*(d : ℝ))*m*L) := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hmL (by positivity : 0 ≤ 2*(d : ℝ))]
    calc
      (J : ℝ)*((J : ℝ)*E) = (J : ℝ)^2*E := by ring
      _ ≤ ((m : ℝ)^d)^2*E := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg J) hJm 2) hE.le
      _ ≤ Real.exp ((2*(d : ℝ))*m*L)*E := by
        rw [← pow_mul, Nat.mul_comm d 2]
        exact mul_le_mul_of_nonneg_right hpower hE.le
      _ = Real.exp ((C0+2*d)*m*L) := by
        dsimp only [E, L]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [L]; nlinarith)


end
end Papers.CateLrNov22.Prior
