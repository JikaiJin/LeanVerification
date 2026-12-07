module
public import Papers.CateLrNov22.Prior.Helpers.TiledPacketEnergy
public import Papers.CateLrNov22.Prior.Helpers.TISpectralEnergy
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Integer-order Plancherel expansion, uniform tiled Sobolev energy,
and normalized native restriction. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory LineDeriv StatLean.NonparametricStatistics
open scoped BigOperators

/-- For a real Schwartz function and any nonnegative integer powers of its
frequency coordinates, [the squared coordinate monomial times the squared
modulus of the angular Fourier transform is Lebesgue integrable](goal). -/
lemma tiled_coordinate_moment_integrable {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (beta : Fin d → ℕ) :
    Integrable (fun xi => (∏ j, (xi j)^(beta j))^2 * ‖angularFourier d f xi‖^2)
      (volume : Measure (Euclid d)) := by
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  classical
  have ht' (s : Finset (Fin d)) :
      (fun xi : Euclid d => ∏ j ∈ s, (xi j)^(beta j)).HasTemperateGrowth := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using Function.HasTemperateGrowth.const (1 : ℝ)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((EuclideanSpace.proj i).hasTemperateGrowth.pow (beta i)).mul ih
  have ht := ht' Finset.univ
  let H : SchwartzMap (Euclid d) ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun xi : Euclid d => ∏ j, (xi j)^(beta j)) G
  have hi := (H.memLp 2 volume).norm.integrable_sq
  simpa only [H, SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hG, angularFourier] using hi

/-- For any frequency vector and nonnegative integer order j, [one plus the
squared Euclidean norm, raised to j, equals the sum of squared coordinate
monomials with multinomial coefficients, indexed by allocations of j among the
frequency coordinates and one extra coordinate for the constant term](goal). -/
lemma tiled_integer_weight_expansion {d : ℕ} (j : ℕ) (xi : Euclid d) :
    (1+‖xi‖^2)^j =
      ∑ k ∈ (Finset.univ : Finset (Option (Fin d))).piAntidiag j,
        (Nat.multinomial Finset.univ k : ℝ) * (∏ i, (xi i)^(k (some i)))^2 := by
  classical
  have h := Finset.sum_pow_eq_sum_piAntidiag
    (Finset.univ : Finset (Option (Fin d))) (fun i => i.elim 1 (fun i => (xi i)^2)) j
  simpa only [Fintype.sum_option, Finset.mem_univ, if_true, Option.elim_none,
    Option.elim_some, Finset.sum_const_zero, EuclideanSpace.real_norm_sq_eq,
    Fintype.prod_option, one_pow, one_mul, ← Finset.prod_pow, ← pow_mul, Nat.mul_comm] using h

/-- For a real Schwartz function and nonnegative integer order j, [its Fourier
energy weighted by one plus squared frequency norm raised to j equals (2π)^d
times the multinomially weighted sum of squared L² norms of coordinate
derivatives, with derivative orders given by allocations of j among the
coordinates and an extra coordinate for the constant term](goal). -/
lemma tiled_integer_energy_expansion {d : ℕ} (f : SchwartzMap (Euclid d) ℝ) (j : ℕ) :
    (∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d f xi‖^2) =
      (2*Real.pi)^d *
        ∑ k ∈ (Finset.univ : Finset (Option (Fin d))).piAntidiag j,
          (Nat.multinomial Finset.univ k : ℝ) *
            ∫ x, (coordinateDerivative d (fun i => k (some i)) f x)^2 := by
  simp_rw [Real.rpow_natCast, tiled_integer_weight_expansion, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp_rw [mul_assoc, integral_const_mul, tiled_coordinate_moment_plancherel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _
    simpa only [mul_assoc] using
      (tiled_coordinate_moment_integrable f (fun i => k (some i))).const_mul
        (Nat.multinomial Finset.univ k : ℝ)

/-- For a finite family of real Schwartz functions and real coefficients,
[any mixed coordinate derivative of their linear combination, evaluated at
any point, equals the same linear combination of their derivatives at that point](goal). -/
lemma tiled_coordinateDerivative_sum {d : ℕ} {I : Type*} [Fintype I]
    (f : I → SchwartzMap (Euclid d) ℝ) (b : I → ℝ) (beta : Fin d → ℕ) (x : Euclid d) :
    coordinateDerivative d beta (∑ i, b i • f i : SchwartzMap (Euclid d) ℝ) x =
      ∑ i, b i * coordinateDerivative d beta (f i) x := by
  have hlin (ds : List (Euclid d)) :
      ds.foldr (fun v G => ∂_{v} G) (∑ i, b i • f i) =
        ∑ i, b i • ds.foldr (fun v G => ∂_{v} G) (f i) := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      simp only [List.foldr_cons, ih]
      change (lineDerivOpCLM ℝ _ v) _ = _
      simp only [map_sum, map_smul]
      rfl
  let ds := ((List.finRange d).flatMap (fun j => List.replicate (beta j) j)).map
    (fun j => (WithLp.toLp 2 (Pi.single j 1) : Euclid d))
  have hcoe (g : SchwartzMap (Euclid d) ℝ) :
      (ds.foldr (fun v G => ∂_{v} G) g : SchwartzMap (Euclid d) ℝ) x =
        coordinateDerivative d beta g x := by
    rw [tiled_mixed_derivative_coe]
    simp only [ds, coordinateDerivative, List.foldr_map]
  rw [← hcoe, hlin]
  simp only [sum_apply, smul_apply, smul_eq_mul, hcoe]

/-- If [a finite family of real Schwartz functions has pairwise disjoint closed
supports](hyp:hdisjoint), then [at every nonnegative integer Sobolev order, the
weighted Fourier energy of any real linear combination equals the sum of the
individual weighted Fourier energies multiplied by the squared coefficients](goal). -/
lemma tiled_disjoint_integer_energy {d : ℕ} {I : Type*} [Fintype I]
    (f : I → SchwartzMap (Euclid d) ℝ)
    (hdisjoint : Pairwise (fun i k => Disjoint (tsupport (f i)) (tsupport (f k))))
    (b : I → ℝ) (j : ℕ) :
    (∫ xi, (1+‖xi‖^2)^(j : ℝ) *
      ‖angularFourier d (∑ i, b i • f i : SchwartzMap (Euclid d) ℝ) xi‖^2) =
      ∑ i, b i^2 * ∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d (f i) xi‖^2 := by
  classical
  rw [tiled_integer_energy_expansion]
  simp_rw [tiled_integer_energy_expansion, tiled_coordinateDerivative_sum,
    tiled_disjoint_coordinate_energy f hdisjoint _ b]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If [the dilation ε is positive](hyp:heps), [ε is at most one](hyp:heps1),
[the Sobolev order α is nonnegative](hyp:ha), and [F is the profile f evaluated
at the displacement from its center divided by ε](hyp:hF), then [the weighted
Fourier energy of F at order α is at most ε raised to d − 2α times the
corresponding energy of f](goal). -/
lemma tiled_dilation_energy_bound {d : ℕ} (f F : SchwartzMap (Euclid d) ℝ)
    (x0 : Euclid d) (eps alpha : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (ha : 0 ≤ alpha) (hF : ∀ x, F x = f (eps⁻¹ • (x - x0))) :
    (∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d F xi‖^2) ≤
      eps^((d : ℝ)-2*alpha) *
        ∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2 := by
  obtain ⟨G, hG⟩ := real_angular_fourier_schwartz f
  obtain ⟨GF, hGF⟩ := real_angular_fourier_schwartz F
  have hi : Integrable (fun xi => (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2) volume := by
    simpa only [hG, angularFourier] using schwartz_weighted_energy_integrable G alpha
  have hFi : Integrable (fun xi => (1+‖xi‖^2)^alpha * ‖angularFourier d F xi‖^2) volume := by
    simpa only [hGF, angularFourier] using schwartz_weighted_energy_integrable GF alpha
  have hfour (xi : Euclid d) : ‖angularFourier d F xi‖^2 =
      (eps^d)^2 * ‖angularFourier d f (eps • xi)‖^2 := by
    rw [show (F : Euclid d → ℝ) = (fun x => f (eps⁻¹ • (x - x0))) from funext hF]
    exact ti_fourier_dilation_norm_sq f x0 eps heps xi
  have hp (xi : Euclid d) : (1+‖xi‖^2)^alpha ≤
      eps^(-2*alpha) * (1+‖eps • xi‖^2)^alpha := by
    simpa only [smul_smul, inv_mul_cancel₀ heps.ne', one_smul] using
      ti_dilated_weight_upper eps alpha heps heps1 ha (eps • xi)
  calc
    _ ≤ ∫ xi, ((eps^d)^2 * eps^(-2*alpha)) *
        ((1+‖eps • xi‖^2)^alpha * ‖angularFourier d f (eps • xi)‖^2) := by
      apply integral_mono hFi ((hi.comp_smul heps.ne').const_mul _)
      intro xi
      dsimp only
      rw [hfour]
      calc
        _ ≤ (eps^(-2*alpha) * (1+‖eps • xi‖^2)^alpha) *
            ((eps^d)^2 * ‖angularFourier d f (eps • xi)‖^2) :=
          mul_le_mul_of_nonneg_right (hp xi) (by positivity)
        _ = _ := by ring
    _ = ((eps^d)^2 * eps^(-2*alpha)) * ((eps^d)⁻¹ *
        ∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2) := by
      rw [integral_const_mul]
      congr 1
      have hc := Measure.integral_comp_smul (E := Euclid d) (F := ℝ) volume
        (fun xi => (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2) eps
      simpa only [Euclid, finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos heps d)), smul_eq_mul] using hc
    _ = _ := by
      have hc : (eps^d)^2 * eps^(-2*alpha) * (eps^d)⁻¹ = eps^((d : ℝ)-2*alpha) := by
        calc
          _ = eps^d * eps^(-2*alpha) := by field_simp
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add heps]; congr 1; ring
      rw [← mul_assoc, hc]

/-- If [the spacing ε is positive](hyp:heps), [ε is at most one](hyp:heps1),
[each member of a finite Schwartz family is a translated dilation of the same
profile by ε](hyp:hF), and [their closed supports are pairwise disjoint](hyp:hdisjoint),
then [at every nonnegative integer order j, the weighted Fourier energy of
any real linear combination is at most the profile's energy at order j times
ε raised to d − 2j times the coefficient square sum](goal). -/
lemma tiled_dilated_integer_energy {d : ℕ} {I : Type*} [Fintype I]
    (phi : SchwartzMap (Euclid d) ℝ) (F : I → SchwartzMap (Euclid d) ℝ)
    (centers : I → Euclid d) (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hF : ∀ i x, F i x = phi (eps⁻¹ • (x - centers i)))
    (hdisjoint : Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))))
    (b : I → ℝ) (j : ℕ) :
    (∫ xi, (1+‖xi‖^2)^(j : ℝ) *
      ‖angularFourier d (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) xi‖^2) ≤
      (∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d phi xi‖^2) *
        eps^((d : ℝ)-2*j) * ∑ i, b i^2 := by
  rw [tiled_disjoint_integer_energy F hdisjoint b j, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (tiled_dilation_energy_bound phi (F i) (centers i) eps j heps heps1
      (Nat.cast_nonneg j) (hF i)) (sq_nonneg (b i))
  convert h using 1; ring

/-- If [the Sobolev order α is nonnegative](hyp:ha), then [there is a nonnegative
constant such that, for every finite family of translated dilations of the
given Schwartz profile with pairwise disjoint closed supports and common
positive scale ε at most one, every real linear combination has weighted
Fourier energy at order α at most that constant times ε raised to d − 2α
times the coefficient square sum](goal). -/
lemma tiled_dilated_sobolev_energy {d : ℕ} (phi : SchwartzMap (Euclid d) ℝ)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type*) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x - centers i))) →
      Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))) →
      ∀ b : I → ℝ,
        (∫ xi, (1+‖xi‖^2)^alpha *
          ‖angularFourier d (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) xi‖^2) ≤
          C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  let E (j : ℕ) : ℝ := ∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d phi xi‖^2
  have hE (j : ℕ) : 0 ≤ E j :=
    integral_nonneg (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  let j := (⌊alpha⌋).toNat
  have hj : (j : ℝ) = (⌊alpha⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)
  by_cases halpha : alpha = (⌊alpha⌋ : ℝ)
  · refine ⟨E j, hE j, ?_⟩
    intro I inst eps heps heps1 centers F hF hdisjoint b
    simpa only [E, hj, ← halpha] using
      tiled_dilated_integer_energy phi F centers eps heps heps1 hF hdisjoint b j
  · refine ⟨(E j)^(1-(alpha-(⌊alpha⌋ : ℝ))) * (E (j+1))^(alpha-(⌊alpha⌋ : ℝ)),
      mul_nonneg (Real.rpow_nonneg (hE j) _) (Real.rpow_nonneg (hE (j+1)) _), ?_⟩
    intro I inst eps heps heps1 centers F hF hdisjoint b
    apply tiled_fractional_energy_bound alpha ha halpha (∑ i, b i • F i)
      eps (∑ i, b i^2) (E j) (E (j+1)) heps
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (hE j) (hE (j+1))
    · simpa only [E, hj] using
        tiled_dilated_integer_energy phi F centers eps heps heps1 hF hdisjoint b j
    · simpa only [E, Nat.cast_add, Nat.cast_one, hj] using
        tiled_dilated_integer_energy phi F centers eps heps heps1 hF hdisjoint b (j+1)

/-- If [the stationary kernel profile and spectral density satisfy continuity,
positive definiteness, measurability, strict positivity, integrability, and the
inverse Fourier identity](hyp:hK), and [the density has two-sided polynomial
decay of order α greater than half the dimension, with positive comparison
constants](hyp:hS), then [there is a nonnegative constant such that every finite
real linear combination of pairwise disjoint translated dilations of the given
Schwartz profile, at any positive scale ε at most one, is represented in the
whole native RKHS with squared norm at most that constant times ε raised to
d − 2α times the coefficient square sum](goal). -/
lemma tiled_native_sobolev_energy {d : ℕ}
    (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (alpha cMinus cPlus : ℝ) (hK : assumption_ti_packet_kernel d Phi mu)
    (hS : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (phi : SchwartzMap (Euclid d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type*) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x - centers i))) →
      Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))) →
      ∀ b : I → ℝ, ∃ G : WholeNative d Phi,
        (∀ x, G x = ∑ i, b i * F i x) ∧
        ‖G‖^2 ≤ C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  have ha : 0 ≤ alpha := by linarith [hS.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨C, hC, henergy⟩ := tiled_dilated_sobolev_energy phi alpha ha
  obtain ⟨a, A, ha', hA, hnative⟩ :=
    native_schwartz_energy d Phi mu alpha cMinus cPlus hK hS
  refine ⟨A * cMinus⁻¹ * C,
    mul_nonneg (mul_nonneg hA.le (inv_nonneg.mpr hS.2.1.le)) hC, ?_⟩
  intro I inst eps heps heps1 centers F hF hdisjoint b
  let H : SchwartzMap (Euclid d) ℝ := ∑ i, b i • F i
  obtain ⟨G, hG, _, hup⟩ := hnative H
  obtain ⟨GH, hGH⟩ := real_angular_fourier_schwartz H
  have hspec : (∫ xi, ‖angularFourier d H xi‖^2 / mu xi) ≤
      cMinus⁻¹ * ∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d H xi‖^2 := by
    simpa only [hGH, angularFourier] using
      (ti_spectral_energy_comparison hK.2.2.1 hS GH).2
  refine ⟨G, ?_, ?_⟩
  · intro x
    simpa only [H, sum_apply, smul_apply, smul_eq_mul] using hG x
  · calc
      ‖G‖^2 ≤ A * (∫ xi, ‖angularFourier d H xi‖^2 / mu xi) := hup
      _ ≤ A * (cMinus⁻¹ * ∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d H xi‖^2) :=
        mul_le_mul_of_nonneg_left hspec hA.le
      _ ≤ A * (cMinus⁻¹ * (C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (henergy I eps heps heps1 centers F hF hdisjoint b)
            (inv_nonneg.mpr hS.2.1.le)) hA.le
      _ = _ := by ring

/-- If [the stationary kernel profile and spectral density satisfy continuity,
positive definiteness, measurability, strict positivity, integrability, and the
inverse Fourier identity](hyp:hK), and [the density has two-sided polynomial
decay of order α greater than half the dimension, with positive comparison
constants](hyp:hS), then [there is a nonnegative constant such that every finite
real linear combination of pairwise disjoint translated dilations of the given
Schwartz profile, restricted to any fixed domain, belongs to the restricted
native RKHS and has squared restriction norm at most that constant times
ε raised to d − 2α times the coefficient square sum, at every positive scale
ε at most one](goal). -/
lemma tiled_restriction_sobolev_energy {d : ℕ}
    (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (alpha cMinus cPlus : ℝ) (hK : assumption_ti_packet_kernel d Phi mu)
    (hS : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (phi : SchwartzMap (Euclid d) ℝ) (Omega : Set (Euclid d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type*) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x - centers i))) →
      Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))) →
      ∀ b : I → ℝ,
        (fun x : Omega => ∑ i, b i * F i x.1) ∈ matern_rkhs d Phi Omega ∧
        nativeRestrictionNorm d Phi Omega (fun x => ∑ i, b i * F i x.1)^2 ≤
          C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  obtain ⟨C, hC, hnative⟩ := tiled_native_sobolev_energy Phi mu alpha cMinus cPlus hK hS phi
  refine ⟨C, hC, ?_⟩
  intro I inst eps heps heps1 centers F hF hdisjoint b
  obtain ⟨G, hG, hnorm⟩ := hnative I eps heps heps1 centers F hF hdisjoint b
  have hmem : (fun x : Omega => ∑ i, b i * F i x.1) ∈ matern_rkhs d Phi Omega :=
    ⟨G, fun x => hG x.1⟩
  refine ⟨hmem, ?_⟩
  exact (pow_le_pow_left₀ (nativeRestrictionNorm_nonneg d Phi Omega _ hmem)
    (nativeRestrictionNorm_le d Phi Omega _ G (fun x => hG x.1)) 2).trans hnorm

/-- If [ε is positive](hyp:heps), then [ε raised to d − 2α times the square of
ε raised to α − d/2 equals one](goal). -/
lemma tiled_amplitude_energy_cancel (d : ℕ) (eps alpha : ℝ) (heps : 0 < eps) :
    eps^((d : ℝ)-2*alpha) * (eps^(alpha-(d : ℝ)/2))^2 = 1 := by
  rw [← Real.rpow_mul_natCast heps.le, ← Real.rpow_add heps]
  have he : (d : ℝ)-2*alpha+(alpha-(d : ℝ)/2)*2 = 0 := by ring
  norm_num only [Nat.cast_ofNat] at *
  rw [he, Real.rpow_zero]

/-- If [the stationary kernel profile and spectral density satisfy continuity,
positive definiteness, measurability, strict positivity, integrability, and the
inverse Fourier identity](hyp:hK), and [the density has two-sided polynomial
decay of order α greater than half the dimension, with positive comparison
constants](hyp:hS), then [there is a positive amplitude constant such that every
finite real linear combination of pairwise disjoint translated dilations of
the given Schwartz profile, multiplied by that constant times ε raised to
α − d/2 and restricted to the domain, belongs to the restricted native RKHS
and has squared restriction norm at most the coefficient square sum, uniformly
over positive scales ε at most one and all centers](goal). -/
lemma tiled_normalized_restriction_energy {d : ℕ}
    (Phi mu : Euclid d → ℝ) [Fact (IsKernelFun (fun x y => Phi (x - y)))]
    (alpha cMinus cPlus : ℝ) (hK : assumption_ti_packet_kernel d Phi mu)
    (hS : assumption_ti_packet_spectrum d mu alpha cMinus cPlus)
    (phi : SchwartzMap (Euclid d) ℝ) (Omega : Set (Euclid d)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (I : Type*) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x - centers i))) →
      Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))) →
      ∀ b : I → ℝ,
        (fun x : Omega => ∑ i, b i * (c0*eps^(alpha-(d : ℝ)/2)*F i x.1)) ∈
          matern_rkhs d Phi Omega ∧
        nativeRestrictionNorm d Phi Omega
          (fun x => ∑ i, b i * (c0*eps^(alpha-(d : ℝ)/2)*F i x.1))^2 ≤ ∑ i, b i^2 := by
  obtain ⟨C, hC, hbound⟩ :=
    tiled_restriction_sobolev_energy Phi mu alpha cMinus cPlus hK hS phi Omega
  let c0 := (Real.sqrt (C+1))⁻¹
  have hpos : 0 < Real.sqrt (C+1) := Real.sqrt_pos.mpr (by linarith)
  have hc0 : 0 < c0 := inv_pos.mpr hpos
  have hc : C*c0^2 ≤ 1 := by
    have hid : (C+1)*c0^2 = 1 := by
      dsimp only [c0]
      rw [inv_pow, Real.sq_sqrt (by linarith : 0 ≤ C+1),
        mul_inv_cancel₀ (by linarith : C+1 ≠ 0)]
    nlinarith [sq_nonneg c0]
  refine ⟨c0, hc0, ?_⟩
  intro I inst eps heps heps1 centers F hF hdisjoint b
  obtain ⟨hmem, hn⟩ := hbound I eps heps heps1 centers F hF hdisjoint
    (fun i => b i * (c0*eps^(alpha-(d : ℝ)/2)))
  have hfun : (fun x : Omega => ∑ i, (b i * (c0*eps^(alpha-(d : ℝ)/2))) * F i x.1) =
      (fun x : Omega => ∑ i, b i * (c0*eps^(alpha-(d : ℝ)/2)*F i x.1)) := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfun] at hmem hn
  refine ⟨hmem, hn.trans ?_⟩
  have hsum : (∑ i, (b i * (c0*eps^(alpha-(d : ℝ)/2)))^2) =
      (c0*eps^(alpha-(d : ℝ)/2))^2 * ∑ i, b i^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  calc
    _ = (C*c0^2) *
        (eps^((d : ℝ)-2*alpha) * (eps^(alpha-(d : ℝ)/2))^2) * ∑ i, b i^2 := by ring
    _ = (C*c0^2) * ∑ i, b i^2 := by rw [tiled_amplitude_energy_cancel d eps alpha heps, mul_one]
    _ ≤ ∑ i, b i^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
        (Finset.sum_nonneg (fun i _ => sq_nonneg (b i)))

end Papers.CateLrNov22.Prior
