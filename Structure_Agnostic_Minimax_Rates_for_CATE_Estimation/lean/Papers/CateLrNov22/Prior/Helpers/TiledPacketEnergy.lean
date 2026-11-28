module
public import Papers.CateLrNov22.Prior.Helpers.SobolevSpaces
public import Causalean.Mathlib.MeasureTheory.Integral.FiniteOrthonormal

/-! Disjoint derivative energies, exact angular Plancherel and fractional-order transfer.
Finite integer-order assembly and normalized native transfer are in TiledIntegerEnergy.
-/

public section

set_option linter.style.whitespace false

namespace Papers.CateLrNov22.Prior
open MeasureTheory LineDeriv
open scoped BigOperators FourierTransform

/-- If [each function is square integrable](hyp:hf) and [distinct functions are never
simultaneously nonzero almost everywhere](hyp:hdisjoint), then [the integrated square of
any weighted sum equals the sum of the individual squared integrals weighted by the
squared coefficients](goal). -/
lemma tiled_disjoint_square_integral {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (f : I → X → ℝ) (hf : ∀ i, MemLp (f i) 2 mu)
    (hdisjoint : ∀ i j, i ≠ j → ∀ᵐ x ∂mu, f i x = 0 ∨ f j x = 0)
    (b : I → ℝ) :
    (∫ x, (∑ i, b i * f i x)^2 ∂mu) =
      ∑ i, b i^2 * ∫ x, (f i x)^2 ∂mu := by
  classical
  apply Causalean.Mathlib.MeasureTheory.finite_orthogonal_sum_integral_sq mu Finset.univ
    (fun i x => b i * f i x)
  · intro i _ j _
    convert ((hf i).integrable_mul (hf j)).const_mul (b i * b j) using 1
    ext x
    simp only [Pi.mul_apply]
    ring
  · intro i _ j _
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    · rw [if_neg hij]
      apply integral_eq_zero_of_ae
      filter_upwards [hdisjoint i j hij] with x hx
      rcases hx with hx | hx <;> simp [hx]

/-- If [each function is square integrable](hyp:hf), [distinct functions are never
simultaneously nonzero almost everywhere](hyp:hdisjoint), and [each squared integral equals
A](hyp:henergy), then [the integrated square of any weighted sum is A times the sum of
squared coefficients](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma tiled_disjoint_scaled_energy {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (f : I → X → ℝ) (hf : ∀ i, MemLp (f i) 2 mu)
    (hdisjoint : ∀ i j, i ≠ j → ∀ᵐ x ∂mu, f i x = 0 ∨ f j x = 0)
    (A : ℝ) (henergy : ∀ i, (∫ x, (f i x)^2 ∂mu) = A) (b : I → ℝ) :
    (∫ x, (∑ i, b i * f i x)^2 ∂mu) = A * ∑ i, b i^2 := by
  rw [tiled_disjoint_square_integral mu f hf hdisjoint b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [henergy i, mul_comm]

/-- If [the scale eps is positive](hyp:heps), [S is nonnegative](hyp:hS),
[C0 and C1 are nonnegative](hyp:hC0,hC1), and [t lies between zero and one](hyp:ht,ht1),
then [the geometric interpolation of C0 times eps to power a times S and C1 times eps
to power b times S equals C0 to power one minus t times C1 to power t, times eps to
power a times one minus t plus b times t, times S](goal). -/
lemma tiled_energy_geometric_scaling (eps S C0 C1 a b t : ℝ)
    (heps : 0 < eps) (hS : 0 ≤ S) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (C0 * eps^a * S)^(1-t) * (C1 * eps^b * S)^t =
      C0^(1-t) * C1^t * eps^(a*(1-t)+b*t) * S := by
  rw [Real.mul_rpow (mul_nonneg hC0 (Real.rpow_nonneg heps.le _)) hS,
    Real.mul_rpow hC0 (Real.rpow_nonneg heps.le _),
    Real.mul_rpow (mul_nonneg hC1 (Real.rpow_nonneg heps.le _)) hS,
    Real.mul_rpow hC1 (Real.rpow_nonneg heps.le _),
    ← Real.rpow_mul heps.le, ← Real.rpow_mul heps.le]
  calc
    _ = C0^(1-t) * C1^t *
        (eps^(a*(1-t)) * eps^(b*t)) * (S^(1-t) * S^t) := by ring
    _ = _ := by
      rw [← Real.rpow_add heps,
        ← Real.rpow_add_of_nonneg hS (sub_nonneg.mpr ht1) ht]
      simp

/-- Suppose [the smoothness order alpha is nonnegative](hyp:ha) and
[noninteger](hyp:hnotint), [eps is positive](hyp:heps), [S is nonnegative](hyp:hS), and
[C0 and C1 are nonnegative](hyp:hC0,hC1). If [the Fourier energy at the integer part of
alpha is bounded by C0 times eps to power d minus twice that integer part, times S](hyp:hlo)
and [the energy at the next integer order has the analogous bound with C1](hyp:hhi), then
[the energy at order alpha is bounded by the geometric interpolation of C0 and C1,
with weight equal to the fractional part of alpha, times eps to power d minus twice
alpha, times S](goal). -/
lemma tiled_fractional_energy_bound {d : ℕ} (alpha : ℝ) (ha : 0 ≤ alpha)
    (hnotint : alpha ≠ (⌊alpha⌋ : ℝ)) (f : SchwartzMap (Euclid d) ℝ)
    (eps S C0 C1 : ℝ) (heps : 0 < eps) (hS : 0 ≤ S)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hlo : (∫ xi, (1+‖xi‖^2)^(⌊alpha⌋ : ℝ) * ‖angularFourier d f xi‖^2) ≤
      C0 * eps^((d : ℝ)-2*(⌊alpha⌋ : ℝ)) * S)
    (hhi : (∫ xi, (1+‖xi‖^2)^((⌊alpha⌋ : ℝ)+1) * ‖angularFourier d f xi‖^2) ≤
      C1 * eps^((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1)) * S) :
    (∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d f xi‖^2) ≤
      C0^(1-(alpha-(⌊alpha⌋ : ℝ))) * C1^(alpha-(⌊alpha⌋ : ℝ)) *
        eps^((d : ℝ)-2*alpha) * S := by
  obtain ⟨ht, ht1, hinterp⟩ := tiled_fractional_energy d alpha ha hnotint f
  have hnonneg (a : ℝ) :
      0 ≤ ∫ xi, (1+‖xi‖^2)^a * ‖angularFourier d f xi‖^2 :=
    integral_nonneg (fun xi => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  calc
    _ ≤ _ := hinterp
    _ ≤ (C0 * eps^((d : ℝ)-2*(⌊alpha⌋ : ℝ)) * S)^(1-(alpha-(⌊alpha⌋ : ℝ))) *
        (C1 * eps^((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1)) * S)^(alpha-(⌊alpha⌋ : ℝ)) := by
      exact mul_le_mul
        (Real.rpow_le_rpow (hnonneg _) hlo (by linarith))
        (Real.rpow_le_rpow (hnonneg _) hhi ht.le)
        (Real.rpow_nonneg (hnonneg _) _)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [tiled_energy_geometric_scaling eps S C0 C1 _ _ _ heps hS hC0 hC1 ht.le ht1.le]
      have hexp : ((d : ℝ)-2*(⌊alpha⌋ : ℝ))*(1-(alpha-(⌊alpha⌋ : ℝ))) +
          ((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1))*(alpha-(⌊alpha⌋ : ℝ)) = (d : ℝ)-2*alpha := by
        ring
      rw [hexp]

/-- If [at every nonnegative integer order the Fourier energy of the family is bounded
by an order-dependent nonnegative constant times eps to power d minus twice the order,
times the sum of squared coefficients, uniformly over positive eps at most one and all
coefficients](hyp:hint), then [for any nonnegative smoothness order alpha](hyp:ha),
[the same uniform bound holds with a nonnegative constant and exponent d minus twice
alpha](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma tiled_fourier_energy_of_integer_bounds {d : ℕ} {I : Type*} [Fintype I]
    (F : ℝ → (I → ℝ) → SchwartzMap (Euclid d) ℝ)
    (hint : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ b : I → ℝ,
      (∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d (F eps b) xi‖^2) ≤
        C * eps^((d : ℝ)-2*j) * ∑ i, b i^2)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ b : I → ℝ,
      (∫ xi, (1+‖xi‖^2)^alpha * ‖angularFourier d (F eps b) xi‖^2) ≤
        C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  let j := (⌊alpha⌋).toNat
  have hj : (j : ℝ) = (⌊alpha⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)
  obtain ⟨C0, hC0, hlo⟩ := hint j
  by_cases halpha : alpha = (⌊alpha⌋ : ℝ)
  · refine ⟨C0, hC0, ?_⟩
    intro eps heps heps1 b
    simpa only [hj, ← halpha] using hlo eps heps heps1 b
  · obtain ⟨C1, hC1, hhi⟩ := hint (j+1)
    refine ⟨C0^(1-(alpha-(⌊alpha⌋ : ℝ))) * C1^(alpha-(⌊alpha⌋ : ℝ)),
      mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg hC1 _), ?_⟩
    intro eps heps heps1 b
    apply tiled_fractional_energy_bound alpha ha halpha (F eps b) eps (∑ i, b i^2)
      C0 C1 heps (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hC0 hC1
    · simpa only [hj] using hlo eps heps heps1 b
    · simpa only [Nat.cast_add, Nat.cast_one, hj] using hhi eps heps heps1 b

/-- For a complex Schwartz function in d dimensions, [the integrated squared magnitude
of its angular Fourier transform equals the integrated squared magnitude of the function
times two pi to power d](goal). -/
lemma tiled_angular_plancherel {d : ℕ} (F : SchwartzMap (Euclid d) ℂ) :
    (∫ xi, ‖NativeFourier.angularFourier (fun x => F x) xi‖^2) =
      (2*Real.pi)^d * ∫ x, ‖F x‖^2 := by
  change (∫ xi, ‖(𝓕 (F : Euclid d → ℂ)) ((2*Real.pi)⁻¹ • xi)‖^2) = _
  have hdilate := Measure.integral_comp_smul (E := Euclid d) volume
    (fun xi : Euclid d => ‖(𝓕 (F : Euclid d → ℂ)) xi‖^2) ((2*Real.pi)⁻¹)
  calc
    _ = _ := hdilate
    _ = _ := by
      simp only [Euclid, finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
        abs_of_nonneg (by positivity : 0 ≤ (2*Real.pi)^d), smul_eq_mul]
      congr 1
      exact F.integral_norm_sq_fourier

/-- For a real Schwartz function in d dimensions, [the integrated squared magnitude of
its angular Fourier transform equals its integrated square times two pi to power d](goal). -/
lemma tiled_real_angular_plancherel {d : ℕ} (f : SchwartzMap (Euclid d) ℝ) :
    (∫ xi, ‖angularFourier d f xi‖^2) =
      (2*Real.pi)^d * ∫ x, (f x)^2 := by
  have h := tiled_angular_plancherel (f.postcompCLM Complex.ofRealCLM)
  simpa only [NativeFourier.angularFourier_eq_integral,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, angularFourier] using h

/-- If [distinct real Schwartz functions are never simultaneously nonzero almost
everywhere](hyp:hdisjoint), then [the integrated squared magnitude of the angular Fourier
transform of any weighted sum equals two pi to power d times the sum of individual
squared integrals weighted by the squared coefficients](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma tiled_disjoint_fourier_energy {d : ℕ} {I : Type*} [Fintype I]
    (f : I → SchwartzMap (Euclid d) ℝ)
    (hdisjoint : ∀ i j, i ≠ j → ∀ᵐ x ∂(volume : Measure (Euclid d)),
      f i x = 0 ∨ f j x = 0) (b : I → ℝ) :
    (∫ xi, ‖angularFourier d (∑ i, b i • f i : SchwartzMap (Euclid d) ℝ) xi‖^2) =
      (2*Real.pi)^d * ∑ i, b i^2 * ∫ x, (f i x)^2 := by
  rw [tiled_real_angular_plancherel]
  congr 1
  simpa only [sum_apply, smul_apply, smul_eq_mul] using
    tiled_disjoint_square_integral volume (fun i x => f i x)
      (fun i => (f i).memLp 2 volume) hdisjoint b

/-- For a complex Schwartz function, [the angular Fourier transform of its directional
derivative at frequency xi equals the imaginary unit times the inner product of xi
with the direction, times the angular Fourier transform of the function](goal). -/
lemma tiled_angular_lineDeriv {d : ℕ} (F : SchwartzMap (Euclid d) ℂ)
    (v xi : Euclid d) :
    NativeFourier.angularFourier (fun x => (∂_{v} F) x) xi =
      Complex.I * (inner ℝ xi v : ℂ) * NativeFourier.angularFourier (fun x => F x) xi := by
  change (𝓕 (∂_{v} F)) ((2*Real.pi)⁻¹ • xi) = _
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (fun x : Euclid d => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply ht, smul_eq_mul,
    real_inner_smul_left, Complex.real_smul, Complex.ofReal_mul]
  change (2 * (Real.pi : ℂ) * Complex.I) *
      ((((2*Real.pi)⁻¹ : ℝ) : ℂ) * (inner ℝ xi v : ℂ) *
        NativeFourier.angularFourier (fun x => F x) xi) = _
  push_cast
  field_simp

/-- For a complex Schwartz function, [the squared magnitude of the angular Fourier
transform of its directional derivative at frequency xi equals the squared inner product
of xi with the direction times the squared magnitude of the function's transform](goal). -/
lemma tiled_angular_lineDeriv_sq {d : ℕ} (F : SchwartzMap (Euclid d) ℂ)
    (v xi : Euclid d) :
    ‖NativeFourier.angularFourier (fun x => (∂_{v} F) x) xi‖^2 =
      (inner ℝ xi v)^2 * ‖NativeFourier.angularFourier (fun x => F x) xi‖^2 := by
  rw [tiled_angular_lineDeriv]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- For a complex Schwartz function and a finite list of directions, [the integral of
its squared angular Fourier magnitude weighted by the squared product of frequency inner
products with those directions equals two pi to power d times the integrated squared
magnitude of the successive directional derivatives](goal). -/
lemma tiled_mixed_derivative_plancherel {d : ℕ} (F : SchwartzMap (Euclid d) ℂ)
    (directions : List (Euclid d)) :
    (∫ xi, ((directions.map (fun v => inner ℝ xi v)).prod)^2 *
      ‖NativeFourier.angularFourier (fun x => F x) xi‖^2) =
      (2*Real.pi)^d * ∫ x, ‖(directions.foldr (fun v G => ∂_{v} G) F) x‖^2 := by
  have hpoint (ds : List (Euclid d)) (xi : Euclid d) :
      ‖NativeFourier.angularFourier
        (fun x => (ds.foldr (fun v G => ∂_{v} G) F) x) xi‖^2 =
        ((ds.map (fun v => inner ℝ xi v)).prod)^2 *
          ‖NativeFourier.angularFourier (fun x => F x) xi‖^2 := by
    induction ds with
    | nil => simp
    | cons v ds ih =>
      simp only [List.foldr_cons, tiled_angular_lineDeriv_sq, ih, List.map_cons,
        List.prod_cons, mul_pow, mul_assoc]
  calc
    _ = ∫ xi, ‖NativeFourier.angularFourier
        (fun x => (directions.foldr (fun v G => ∂_{v} G) F) x) xi‖^2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun xi => (hpoint directions xi).symm)
    _ = _ := tiled_angular_plancherel _

/-- For a real Schwartz function and any direction, [taking the directional derivative
after viewing the function as complex valued gives the same Schwartz function as viewing
its real directional derivative as complex valued](goal). -/
lemma tiled_lineDeriv_complexify {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (v : Euclid d) :
    ∂_{v} (f.postcompCLM Complex.ofRealCLM) = (∂_{v} f).postcompCLM Complex.ofRealCLM := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply]
  exact congrArg (fun L : Euclid d →L[ℝ] ℂ => L v)
    ((Complex.ofRealCLM.hasFDerivAt).comp x (f.hasFDerivAt x)).fderiv

/-- For a real Schwartz function and a finite list of directions, [successive
directional differentiation in Schwartz space gives the same ordinary function as
successively evaluating the total derivative in those directions](goal). -/
lemma tiled_mixed_derivative_coe {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (ds : List (Euclid d)) :
    ((ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) : Euclid d → ℝ) =
      ds.foldr (fun v h x => fderiv ℝ h x v) (f : Euclid d → ℝ) := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext x
    simp only [List.foldr_cons, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [ih]

/-- For a real Schwartz function and any coordinate derivative orders, [there exists a
real Schwartz function equal to that mixed coordinate derivative, whose integrated square
times two pi to power d equals the original function's integrated squared angular Fourier
magnitude weighted by the squared coordinate monomial of those orders](goal). -/
lemma tiled_coordinateDerivative_schwartz {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (beta : Fin d → ℕ) :
    ∃ g : SchwartzMap (Euclid d) ℝ, (g : Euclid d → ℝ) = coordinateDerivative d beta f ∧
      (∫ xi, (∏ j, (xi j)^(beta j))^2 * ‖angularFourier d f xi‖^2) =
        (2*Real.pi)^d * ∫ x, (g x)^2 := by
  let js := (List.finRange d).flatMap (fun j => List.replicate (beta j) j)
  let vs := js.map (fun j => (WithLp.toLp 2 (Pi.single j 1) : Euclid d))
  let g := vs.foldr (fun v G => ∂_{v} G) f
  have hcomplex (ds : List (Euclid d)) :
      ds.foldr (fun v G => ∂_{v} G) (f.postcompCLM Complex.ofRealCLM) =
        (ds.foldr (fun v G => ∂_{v} G) f).postcompCLM Complex.ofRealCLM := by
    induction ds with
    | nil => rfl
    | cons v ds ih => simp only [List.foldr_cons, ih, tiled_lineDeriv_complexify]
  refine ⟨g, ?_, ?_⟩
  · simpa only [g, vs, js, coordinateDerivative, List.foldr_map] using tiled_mixed_derivative_coe f vs
  · have h := tiled_mixed_derivative_plancherel (f.postcompCLM Complex.ofRealCLM) vs
    rw [hcomplex] at h
    have hm (xi : Euclid d) : (vs.map (fun v => inner ℝ xi v)).prod =
        ∏ j, (xi j)^(beta j) := by
      have hp (ls : List (Fin d)) :
          (ls.flatMap (fun j => List.replicate (beta j) (xi j))).prod =
            (ls.map (fun j => (xi j)^(beta j))).prod := by
        induction ls with
        | nil => rfl
        | cons j ls ih => simp [ih]
      simp [vs, js, List.map_flatMap, EuclideanSpace.inner_single_right,
        hp, ← Fin.prod_univ_def]
    simpa only [hm, NativeFourier.angularFourier_eq_integral,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, angularFourier] using h

/-- For a real Schwartz function and any coordinate derivative orders, [the integral of
its squared angular Fourier magnitude weighted by the squared coordinate monomial equals
two pi to power d times the integrated square of the corresponding mixed coordinate
derivative](goal). -/
lemma tiled_coordinate_moment_plancherel {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (beta : Fin d → ℕ) :
    (∫ xi, (∏ j, (xi j)^(beta j))^2 * ‖angularFourier d f xi‖^2) =
      (2*Real.pi)^d * ∫ x, (coordinateDerivative d beta f x)^2 := by
  obtain ⟨g, hg, henergy⟩ := tiled_coordinateDerivative_schwartz f beta
  simpa only [← hg] using henergy

/-- For any real function and any coordinate derivative orders, [the closed support of
the mixed coordinate derivative is contained in the closed support of the function](goal). -/
lemma tiled_coordinateDerivative_tsupport {d : ℕ} (f : Euclid d → ℝ)
    (beta : Fin d → ℕ) :
    tsupport (coordinateDerivative d beta f) ⊆ tsupport f := by
  have h (ds : List (Fin d)) :
      tsupport (ds.foldr (fun j g x =>
        fderiv ℝ g x (WithLp.toLp 2 (Pi.single j 1))) f) ⊆ tsupport f := by
    induction ds with
    | nil => exact Set.Subset.rfl
    | cons j ds ih =>
      exact (tsupport_fderiv_apply_subset ℝ _).trans ih
  exact h _

/-- If [the real Schwartz functions have pairwise disjoint closed supports](hyp:hdisjoint),
then [the integrated square of any weighted sum of their mixed coordinate derivatives
equals the sum of the individual derivative squared integrals weighted by the squared
coefficients](goal). -/
lemma tiled_disjoint_coordinate_energy {d : ℕ} {I : Type*} [Fintype I]
    (f : I → SchwartzMap (Euclid d) ℝ)
    (hdisjoint : Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))))
    (beta : Fin d → ℕ) (b : I → ℝ) :
    (∫ x, (∑ i, b i * coordinateDerivative d beta (f i) x)^2) =
      ∑ i, b i^2 * ∫ x, (coordinateDerivative d beta (f i) x)^2 := by
  have hmem (i : I) : MemLp (coordinateDerivative d beta (f i)) 2 volume := by
    obtain ⟨g, hg, _⟩ := tiled_coordinateDerivative_schwartz (f i) beta
    rw [← hg]
    exact g.memLp 2 volume
  apply tiled_disjoint_square_integral volume _ hmem
  intro i j hij
  exact Filter.Eventually.of_forall (fun x => by
    by_cases hi : coordinateDerivative d beta (f i) x = 0
    · exact Or.inl hi
    · right
      by_contra hj
      have hxi := tiled_coordinateDerivative_tsupport (f i) beta
        (subset_closure (show x ∈ Function.support (coordinateDerivative d beta (f i)) from hi))
      have hxj := tiled_coordinateDerivative_tsupport (f j) beta
        (subset_closure (show x ∈ Function.support (coordinateDerivative d beta (f j)) from hj))
      exact Set.disjoint_left.mp (hdisjoint hij) hxi hxj)

end Papers.CateLrNov22.Prior
