module
public import Papers.CateLrNov22.Prior.Helpers.TiledIntegerEnergy
public import Papers.CateLrNov22.Prior.Helpers.PeriodicEnergyInterpolation
public import Papers.CateLrNov22.Prior.Helpers.PeriodicRepresentatives

/-! Measure-preserving cube/torus transport for the exact periodic Fourier coefficients.
Adapted locally from the preserved PeriodicCubeMeasure and PeriodicCubeInverse proofs.
No old-paper module is imported. Endpoint faces are handled by explicit a.e. inverse identities.
-/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open LineDeriv
open scoped BigOperators
noncomputable section

/-- For every continuous real function on Euclidean space, [the squared magnitudes
of its periodic Fourier coefficients sum to the integral of its square over the
unit cube](goal). -/
lemma periodic_fourier_parseval {d : ℕ} (F : C(Euclid d, ℝ)) :
    HasSum (fun k : Fin d → ℤ => ‖periodicFourierCoefficient d F k‖^2)
      (∫ x : Cube d, (F (cubeEuclid d x))^2 ∂cubeMeasure d) := by
  let f : C(Cube d, ℂ) := ⟨fun x => (F (cubeEuclid d x) : ℂ), by
    unfold cubeEuclid
    fun_prop⟩
  let u : Lp ℂ 2 (cubeMeasure d) := f.toLp 2 (cubeMeasure d) ℂ
  have hrepr (k : Fin d → ℤ) :
      (PeriodicCubeTransport.cubeFourierBasis d).repr u k =
        periodicFourierCoefficient d F k := by
    rw [PeriodicCubeTransport.cubeFourierBasis_repr_integral]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp (𝕜 := ℂ) (p := 2) (cubeMeasure d)] with x hx
    rw [hx]
    rfl
  have hp := (PeriodicCubeTransport.cubeFourierBasis d).hasSum_inner_mul_inner u u
  have hterm (k : Fin d → ℤ) :
      RCLike.re (inner ℂ u (PeriodicCubeTransport.cubeFourierBasis d k) *
        inner ℂ (PeriodicCubeTransport.cubeFourierBasis d k) u) =
          ‖periodicFourierCoefficient d F k‖^2 := by
    rw [← inner_conj_symm (𝕜 := ℂ) u (PeriodicCubeTransport.cubeFourierBasis d k),
      ← HilbertBasis.repr_apply_apply, hrepr, ← RCLike.inner_apply']
    exact inner_self_eq_norm_sq _
  have hnorm : RCLike.re (inner ℂ u u) = ∫ x : Cube d, ‖u x‖^2 ∂cubeMeasure d := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
    simp only [inner_self_eq_norm_sq]
  have hparseval : HasSum
      (fun k : Fin d → ℤ => ‖periodicFourierCoefficient d F k‖^2)
      (∫ x : Cube d, ‖u x‖^2 ∂cubeMeasure d) := by
    simpa only [hterm, hnorm] using RCLike.hasSum_re ℂ hp
  convert hparseval using 1
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (𝕜 := ℂ) (p := 2) (cubeMeasure d)] with x hx
  rw [hx]
  simp only [f, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For every continuous real function on Euclidean space, [the square of its
periodic Sobolev norm of order zero equals the integral of its square over the
unit cube](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma periodicNorm_zero_sq {d : ℕ} (F : C(Euclid d, ℝ)) :
    periodicNorm d 0 F ^ 2 =
      ∫ x : Cube d, (F (cubeEuclid d x))^2 ∂cubeMeasure d := by
  unfold periodicNorm
  simp only [Real.rpow_zero, one_mul]
  rw [Real.sq_sqrt (tsum_nonneg (fun k => sq_nonneg _))]
  exact (periodic_fourier_parseval F).tsum_eq

/-- In any dimension, [embedding the unit cube in Euclidean space sends its
product uniform probability measure to Lebesgue measure restricted to the closed
unit cube](goal). -/
lemma cubeEuclid_measurePreserving (d : ℕ) :
    MeasurePreserving (cubeEuclid d) (cubeMeasure d)
      ((volume : Measure (Euclid d)).restrict {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}) := by
  have hbox : MeasurableSet {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
    convert MeasurableSet.iInter (fun j : Fin d =>
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).preimage
        (show Measurable (fun x : Euclid d => x j) by fun_prop)) using 1
    ext x
    simp
  have hbase : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ))
      volume (volume : Measure (Euclid d)) := by
    convert! PiLp.volume_preserving_toLp (Fin d)
    exact BorelSpace.measurable_eq.symm
  have hLp := hbase.restrict_preimage hbox
  have hreal : MeasurePreserving (fun x : Cube d => fun j => (x j : ℝ))
      (cubeMeasure d)
      ((volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi (fun _ => Set.Icc 0 1))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ (fun _ => unitInterval.measurePreserving_coe)
  have heq : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹'
      {x : Euclid d | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext x
    change (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ↔
      ∀ j ∈ (Set.univ : Set (Fin d)), x j ∈ Set.Icc (0 : ℝ) 1
    simp only [Set.mem_univ, forall_const]
  rw [heq] at hLp
  exact hLp.comp hreal

/-- If [a function with values in a complete real normed space vanishes outside
the closed unit cube](hyp:hf), [its integral under the cube's product uniform
measure equals its integral over all Euclidean space](goal). -/
lemma cube_integral_supported {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Euclid d → E)
    (hf : ∀ x, ¬ (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → f x = 0) :
    (∫ x : Cube d, f (cubeEuclid d x) ∂cubeMeasure d) = ∫ x, f x := by
  have hcont : Continuous (cubeEuclid d) := by unfold cubeEuclid; fun_prop
  have hinj : Function.Injective (cubeEuclid d) := by
    intro x y h
    funext j
    exact Subtype.ext (congrArg (fun z : Euclid d => z j) h)
  rw [(cubeEuclid_measurePreserving d).integral_comp
    (hcont.isClosedEmbedding hinj).measurableEmbedding f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf

/-- If [a continuous real function vanishes outside the closed unit cube](hyp:hF),
[its periodic Fourier coefficient at any integer frequency vector equals its
angular Fourier transform at two pi times that vector](goal). -/
lemma periodic_coefficient_supported {d : ℕ} (F : C(Euclid d, ℝ))
    (hF : ∀ x, ¬ (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → F x = 0)
    (k : Fin d → ℤ) :
    periodicFourierCoefficient d F k =
      angularFourier d F (WithLp.toLp 2 (fun j => 2*Real.pi*(k j : ℝ))) := by
  have hphase (x : Euclid d) :
      -(Complex.I)*(inner ℝ x (WithLp.toLp 2 (fun j => 2*Real.pi*(k j : ℝ))) : ℂ) =
        -2*Real.pi*Complex.I*(∑ j, (k j : ℝ)*x j : ℝ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold angularFourier
  simp_rw [hphase]
  rw [← cube_integral_supported
    (fun x => Complex.exp (-2*Real.pi*Complex.I*(∑ j, (k j : ℝ)*x j : ℝ)) * (F x : ℂ))
    (fun x hx => by rw [hF x hx]; simp)]
  unfold periodicFourierCoefficient
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

/-- For a real Schwartz function and any finite list of derivative directions,
[the squared magnitude of the angular Fourier transform of the iterated
directional derivative equals the original squared transform magnitude times
the square of the product of the inner products of the frequency with those
directions](goal). -/
lemma tiled_mixed_derivative_fourier_sq {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (ds : List (Euclid d)) (xi : Euclid d) :
    ‖angularFourier d (ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) xi‖^2 =
      ((ds.map (fun v => inner ℝ xi v)).prod)^2 * ‖angularFourier d f xi‖^2 := by
  have hcomplex (ls : List (Euclid d)) :
      ls.foldr (fun v G => ∂_{v} G) (f.postcompCLM Complex.ofRealCLM) =
        (ls.foldr (fun v G => ∂_{v} G) f).postcompCLM
          Complex.ofRealCLM := by
    induction ls with
    | nil => rfl
    | cons v ls ih => simp only [List.foldr_cons, ih, tiled_lineDeriv_complexify]
  have h (ls : List (Euclid d)) :
      ‖NativeFourier.angularFourier
        (fun x => (ls.foldr (fun v G => ∂_{v} G)
          (f.postcompCLM Complex.ofRealCLM)) x) xi‖^2 =
        ((ls.map (fun v => inner ℝ xi v)).prod)^2 * ‖angularFourier d f xi‖^2 := by
    induction ls with
    | nil => simp [NativeFourier.angularFourier_eq_integral, angularFourier]
    | cons v ls ih =>
      simp only [List.foldr_cons, tiled_angular_lineDeriv_sq, ih, List.map_cons,
        List.prod_cons, mul_pow, mul_assoc]
  simpa only [hcomplex, NativeFourier.angularFourier_eq_integral,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, angularFourier] using h ds

/-- For a real Schwartz function and any finite list of derivative directions,
[the closed support of the iterated directional derivative is contained in the
closed support of the original function](goal). -/
lemma tiled_mixed_derivative_tsupport {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (ds : List (Euclid d)) :
    tsupport (ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) ⊆ tsupport f := by
  induction ds with
  | nil => exact Set.Subset.rfl
  | cons v ds ih =>
    have h := tsupport_fderiv_apply_subset ℝ
      (f := fun x => (ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) x) v
    change tsupport (fun x => fderiv ℝ
      (fun y => (ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) y) x v) ⊆
        tsupport f
    exact h.trans ih

/-- If [a real Schwartz function has closed support contained in the closed unit
cube](hyp:hf), then, for any finite list of derivative directions, [its squared
periodic Fourier coefficients, weighted by the square of the product of the
inner products of two pi times the integer frequency with those directions,
sum to the whole-space integral of the squared iterated directional
derivative](goal). -/
lemma periodic_mixed_derivative_parseval {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (hf : tsupport f ⊆ {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1})
    (ds : List (Euclid d)) :
    HasSum (fun k : Fin d → ℤ =>
      ((ds.map (fun v => inner ℝ (WithLp.toLp 2 (fun j => 2*Real.pi*(k j : ℝ))) v)).prod)^2 *
        ‖periodicFourierCoefficient d f.toContinuousMap k‖^2)
      (∫ x, (ds.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) x ^ 2) := by
  let g : SchwartzMap (Euclid d) ℝ := ds.foldr (fun v G => ∂_{v} G) f
  have hgf : tsupport g ⊆ tsupport f := tiled_mixed_derivative_tsupport f ds
  have hzero (F : SchwartzMap (Euclid d) ℝ) (hF : tsupport F ⊆ tsupport f)
      (x : Euclid d) (hx : ¬ (∀ j, x j ∈ Set.Icc (0 : ℝ) 1)) : F x = 0 := by
    by_contra hn
    exact hx (hf (hF (subset_closure hn)))
  have hid (k : Fin d → ℤ) :
      ‖periodicFourierCoefficient d g.toContinuousMap k‖^2 =
        ((ds.map (fun v => inner ℝ (WithLp.toLp 2 (fun j => 2*Real.pi*(k j : ℝ))) v)).prod)^2 *
          ‖periodicFourierCoefficient d f.toContinuousMap k‖^2 := by
    rw [periodic_coefficient_supported g.toContinuousMap (hzero g hgf),
      periodic_coefficient_supported f.toContinuousMap (hzero f Set.Subset.rfl)]
    exact tiled_mixed_derivative_fourier_sq f ds _
  have hi : (∫ x : Cube d, g (cubeEuclid d x)^2 ∂cubeMeasure d) = ∫ x, g x^2 :=
    cube_integral_supported (fun x => g x^2) (fun x hx => by rw [hzero g hgf x hx]; simp)
  have hp := periodic_fourier_parseval g.toContinuousMap
  change HasSum (fun k => ‖periodicFourierCoefficient d g.toContinuousMap k‖^2)
    (∫ x : Cube d, g (cubeEuclid d x)^2 ∂cubeMeasure d) at hp
  rw [hi] at hp
  simpa only [hid] using hp

/-- If [a real Schwartz function has closed support contained in the closed unit
cube](hyp:hf), then, for any nonnegative integer derivative order in each
coordinate, [its squared periodic Fourier coefficients weighted by the squared
product of the corresponding powers of two pi times each integer frequency
coordinate sum to the whole-space integral of the squared coordinate
derivative](goal). -/
lemma periodic_coordinate_moment_parseval {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (hf : tsupport f ⊆ {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1})
    (beta : Fin d → ℕ) :
    HasSum (fun k : Fin d → ℤ => (∏ j, (2*Real.pi*(k j : ℝ))^(beta j))^2 *
      ‖periodicFourierCoefficient d f.toContinuousMap k‖^2)
      (∫ x, (coordinateDerivative d beta f x)^2) := by
  let js := (List.finRange d).flatMap (fun j => List.replicate (beta j) j)
  let vs := js.map (fun j => (WithLp.toLp 2 (Pi.single j 1) : Euclid d))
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
  have hg : ((vs.foldr (fun v G => ∂_{v} G) f : SchwartzMap (Euclid d) ℝ) : Euclid d → ℝ) =
      coordinateDerivative d beta f := by
    simpa only [vs, js, coordinateDerivative, List.foldr_map] using tiled_mixed_derivative_coe f vs
  simpa only [hm, hg] using periodic_mixed_derivative_parseval f hf vs

/-- For every nonnegative integer order and integer frequency vector, [the power
of one plus four pi squared times the sum of squared frequency coordinates
equals the multinomial sum of squared coordinate monomials in two pi times
the frequency vector, with an additional constant coordinate accounting for
the remaining order](goal). -/
lemma periodic_integer_weight_expansion {d : ℕ} (j : ℕ) (k : Fin d → ℤ) :
    (1+4*Real.pi^2*∑ i, (k i : ℝ)^2)^j =
      ∑ b ∈ (Finset.univ : Finset (Option (Fin d))).piAntidiag j,
        (Nat.multinomial Finset.univ b : ℝ) * (∏ i, (2*Real.pi*(k i : ℝ))^(b (some i)))^2 := by
  have hn : ‖(WithLp.toLp 2 (fun i => 2*Real.pi*(k i : ℝ)) : Euclid d)‖^2 =
      4*Real.pi^2*∑ i, (k i : ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hn] using tiled_integer_weight_expansion j
    (WithLp.toLp 2 (fun i => 2*Real.pi*(k i : ℝ)) : Euclid d)

/-- If [a real Schwartz function has closed support contained in the closed unit
cube](hyp:hf), then, for every nonnegative integer order, [its squared periodic
Fourier coefficients weighted by that power of one plus four pi squared times
the sum of squared frequency coordinates sum to the multinomially weighted
sum of whole-space squared derivative integrals over all coordinate derivative
orders up to that order](goal). -/
lemma periodic_integer_energy_parseval {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (hf : tsupport f ⊆ {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) (j : ℕ) :
    HasSum (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ i, (k i : ℝ)^2)^(j : ℝ) *
        ‖periodicFourierCoefficient d f.toContinuousMap k‖^2)
      (∑ b ∈ (Finset.univ : Finset (Option (Fin d))).piAntidiag j,
        (Nat.multinomial Finset.univ b : ℝ) *
          ∫ x, (coordinateDerivative d (fun i => b (some i)) f x)^2) := by
  classical
  have h := hasSum_sum (s := (Finset.univ : Finset (Option (Fin d))).piAntidiag j)
    (fun b _ => (periodic_coordinate_moment_parseval f hf (fun i => b (some i))).mul_left
      (Nat.multinomial Finset.univ b : ℝ))
  convert h using 1
  · rfl
  funext k
  rw [Real.rpow_natCast, periodic_integer_weight_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- If [a real Schwartz function has closed support contained in the closed unit
cube](hyp:hf), then, for every nonnegative integer order, [its periodic Sobolev
energy series is summable, and its squared periodic Sobolev norm multiplied by
two pi to the dimension equals the integral of its squared angular Fourier
transform weighted by that power of one plus squared Euclidean frequency
norm](goal). -/
lemma periodic_integer_energy_eq_angular {d : ℕ} (f : SchwartzMap (Euclid d) ℝ)
    (hf : tsupport f ⊆ {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) (j : ℕ) :
    Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ i, (k i : ℝ)^2)^(j : ℝ) *
        ‖periodicFourierCoefficient d f.toContinuousMap k‖^2) ∧
    (2*Real.pi)^d * periodicNorm d j f.toContinuousMap ^ 2 =
      ∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d f xi‖^2 := by
  have h := periodic_integer_energy_parseval f hf j
  refine ⟨h.summable, ?_⟩
  rw [periodicNorm_sq, h.tsum_eq, tiled_integer_energy_expansion]

universe u

/-- For a real Schwartz function and [a nonnegative smoothness order](hyp:ha),
[there is a nonnegative constant such that every finite family of translated
dilations at a common positive scale at most one, with pairwise disjoint closed
supports and a real linear combination supported in the closed unit cube, has
a summable periodic Sobolev energy series and squared periodic Sobolev norm at
most that constant times the scale to the power dimension minus twice the
smoothness order times the sum of squared coefficients](goal). -/
lemma periodic_tiled_schwartz_energy {d : ℕ} (phi : SchwartzMap (Euclid d) ℝ)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type u) [Fintype I],
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 → ∀ centers : I → Euclid d,
      ∀ F : I → SchwartzMap (Euclid d) ℝ,
      (∀ i x, F i x = phi (eps⁻¹ • (x - centers i))) →
      Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))) →
      ∀ b : I → ℝ,
      tsupport (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) ⊆
        {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} →
      Summable (fun k : Fin d → ℤ =>
        (1+4*Real.pi^2*∑ i, (k i : ℝ)^2)^alpha *
          ‖periodicFourierCoefficient d
            (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap k‖^2) ∧
      periodicNorm d alpha (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap ^ 2 ≤
        C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  let E (j : ℕ) :=
    (∫ xi, (1+‖xi‖^2)^(j : ℝ) * ‖angularFourier d phi xi‖^2) / (2*Real.pi)^d
  have hp : 0 < (2*Real.pi)^d := by positivity
  have hE (j : ℕ) : 0 ≤ E j :=
    div_nonneg (integral_nonneg (fun xi =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))) hp.le
  have hint (j : ℕ) (I : Type u) [Fintype I] (eps : ℝ) (heps : 0 < eps) (heps1 : eps ≤ 1)
      (centers : I → Euclid d) (F : I → SchwartzMap (Euclid d) ℝ)
      (hF : ∀ i x, F i x = phi (eps⁻¹ • (x - centers i)))
      (hdis : Pairwise (fun i k => Disjoint (tsupport (F i)) (tsupport (F k))))
      (b : I → ℝ) (hsupp : tsupport (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) ⊆
        {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
      Summable (fun k : Fin d → ℤ =>
        (1+4*Real.pi^2*∑ i, (k i : ℝ)^2)^(j : ℝ) *
          ‖periodicFourierCoefficient d
            (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap k‖^2) ∧
      periodicNorm d j (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap ^ 2 ≤
        E j * eps^((d : ℝ)-2*j) * ∑ i, b i^2 := by
    have h := periodic_integer_energy_eq_angular (∑ i, b i • F i) hsupp j
    have hb := tiled_dilated_integer_energy phi F centers eps heps heps1 hF hdis b j
    refine ⟨h.1, ?_⟩
    calc
      _ = (∫ xi, (1+‖xi‖^2)^(j : ℝ) *
          ‖angularFourier d (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ) xi‖^2) /
            (2*Real.pi)^d := (eq_div_iff hp.ne').mpr (by simpa only [mul_comm] using h.2)
      _ ≤ _ := div_le_div_of_nonneg_right hb hp.le
      _ = _ := by dsimp only [E]; ring
  let j := (⌊alpha⌋).toNat
  have hj : (j : ℝ) = (⌊alpha⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)
  by_cases halpha : alpha = (⌊alpha⌋ : ℝ)
  · refine ⟨E j, hE j, ?_⟩
    intro I inst eps heps heps1 centers F hF hdis b hsupp
    simpa only [hj, ← halpha] using hint j I eps heps heps1 centers F hF hdis b hsupp
  · refine ⟨(E j)^(1-(alpha-(⌊alpha⌋ : ℝ))) * (E (j+1))^(alpha-(⌊alpha⌋ : ℝ)),
      mul_nonneg (Real.rpow_nonneg (hE j) _) (Real.rpow_nonneg (hE (j+1)) _), ?_⟩
    intro I inst eps heps heps1 centers F hF hdis b hsupp
    have h0 := hint j I eps heps heps1 centers F hF hdis b hsupp
    have h1 := hint (j+1) I eps heps heps1 centers F hF hdis b hsupp
    exact periodic_tiled_fractional_energy
      (∑ i, b i • F i : SchwartzMap (Euclid d) ℝ).toContinuousMap
      alpha eps (∑ i, b i^2) (E j) (E (j+1)) heps
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (hE j) (hE (j+1))
      (by simpa only [hj] using h0.1)
      (by simpa only [Nat.cast_add, Nat.cast_one, hj] using h1.1)
      (by simpa only [hj] using h0.2)
      (by simpa only [Nat.cast_add, Nat.cast_one, hj] using h1.2)

end
end Papers.CateLrNov22.Prior
