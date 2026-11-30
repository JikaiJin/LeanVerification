module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Papers.GeneralFunctional.NoShiftComponents
public import Papers.GeneralFunctional.Helpers.MeasureModel

/-!
# Marginalization and modulation in the no-shift model

Paper-owned supplementary obligation from the no-shift coupling remark,
`sections/main/structure-agnostic-general.tex:313–318`.
These identities use actual signed density measures. They apply to the
paper's feasible directions by their integrability and bounded-modulation
conditions, without adding a coupling or rate assumption to a theorem.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]

/-- Assume [absolute integrability (`Integrable g ((μ₁.prod μ₂).prod μW)`)](hyp:hg). Then [The actual signed training marginal has the integrated density](goal).

In notation: `(((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst = (μ₁.prod μ₂).withDensityᵥ fun z => ∫ (w : W), g (z, w) ∂μW`. -/
lemma signed_density_marginal
    (g : (Z₁ × Z₂) × W → ℝ) (hg : Integrable g ((μ₁.prod μ₂).prod μW)) :
    (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst =
      (μ₁.prod μ₂).withDensityᵥ (fun z => ∫ w, g (z, w) ∂μW) := by
  exact NoShiftComponents.density_marginal (μ₁.prod μ₂) μW g hg

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signed_marginal_modulation_commutes in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [integrability expressed by `Integrable g ((μ₁.prod μ₂).prod μW)`](hyp:hg), and [measurability of `ψ`](hyp:hψ), and [the quantified bounds and implications `∀ z, |ψ z| ≤ C`](hyp:hbound). Then [Marginalization commutes with every bounded measurable Z1 modulation,
including the zero modulation and signed or zero direction densities](goal).

The conclusion in notation is `(((μ₁.prod μ₂).prod μW).withDensityᵥ fun o => ψ o.1.1 * g o).map Prod.fst = (μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * ∫ (w : W), g (z, w) ∂μW`. -/
lemma signed_marginal_modulation_commutes
    (g : (Z₁ × Z₂) × W → ℝ) (hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    (((μ₁.prod μ₂).prod μW).withDensityᵥ
      (fun o => ψ o.1.1 * g o)).map Prod.fst =
    (μ₁.prod μ₂).withDensityᵥ
      (fun z => ψ z.1 * ∫ w, g (z, w) ∂μW) := by
  exact NoShiftComponents.marginal_modulation_commutes μ₁ μ₂ μW g hg ψ hψ C hbound

-- keep: Currently unused saved-checkpoint/API compatibility endpoint signed_affine_path_no_shift in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`p` is integrable under `((μ₁.prod μ₂).prod μW)`](hyp:hp); [`g` is integrable under `((μ₁.prod μ₂).prod μW)`](hyp:hg). Then [The marginal of the actual affine signed path is the affine path of marginals. On admissible probability paths this is exactly Q = P_Z and K = G_Z](goal). -/
lemma signed_affine_path_no_shift
    (p g : (Z₁ × Z₂) × W → ℝ)
    (hp : Integrable p ((μ₁.prod μ₂).prod μW))
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (t : ℝ) :
    ((((μ₁.prod μ₂).prod μW).withDensityᵥ p) +
      t • (((μ₁.prod μ₂).prod μW).withDensityᵥ g)).map Prod.fst =
    (μ₁.prod μ₂).withDensityᵥ (fun z => ∫ w, p (z, w) ∂μW) +
      t • (μ₁.prod μ₂).withDensityᵥ (fun z => ∫ w, g (z, w) ∂μW) := by
  exact NoShiftComponents.affine_density_path_marginal (μ₁.prod μ₂) μW p g hp hg t

-- keep: Currently unused saved-checkpoint/API compatibility endpoint no_shift_direction_of_nonzero_path in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [nonvanishing `t ≠ 0`](hyp:ht); [the equality `VectorMeasure.map (↑P).toSignedMeasure Prod.fst = (↑Q).toSignedMeasure`](hyp:hbase); [the equality `VectorMeasure.map ((↑P).toSignedMeasure + t • G) Prod.fst = (↑Q).toSignedMeasure + t • K`](hyp:hpath). Then [Conversely, coupling at the base and at any nonzero admissible scalar
forces the target direction to equal the training marginal direction](goal).
Source: `sections/main/structure-agnostic-general.tex:313–318`.
The equalities concern the signed embeddings of the actual probability laws;
no positivity assumption on a direction is needed.

In notation: `K = VectorMeasure.map G Prod.fst`. -/
lemma no_shift_direction_of_nonzero_path
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
    (t : ℝ) (ht : t ≠ 0)
    (hbase : (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure.map Prod.fst =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure)
    (hpath : ((P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • G).map Prod.fst =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • K) :
    K = G.map Prod.fst := by
  exact (NoShiftComponents.coupled_direction_eq_of_nonzero_step
    (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure G
    (Q : Measure (Z₁ × Z₂)).toSignedMeasure K Prod.fst t ht hbase hpath).symm

-- keep: Currently unused saved-checkpoint/API compatibility endpoint modulated_no_shift_direction_of_nonzero_path in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [absolute integrability (`Integrable g ((μ₁.prod μ₂).prod μW)`)](hyp:hg); [measurability (`Measurable ψ`)](hyp:hψ); [the quantified bounds `∀ (z : Z₁), |ψ z| ≤ C`](hyp:hbound); [nonvanishing `t ≠ 0`](hyp:ht); [the equality `VectorMeasure.map (↑P).toSignedMeasure Prod.fst = (↑Q).toSignedMeasure`](hyp:hbase); [the equality `VectorMeasure.map ((↑P).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ fun o => ψ o.1.1 * g o) Prod.fst = (↑Q).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * k z`](hyp:hpath). Then [The modulated target signed-density measure equals the signed measure whose density is the same modulation times the outcome integral of the training density direction](goal).

The converse also applies to any centered modulation on an admissible
nonzero path. This includes zero direction densities and zero modulations.
Source: `sections/main/structure-agnostic-general.tex:313–318`.

In notation: `((μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * k z) = (μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * ∫ (w : W), g (z, w) ∂μW`. -/
lemma modulated_no_shift_direction_of_nonzero_path
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (_hk : Integrable k (μ₁.prod μ₂))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C)
    (t : ℝ) (ht : t ≠ 0)
    (hbase : (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure.map Prod.fst =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure)
    (hpath : ((P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o))).map
        Prod.fst =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z))) :
    (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z) =
      (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * ∫ w, g (z, w) ∂μW) := by
  have hdir := NoShiftComponents.coupled_direction_eq_of_nonzero_step
    (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o))
    (Q : Measure (Z₁ × Z₂)).toSignedMeasure
    ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z))
    Prod.fst t ht hbase hpath
  exact hdir.symm.trans
    (NoShiftComponents.marginal_modulation_commutes μ₁ μ₂ μW g hg ψ hψ C hbound)

/-- [The signed embedding of the actual probability marginal equals the signed pushforward of the training law](goal). -/
lemma training_marginal_signed_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure (A × B)) :
    (P : Measure (A × B)).toSignedMeasure.map Prod.fst = (trainingMarginal P : Measure A).toSignedMeasure := by
  ext s hs
  rw [VectorMeasure.map_apply _ measurable_fst hs,
    Measure.toSignedMeasure_apply_measurable (measurable_fst hs),
    Measure.toSignedMeasure_apply_measurable hs]
  change (P : Measure (A × B)).real (Prod.fst ⁻¹' s) = (Measure.map Prod.fst (P : Measure (A × B))).real s
  rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst hs]

/-- Assume [the identity `Q = trainingMarginal P`](hyp:hQ), and [the identity `S = trainingMarginal R`](hyp:hS), and [nonvanishing or inequality `t ≠ 0`](hyp:ht), and [the identity `(R : Measure (A × B)).toSignedMeasure = (P : Measure (A × B)).toSignedMeasure + t • G`](hyp:hR), and [the identity `(S : Measure A).toSignedMeasure = (Q : Measure A).toSignedMeasure + t • K`](hyp:hSaff). Then [Actual coupled probability endpoints at a nonzero affine step force the target direction to equal the training marginal direction](goal).

The conclusion in notation is `K = VectorMeasure.map G Prod.fst`. -/
lemma no_shift_direction_of_probability_endpoints {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (P R : ProbabilityMeasure (A × B)) (Q S : ProbabilityMeasure A)
    (hQ : Q = trainingMarginal P) (hS : S = trainingMarginal R)
    (G : SignedMeasure (A × B)) (K : SignedMeasure A)
    (t : ℝ) (ht : t ≠ 0)
    (hR : (R : Measure (A × B)).toSignedMeasure = (P : Measure (A × B)).toSignedMeasure + t • G)
    (hSaff : (S : Measure A).toSignedMeasure = (Q : Measure A).toSignedMeasure + t • K) :
    K = G.map Prod.fst := by
  have hbase : (P : Measure (A × B)).toSignedMeasure.map Prod.fst = (Q : Measure A).toSignedMeasure := by
    rw [hQ]; exact training_marginal_signed_map P
  have hpath : ((P : Measure (A × B)).toSignedMeasure + t • G).map Prod.fst =
      (Q : Measure A).toSignedMeasure + t • K := by
    rw [← hR, ← hSaff, hS]
    exact training_marginal_signed_map R
  exact (NoShiftComponents.coupled_direction_eq_of_nonzero_step
    (P : Measure (A × B)).toSignedMeasure G (Q : Measure A).toSignedMeasure K Prod.fst t ht hbase hpath).symm

omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- Assume [integrability expressed by `Integrable g ((μ₁.prod μ₂).prod μW)`](hyp:hg), and [integrability expressed by `Integrable k (μ₁.prod μ₂)`](hyp:hk), and [measurability of `ψ`](hyp:hψ), and [the quantified bounds and implications `∀ z, |ψ z| ≤ C`](hyp:hbound). Then [Bounded measurable modulation preserves the actual integrability of both direction densities](goal).

The conclusion in notation is `Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) ∧ Integrable (fun z => ψ z.1 * k z) (μ₁.prod μ₂)`. -/
lemma modulated_no_shift_integrable
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (hk : Integrable k (μ₁.prod μ₂))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) ∧
      Integrable (fun z => ψ z.1 * k z) (μ₁.prod μ₂) := by
  constructor
  · apply hg.bdd_mul (c := C) ((hψ.comp measurable_fst).comp measurable_fst).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun o => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound o.1.1
  · apply hk.bdd_mul (c := C) (hψ.comp measurable_fst).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hbound z.1

/-- With [absolute integrability of `g` under `((μ₁.prod μ₂).prod μW)`](hyp:hg); [absolute integrability of `k` under `(μ₁.prod μ₂)`](hyp:hk); [the equality `(μ₁.prod μ₂).withDensityᵥ k = (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst`](hyp:hdir); [measurability of `ψ`](hyp:hψ); [for every `(z : Z₁)`, the bound `|ψ z| ≤ C`](hyp:hbound), [The existing signed marginal relation is preserved by the same bounded modulation in both coordinates](goal). -/
lemma modulated_no_shift_marginal
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (hk : Integrable k (μ₁.prod μ₂))
    (hdir : (μ₁.prod μ₂).withDensityᵥ k = (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    ((((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)).map Prod.fst) =
      (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z) := by
  have heq : k =ᵐ[μ₁.prod μ₂] fun z => ∫ w, g (z, w) ∂μW :=
    hk.ae_eq_of_withDensityᵥ_eq hg.integral_prod_left
      (hdir.trans (NoShiftComponents.density_marginal (μ₁.prod μ₂) μW g hg))
  apply (NoShiftComponents.marginal_modulation_commutes μ₁ μ₂ μW g hg ψ hψ C hbound).trans
  apply WithDensityᵥEq.congr_ae
  filter_upwards [heq] with z hz
  rw [hz]

/-- With [the equality `Q = trainingMarginal P`](hyp:hQ); [absolute integrability of `g` under `((μ₁.prod μ₂).prod μW)`](hyp:hg); [absolute integrability of `k` under `(μ₁.prod μ₂)`](hyp:hk); [the equality `(μ₁.prod μ₂).withDensityᵥ k = (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst`](hyp:hdir); [measurability of `ψ`](hyp:hψ); [for every `(z : Z₁)`, the bound `|ψ z| ≤ C`](hyp:hbound), [The actual modulated pair has equal total masses and satisfies the no-shift coupling identity on every signed affine path](goal). -/
lemma no_shift_modulated_pair
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hQ : Q = trainingMarginal P)
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (hk : Integrable k (μ₁.prod μ₂))
    (hdir : (μ₁.prod μ₂).withDensityᵥ k = (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
    let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
    Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) ∧
      Integrable (fun z => ψ z.1 * k z) (μ₁.prod μ₂) ∧
      Gψ.map Prod.fst = Kψ ∧ (Gψ Set.univ = 0 ↔ Kψ Set.univ = 0) ∧
      ∀ t : ℝ, ((P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • Gψ).map Prod.fst =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • Kψ := by
  let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
  let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
  have hi := modulated_no_shift_integrable μ₁ μ₂ μW g k hg hk ψ hψ C hbound
  have hmod : Gψ.map Prod.fst = Kψ := modulated_no_shift_marginal μ₁ μ₂ μW g k hg hk hdir ψ hψ C hbound
  have hmass : Gψ Set.univ = Kψ Set.univ := by
    rw [← hmod, VectorMeasure.map_apply _ measurable_fst MeasurableSet.univ]
    simp
  have hbase : (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure.map Prod.fst = (Q : Measure (Z₁ × Z₂)).toSignedMeasure := by
    rw [hQ]
    exact training_marginal_signed_map P
  refine ⟨hi.1, hi.2, hmod, ?_, ?_⟩
  · rw [hmass]
  · intro t
    rw [VectorMeasure.map_add, VectorMeasure.map_smul, hbase, hmod]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint no_shift_modulation_from_probability_path in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the equality `Q = trainingMarginal P`](hyp:hQ); [the equality `S = trainingMarginal R`](hyp:hS); [absolute integrability (`Integrable g ((μ₁.prod μ₂).prod μW)`)](hyp:hg); [absolute integrability (`Integrable k (μ₁.prod μ₂)`)](hyp:hk); [nonvanishing `t₀ ≠ 0`](hyp:ht₀); [the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + t₀ • ((μ₁.prod μ₂).prod μW).withDensityᵥ g`](hyp:hR); [the equality `(↑S).toSignedMeasure = (↑Q).toSignedMeasure + t₀ • (μ₁.prod μ₂).withDensityᵥ k`](hyp:hSaff); [measurability (`Measurable ψ`)](hyp:hψ); [the quantified bounds `∀ (z : Z₁), |ψ z| ≤ C`](hyp:hbound). Then [Actual feasible probability endpoints imply the complete modulated marginal, centering and affine-coupling conclusions](goal).

In notation: `have Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ fun o => ψ o.1.1 * g o; have Kψ := (μ₁.prod μ₂).withDensityᵥ fun z => ψ z.1 * k z; Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) ∧ Integrable (fun z => ψ z.1 * k z) (μ₁.prod μ₂) ∧ Gψ.map Prod.fst = Kψ ∧ (Gψ Set.univ = 0 ↔ Kψ Set.univ = 0) ∧ ∀ (t : ℝ), VectorMeasure.map ((↑P).toSignedMeasure + t • Gψ) Prod.fst = (↑Q).toSignedMeasure + t • Kψ`. -/
lemma no_shift_modulation_from_probability_path
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (hQ : Q = trainingMarginal P) (hS : S = trainingMarginal R)
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (hk : Integrable k (μ₁.prod μ₂))
    (t₀ : ℝ) (ht₀ : t₀ ≠ 0)
    (hR : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t₀ • (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hSaff : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t₀ • ((μ₁.prod μ₂).withDensityᵥ k))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
    let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
    Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) ∧
      Integrable (fun z => ψ z.1 * k z) (μ₁.prod μ₂) ∧
      Gψ.map Prod.fst = Kψ ∧ (Gψ Set.univ = 0 ↔ Kψ Set.univ = 0) ∧
      ∀ t : ℝ, ((P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • Gψ).map Prod.fst =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • Kψ := by
  have hdir := no_shift_direction_of_probability_endpoints P R Q S hQ hS
    (((μ₁.prod μ₂).prod μW).withDensityᵥ g) ((μ₁.prod μ₂).withDensityᵥ k) t₀ ht₀ hR hSaff
  exact no_shift_modulated_pair μ₁ μ₂ μW P Q hQ g k hg hk hdir ψ hψ C hbound

/-- Assume [`(P : Measure (A × B)).toSignedMeasure.map Prod.fst` equals `(Q : Measure A).toSignedMeasure`](hyp:h). Then [Equality of the actual signed marginal embeddings implies equality of the original probability marginals](goal). -/
lemma probability_marginal_of_signed_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure (A × B)) (Q : ProbabilityMeasure A)
    (h : (P : Measure (A × B)).toSignedMeasure.map Prod.fst = (Q : Measure A).toSignedMeasure) :
    Q = trainingMarginal P := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (h.symm.trans (training_marginal_signed_map P))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint no_shift_modulated_probability_coupling in NoShiftCoupling; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`Q` equals `trainingMarginal P`](hyp:hQ); [`g` is integrable under `((μ₁.prod μ₂).prod μW)`](hyp:hg); [`k` is integrable under `(μ₁.prod μ₂)`](hyp:hk); [`(μ₁.prod μ₂).withDensityᵥ k` equals `(((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst`](hyp:hdir); [`ψ` is measurable](hyp:hψ); [for every `z`, `|ψ z|` is at most `C`](hyp:hbound); [`(R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure` equals `(P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o))`](hyp:hR); [`(S : Measure (Z₁ × Z₂)).toSignedMeasure` equals `(Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z))`](hyp:hS). Then [Whenever the modulated affine endpoints are probability laws, their actual no-shift coupling follows from the original marginal direction relation](goal). -/
lemma no_shift_modulated_probability_coupling
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hQ : Q = trainingMarginal P)
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Integrable g ((μ₁.prod μ₂).prod μW)) (hk : Integrable k (μ₁.prod μ₂))
    (hdir : (μ₁.prod μ₂).withDensityᵥ k = (((μ₁.prod μ₂).prod μW).withDensityᵥ g).map Prod.fst)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C)
    (t : ℝ) (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))
    (hR : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)))
    (hS : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z))) :
    S = trainingMarginal R := by
  apply probability_marginal_of_signed_map R S
  rw [hR, hS]
  exact (no_shift_modulated_pair μ₁ μ₂ μW P Q hQ g k hg hk hdir ψ hψ C hbound).2.2.2.2 t

end Papers.GeneralFunctional
