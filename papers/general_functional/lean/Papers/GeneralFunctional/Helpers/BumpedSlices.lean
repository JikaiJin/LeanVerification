module

public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.Modulation
public import Papers.GeneralFunctional.PairedBumpComponents

/-!
# General selected slice paths and their conditional derivative claims
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the function `Γ` with type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γ), and [the function `p` with type `(Z₁ × Z₂) × W → ℝ`](hyp:p), and [the function `q` with type `Z₁ × Z₂ → ℝ`](hyp:q), and [the object of type `Z₁ × Z₂` `z`](hyp:z), [Evaluate the fixed slice map Γ at the first covariate, the raw training and target sections at that covariate, and the second covariate](goal).

One fixed selected raw slice map, including its target argument. -/
-- @realizes \Gamma_\eta(one fixed selected map of the two raw sections)
def rawEta (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (z : Z₁ × Z₂) : ℝ :=
  Γ z.1 (fun zw => p ((z.1, zw.1), zw.2)) (fun z₂ => q (z.1, z₂)) z.2

namespace Assumptions
/-- For [the reference measure `μ₁`](hyp:μ₁), and [the reference measure `μ₂`](hyp:μ₂), and [the reference measure `μW`](hyp:μW), and [the set `M`](hyp:M), and [the set `model`](hyp:model), and [the function `η` with type `ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ`](hyp:η), and [the function `Γ` with type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γ), [Require every admissible raw presentation to give a measurable raw slice nuisance agreeing almost everywhere with the statistical nuisance](goal).

A.e. statistical agreement on every admissible raw presentation. -/
def BumpedSliceDependence
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (η : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∀ P Q p q, AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
    Measurable (rawEta Γ p q) ∧ η P Q =ᵐ[μ₁.prod μ₂] rawEta Γ p q
-- @node: ass:bumped-slice-perturbation
/-- For [the observation reference measure `μ`](hyp:μ), [the covariate reference measure `μZ`](hyp:μZ), [the training density selector `p`](hyp:p), [the target density selector `q`](hyp:q), [the set of training-and-target law pairs `model`](hyp:model), [the training law `P`](hyp:P), [the target law `Q`](hyp:Q), [the training-and-target raw direction pair `d`](hyp:d), define [measurability and integrability of both raw density directions together with actual joint and target law realizations of their signed perturbation in the model](goal). -/
def BumpedSlicePerturbation
    (μ : Measure ((Z₁ × Z₂) × W)) (μZ : Measure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  Measurable d.1 ∧ Integrable d.1 μ ∧ Measurable d.2 ∧ Integrable d.2 μZ ∧
  Definitions.JointPerturbation μ μZ p q model P Q (μ.withDensityᵥ d.1) (μZ.withDensityᵥ d.2)
/-- Assume [the function `Γ` of type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γ); [the function `p` of type `(Z₁ × Z₂) × W → ℝ`](hyp:p); [the function `q` of type `Z₁ × Z₂ → ℝ`](hyp:q); [the raw direction density pair `d`](hyp:d); [the real parameter `ct`](hyp:ct). Then [The slice-invariance condition says the raw nuisance computed from both affine density perturbations equals its base value at every point for every time with `|t| ≤ ct`](goal). -/
def BumpedSliceInvarianceSubcase
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct → ∀ z,
    rawEta Γ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z =
      rawEta Γ p q z
/-- For [the function `Γ` with input and output type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γ); [the function `p` with input and output type `(Z₁ × Z₂) × W → ℝ`](hyp:p); [the function `q` with input and output type `Z₁ × Z₂ → ℝ`](hyp:q); [the pair of raw direction densities `d`](hyp:d), [At every covariate, the selected raw nuisance is differentiable at time zero along the simultaneous affine path with direction d](goal). -/
def BumpedSliceFirstDerivative
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∀ z, DifferentiableAt ℝ (fun t => rawEta Γ
    (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z) 0
/-- For [the function `Γ` with type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:Γ), and [the function `p` with type `(Z₁ × Z₂) × W → ℝ`](hyp:p), and [the function `q` with type `Z₁ × Z₂ → ℝ`](hyp:q), and [the pair of raw training and target direction densities `d₀, d₁`](hyp:d₀,d₁), [Require the first bumped-slice derivative along the second direction to exist throughout some positive open segment in the first direction, and require its resulting pointwise derivative in the first direction to exist at zero](goal). -/
def BumpedSliceSecondDerivative
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) : Prop :=
  (∃ a : ℝ, 0 < a ∧ ∀ s : ℝ, |s| < a →
    BumpedSliceFirstDerivative Γ (Definitions.affineDensity p d₀.1 s)
      (Definitions.affineDensity q d₀.2 s) d₁) ∧
    ∀ z, DifferentiableAt ℝ (fun s => rawFirst (rawEta Γ)
      (Definitions.affineDensity p d₀.1 s) (Definitions.affineDensity q d₀.2 s) d₁ z) 0
/-- For [the reference measure `μ₁`](hyp:μ₁), and [the reference measure `μ₂`](hyp:μ₂), and [the reference measure `μW`](hyp:μW), and [the set `M`](hyp:M), and [the set `model`](hyp:model), and [the probability law `P`](hyp:P), and [the probability law `Q`](hyp:Q), and [the function `p` with type `(Z₁ × Z₂) × W → ℝ`](hyp:p), and [the function `q` with type `Z₁ × Z₂ → ℝ`](hyp:q), and [the pair of raw training and target direction densities `d₀, d₁`](hyp:d₀,d₁), and [the function `ψ` with type `Z₁ → ℝ`](hyp:ψ), [Require a positive common radius on which the two modulated directions form a presented feasible rectangle](goal).

Feasible bumped neighborhoods for the actual derivatives. -/
def Bk4
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ PresentedRectangle μ₁ μ₂ μW M model P Q p q
    (modulateRaw ψ d₀) (modulateRaw ψ d₁) r r
end Assumptions

set_option linter.unusedSectionVars false in
/-- Assume [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB). Then [Literal path identities and the three separately conditional conclusions.
No modulated identity is a premise](goal).

The conclusion in notation is `have ψ := Definitions.GeneralPairedBump m hm B hB signs; (∀ (t : ℝ) (z₁ : Z₁), Definitions.ConditionalDensitySlices (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) (Definitions.affineDensity q (modulateRaw ψ d₀).2 t) z₁ = Definitions.ConditionalDensitySlices (Definitions.affineDensity p d₀.1 (t * ψ z₁)) (Definitions.affineDensity q d₀.2 (t * ψ z₁)) z₁) ∧ (Assumptions.BumpedSliceInvarianceSubcase Γ p q d₀ ct → Assumptions.BumpedSliceInvarianceSubcase Γ p q (modulateRaw ψ d₀) ct) ∧ (Assumptions.BumpedSliceFirstDerivative Γ p q d₀ → ∀ (z : Z₁ × Z₂), rawFirst (rawEta Γ) p q (modulateRaw ψ d₀) z = ψ z.1 * rawFirst (rawEta Γ) p q d₀ z) ∧ (Assumptions.BumpedSliceSecondDerivative Γ p q d₀ d₁ → ∀ (z : Z₁ × Z₂), rawSecond (rawEta Γ) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z = ψ z.1 ^ 2 * rawSecond (rawEta Γ) p q d₀ d₁ z)`. -/
lemma BumpedSlice
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool) (ct : ℝ) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    (∀ t z₁, Definitions.ConditionalDensitySlices
      (Definitions.affineDensity p (modulateRaw ψ d₀).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d₀).2 t) z₁ =
      Definitions.ConditionalDensitySlices
        (Definitions.affineDensity p d₀.1 (t * ψ z₁))
        (Definitions.affineDensity q d₀.2 (t * ψ z₁)) z₁) ∧
    (Assumptions.BumpedSliceInvarianceSubcase Γ p q d₀ ct →
      Assumptions.BumpedSliceInvarianceSubcase Γ p q (modulateRaw ψ d₀) ct) ∧
    (Assumptions.BumpedSliceFirstDerivative Γ p q d₀ →
      ∀ z, rawFirst (rawEta Γ) p q (modulateRaw ψ d₀) z =
        ψ z.1 * rawFirst (rawEta Γ) p q d₀ z) ∧
    (Assumptions.BumpedSliceSecondDerivative Γ p q d₀ d₁ →
      ∀ z, rawSecond (rawEta Γ) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
        ψ z.1 ^ 2 * rawSecond (rawEta Γ) p q d₀ d₁ z) := by
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  have hnorm (x : Z₁) : |ψ x| = 1 := by
    have hsquare := PairedBumpComponents.bump_square_one hm B hB signs x
    change ψ x ^ 2 = 1 at hsquare
    nlinarith [sq_abs (ψ x), abs_nonneg (ψ x)]
  have hpath (s : ℝ) (z : Z₁ × Z₂) :
      rawEta Γ (Definitions.affineDensity p (modulateRaw ψ d₀).1 s)
        (Definitions.affineDensity q (modulateRaw ψ d₀).2 s) z =
      rawEta Γ (Definitions.affineDensity p d₀.1 (s * ψ z.1))
        (Definitions.affineDensity q d₀.2 (s * ψ z.1)) z :=
    modulated_alpha_path_eq Γ p d₀.1 q d₀.2 ψ s z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t z₁
    apply Prod.ext
    · funext zw
      simp only [Definitions.ConditionalDensitySlices, Definitions.affineDensity, modulateRaw]
      ring
    · funext z₂
      simp only [Definitions.ConditionalDensitySlices, Definitions.affineDensity, modulateRaw]
      ring
  · intro hinv t ht z
    rw [hpath]
    exact hinv (t * ψ z.1) (by simpa only [abs_mul, hnorm, mul_one] using ht) z
  · intro hfirst z
    have hbase := (hfirst z).hasDerivAt
    have h := modulated_alpha_hasDerivAt Γ p d₀.1 q d₀.2 ψ z _ hbase
    exact h.deriv
  · intro _ z
    let f : ℝ → ℝ → ℝ := fun s t => rawEta Γ
      (Definitions.affineDensity (Definitions.affineDensity p d₀.1 s) d₁.1 t)
      (Definitions.affineDensity (Definitions.affineDensity q d₀.2 s) d₁.2 t) z
    have heq (s t : ℝ) :
        rawEta Γ
          (Definitions.affineDensity
            (Definitions.affineDensity p (modulateRaw ψ d₀).1 s) (modulateRaw ψ d₁).1 t)
          (Definitions.affineDensity
            (Definitions.affineDensity q (modulateRaw ψ d₀).2 s) (modulateRaw ψ d₁).2 t) z =
        f (s * ψ z.1) (t * ψ z.1) := by
      dsimp only [f, rawEta]
      congr 2
      · funext zw
        simp only [Definitions.affineDensity, modulateRaw]
        ring
      · funext z₂
        simp only [Definitions.affineDensity, modulateRaw]
        ring
    change deriv (fun s => deriv (fun t => rawEta Γ
      (Definitions.affineDensity
        (Definitions.affineDensity p (modulateRaw ψ d₀).1 s) (modulateRaw ψ d₁).1 t)
      (Definitions.affineDensity
        (Definitions.affineDensity q (modulateRaw ψ d₀).2 s) (modulateRaw ψ d₁).2 t) z) 0) 0 = _
    calc
      _ = deriv (fun s => deriv (fun t => f (s * ψ z.1) (t * ψ z.1)) 0) 0 := by
        congr 1
        funext s
        congr 1
        funext t
        exact heq s t
      _ = ψ z.1 ^ 2 * deriv (fun s => deriv (f s) 0) 0 := mixed_deriv_rescaled f (ψ z.1)
      _ = _ := rfl


end Papers.GeneralFunctional
