module

public import Papers.GeneralFunctional.Helpers.MeasureModel
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!+# Feasible signed directions and modulation

Paths are affine paths of actual finite signed measures. A probability law is
selected only when its signed embedding equals that path. Outside that domain
the path map returns its anchor; local path hypotheses exclude that branch.
Source: `sections/main/structure-agnostic-general.tex:273–331`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For an [anchor probability law](hyp:P), a [finite signed direction](hyp:G), and a [real path time](hyp:t), [the selected probability law along the signed path](goal) realizes the anchor's signed embedding plus time times the direction whenever such a probability law exists. At other times the definition returns the anchor. -/
noncomputable def signedPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (G : SignedMeasure Ω) (t : ℝ) : ProbabilityMeasure Ω :=
  letI : Decidable (∃ R : ProbabilityMeasure Ω,
    (R : Measure Ω).toSignedMeasure = (P : Measure Ω).toSignedMeasure + t • G) :=
    Classical.propDecidable _
  if h : ∃ R : ProbabilityMeasure Ω,
      (R : Measure Ω).toSignedMeasure = (P : Measure Ω).toSignedMeasure + t • G then
    Classical.choose h
  else P

/-- For a [reference measure](hyp:μ) and [two real density versions](hyp:p,q), [the extended density-supremum distance](goal) is the essential supremum of their absolute difference, with infinity allowed. -/
noncomputable def densityDistance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p q : Ω → ℝ) : ℝ≥0∞ := eLpNorm (fun x => p x - q x) ⊤ μ

/-- For a [reference measure](hyp:μ) and an [extended nonnegative function on finite signed measures](hyp:normDirection), [the direction-norm condition](goal) requires vanishing at zero, nondegeneracy, the triangle inequality, absolute real-scalar homogeneity, and domination of the density essential supremum for every integrable signed density. Infinite norm values are allowed. -/
def IsDirectionNorm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (normDirection : SignedMeasure Ω → ℝ≥0∞) : Prop :=
  normDirection 0 = 0 ∧
    (∀ G, normDirection G = 0 → G = 0) ∧
    (∀ G H, normDirection (G + H) ≤ normDirection G + normDirection H) ∧
    (∀ (a : ℝ) G, normDirection (a • G) = ENNReal.ofReal |a| * normDirection G) ∧
    (∀ g : Ω → ℝ, Integrable g μ → eLpNorm g ⊤ μ ≤ normDirection (μ.withDensityᵥ g))

namespace Definitions

-- @node: def:direction-norm
/-- For [training and target reference measures](hyp:μ,μZ), [training and target direction norms](hyp:normG,normK), and [signed directions](hyp:G,K), [the joint direction norm](goal) is the sum of the two component norm values. The inputs assert the [training norm properties](hyp:_hG), [target norm properties](hyp:_hK), and bounded first-coordinate modulation bounds for the [training](hyp:_hmodG) and [target norms](hyp:_hmodK). The sum may be infinite and includes zero directions.

@realizes \mathcal T(the prescribed norm on signed directions) -/
noncomputable def DirectionNorm {Z₁ Z₂ : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ : Measure ((Z₁ × Z₂) × W)) (μZ : Measure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (_hG : IsDirectionNorm μ normG) (_hK : IsDirectionNorm μZ normK)
    (_hmodG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ →
      (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g μ →
        normG (μ.withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (μ.withDensityᵥ g))
    (_hmodK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ →
      (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ, Integrable k μZ →
        normK (μZ.withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK (μZ.withDensityᵥ k))
    (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂)) : ℝ≥0∞ :=
  normG G + normK K

end Definitions

namespace Assumptions

-- @node: ass:joint-direction-mass-and-density
/-- For [training and target reference measures](hyp:μ,μZ) and [finite signed directions](hyp:G,K), [the joint mass and density condition](goal) requires zero total mass in both coordinates. Each direction must have a measurable integrable real density that represents it exactly and has finite essential supremum. -/
def JointDirectionMassAndDensity (μ : Measure (Z × W)) (μZ : Measure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) : Prop :=
  G Set.univ = 0 ∧ K Set.univ = 0 ∧
    (∃ g : Z × W → ℝ, Measurable g ∧ Integrable g μ ∧
      μ.withDensityᵥ g = G ∧ eLpNorm g ⊤ μ < ⊤) ∧
    (∃ k : Z → ℝ, Measurable k ∧ Integrable k μZ ∧
      μZ.withDensityᵥ k = K ∧ eLpNorm k ⊤ μZ < ⊤)

-- @node: ass:joint-direction-local-path
/-- For [training and target references](hyp:μ,μZ), [density selections](hyp:p,q), a [model of law pairs](hyp:model), [anchor laws](hyp:Phat,Qhat), and [signed directions](hyp:G,K), [the local-path condition](goal) requires one positive two-sided time radius with probability-law realizations of both signed affine paths in the model. Their selected density functions have finite density-supremum distance from the corresponding anchor selections. -/
def JointDirectionLocalPath (μ : Measure (Z × W)) (μZ : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
    ∃ P : ProbabilityMeasure (Z × W), ∃ Q : ProbabilityMeasure Z,
      (P : Measure (Z × W)).toSignedMeasure =
        (Phat : Measure (Z × W)).toSignedMeasure + t • G ∧
      (Q : Measure Z).toSignedMeasure = (Qhat : Measure Z).toSignedMeasure + t • K ∧
      (P, Q) ∈ model ∧
      densityDistance μ (p P) (p Phat) < ⊤ ∧ densityDistance μZ (q Q) (q Qhat) < ⊤

end Assumptions

namespace Definitions

/-- For [training and target references](hyp:μ,μZ), [density selections](hyp:p,q), a [model](hyp:model), [anchor probability laws](hyp:Phat,Qhat), and [signed directions](hyp:G,K), [a feasible joint perturbation](goal) combines zero masses and integrable signed density representations with finite essential supremum, together with a common probability-law path of positive radius in the model. The selected density distances along that path are finite.

@realizes G(the signed training direction on the observation space)
@realizes K(the signed target direction on the covariate space)
@realizes H(the signed training direction when named H)
@realizes r_{G,K}(a positive radius in the local-path atom) -/
structure JointPerturbation (μ : Measure (Z × W)) (μZ : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (q : ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (Phat : ProbabilityMeasure (Z × W)) (Qhat : ProbabilityMeasure Z)
    (G : SignedMeasure (Z × W)) (K : SignedMeasure Z) : Prop where
  density : Assumptions.JointDirectionMassAndDensity μ μZ G K
  path : Assumptions.JointDirectionLocalPath μ μZ p q model Phat Qhat G K

end Definitions

-- @env: S3
variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

namespace Definitions

-- @node: def:z1-modulated-measures
/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), [original signed directions](hyp:G,K), [raw density representatives](hyp:g,k), and a [first-coordinate multiplier](hyp:ψ), [the modulated signed measures](goal) multiply each density by the multiplier evaluated at that coordinate. The data include [integrability](hyp:_hg,_hk), [the density representation equalities](hyp:_hG,_hK), [zero masses of the original directions](hyp:_hGzero,_hKzero), [multiplier measurability](hyp:_hψ), and a [pointwise absolute bound](hyp:_hbound) by a [real constant](hyp:C). Centering of the resulting measures is a separate condition.

@realizes G^\psi(the training signed measure with density ψ(z1) g(o))
@realizes K^\psi(the target signed measure with density ψ(z1) k(z)) -/
noncomputable def Z1ModulatedMeasures
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (_hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (_hk : Integrable k (μ₁.prod μ₂))
    (_hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ g = G)
    (_hK : (μ₁.prod μ₂).withDensityᵥ k = K)
    (_hGzero : G Set.univ = 0) (_hKzero : K Set.univ = 0)
    (ψ : Z₁ → ℝ) (_hψ : Measurable ψ) (C : ℝ) (_hbound : ∀ z, |ψ z| ≤ C) :=
  (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o),
    (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z))

end Definitions

namespace Assumptions

-- @node: ass:z1-modulation-path
/-- For [coordinate references](hyp:μ₁,μ₂,μW), a [model of law pairs](hyp:model), [anchor laws](hyp:Phat,Qhat), and [raw direction densities](hyp:g,k), [the modulation-path condition](goal) requires one positive radius that works for every measurable first-coordinate multiplier bounded by one at every point whose two resulting signed measures are centered. Both signed affine paths must have probability-law realizations in the model throughout that radius. -/
def Z1ModulationPath (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ) : Prop :=
  ∃ rmod : ℝ, 0 < rmod ∧ ∀ ψ : Z₁ → ℝ, Measurable ψ →
    (∀ z, |ψ z| ≤ 1) →
    let Gψ := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)
    let Kψ := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
    Gψ Set.univ = 0 → Kψ Set.univ = 0 → ∀ t : ℝ, |t| ≤ rmod →
      ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • Gψ ∧
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Qhat : Measure (Z₁ × Z₂)).toSignedMeasure + t • Kψ ∧ (P, Q) ∈ model

end Assumptions

namespace Definitions

-- @node: def:z1-modulation-closure
/-- For [coordinate references](hyp:μ₁,μ₂,μW), [density selections](hyp:p,q), a [model of law pairs](hyp:model), [anchor laws](hyp:Phat,Qhat), and [signed directions](hyp:G,K), [modulation closure](goal) requires one common path of positive radius for all centered measurable first-coordinate modulations bounded by one at every point. The directions are [feasible](hyp:_hfeasible), and their [density representatives](hyp:g,k) are [integrable](hyp:_hg,_hk) and satisfy the [exact signed-measure representation equalities](hyp:_hG,_hK).

@realizes r_{G,K}^{\mathrm{mod}}(the common positive radius in the path atom) -/
structure Z1ModulationClosure
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (G : SignedMeasure ((Z₁ × Z₂) × W)) (K : SignedMeasure (Z₁ × Z₂))
    (_hfeasible : JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      p q model Phat Qhat G K)
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (_hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (_hk : Integrable k (μ₁.prod μ₂))
    (_hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ g = G)
    (_hK : (μ₁.prod μ₂).withDensityᵥ k = K) : Prop where
  path : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat g k

end Definitions

/-- For an [anchor law](hyp:P), a [signed direction](hyp:G), and a [path time](hyp:t), [existence of a probability law with the required signed affine embedding](hyp:h) ensures that [the selected signed-path law has exactly that embedding](goal). -/
lemma signedPathLaw_realizes {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (G : SignedMeasure Ω) (t : ℝ)
    (h : ∃ R : ProbabilityMeasure Ω,
      (R : Measure Ω).toSignedMeasure = (P : Measure Ω).toSignedMeasure + t • G) :
    (signedPathLaw P G t : Measure Ω).toSignedMeasure =
      (P : Measure Ω).toSignedMeasure + t • G := by
  simp only [signedPathLaw, dif_pos h]
  exact Classical.choose_spec h


/-- For [coordinate reference measures](hyp:μ₁,μ₂,μW), a [signed density](hyp:g) satisfying [integrability](hyp:hg), and a [first-coordinate multiplier](hyp:ψ), [measurability](hyp:hψ) and a [pointwise absolute bound](hyp:hbound) by a [real constant](hyp:C) imply [integrability of the modulated observation density](goal). -/
lemma modulated_density_integrable
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (g : (Z₁ × Z₂) × W → ℝ) (hg : Integrable g ((μ₁.prod μ₂).prod μW))
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hbound : ∀ z, |ψ z| ≤ C) :
    Integrable (fun o => ψ o.1.1 * g o) ((μ₁.prod μ₂).prod μW) := by
  exact hg.bdd_mul
    (hψ.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun o => by
      simpa only [Real.norm_eq_abs] using hbound o.1.1)


end Papers.GeneralFunctional
