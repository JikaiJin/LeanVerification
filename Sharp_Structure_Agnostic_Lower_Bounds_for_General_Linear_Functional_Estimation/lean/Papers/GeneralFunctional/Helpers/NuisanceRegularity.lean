module

public import Papers.GeneralFunctional.Helpers.PathRegularity

/-!
# Nuisance differentiability and uniform bounds

Statistical paths use L2 classes of the same selected Gamma versions of
literal affine presentations. The finite-norm and feasible-path domains are shared across
these atoms. Source: Assumption regularity, items (1)--(3).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

open Classical in
/-- For [a reference measure](hyp:μ) and [a raw real-valued function](hyp:f), [the presentation-to-L2 construction](goal) returns the function class when it has a finite L2 witness and returns zero otherwise. The admitted-path regularity conditions supply L2 membership on their neighborhoods. -/
noncomputable def presentationL2 {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (f : Z → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

/-- For [a fixed reference measure](hyp:μ), [a raw nuisance map](hyp:η), [base raw densities](hyp:p,q), and [a direction](hyp:d), [the statistical first derivative construction](goal) differentiates the L2-valued affine presentation path at zero. The path first passes through presentationL2. Its derivative existence and local L2 membership are separate regularity requirements. -/
noncomputable def nuisanceFirst {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) : Lp ℝ 2 μ :=
  deriv (fun t => presentationL2 μ
    (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) 0

/-- For [a fixed reference measure](hyp:μ), [a raw nuisance map](hyp:η), [base raw densities](hyp:p,q), and [outer and inner directions](hyp:d₀,d₁), [the statistical mixed derivative construction](goal) differentiates the L2-valued first derivative along the outer affine perturbation at zero. The inner derivative keeps direction d1 fixed. -/
noncomputable def nuisanceSecond {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d₀ d₁ : RawDirection Z W) : Lp ℝ 2 μ :=
  deriv (fun s => nuisanceFirst μ η (Definitions.affineDensity p d₀.1 s)
    (Definitions.affineDensity q d₀.2 s) d₁) 0

/-- For [a reference measure](hyp:μ), [raw nuisance map](hyp:η), [base density functions](hyp:p,q), and [a direction](hyp:d), [the selected first-derivative function](goal) is the chosen function representative of nuisanceFirst. Pointwise scalar derivatives of raw representatives are separate constructions; this definition selects a representative of an L2 derivative class. -/
noncomputable def l2First {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W) : Z → ℝ :=
  nuisanceFirst μ η p q d

/-- For [a reference measure](hyp:μ), [raw nuisance map](hyp:η), [base density functions](hyp:p,q), and [outer and inner directions](hyp:d₀,d₁), [the selected mixed-derivative function](goal) is the chosen function representative of nuisanceSecond. The derivative class uses the indicated order of its two directions. -/
noncomputable def l2Second {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d₀ d₁ : RawDirection Z W) : Z → ℝ :=
  nuisanceSecond μ η p q d₀ d₁

/-- For [a reference measure](hyp:μ), [raw nuisance map](hyp:η), [base raw densities](hyp:p,q), [an admitted direction set](hyp:S), and [an admitted-pair relation](hyp:R), [the L2 directional regularity condition](goal) requires base L2 membership, first derivatives along admitted directions and ordered mixed derivatives along admitted pairs. Positive open neighborhoods carry L2 witnesses, and the inner derivative exists throughout each admitted rectangle. The first derivative is linear on its allowed domain, and the second derivative is linear in each direction on the corresponding allowed pairs. Pointwise raw derivatives are separate constructions. -/
def RawC2At {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ)
    (S : Set (RawDirection Z W)) (R : RawDirection Z W → RawDirection Z W → Prop) : Prop :=
  MemLp (η p q) 2 μ ∧
  (∀ d ∈ S,
    (∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a →
      MemLp (η (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t)) 2 μ) ∧
    HasDerivAt (fun t => presentationL2 μ
      (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (nuisanceFirst μ η p q d) 0) ∧
  (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s t : ℝ, |s| < a → |t| < b →
      MemLp (η (Definitions.twoParameterDensity p d₀.1 d₁.1 s t)
        (Definitions.twoParameterDensity q d₀.2 d₁.2 s t)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ
        (η (Definitions.twoParameterDensity p d₀.1 d₁.1 s v)
          (Definitions.twoParameterDensity q d₀.2 d₁.2 s v)))
        (deriv (fun v => presentationL2 μ
          (η (Definitions.twoParameterDensity p d₀.1 d₁.1 s v)
            (Definitions.twoParameterDensity q d₀.2 d₁.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst μ η (Definitions.affineDensity p d₀.1 s)
      (Definitions.affineDensity q d₀.2 s) d₁) (nuisanceSecond μ η p q d₀ d₁) 0) ∧
  LinearOnDomain S (fun d => nuisanceFirst μ η p q d) ∧
  (∀ d₀ ∈ S, LinearOnDomain {d₁ | d₁ ∈ S ∧ R d₀ d₁}
    (fun d₁ => nuisanceSecond μ η p q d₀ d₁)) ∧
  (∀ d₁ ∈ S, LinearOnDomain {d₀ | d₀ ∈ S ∧ R d₀ d₁}
    (fun d₀ => nuisanceSecond μ η p q d₀ d₁))

/-- For [admitted directions and pairs](hyp:S,R) and [first and second values](hyp:f,g),
[one common algebraic linear map and one common bilinear map realize those values
on the admitted domain](goal). Their values elsewhere are unconstrained, and no
continuity or norm bound outside the domain is imposed. -/
def CommonDerivativeOperatorsOn {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (S : Set E) (R : E → E → Prop)
    (f : E → F) (g : E → E → F) : Prop :=
  ∃ L : E →ₗ[ℝ] F, ∃ B : E →ₗ[ℝ] (E →ₗ[ℝ] F),
    (∀ d ∈ S, L d = f d) ∧
    (∀ d ∈ S, ∀ e ∈ S, R d e → B d e = g d e)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonDerivativeOperatorsOn_first_linearOnDomain in NuisanceRegularity; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [Common algebraic operator witnesses](hyp:h) imply [the conditional first
linearity identities used by the existing computational profile](goal). -/
lemma commonDerivativeOperatorsOn_first_linearOnDomain
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {S : Set E} {R : E → E → Prop} {f : E → F} {g : E → E → F}
    (h : CommonDerivativeOperatorsOn S R f g) : LinearOnDomain S f := by
  obtain ⟨L,_B,hf,_hg⟩ := h
  constructor
  · intro x hx y hy hxy
    rw [← hf (x+y) hxy,L.map_add,hf x hx,hf y hy]
  · intro a x hx hax
    rw [← hf (a • x) hax,L.map_smul,hf x hx]


namespace Assumptions

/-- For [an anchor training law fixing the L2 reference marginal](hyp:Phat), [law-indexed L2 regression and auxiliary maps](hyp:γ,α), [base training and target laws](hyp:P,Q), [two training signed directions](hyp:G₀,G₁), [two target signed directions](hyp:K₀,K₁), and [four proposed L2 derivative values](hyp:dγ,dα,ddγ,ddα), [the first two values equal the derivatives at zero along direction one and the last two equal the iterated derivatives, direction zero outermost and direction one innermost, of the actual signed-law paths](goal). Regression paths use only the training law. Existence and linearity are separate regularity requirements; these equations alone use totalized derivative notation. -/
def Pin79 {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (Phat : ProbabilityMeasure (Z × Ω))
    (γ : ProbabilityMeasure (Z × Ω) → Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (α : ProbabilityMeasure (Z × Ω) → ProbabilityMeasure Z →
      Lp ℝ 2 (trainingMarginal Phat : Measure Z))
    (P : ProbabilityMeasure (Z × Ω)) (Q : ProbabilityMeasure Z)
    (G₀ G₁ : SignedMeasure (Z × Ω)) (K₀ K₁ : SignedMeasure Z)
    (dγ dα ddγ ddα : Lp ℝ 2 (trainingMarginal Phat : Measure Z)) : Prop :=
  dγ = deriv (fun t => γ (signedPathLaw P G₁ t)) 0 ∧
  dα = deriv (fun t => α (signedPathLaw P G₁ t) (signedPathLaw Q K₁ t)) 0 ∧
  ddγ = deriv (fun s => deriv (fun t =>
    γ (signedPathLaw (signedPathLaw P G₀ s) G₁ t)) 0) 0 ∧
  ddα = deriv (fun s => deriv (fun t =>
    α (signedPathLaw (signedPathLaw P G₀ s) G₁ t)
      (signedPathLaw (signedPathLaw Q K₀ s) K₁ t)) 0) 0

end Assumptions

section Local

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (r ct : ℝ)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- For [the regression slice-value map](hyp:valueγ), [a raw training density](hyp:p), and [a target-density slot](hyp:_q), [the raw regression construction](goal) applies the selected regression map to the training density. The target-density argument is ignored. This is a function construction, with regularity asserted separately. -/
def rawGamma (p : (Z₁ × Z₂) × W → ℝ) (_q : Z₁ × Z₂ → ℝ) : Z₁ × Z₂ → ℝ :=
  Definitions.selectedGamma valueγ p

/-- For [the auxiliary slice-value map](hyp:valueα) and [raw training and target densities](hyp:p,q), [the raw auxiliary construction](goal) applies the selected auxiliary map to both literal density sections. No derivative existence is part of this definition. -/
def rawAlpha (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) : Z₁ × Z₂ → ℝ :=
  Definitions.selectedAlpha valueα p q

/-- Fix [reference measures](hyp:μ₁,μ₂,μW), [the raw slice class and model](hyp:M,model), and [anchor raw density functions](hyp:phat,qhat). Take [base laws and their raw densities](hyp:P,Q,p,q), [two raw directions](hyp:d₀,d₁), and [a density-distance cap](hyp:r). Then [the regular-rectangle condition](goal) requires positive parameter radii and an actual presented rectangle. Both two-parameter density distances stay inside the same anchor neighborhood throughout that closed rectangle. Finiteness of direction sizes is a separate requirement. -/
def RegularRectangle (P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    PresentedRectangle μ₁ μ₂ μW M model P Q p q d₀ d₁ a b ∧
    ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
      densityDistance ((μ₁.prod μ₂).prod μW)
        (Definitions.twoParameterDensity p d₀.1 d₁.1 s t) phat ≤ ENNReal.ofReal r ∧
      densityDistance (μ₁.prod μ₂)
        (Definitions.twoParameterDensity q d₀.2 d₁.2 s t) qhat ≤ ENNReal.ofReal r

namespace Assumptions

/-- For [reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor raw density functions](hyp:phat,qhat), [training and target direction-size functions](hyp:normG,normK), [a density-distance cap](hyp:r), and [the two nuisance slice-value maps](hyp:valueγ,valueα), [nuisance directional regularity](goal) requires RawC2At for both rawGamma and rawAlpha at every regular base. The admitted directions have finite size and positive feasible segments, and mixed pairs admit regular rectangles. These are L2 derivatives under the product covariate reference μ₁ times μ₂, with the domain and pair relation specified at each base. -/
def NuisanceTwiceDifferentiable : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    RawC2At (μ₁.prod μ₂) (rawGamma valueγ) p q S R ∧
      RawC2At (μ₁.prod μ₂) (rawAlpha valueα) p q S R

/-- For [the same regular bases and finite feasible domains](hyp:μ₁,μ₂,μW,M,model,phat,qhat,normG,normK,r),
[nuisance differentiability has common linear first and bilinear second operators
for both nuisance maps at each base](goal). The existing directional profile is
retained; operator agreement is required only on admitted directions and pairs. -/
-- @node: ass:nuisance-twice-differentiable
def NuisanceTwiceDifferentiableWithOperators : Prop :=
  NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK r valueγ valueα ∧
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    CommonDerivativeOperatorsOn S R
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p q)
      (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) p q) ∧
    CommonDerivativeOperatorsOn S R
      (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p q)
      (nuisanceSecond (μ₁.prod μ₂) (rawAlpha valueα) p q)

/-- [The complete nuisance condition](hyp:h) supplies [the existing weaker
computational profile](goal), so closed rate proofs can be reused. -/
lemma NuisanceTwiceDifferentiableWithOperators.to_legacy
    (h : NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model phat qhat
      normG normK r valueγ valueα) :
    NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK r valueγ valueα := h.1

-- @node: ass:nuisance-derivatives-bounded
/-- For [reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor raw density functions](hyp:phat,qhat), [training and target direction-size functions](hyp:normG,normK), [a density-distance cap](hyp:r), and [the two nuisance slice-value maps](hyp:valueγ,valueα), use [an anchor training law](hyp:Phat) and [derivative-bound coefficients](hyp:L₁,L₂). Then [the nuisance derivative-bound condition](goal) bounds the sum of the two selected first-derivative essential norms by ofReal(L₁*size(d)). For admitted mixed pairs, the sum of the selected second-derivative essential norms is bounded by ofReal(L₂*size(d0)*size(d1)). These norms use the fixed anchor training marginal; coefficient positivity is recorded separately. -/
def NuisanceDerivativesBounded (L₁ L₂ : ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    (∀ d, LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d →
      eLpNorm (l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d)
        ⊤ (trainingMarginal Phat : Measure _) +
        eLpNorm (l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d)
          ⊤ (trainingMarginal Phat : Measure _) ≤
          ENNReal.ofReal (L₁ * rawDirectionNorm μ₁ μ₂ μW normG normK d)) ∧
    (∀ d₀ d₁,
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀ →
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
      RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁ →
      eLpNorm (l2Second (μ₁.prod μ₂) (rawGamma valueγ) p q d₀ d₁)
        ⊤ (trainingMarginal Phat : Measure _) +
        eLpNorm (l2Second (μ₁.prod μ₂) (rawAlpha valueα) p q d₀ d₁)
          ⊤ (trainingMarginal Phat : Measure _) ≤
          ENNReal.ofReal (L₂ * rawDirectionNorm μ₁ μ₂ μW normG normK d₀ *
            rawDirectionNorm μ₁ μ₂ μW normG normK d₁))

-- @node: ass:nuisance-taylor-remainders
/-- For [reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor raw density functions](hyp:phat,qhat), [training and target direction-size functions](hyp:normG,normK), [a density-distance cap](hyp:r), and [the two nuisance slice-value maps](hyp:valueγ,valueα), use [the anchor training law](hyp:Phat), [path cap](hyp:ct), and [quadratic coefficient](hyp:L₂). Then [the nuisance Taylor condition](goal) bounds the sum of both L2 remainder norms along every admitted path by ofReal(L₂*t^2*size(d)^2). The linear terms use the selected L2 first derivatives, and both errors are measured under the fixed anchor marginal. -/
def NuisanceTaylorRemainders (L₂ : ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    ∀ d a t, RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct
      P Q p q d a t →
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawGamma valueγ p q z -
        t * l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d z) 2 (trainingMarginal Phat : Measure _) +
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity p d.1 t)
      (Definitions.affineDensity q d.2 t) z - rawAlpha valueα p q z -
        t * l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d z) 2 (trainingMarginal Phat : Measure _) ≤
      ENNReal.ofReal (L₂ * t ^ 2 * (rawDirectionNorm μ₁ μ₂ μW normG normK d) ^ 2)

-- @node: ass:first-derivative-changes
/-- For [reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor raw density functions](hyp:phat,qhat), [training and target direction-size functions](hyp:normG,normK), [a density-distance cap](hyp:r), and [the two nuisance slice-value maps](hyp:valueγ,valueα), use [the anchor training law](hyp:Phat), [path cap](hyp:ct), and [variation coefficient](hyp:L₁). [The first-derivative variation condition](goal) bounds the maximum of the regression and auxiliary derivative-change essential norms by ofReal(L₁*abs(t)*size(d0)*size(d1)). The moving direction follows an admitted path, and the comparison direction is locally feasible at both the original and shifted bases. The norms use the fixed anchor training marginal. -/
def FirstDerivativeChanges (L₁ : ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    ∀ d₀ d₁ a t, RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct
      P Q p q d₀ a t →
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) t)
      (Definitions.affineDensity p d₀.1 t) (Definitions.affineDensity q d₀.2 t) d₁ →
    max (eLpNorm (fun z =>
      l2First (μ₁.prod μ₂) (rawGamma valueγ) (Definitions.affineDensity p d₀.1 t)
        (Definitions.affineDensity q d₀.2 t) d₁ z - l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d₁ z)
          ⊤ (trainingMarginal Phat : Measure _))
      (eLpNorm (fun z =>
      l2First (μ₁.prod μ₂) (rawAlpha valueα) (Definitions.affineDensity p d₀.1 t)
        (Definitions.affineDensity q d₀.2 t) d₁ z - l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d₁ z)
          ⊤ (trainingMarginal Phat : Measure _)) ≤
      ENNReal.ofReal (L₁ * |t| * rawDirectionNorm μ₁ μ₂ μW normG normK d₀ *
        rawDirectionNorm μ₁ μ₂ μW normG normK d₁)

-- @node: ass:pin-33
/-- For [reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor raw density functions](hyp:phat,qhat), [training and target direction-size functions](hyp:normG,normK), [a density-distance cap](hyp:r), and [the two nuisance slice-value maps](hyp:valueγ,valueα), use [the anchor training law](hyp:Phat), [path cap](hyp:ct), and [variation coefficient](hyp:L₁). [The pinned first-variation reading](goal) repeats the admitted-path and endpoint-feasibility conditions of FirstDerivativeChanges with exactly the same maximum of derivative-change norms and coefficient. It refers to the same selected L2 derivative representatives and anchor marginal. -/
def Pin33 (L₁ : ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    ∀ d₀ d₁ a t, RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct
      P Q p q d₀ a t →
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2) t)
      (Definitions.affineDensity p d₀.1 t) (Definitions.affineDensity q d₀.2 t) d₁ →
    max (eLpNorm (fun z =>
      l2First (μ₁.prod μ₂) (rawGamma valueγ) (Definitions.affineDensity p d₀.1 t)
        (Definitions.affineDensity q d₀.2 t) d₁ z - l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d₁ z)
          ⊤ (trainingMarginal Phat : Measure _))
      (eLpNorm (fun z =>
      l2First (μ₁.prod μ₂) (rawAlpha valueα) (Definitions.affineDensity p d₀.1 t)
        (Definitions.affineDensity q d₀.2 t) d₁ z - l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d₁ z)
          ⊤ (trainingMarginal Phat : Measure _)) ≤
      ENNReal.ofReal (L₁ * |t| * rawDirectionNorm μ₁ μ₂ μW normG normK d₀ *
        rawDirectionNorm μ₁ μ₂ μW normG normK d₁)

end Assumptions
end Local
end Papers.GeneralFunctional
