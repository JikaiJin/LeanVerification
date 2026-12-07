module

public import Papers.GeneralFunctional.CertifiedNormalizationComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalCase1Aux
public import Papers.GeneralFunctional.PhysicalAffinePathComponents
public import Papers.GeneralFunctional.EqdJointFamilyComponents
public import Papers.GeneralFunctional.AcceptedSourceReadings
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Papers.GeneralFunctional.FixedKernelCanonicalSourceComponents
public import Papers.GeneralFunctional.SourcePin70Components
public import Papers.GeneralFunctional.T22
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Papers.GeneralFunctional.AlignmentV2SourceOwnerComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalBk4Components
public import Papers.GeneralFunctional.AlignmentV2PredicateBindings
public import Papers.GeneralFunctional.NormedBumpedSliceScopeReviewProposal

/-!
# AlignmentV2SupportComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section SupportPacket0


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PhysicalAffinePathComponents

/-- For [the outer probability reference](hyp:μX), [the anchor law and raw density](hyp:P,p), and [density bounds, derivative budgets and quantile level](hyp:l,u,CX,CY₁,CY₂,q), assume [the interior quantile condition](hyp:hq), [the density representation](hyp:hp), [the original density differentiability](hyp:hc), [positive density bounds](hyp:hb), [positive derivative budgets](hyp:hd), and [the original bounded continuous mixed anchor derivatives](hyp:hmixed). Then [one signed direction, its measurable integrable finite-norm density, one positive cap and the same represented physical affine path retain zero row mass, density-at-moving-quantile invariance and positive anchor-prefix mass for every physical covariate-dose point, while every path time with absolute value at most that cap satisfies the accepted joint source slice domain at every outer covariate](goal). -/
-- @node: thm:cor-eqd-alpha-invariant-perturbation
theorem SourceCorEqdAlphaInvariantPerturbationJoint {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    -- @realizes \hat H_0(constructed feasible signed training measure)
    -- @realizes \hat h_0(single measurable signed density shared by all three conclusions)
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      ∃ ct : ℝ, 0 < ct ∧
      ∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,
      RepresentedPhysicalAffinePath μX P H pa h ct rawPath ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0) ∧
      (∀ s : ℝ, |s| ≤ ct →
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
          (signedPathLaw P H s) (rawPath s) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧
        EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧
        (∀ x, SourceAcceptedReadings.SourcePinOwner5 l u CX CY₁ CY₂
          (fun z : ℝ × ℝ => rawPath s ((x,z.1),z.2))) ∧
        ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          let γs := eqdQuantileRaw (rawPath s) q (x, t)
          rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) =
          eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)) := by
  obtain ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,hPin,hzero,hPaths,hPref,_hDirectionJoint,_hDirectionValue⟩ :=
    EqdJointFamilyBridge.CorEqdAlphaInvariantPerturbationJoint μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,?_,hzero,?_,hPref⟩
  · exact represented_physical_path_of_global μX P H _ h ct rawPath hPin
      (fun s hs => (hPaths s hs).1)
  · intro s hs
    obtain ⟨hRep,hWeak,hSmooth,hJoint,hQuantile⟩ := hPaths s hs
    refine ⟨hRep,hWeak,hSmooth,?_,hQuantile⟩
    intro x
    have hI := EqdPresentationSlicesDraft.smooth_slice_integrable (rawPath s) hRep.1
      l u CX CY₁ CY₂ hSmooth hb.1 x
    have hSource := EqdJointFamilyBridge.joint_slice_member_source_plan l u CX CY₁ CY₂ hb.1
      (fun z : ℝ × ℝ => rawPath s ((x,z.1),z.2))
      ⟨⟨fun _unit => hSmooth x,hI⟩,hJoint.2 x⟩
    change EqdJointSliceScopeProposal.sourceCanonicalJointSliceDomain l u CX CY₁ CY₂
      (fun z : ℝ × ℝ => rawPath s ((x,z.1),z.2))
    exact hSource

end Papers.GeneralFunctional.PhysicalAffinePathComponents


open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourcePeanoRepair

/-- For [a real direction domain](hyp:S), [its admitted rectangle-pair relation](hyp:R), [the scalar direction paths](hyp:path), [the common base value](hyp:base), [the first coefficient](hyp:A) and [the second coefficient](hyp:B), [the first coefficient is linear on the domain, the second is separately linear and symmetric on admitted pairs, and every admitted scalar path has remainder little-o of squared time after subtracting its common constant, linear and half-quadratic terms](goal). -/
def ScalarPeanoCoefficients {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (R : E → E → Prop) (path : E → ℝ → ℝ) (base : ℝ)
    (A : E → ℝ) (B : E → E → ℝ) : Prop :=
  LinearOnDomain S A ∧
  (∀ d₀ ∈ S, LinearOnDomain {d₁ | d₁ ∈ S ∧ R d₀ d₁} (B d₀)) ∧
  (∀ d₁ ∈ S, LinearOnDomain {d₀ | d₀ ∈ S ∧ R d₀ d₁} (fun d₀ => B d₀ d₁)) ∧
  (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ → B d₀ d₁ = B d₁ d₀) ∧
  ∀ d ∈ S, Asymptotics.IsLittleO (𝓝 (0 : ℝ))
    (fun t => path d t-base-t*A d-(t^2/2)*B d d) (fun t : ℝ => t^2)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the physical slice class](hyp:M), [the actual law-pair model](hyp:model), [the fixed anchor densities](hyp:phat,qhat), [the two direction-size functions](hyp:normG,normK), [the local density radius](hyp:r), [the base laws](hyp:P,Q), [their fixed raw presentations](hyp:p,q), and [the conditional slice-value map](hyp:Γ), [at each fixed covariate point there exist linear first and symmetric bilinear second scalar coefficients on the full finite locally feasible direction domain and all admitted rectangles, giving a Peano second-order expansion with squared-time little-o remainder along every admitted affine direction](goal). -/
def SourcePin101Peano
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
  let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
  let η := rawEta Γ
  ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
    ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
      ScalarPeanoCoefficients S R
        (fun d t => η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z)
        (η p q z) A B

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourcePin101_strong_implies_peano in AlignmentV2SupportComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [the physical slice class](hyp:M), [the actual law-pair model](hyp:model), [the fixed anchor densities](hyp:phat,qhat), [the two direction-size functions](hyp:normG,normK), [the local density radius](hyp:r), [the base laws](hyp:P,Q), [their fixed raw presentations](hyp:p,q), and [the conditional slice-value map](hyp:Γ), assume [the legacy expansion condition with coefficients fixed to totalized rawFirst and rawSecond](hyp:hStrong). Then [the quantified Peano reading holds on exactly the same direction and rectangle domains, choosing those two legacy coefficient functions as witnesses](goal). -/
lemma sourcePin101_strong_implies_peano
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hStrong : SourceAcceptedReadings.SourcePin101 μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ) :
    SourcePin101Peano μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ := by
  dsimp only [SourcePin101Peano]
  intro z
  refine ⟨(fun d => rawFirst (rawEta Γ) p q d z),
    (fun d₀ d₁ => rawSecond (rawEta Γ) p q d₀ d₁ z),?_⟩
  exact hStrong z

/-- For [a scalar path](hyp:f), [a base value and linear and quadratic coefficients](hyp:base,a,b), assume [the path value at zero is the base value](hyp:h0) and [its remainder after the constant, linear and half-quadratic terms is little-o of squared time](hyp:hRem). Then [the actual first derivative at zero exists and equals the linear coefficient](goal). -/
lemma peano_first_derivative (f : ℝ → ℝ) (base a b : ℝ) (h0 : f 0 = base)
    (hRem : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f t-base-t*a-(t^2/2)*b) (fun t : ℝ => t^2)) : HasDerivAt f a 0 := by
  have hPow : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun t : ℝ => t^2) (fun t => t) :=
    Asymptotics.isLittleO_pow_id (by norm_num : 1 < (2 : ℕ))
  have hSmall := (hRem.trans hPow).add (hPow.const_mul_left (b/2))
  apply HasDerivAt.of_isLittleO
  convert hSmall using 1 <;> first
    | rfl
    | (funext t; rw [h0]; simp only [sub_zero, smul_eq_mul]; ring)
    | (funext t; exact sub_zero t)

/-- For [product reference measures](hyp:μ₁,μ₂,μW), [a raw slice class](hyp:M), [a law-pair model](hyp:model), [anchor density functions](hyp:phat,qhat), [training and target direction sizes](hyp:normG,normK), [a neighborhood radius](hyp:r), [base laws](hyp:P,Q), [their density presentations](hyp:p,q), and [a fixed raw slice evaluator](hyp:Γ), [the scalar second-order condition](goal) is exactly the existing Peano-expansion condition on finite locally feasible directions and admitted rectangles. -/
def SourceBumpedSliceSecondDerivativePeano
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  SourcePin101Peano μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ


end Papers.GeneralFunctional.SourcePeanoRepair
end SupportPacket0

section SupportPacket1


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft
/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the raw anchor training density](hyp:p), [the raw anchor target density](hyp:q), [the two-law target functional](hyp:χ), [the paired raw density direction](hyp:d), [the slicing multiplier family](hyp:ψ), [the old and new regression error radii](hyp:εold,εγ), [the derivative constants and old and new time caps](hyp:L₁,L₂,oldCap,t₀), [the previously certified Case2 alternative](hyp:A), [equality of the old and new capped perturbation times](hyp:hTime). [The same certified Case2 density values and laws can be reindexed by the new error radius and cap whenever the two capped perturbation times agree; admissibility, both density representations and the signed quadratic gap are preserved](goal). -/
def recapCertifiedAlternative
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ)
    (εold εγ : ℝ≥0) (L₁ L₂ oldCap t₀ : ℝ)
    (A : CertifiedCase2Alternative μ₁ μ₂ μW M model P Q p q χ d ψ εold L₁ L₂ oldCap)
    (hTime : min ((εold : ℝ) / (8 * (L₁ + L₂ + 1))) oldCap =
      min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀) :
    CertifiedCase2Alternative μ₁ μ₂ μW M model P Q p q χ d ψ εγ L₁ L₂ t₀ where
  value := A.value
  laws := A.laws
  value_eq := by
    simpa only [Definitions.Case2Alternatives, hTime] using A.value_eq
  laws_eq := by
    simpa only [hTime] using A.laws_eq
  admissible := A.admissible
  training_represents := A.training_represents
  target_represents := A.target_represents
  gap := A.gap


end Papers.GeneralFunctional.FixedKernelLowerRebased.CertifiedCase2AlternativesDraft

namespace Papers.GeneralFunctional.FactoryUniformityRepair
open FixedKernelLowerRebased.CertifiedCase2AlternativesDraft
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- sourceCase2AtAnySmallCap in AlignmentV2SupportComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [nonzero diagonal target curvature in the auxiliary-invariant direction](hyp:hpure). [One certified alternative factory supplies every positive caller cap below its original threshold, every five-balanced paired partition and every sign vector, retaining the capped affine alternatives, auxiliary invariance and membership in the original fitted uncertainty class](goal). -/
noncomputable def sourceCase2AtAnySmallCap
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : FixedKernelLowerConsumerProposal.SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂)
      (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
 :
    let S := FixedKernelLowerCanonicalSource.SourceCase2AlternativesFactoryWithInvariant
        (h_anchor := h_anchor)
        (h_normG := h_normG)
        (h_normK := h_normK)
        (h_normModG := h_normModG)
        (h_normModK := h_normModK)
        (h_density := h_density)
        (h_neighborhood := h_neighborhood)
        (h_nuisanceC2 := h_nuisanceC2)
        (h_nuisanceBounds := h_nuisanceBounds)
        (h_remainder := h_remainder)
        (h_change := h_change)
        (h_targetC2 := h_targetC2)
        (h_hessian := h_hessian)
        (h_nontrivial := h_nontrivial)
        (h_convex := h_convex)
        (h_slice := h_slice)
        (h_riesz := h_riesz)
        (h_integrable := h_integrable)
        (h_representation := h_representation)
        (h_dominated := h_dominated)
        (h_directions := h_directions)
        (h_invariant := h_invariant)
        (h_rectangle := h_rectangle)
        (h_mixed := h_mixed)
        (h_parametric := h_parametric)
        (h_owner := h_owner)
        (h_quantile := h_quantile)
        (h_floorConstant := h_floorConstant)
        (h_modulation := h_modulation)
        (hpure := hpure)
    let F := S.val
    ∀ (t₀ : ℝ) (_ht₀ : 0 < t₀) (_hcap : t₀ ≤ F.cap),
    ∀ (m : ℕ) (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (_hTraining : ∀ f ∈ ({p Phat, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (_hTarget : ∀ f ∈ ({q Qhat, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (_hSlice : ∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁) =
      ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) F.direction z₁ ∂μ₁)
    (εγ εα : ℝ≥0) (signs : Fin m → Bool),

    {A : CertifiedCase2Alternative μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) χ F.direction
      (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ t₀ //
      (let ψ := Definitions.GeneralPairedBump m hm B hB signs
       let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
       rawAlpha valueα
         (Definitions.affineDensity (p Phat) (modulateRaw ψ F.direction).1 t)
         (Definitions.affineDensity (q Qhat) (modulateRaw ψ F.direction).2 t)
         =ᵐ[μ₁.prod μ₂] rawAlpha valueα (p Phat) (q Qhat)) ∧
      A.laws ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εγ εα} := by
  classical
  let S := FixedKernelLowerCanonicalSource.SourceCase2AlternativesFactoryWithInvariant
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (hpure := hpure)
  let F := S.val
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hC : 0 < 8*(L₁+L₂+1) := by positivity
  dsimp only
  intro t₀ ht₀ hcap m hm B hB hTraining hTarget hSlice εγ εα signs
  let C := 8*(L₁+L₂+1)
  let t := min ((εγ : ℝ)/C) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hC.le) ht₀.le
  let εold : ℝ≥0 := ⟨C*t, mul_nonneg hC.le ht⟩
  have hε : εold ≤ εγ := by
    change C*t ≤ (εγ : ℝ)
    have h : t * C ≤ (εγ : ℝ) :=
      (le_div_iff₀ (show 0 < C from hC)).mp (min_le_left ((εγ : ℝ)/C) t₀)
    simpa only [mul_comm t C] using h
  have hTime : min ((εold : ℝ)/C) F.cap = t := by
    change min ((C*t)/C) F.cap = t
    have hCancel : (C*t)/C=t := by exact mul_div_cancel_left₀ t (ne_of_gt hC)
    rw [hCancel]
    exact min_eq_left ((min_le_right _ _).trans hcap)
  let oldA := F.build m hm B hB hTraining hTarget hSlice εold signs
  let A := recapCertifiedAlternative (A := oldA) (t₀ := t₀) (εγ := εγ) (hTime := hTime)
  refine ⟨A, ?_, ?_⟩
  · have hInv := S.property.2.2.1 m hm B hB εold signs
    have hTimeExpanded :
        min ((εold : ℝ)/(8*(L₁+L₂+1))) S.val.cap =
          min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀ := hTime
    simpa only [hTimeExpanded] using hInv
  · have hFit := S.property.2.2.2 m hm B hB hTraining hTarget hSlice εold εα signs
    rcases hFit with ⟨hmodel,hgm,ham,hg,ha,heγ,heα⟩
    exact ⟨hmodel,hgm,ham,hg,ha,heγ.trans (by exact_mod_cast hε),heα⟩


end Papers.GeneralFunctional.FactoryUniformityRepair

end SupportPacket1

section SupportPacket2


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FactoryUniformityRepair
open ConditionalFamilySourceDraft FixedKernelPin70SourceDraft FixedKernelUniformSourceDraft
open FixedKernelUpperLowerLinkage FixedKernelLowerConsumerProposal
/-- Use [the covariate reference measure](hyp:μZ), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the statistical training-density selector](hyp:p), [the fixed conditional kernel family](hyp:κ), [the score function](hyp:ρ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the fixed conditional score-derivative version](hyp:a), [the fixed-kernel conditional score mean](hyp:mean), [the target moment map](hyp:m₁), [the linear moment domain](hyp:domain), [the fitted regression and auxiliary functions](hyp:γhat,ahat), [the regression and auxiliary radii](hyp:εd,εa). [One six-constant tuple, chosen before the candidates of the fixed fitted class, supplies represented training densities, target-moment extensions, weights, an admitted positive remainder radius and the full fixed-kernel upper conditions on that class](goal). -/
structure SixConstantKernelClassInputs
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) (εd εa : ℝ≥0) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  radius_positive : 0 < r2
  density : ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa, RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  target_extension : ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa,
    RieszMomentComponents.IsTargetMomentExtension PQ.1 PQ.2 m₁ domain (extension PQ)
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  radius_admitted : (εd : ℝ) ≤ r2
  per_candidate :
    ∀ PQ, ∀ hPQ : PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa,
      FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁
        (extension PQ) domain (p PQ.1) ρ (γ PQ.1) γhat (a PQ.1) ahat (weight PQ) (mean PQ.1)
        A C C2 Cm Cρ (density PQ hPQ) r2 εd εa


/-- Use [the covariate reference measure](hyp:μZ), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the statistical training-density selector](hyp:p), [the fixed conditional kernel family](hyp:κ), [the score function](hyp:ρ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the fixed conditional score-derivative version](hyp:a), [the fixed-kernel conditional score mean](hyp:mean), [the target moment map](hyp:m₁), [the linear moment domain](hyp:domain), [the fitted regression and auxiliary functions](hyp:γhat,ahat), [the regression and auxiliary radii](hyp:εd,εa), [the six-constant data for the specified fitted class](hyp:E). [The fixed-class six-constant data give the existing candidate-uniform upper-bound package on exactly that fitted uncertainty class, with the same constants, derivative, weight and conditional mean](goal). -/
def class_to_uniform
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (εd εa : ℝ≥0)
    (E : SixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa) :
    FixedKernelCandidateUniformInputs μZ μW
      (fittedUncertaintyClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain εd εa where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  density := fun PQ hPQ => E.density PQ hPQ
  extension := E.extension
  derivative := a
  weight := E.weight
  mean := mean
  per_candidate := E.per_candidate

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- envelope_to_class in AlignmentV2SupportComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Use [the covariate reference measure](hyp:μZ), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the statistical training-density selector](hyp:p), [the fixed conditional kernel family](hyp:κ), [the score function](hyp:ρ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the fixed conditional score-derivative version](hyp:a), [the fixed-kernel conditional score mean](hyp:mean), [the target moment map](hyp:m₁), [the linear moment domain](hyp:domain), [the fitted regression and auxiliary functions](hyp:γhat,ahat), [the six-constant all-class envelope](hyp:E), [the regression and auxiliary radii](hyp:εd,εa), [the regression error radius lying within the envelope’s local remainder radius](hyp:hRadius). [The stronger envelope yields fixed-class data at the supplied admitted radii, keeping its six constants and restricting density, target-extension and candidate bounds to that class](goal). -/
def envelope_to_class
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (E : SixConstantKernelEnvelope μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat)
    (εd εa : ℝ≥0) (hRadius : (εd : ℝ) ≤ E.r2) :
    SixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  radius_positive := E.radius_positive
  radius_admitted := hRadius
  density := fun PQ hPQ => E.density PQ hPQ.1
  extension := E.extension
  target_extension := fun PQ hPQ => E.target_extension PQ hPQ.1
  weight := E.weight
  per_candidate := E.per_radii εd εa hRadius

/-- Use [the source fixed-kernel Riesz identities on the given moment domain](hyp:hSource), [the regression and auxiliary radii](hyp:εg,εa). [For every candidate in the fitted class, the constructed weight equals the actual auxiliary almost everywhere under its training marginal, and its fitted error is in L2 with norm at most the auxiliary radius](goal). -/
lemma class_weight_and_accuracy
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → ProbabilityTheory.Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α νm : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (νρ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (H : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (hSource : SourceFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (εg εa : ℝ≥0)
    (E : SixConstantKernelClassInputs μZ μW model p κ ρ γ α νρ mean m₁ H γhat ahat εg εa) :
      ∀ PQ, ∀ _hPQ : PQ ∈ fittedUncertaintyClass model γ α γhat ahat εg εa,
        E.weight PQ =ᵐ[(trainingMarginal PQ.1 : Measure Z)] α PQ.1 PQ.2 ∧
        MemLp (fun z => ahat z-E.weight PQ z) 2 (trainingMarginal PQ.1 : Measure Z) ∧
        eLpNorm (fun z => ahat z-E.weight PQ z) 2
          (trainingMarginal PQ.1 : Measure Z) ≤ (εa : ℝ≥0∞) := by
  intro PQ hPQ
  let I := E.per_candidate PQ hPQ
  have core := (hSource PQ hPQ.1).1
  have hL := E.target_extension PQ hPQ
  refine ⟨upper_weight_ae_source_auxiliary PQ.1 PQ.2 (γ PQ.1) (α PQ.1 PQ.2)
    (νm PQ.1 PQ.2) (νρ PQ.1) (E.weight PQ) m₁ H core (E.extension PQ) hL I.hWeight,?_⟩
  exact candidate_derives_upper_auxiliary_accuracy model γ α νm νρ m₁ H γhat ahat εg εa
    PQ.1 PQ.2 hPQ core (E.extension PQ) hL (E.weight PQ) I.hWeight

/-- Use [the regression and auxiliary radii](hyp:εd,εa), [positivity of the quantile level](hyp:hξ), [the quantile level below one](hyp:hξ1). [For every candidate in the specified fitted class and every positive sample count, the DML absolute-error quantile is at most sqrt(2/(1−ξ)) times C εa εd + A C2 εd² + (Cm + A Cρ)/sqrt(n), with the package constants fixed across the class](goal). -/
theorem class_uniform_quantile
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (γhat ahat : Z → ℝ) (domain : Set (Z → ℝ)) (εd εa : ℝ≥0)
    (E : SixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat εd εa, ∀ n : ℕ, ∀ hn : 0 < n,
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw PQ.1 PQ.2 n)
        (fun sample => Definitions.DmlEstimator n hn m₁ ρ γhat ahat sample.1 sample.2)
        (∫ z, m₁ z (γ PQ.1) ∂(PQ.2 : Measure Z)) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2/(1-ξ)) *
        (E.C*(εa : ℝ)*(εd : ℝ) + E.A*E.C2*(εd : ℝ)^2 +
          (E.Cm+E.A*E.Cρ)*(Real.sqrt n)⁻¹)) := by
  exact fixed_kernel_candidate_uniform_quantile μZ μW
    (fittedUncertaintyClass model γ α γhat ahat εd εa) p κ ρ m₁ γ γhat ahat domain
    εd εa (class_to_uniform μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa E)
    ξ hξ hξ1

/-- Use [the covariate reference measure](hyp:μZ), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the statistical training-density selector](hyp:p), [the fixed conditional kernel family](hyp:κ), [the score function](hyp:ρ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the fixed conditional score-derivative version](hyp:a), [the fixed-kernel conditional score mean](hyp:mean), [the target moment map](hyp:m₁), [the linear moment domain](hyp:domain), [the fitted regression and auxiliary functions](hyp:γhat,ahat), [the indexed families of nonnegative nuisance radii](hyp:εd,εa). [One six-constant tuple and one extension and weight family work simultaneously for every specified radius-pair index and every candidate in its fitted class, with each regression radius admitted by the same positive remainder radius](goal). -/
structure SixConstantKernelClassFamilyInputs
    {ι Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ))
    (γhat ahat : Z → ℝ) (εd εa : ι → ℝ≥0) where
  A : ℝ
  Cm : ℝ
  Cρ : ℝ
  C : ℝ
  C2 : ℝ
  r2 : ℝ
  radius_positive : 0 < r2
  density : ∀ i, ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat (εd i) (εa i), RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  target_extension : ∀ i, ∀ PQ ∈ fittedUncertaintyClass model γ α γhat ahat (εd i) (εa i),
    RieszMomentComponents.IsTargetMomentExtension PQ.1 PQ.2 m₁ domain (extension PQ)
  weight : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  radius_admitted : ∀ i, (εd i : ℝ) ≤ r2
  per_candidate :
    ∀ i, ∀ PQ, ∀ hPQ : PQ ∈ fittedUncertaintyClass model γ α γhat ahat (εd i) (εa i),
      FixedKernelUpperSourceInputs μZ μW PQ.1 (κ PQ.1) PQ.2 m₁
        (extension PQ) domain (p PQ.1) ρ (γ PQ.1) γhat (a PQ.1) ahat (weight PQ) (mean PQ.1)
        A C C2 Cm Cρ (density i PQ hPQ) r2 (εd i) (εa i)

/-- Use [the covariate reference measure](hyp:μZ), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the statistical training-density selector](hyp:p), [the fixed conditional kernel family](hyp:κ), [the score function](hyp:ρ), [the regression family](hyp:γ), [the auxiliary family](hyp:α), [the fixed conditional score-derivative version](hyp:a), [the fixed-kernel conditional score mean](hyp:mean), [the target moment map](hyp:m₁), [the linear moment domain](hyp:domain), [the fitted regression and auxiliary functions](hyp:γhat,ahat), [the indexed families of nonnegative nuisance radii](hyp:εd,εa), [the common six-constant data for the specified family of fitted classes](hyp:E), [the family index](hyp:i). [At any family index, the six-constant family data yield fixed-class data at that index’s radius pair, preserving the single constant tuple shared by the family](goal). -/
def family_at_index
    {ι Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (κ : ProbabilityMeasure (Z × W) → Kernel Z W)
    (ρ : Z × W → ℝ → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (a : ProbabilityMeasure (Z × W) → Z → ℝ)
    (mean : ProbabilityMeasure (Z × W) → Z → ℝ → ℝ)
    (m₁ : Z → (Z → ℝ) → ℝ) (domain : Set (Z → ℝ)) (γhat ahat : Z → ℝ)
    (εd εa : ι → ℝ≥0)
    (E : SixConstantKernelClassFamilyInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat εd εa)
    (i : ι) :
    SixConstantKernelClassInputs μZ μW model p κ ρ γ α a mean m₁ domain γhat ahat (εd i) (εa i) where
  A := E.A
  Cm := E.Cm
  Cρ := E.Cρ
  C := E.C
  C2 := E.C2
  r2 := E.r2
  radius_positive := E.radius_positive
  radius_admitted := E.radius_admitted i
  density := E.density i
  extension := E.extension
  target_extension := E.target_extension i
  weight := E.weight
  per_candidate := E.per_candidate i

section CorrespondingClassReading
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


variable
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
  (mean : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ → ℝ)

/-- Use [the regression and auxiliary radii](hyp:εg,εa). [The supplying data combine the existing mixed-bias or nonaffine lower-input record with six-constant upper inputs uniform on exactly the fitted class at the supplied radii](goal). -/
structure SourceSupplyingAtRadii (εg εa : ℝ≥0) where
  lower : SourceMixedBiasSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) ∨ SourceNonaffineSupplyingHypotheses (κ := κ) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
  upper : SixConstantKernelClassInputs (μ₁.prod μ₂) μW model p κ ρ γ α νρ mean m₁ domain
    (γ Phat) (α Phat Qhat) εg εa


-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourcePin90AtRadii in AlignmentV2SupportComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Use [the regression and auxiliary radii](hyp:εg,εa). [At the supplied two nuisance radii, this proposition asserts existence of the source supplying package: an affine or nonaffine lower-input record together with the upper data uniform on the corresponding fitted class](goal). The lower branch is the stated affine or nonaffine supplying record, while upper constants are uniform only on this radius pair’s fitted class. -/
def SourcePin90AtRadii (εg εa : ℝ≥0) : Prop :=
  Nonempty (SourceSupplyingAtRadii (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) κ mean εg εa)
end CorrespondingClassReading

end Papers.GeneralFunctional.FactoryUniformityRepair








end SupportPacket2

section SupportPacket3


open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Papers.GeneralFunctional.ProductReferenceBalanceRepair

/-- Use [absolute continuity of the new measure with respect to the reference](hyp:hσ). [The order-ten nondegeneracy condition passes from a reference measure to every measure absolutely continuous with respect to it](goal). -/
lemma nondegenerate_of_absolutelyContinuous {Z : Type*} [MeasurableSpace Z]
    (μ σ : Measure Z) (hσ : σ ≪ μ) (h : Assumptions.CondSpaceNontrivial μ) :
    Assumptions.CondSpaceNontrivial σ := by
  obtain ⟨f, hf, hz⟩ := h.family
  refine ⟨?_⟩
  exact ⟨f, hf, fun a ha => hσ (hz a ha)⟩

/-- Use [the order-ten nondegeneracy of the slicing measure](hyp:hnondeg), [absolute continuity of every signed measure with respect to the reference vector measure](hyp:hν), [the bound of nine on the number of signed measures](hyp:hcard). [For every nonnegative integer r, there is a measurable disjoint partition into 2^r cells covering the whole space, with each of the at most nine signed measures taking exactly its total mass divided by 2^r on every cell](goal). -/
lemma finite_signed_family_balance {Z I : Type*} [MeasurableSpace Z] [Fintype I]
    (μ : Measure Z) (hnondeg : Assumptions.CondSpaceNontrivial μ)
    (ν : I → SignedMeasure Z)
    (hν : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure)
    (hcard : Fintype.card I ≤ 9) (r : ℕ) :
    ∃ B : Fin (2 ^ r) → Set Z,
      (∀ j, MeasurableSet (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      ∀ j i, ν i (B j) = ((2 ^ r : ℕ) : ℝ)⁻¹ * ν i Set.univ := by
  classical
  let σ : Measure Z := Measure.sum (fun i => (ν i).totalVariation)
  have hTV (i : I) : (ν i).totalVariation ≪ μ := by
    simpa only [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using
      (SignedMeasure.absolutelyContinuous_ennreal_iff (ν i) μ.toENNRealVectorMeasure).mp (hν i)
  have hσ : σ ≪ μ := Measure.absolutelyContinuous_sum_left hTV
  have hνσ (i : I) : ν i ≪ᵥ σ.toENNRealVectorMeasure := by
    apply (SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr
    simpa only [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using
      (Measure.absolutelyContinuous_sum_right (μs := fun i => (ν i).totalVariation) i
        (Measure.AbsolutelyContinuous.refl (ν i).totalVariation))
  let w : I → Z → ℝ := fun i => (ν i).rnDeriv σ
  have hw (i : I) : Integrable (w i) σ := SignedMeasure.integrable_rnDeriv (ν i) σ
  have hrepr (i : I) : σ.withDensityᵥ (w i) = ν i :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq (ν i) σ (hνσ i)
  obtain ⟨B, hB, hd, hc, hb⟩ := SimultaneousBalanceComponents.finite_family_balance
    σ (nondegenerate_of_absolutelyContinuous μ σ hσ hnondeg) w hw hcard r
  refine ⟨B, hB, hd, hc, ?_⟩
  intro j i
  calc
    ν i (B j) = ∫ x in B j, w i x ∂σ := by
      rw [← hrepr i, withDensityᵥ_apply (hw i) (hB j)]
    _ = ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, w i x ∂σ := hb j i
    _ = ((2 ^ r : ℕ) : ℝ)⁻¹ * ν i Set.univ := by
      rw [← hrepr i, withDensityᵥ_apply (hw i) MeasurableSet.univ,
        Measure.restrict_univ]

/-- Use [integrability of the density weight](hyp:hf), [measurability of the projection](hyp:hπ), [the projection pulling reference-null sets back to null sets](hyp:hnull). [The weighted signed measure pushed through the projection is absolutely continuous with respect to the target reference](goal). -/
lemma weighted_pushforward_absolutelyContinuous {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    (η : Measure X) (μ : Measure Z) (f : X → ℝ) (hf : Integrable f η)
    (π : X → Z) (hπ : Measurable π)
    (hnull : ∀ s : Set Z, μ s = 0 → η (π ⁻¹' s) = 0) :
    (η.withDensityᵥ f).map π ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hzero
  rw [VectorMeasure.map_apply _ hπ hs,
    withDensityᵥ_apply hf (hπ hs),
    Measure.restrict_zero_set (hnull s hzero), integral_zero_measure]

/-- Use [the nullity of the first-coordinate set](hyp:hs). [A cylinder above a null set in the first factor has zero product measure](goal). -/
lemma first_cylinder_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (s : Set X) (hs : μ s = 0) :
    μ.prod ν (Prod.fst ⁻¹' s) = 0 := by
  have heq : (Prod.fst ⁻¹' s : Set (X × Y)) = s ×ˢ Set.univ := by
    ext x
    simp
  rw [heq]
  apply le_antisymm _ bot_le
  exact (Measure.prod_prod_le _ _).trans_eq (by rw [hs]; simp)

-- Same source conclusion as T22; only product sigma-finiteness and outcome
-- sigma-finiteness are retained. The proof actually avoids Fubini entirely.
/-- Use [the order-ten nondegeneracy of the slicing measure](hyp:hnondeg), [positivity of the partition exponent](hyp:hr), [integrability of the three weight families and a combined count at most nine](hyp:hweights). [There is a measurable disjoint partition into 2^r cells covering the slicing space that divides every training-cylinder integral, target-cylinder integral and slicing integral into equal fractions of its total integral](goal). -/
-- @node: thm:cor-ham-sandwich
theorem CorHamSandwichProductReference {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite (μ₁.prod μ₂)] [SigmaFinite μW]
    (hnondeg : Assumptions.CondSpaceNontrivial μ₁)
    (L K J r : ℕ) (hr : Assumptions.Pin50 r)
    (training : Fin L → ((Z₁ × Z₂) × W) → ℝ)
    (target : Fin K → (Z₁ × Z₂) → ℝ) (slicing : Fin J → Z₁ → ℝ)
    (hweights : Assumptions.HamSandwichWeightCount μ₁ ((μ₁.prod μ₂).prod μW)
      (μ₁.prod μ₂) L K J training target slicing) :
    ∃ B : Fin (2 ^ r) → Set Z₁,
      (∀ j, MeasurableSet (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (⋃ j, B j) = Set.univ ∧
      (∀ j i, (∫ o in {o | o.1.1 ∈ B j}, training i o ∂(μ₁.prod μ₂).prod μW) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ o, training i o ∂(μ₁.prod μ₂).prod μW) ∧
      (∀ j i, (∫ z in {z | z.1 ∈ B j}, target i z ∂μ₁.prod μ₂) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ z, target i z ∂μ₁.prod μ₂) ∧
      (∀ j i, (∫ x in B j, slicing i x ∂μ₁) =
        ((2 ^ r : ℕ) : ℝ)⁻¹ * ∫ x, slicing i x ∂μ₁) := by
  classical
  have _ := hr
  let νT : Fin L → SignedMeasure Z₁ := fun i =>
    (((μ₁.prod μ₂).prod μW).withDensityᵥ (training i)).map (fun o => o.1.1)
  let νQ : Fin K → SignedMeasure Z₁ := fun i =>
    ((μ₁.prod μ₂).withDensityᵥ (target i)).map Prod.fst
  let νS : Fin J → SignedMeasure Z₁ := fun i => μ₁.withDensityᵥ (slicing i)
  let ν : ((Fin L ⊕ Fin K) ⊕ Fin J) → SignedMeasure Z₁ :=
    Sum.elim (Sum.elim νT νQ) νS
  have hT (i : Fin L) : νT i ≪ᵥ μ₁.toENNRealVectorMeasure := by
    apply weighted_pushforward_absolutelyContinuous _ _ _ (hweights.1 i) _
      (measurable_fst.comp measurable_fst)
    intro s hs
    change ((μ₁.prod μ₂).prod μW) (Prod.fst ⁻¹' (Prod.fst ⁻¹' s : Set (Z₁ × Z₂))) = 0
    exact first_cylinder_null (μ₁.prod μ₂) μW _ (first_cylinder_null μ₁ μ₂ s hs)
  have hQ (i : Fin K) : νQ i ≪ᵥ μ₁.toENNRealVectorMeasure :=
    weighted_pushforward_absolutelyContinuous _ _ _ (hweights.2.1 i) _ measurable_fst
      (fun s hs => first_cylinder_null μ₁ μ₂ s hs)
  have hν (i : ((Fin L ⊕ Fin K) ⊕ Fin J)) : ν i ≪ᵥ μ₁.toENNRealVectorMeasure := by
    rcases i with (i | i) | i
    · exact hT i
    · exact hQ i
    · exact Measure.withDensityᵥ_absolutelyContinuous μ₁ (slicing i)
  have hcard : Fintype.card ((Fin L ⊕ Fin K) ⊕ Fin J) ≤ 9 := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hweights.2.2.2
  obtain ⟨B, hB, hd, hc, hb⟩ := finite_signed_family_balance μ₁ hnondeg ν hν hcard r
  refine ⟨B, hB, hd, hc, ?_, ?_, ?_⟩
  · intro j i
    have hπ : Measurable (fun o : ((Z₁ × Z₂) × W) => o.1.1) :=
      measurable_fst.comp measurable_fst
    have h := hb j (Sum.inl (Sum.inl i))
    change ((((μ₁.prod μ₂).prod μW).withDensityᵥ (training i)).map
      (fun o : ((Z₁ × Z₂) × W) => o.1.1)) (B j) =
      ((2 ^ r : ℕ) : ℝ)⁻¹ * ((((μ₁.prod μ₂).prod μW).withDensityᵥ (training i)).map
      (fun o : ((Z₁ × Z₂) × W) => o.1.1)) Set.univ at h
    rw [VectorMeasure.map_apply _ hπ (hB j),
      VectorMeasure.map_apply _ hπ MeasurableSet.univ,
      Set.preimage_univ, withDensityᵥ_apply (hweights.1 i) (hπ (hB j)),
      withDensityᵥ_apply (hweights.1 i) MeasurableSet.univ,
      Measure.restrict_univ] at h
    simpa only [Set.preimage] using h
  · intro j i
    have h := hb j (Sum.inl (Sum.inr i))
    change (((μ₁.prod μ₂).withDensityᵥ (target i)).map Prod.fst) (B j) =
      ((2 ^ r : ℕ) : ℝ)⁻¹ * (((μ₁.prod μ₂).withDensityᵥ (target i)).map Prod.fst) Set.univ at h
    rw [VectorMeasure.map_apply _ measurable_fst (hB j),
      VectorMeasure.map_apply _ measurable_fst MeasurableSet.univ,
      Set.preimage_univ, withDensityᵥ_apply (hweights.2.1 i) (measurable_fst (hB j)),
      withDensityᵥ_apply (hweights.2.1 i) MeasurableSet.univ,
      Measure.restrict_univ] at h
    simpa only [Set.preimage] using h
  · intro j i
    have h := hb j (Sum.inr i)
    simpa only [ν, Sum.elim_inr, νS,
      withDensityᵥ_apply (hweights.2.2.1 i) (hB j),
      withDensityᵥ_apply (hweights.2.2.1 i) MeasurableSet.univ,
      Measure.restrict_univ] using h

end Papers.GeneralFunctional.ProductReferenceBalanceRepair
end SupportPacket3





-- Local coefficient and compatible-domain calculus for the source wrapper.
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SourcePeanoFollowup
open SourcePeanoRepair

/-- If [the curve takes its base value at zero](hyp:h0) and [two quadratic expansions](hyp:h,h') each have remainder smaller than the squared time near zero, [their linear and quadratic coefficients are equal](goal). -/
lemma peano_coefficients_unique (f : ℝ → ℝ) (base a b a' b' : ℝ)
    (h0 : f 0 = base)
    (h : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f t-base-t*a-(t^2/2)*b) (fun t : ℝ => t^2))
    (h' : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f t-base-t*a'-(t^2/2)*b') (fun t : ℝ => t^2)) :
    a = a' ∧ b = b' := by
  have ha : a = a' := (peano_first_derivative f base a b h0 h).unique
    (peano_first_derivative f base a' b' h0 h')
  subst a'
  have hd := (h.sub h').tendsto_div_nhds_zero
  have hEq :
      (fun t : ℝ => ((f t-base-t*a-(t^2/2)*b) -
        (f t-base-t*a-(t^2/2)*b')) / t^2) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun _ => (b'-b)/2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    field_simp [ht0]
    ring
  have hz : Tendsto (fun _ : ℝ => (b'-b)/2) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (hd.mono_left nhdsWithin_le_nhds).congr' hEq
  have hb : (b'-b)/2 = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  exact ⟨rfl, by linarith⟩

/-- If [the time multiplier has square one](hyp:hc) and [the curve has a quadratic expansion with remainder smaller than squared time](hyp:h), [rescaling time multiplies the linear coefficient by that multiplier and the quadratic coefficient by its square, with the same remainder order](goal). -/
lemma peano_sign_transport (f : ℝ → ℝ) (base a b c : ℝ)
    (hc : c^2 = 1)
    (h : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f t-base-t*a-(t^2/2)*b) (fun t : ℝ => t^2)) :
    Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f (t*c)-base-t*(c*a)-(t^2/2)*(c^2*b)) (fun t : ℝ => t^2) := by
  have hCases : c = 1 ∨ c = -1 := by
    have hx : (c-1)*(c+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left; linarith
    · right; linarith
  rcases hCases with rfl | rfl
  · simpa using h
  · have hn : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt.tendsto :
        Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)))
    convert h.comp_tendsto hn using 1 <;> funext t <;> simp only [Function.comp_apply] <;> ring

/-- Suppose [the second-coordinate map is linear on each admitted row](hyp:hRow) and [the first-coordinate map is linear on each admitted column](hyp:hCol). Given [membership of the two directions and their sum](hyp:hu,hv,hs), [all three required pairs involving the sum](hyp:hSU,hSV,hSS), [the four original direction pairs](hyp:hUU,hVU,hUV,hVV), and [symmetry on the cross pair](hyp:hSym), [the quadratic value at the sum is the sum of the two diagonal values and twice the cross value](goal). -/
lemma bilinear_diagonal_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (R : E → E → Prop) (B : E → E → ℝ)
    (hRow : ∀ x ∈ S, LinearOnDomain {y | y ∈ S ∧ R x y} (B x))
    (hCol : ∀ y ∈ S, LinearOnDomain {x | x ∈ S ∧ R x y} (fun x => B x y))
    (u v : E) (hu : u ∈ S) (hv : v ∈ S) (hs : u+v ∈ S)
    (hSU : R (u+v) u) (hSV : R (u+v) v) (hSS : R (u+v) (u+v))
    (hUU : R u u) (hVU : R v u) (hUV : R u v) (hVV : R v v)
    (hSym : B v u = B u v) :
    B (u+v) (u+v) = B u u + 2*B u v + B v v := by
  have hsx := (hRow (u+v) hs).1 u ⟨hu,hSU⟩ v ⟨hv,hSV⟩ ⟨hs,hSS⟩
  have hxu := (hCol u hu).1 u ⟨hu,hUU⟩ v ⟨hv,hVU⟩ ⟨hs,hSU⟩
  have hxv := (hCol v hv).1 u ⟨hu,hUV⟩ v ⟨hv,hVV⟩ ⟨hs,hSV⟩
  change B (u+v) u = B u u+B v u at hxu
  change B (u+v) v = B u v+B v v at hxv
  rw [hsx,hxu,hxv,hSym]
  ring

/-- If [both quadratic forms obey the diagonal addition formula](hyp:hB,hC) and [their diagonal values at each direction and their sum differ by the same squared factor](hyp:hu,hv,hs), [their cross values differ by that squared factor](goal). -/
lemma polarization_of_diagonal_transport {E : Type*}
    [AddCommGroup E] (B C : E → E → ℝ) (u v : E) (c : ℝ)
    (hB : B (u+v) (u+v) = B u u+2*B u v+B v v)
    (hC : C (u+v) (u+v) = C u u+2*C u v+C v v)
    (hu : C u u = c^2*B u u) (hv : C v v = c^2*B v v)
    (hs : C (u+v) (u+v) = c^2*B (u+v) (u+v)) :
    C u v = c^2*B u v := by
  rw [hB,hC,hu,hv] at hs
  nlinarith

/-- Given [the original curve's value at zero](hyp:h0), [a time multiplier with square one](hyp:hc), [equality of the second curve with the time-rescaled first curve](hyp:hPath), and [quadratic expansions of both curves with remainders smaller than squared time](hyp:h,h'), [their linear and quadratic coefficients transform by the multiplier and its square](goal). -/
lemma peano_diagonal_sign_comparison (f g : ℝ → ℝ)
    (base a b a' b' c : ℝ) (h0 : f 0 = base) (hc : c^2 = 1)
    (hPath : ∀ t, g t = f (t*c))
    (h : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => f t-base-t*a-(t^2/2)*b) (fun t : ℝ => t^2))
    (h' : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => g t-base-t*a'-(t^2/2)*b') (fun t : ℝ => t^2)) :
    a' = c*a ∧ b' = c^2*b := by
  have hg0 : g 0 = base := by rw [hPath]; simpa using h0
  have ht := peano_sign_transport f base a b c hc h
  have ht' : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun t => g t-base-t*(c*a)-(t^2/2)*(c^2*b)) (fun t : ℝ => t^2) := by
    simpa only [hPath] using ht
  exact peano_coefficients_unique g base a' b' (c*a) (c^2*b) hg0 h' ht'

end Papers.GeneralFunctional.SourcePeanoFollowup


-- Domain memberships are derived from standing source norm and actual rectangle hypotheses.
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SourcePeanoFollowup

/-- For [training and target direction sizes](hyp:normG,normK) obeying [their norm laws](hyp:hG,hK), if [each raw direction is measurable, integrable and finite in size](hyp:hd,he), [their sum has the same finite-direction properties](goal). -/
lemma finiteRawDirection_add {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z)
    (normG : SignedMeasure (Z × W) → ℝ≥0∞)
    (normK : SignedMeasure Z → ℝ≥0∞)
    (hG : IsDirectionNorm μ normG) (hK : IsDirectionNorm μZ normK)
    (d e : RawDirection Z W)
    (hd : FiniteRawDirection μ μZ normG normK d)
    (he : FiniteRawDirection μ μZ normG normK e) :
    FiniteRawDirection μ μZ normG normK (d+e) := by
  refine ⟨hd.1.add he.1,hd.2.1.add he.2.1,
    hd.2.2.1.add he.2.2.1,hd.2.2.2.1.add he.2.2.2.1,?_⟩
  change normG (μ.withDensityᵥ (d.1+e.1)) + normK (μZ.withDensityᵥ (d.2+e.2)) < ⊤
  rw [withDensityᵥ_add hd.2.1 he.2.1,withDensityᵥ_add hd.2.2.2.1 he.2.2.2.1]
  apply lt_of_le_of_lt (add_le_add (hG.2.2.1 _ _) (hK.2.2.1 _ _))
  have hf := ENNReal.add_lt_top.mpr ⟨hd.2.2.2.2,he.2.2.2.2⟩
  convert hf using 1
  ac_rfl

/-- For [training and target direction sizes](hyp:normG,normK) satisfying [their bounded-modulation inequalities](hyp:hG,hK), take [a measurable integrable finite-size raw direction](hyp:hd) and [a measurable multiplier](hyp:hψ) whose [square is one everywhere](hyp:hSign). Then [the sign-modulated direction is also measurable, integrable and finite in size](goal). -/
lemma finiteRawDirection_sign {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2 = 1) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK
      (modulateRaw ψ d) := by
  apply (BumpPresentationComponents.Family.finite_modulation_norm_data
    μ₁ μ₂ μW normG normK hG hK d hd ψ hψ 1 (by norm_num) ?_).1
  intro z
  nlinarith [hSign z,sq_abs (ψ z),abs_nonneg (ψ z)]

section Rectangle
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Given [a regular feasible rectangle for two directions](hyp:hR), [interchanging the directions gives a regular rectangle with the same base and neighborhood](goal). -/
lemma regularRectangle_swap (d e : RawDirection (Z₁ × Z₂) W)
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q e d := by
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  have hP (s t : ℝ) : Definitions.twoParameterDensity p e.1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 t s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q e.2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 t s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    ring
  refine ⟨b,a,hb,ha,?_,?_⟩
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect t s ht hs
    refine ⟨A,B,?_,?_,?_⟩
    · rw [hA]; abel
    · rw [hB]; abel
    · rw [hP,hQ]; exact hAd
  · intro s t hs ht
    rw [hP,hQ]
    exact hDist t s ht hs

/-- Given [integrability of both training direction densities](hyp:hdG,heG), [integrability of both target direction densities](hyp:hdK,heK), and [a regular rectangle for the original pair](hyp:hR), [the sum direction and the first direction admit a regular rectangle](goal), by restricting the parameter rectangle and using the original coordinates at the corresponding sums. -/
lemma regularRectangle_sum_left (d e : RawDirection (Z₁ × Z₂) W)
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q (d+e) d := by
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  let c := min a b / 4
  have hc : 0 < c := div_pos (lt_min ha hb) (by norm_num)
  have hBound (s t : ℝ) (hs : |s| ≤ c) (ht : |t| ≤ c) :
      |s+t| ≤ a ∧ |s| ≤ b := by
    have habs := abs_add_le s t
    have hca := min_le_left a b
    have hcb := min_le_right a b
    dsimp only [c] at hs ht
    constructor <;> nlinarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p (d+e).1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change p x+s*(d.1 x+e.1 x)+t*d.1 x = p x+(s+t)*d.1 x+s*e.1 x
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q (d+e).2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change q x+s*(d.2 x+e.2 x)+t*d.2 x = q x+(s+t)*d.2 x+s*e.2 x
    ring
  refine ⟨c,c,hc,hc,?_,?_⟩
  · intro s t hs ht
    have hBnd := hBound s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) s hBnd.1 hBnd.2
    refine ⟨A,B,?_,?_,?_⟩
    · change (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1)) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
      rw [withDensityᵥ_add hdG heG,hA]
      simp only [add_smul,smul_add]
      abel
    · change (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        s • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2)) +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2)
      rw [withDensityᵥ_add hdK heK,hB]
      simp only [add_smul,smul_add]
      abel
    · rw [hP,hQ]; exact hAd
  · intro s t hs ht
    rw [hP,hQ]
    exact hDist (s+t) s (hBound s t hs ht).1 (hBound s t hs ht).2

/-- Given [integrability of both training direction densities](hyp:hdG,heG), [integrability of both target direction densities](hyp:hdK,heK), and [a regular rectangle for the original pair](hyp:hR), [the sum direction paired with itself admits a regular rectangle](goal). -/
lemma regularRectangle_sum_diagonal (d e : RawDirection (Z₁ × Z₂) W)
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q (d+e) (d+e) := by
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  let c := min a b / 4
  have hc : 0 < c := div_pos (lt_min ha hb) (by norm_num)
  have hBound (s t : ℝ) (hs : |s| ≤ c) (ht : |t| ≤ c) :
      |s+t| ≤ a ∧ |s+t| ≤ b := by
    have habs := abs_add_le s t
    have hca := min_le_left a b
    have hcb := min_le_right a b
    dsimp only [c] at hs ht
    constructor <;> nlinarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p (d+e).1 (d+e).1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) (s+t) := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change p x+s*(d.1 x+e.1 x)+t*(d.1 x+e.1 x) = p x+(s+t)*d.1 x+(s+t)*e.1 x
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q (d+e).2 (d+e).2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) (s+t) := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change q x+s*(d.2 x+e.2 x)+t*(d.2 x+e.2 x) = q x+(s+t)*d.2 x+(s+t)*e.2 x
    ring
  refine ⟨c,c,hc,hc,?_,?_⟩
  · intro s t hs ht
    have hBnd := hBound s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) (s+t) hBnd.1 hBnd.2
    refine ⟨A,B,?_,?_,?_⟩
    · change (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1)) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1))
      simp only [withDensityᵥ_add hdG heG]
      rw [hA]
      simp only [add_smul,smul_add]
      abel
    · change (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        s • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2)) +
        t • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2))
      simp only [withDensityᵥ_add hdK heK]
      rw [hB]
      simp only [add_smul,smul_add]
      abel
    · rw [hP,hQ]; exact hAd
  · intro s t hs ht
    rw [hP,hQ]
    exact hDist (s+t) (s+t) (hBound s t hs ht).1 (hBound s t hs ht).2


/-- Given [a regular rectangle for two directions](hyp:hR), [the first direction paired with itself admits a regular rectangle](goal). -/
lemma regularRectangle_first_diagonal (d e : RawDirection (Z₁ × Z₂) W)
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d d := by
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  have hP (s t : ℝ) : Definitions.twoParameterDensity p d.1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) 0 := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q d.2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) 0 := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  have hBound (s t : ℝ) (hs : |s| ≤ a/2) (ht : |t| ≤ a/2) : |s+t| ≤ a := by
    have hx := abs_add_le s t
    linarith
  refine ⟨a/2,a/2,by positivity,by positivity,?_,?_⟩
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) 0 (hBound s t hs ht) (by simpa using hb.le)
    refine ⟨A,B,?_,?_,?_⟩
    · rw [hA]; simp only [zero_smul,add_zero,add_smul]; abel
    · rw [hB]; simp only [zero_smul,add_zero,add_smul]; abel
    · rw [hP,hQ]; exact hAd
  · intro s t hs ht
    rw [hP,hQ]
    exact hDist (s+t) 0 (hBound s t hs ht) (by simpa using hb.le)

/-- For [training and target direction sizes](hyp:normG,normK), if [the first direction is measurable, integrable and finite in size](hyp:hd) and [the two directions admit a regular rectangle](hyp:hR), [the first direction is locally feasible in the same neighborhood](goal). -/
lemma localDirection_of_regularRectangle_left
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d := by
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  refine ⟨hd,a,ha,?_⟩
  intro t ht
  obtain ⟨A,B,hA,hB,hAd⟩ := hRect t 0 ht (by simpa using hb.le)
  have hP : Definitions.twoParameterDensity p d.1 e.1 t 0 =
      Definitions.affineDensity p d.1 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hQ : Definitions.twoParameterDensity q d.2 e.2 t 0 =
      Definitions.affineDensity q d.2 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hD := hDist t 0 ht (by simpa using hb.le)
  rw [hP,hQ] at hAd hD
  exact ⟨A,B,by simpa only [zero_smul,add_zero] using hA,
    by simpa only [zero_smul,add_zero] using hB,hAd,hD⟩

/-- For [training and target direction sizes](hyp:normG,normK) satisfying [their norm laws](hyp:hG,hK), assume [both directions have finite measurable integrable densities](hyp:hd,he) and [admit a regular rectangle](hyp:hR). Then [both directions, their sum, and every direction pair needed for diagonal polarization belong to the respective local-direction and regular-rectangle domains](goal). -/
lemma polarization_domain_memberships
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    let S := {v | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q v}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    d ∈ S ∧ e ∈ S ∧ d+e ∈ S ∧
      R (d+e) d ∧ R (d+e) e ∧ R (d+e) (d+e) ∧
      R d d ∧ R e d ∧ R d e ∧ R e e := by
  dsimp only
  have hSwap := regularRectangle_swap μ₁ μ₂ μW M model phat qhat r P Q p q d e hR
  have hSumD := regularRectangle_sum_left μ₁ μ₂ μW M model phat qhat r P Q p q
    d e hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hR
  have hSumE : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q (d+e) e := by
    simpa only [add_comm e d] using
      regularRectangle_sum_left μ₁ μ₂ μW M model phat qhat r P Q p q
        e d he.2.1 hd.2.1 he.2.2.2.1 hd.2.2.2.1 hSwap
  have hSum := finiteRawDirection_add ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    normG normK hG hK d e hd he
  exact ⟨localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r
      P Q p q normG normK d e hd hR,
    localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r
      P Q p q normG normK e d he hSwap,
    localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r
      P Q p q normG normK (d+e) d hSum hSumD,
    hSumD,hSumE,
    regularRectangle_sum_diagonal μ₁ μ₂ μW M model phat qhat r P Q p q
      d e hd.2.1 he.2.1 hd.2.2.2.1 he.2.2.2.1 hR,
    regularRectangle_first_diagonal μ₁ μ₂ μW M model phat qhat r P Q p q d e hR,
    hSwap,hR,
    regularRectangle_first_diagonal μ₁ μ₂ μW M model phat qhat r P Q p q e d hSwap⟩

end Rectangle
end Papers.GeneralFunctional.SourcePeanoFollowup



namespace Papers.GeneralFunctional.SourcePeanoFollowup
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- If [a real number has square one](hyp:hc), [it equals one or minus one](goal). -/
lemma sign_cases (c : ℝ) (hc : c^2 = 1) : c=1 ∨ c= -1 := by
  have hx : (c-1)*(c+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hx with hx | hx
  · left; linarith
  · right; linarith

/-- If [a function is measurable](hyp:hm), [integrable](hyp:hi), and [nonnegative almost everywhere](hyp:hpos), and [its signed density measure equals the signed probability law](hyp:hSigned), [the function represents that probability law as a density](goal). -/
lemma representsDensity_of_signed {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (f : X → ℝ)
    (hm : Measurable f) (hi : Integrable f μ) (hpos : 0 ≤ᵐ[μ] f)
    (hSigned : μ.withDensityᵥ f = (P : Measure X).toSignedMeasure) :
    RepresentsDensity μ P f := by
  let : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine ⟨hm,hpos,?_⟩
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [← hSigned]
  symm
  calc
    μ.withDensityᵥ f = μ.withDensityᵥ (fun x => (ENNReal.ofReal (f x)).toReal) := by
      apply WithDensityᵥEq.congr_ae
      filter_upwards [hpos] with x hx
      exact (ENNReal.toReal_ofReal hx).symm
    _ = _ := withDensityᵥ_toReal (hm.ennreal_ofReal.aemeasurable)
      ((hasFiniteIntegral_iff_ofReal hpos).mp hi.2).ne

/-- For [a common distance bound](hyp:C), if [each of two density functions is within that essential-supremum distance of the base](hyp:hf,hg) and [a third function equals one of them at each point](hyp:hChoice), [the third function obeys that same distance bound](goal). -/
lemma densityDistance_of_two_choices {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g h base : X → ℝ) (C : ℝ≥0∞)
    (hf : densityDistance μ f base ≤ C) (hg : densityDistance μ g base ≤ C)
    (hChoice : ∀ x, h x=f x ∨ h x=g x) : densityDistance μ h base ≤ C := by
  change eLpNorm (fun x => h x-base x) ⊤ μ ≤ C
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  have hf' := enorm_ae_le_eLpNormEssSup (fun x => f x-base x) μ
  have hg' := enorm_ae_le_eLpNormEssSup (fun x => g x-base x) μ
  change eLpNormEssSup (fun x => f x-base x) μ ≤ C at hf
  change eLpNormEssSup (fun x => g x-base x) μ ≤ C at hg
  filter_upwards [hf',hg'] with x hx hy
  rcases hChoice x with heq | heq
  · rw [heq]; exact hx.trans hf
  · rw [heq]; exact hy.trans hg

/-- Given [a density representation of the base law](hyp:hp), [measurable integrable first and second direction densities](hyp:hgm,hgi,hhm,hhi), [almost-everywhere nonnegativity of their two-parameter affine density](hyp:hpos), and [the corresponding signed-law identity for the endpoint law](hyp:hA), [the affine density represents that endpoint probability law](goal). -/
lemma twoParameterDensity_represents {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P A : ProbabilityMeasure X) (p g h : X → ℝ)
    (hp : RepresentsDensity μ P p)
    (hgm : Measurable g) (hgi : Integrable g μ)
    (hhm : Measurable h) (hhi : Integrable h μ) (s t : ℝ)
    (hpos : 0 ≤ᵐ[μ] Definitions.twoParameterDensity p g h s t)
    (hA : (A : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure +
      s • μ.withDensityᵥ g + t • μ.withDensityᵥ h) :
    RepresentsDensity μ A (Definitions.twoParameterDensity p g h s t) := by
  have hpi := DensityPresentationComponents.represented_density_integrable μ P p hp
  have hi := (hpi.add (hgi.const_mul s)).add (hhi.const_mul t)
  apply representsDensity_of_signed μ A _
    ((hp.1.add (measurable_const.mul hgm)).add (measurable_const.mul hhm)) hi hpos
  change μ.withDensityᵥ ((p+(fun x => s*g x))+(fun x => t*h x)) = _
  rw [withDensityᵥ_add (hpi.add (hgi.const_mul s)) (hhi.const_mul t),
    withDensityᵥ_add hpi (hgi.const_mul s)]
  have hsG : μ.withDensityᵥ (fun x => s*g x) = s • μ.withDensityᵥ g := by
    simpa only [smul_eq_mul] using (withDensityᵥ_smul' (μ := μ) g s)
  have htH : μ.withDensityᵥ (fun x => t*h x) = t • μ.withDensityᵥ h := by
    simpa only [smul_eq_mul] using (withDensityᵥ_smul' (μ := μ) h t)
  rw [hsG,htH,DensityPresentationComponents.represented_density_signed μ P p hp]
  exact hA.symm

section Geometry
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- From [a positive path radius](hyp:ha) and [a regular segment in one direction](hyp:h), [that direction paired with itself admits a regular rectangle](goal). -/
lemma regularRectangle_of_regularSegment (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (ha : 0 < a)
    (h : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d d := by
  have hBound (s t : ℝ) (hs : |s| ≤ a/2) (ht : |t| ≤ a/2) : |s+t| ≤ a := by
    have hx := abs_add_le s t
    linarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p d.1 d.1 s t =
      Definitions.affineDensity p d.1 (s+t) := by
    funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q d.2 d.2 s t =
      Definitions.affineDensity q d.2 (s+t) := by
    funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
  refine ⟨a/2,a/2,by positivity,by positivity,?_,?_⟩
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hReg⟩ := h (s+t) (hBound s t hs ht)
    refine ⟨A,B,?_,?_,?_⟩
    · rw [hA]; simp only [add_smul]; abel
    · rw [hB]; simp only [add_smul]; abel
    · rw [hP,hQ]; exact hReg.1
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hReg⟩ := h (s+t) (hBound s t hs ht)
    rw [hP,hQ]
    exact hReg.2

/-- For [training and target direction sizes](hyp:normG,normK), assume [their norm-modulation bounds](hyp:hModG,hModK), [finite measurable integrable original directions](hyp:hd,he), [their regular rectangle](hyp:hR), [a measurable sign multiplier](hyp:hψ,hSign), and [the actual modulated-law rectangle condition](hyp:hLaw). Then [the sign-modulated pair admits a regular rectangle in the same neighborhood](goal). -/
lemma regularRectangle_sign_of_law
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
    (hR : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2=1)
    (hLaw : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ) :
    RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
      (modulateRaw ψ d) (modulateRaw ψ e) := by
  have hdMod := finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK d hd ψ hψ hSign
  have heMod := finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK e he ψ hψ hSign
  obtain ⟨a,b,ha,hb,hRect,hDist⟩ := hR
  obtain ⟨u,hu,hLaw⟩ := hLaw
  obtain ⟨A0,B0,hA0,hB0,hAd0⟩ := hRect 0 0 (by simpa using ha.le) (by simpa using hb.le)
  have hA0P : A0=P := Case1FeasibilityComponents.probability_eq_of_signed A0 P
    (by simpa only [zero_smul,add_zero] using hA0)
  have hB0Q : B0=Q := Case1FeasibilityComponents.probability_eq_of_signed B0 Q
    (by simpa only [zero_smul,add_zero] using hB0)
  subst A0 B0
  have hBase : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q := by
    have hp0 : Definitions.twoParameterDensity p d.1 e.1 0 0=p := by
      funext x; simp [Definitions.twoParameterDensity]
    have hq0 : Definitions.twoParameterDensity q d.2 e.2 0 0=q := by
      funext x; simp [Definitions.twoParameterDensity]
    rw [hp0,hq0] at hAd0
    exact hAd0
  let c := min a (min b u)
  have hc : 0<c := lt_min ha (lt_min hb hu)
  have hca : c≤a := min_le_left _ _
  have hcb : c≤b := (min_le_right a _).trans (min_le_left b u)
  have hcu : c≤u := (min_le_right a _).trans (min_le_right b u)
  have hChoiceG (s t : ℝ) (x : (Z₁ × Z₂) × W) :
      Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t x =
        Definitions.twoParameterDensity p d.1 e.1 s t x ∨
      Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t x =
        Definitions.twoParameterDensity p d.1 e.1 (-s) (-t) x := by
    rcases sign_cases (ψ x.1.1) (hSign x.1.1) with h | h
    · left; simp [Definitions.twoParameterDensity,modulateRaw,h]
    · right; simp [Definitions.twoParameterDensity,modulateRaw,h]
  have hChoiceK (s t : ℝ) (x : Z₁ × Z₂) :
      Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t x =
        Definitions.twoParameterDensity q d.2 e.2 s t x ∨
      Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t x =
        Definitions.twoParameterDensity q d.2 e.2 (-s) (-t) x := by
    rcases sign_cases (ψ x.1) (hSign x.1) with h | h
    · left; simp [Definitions.twoParameterDensity,modulateRaw,h]
    · right; simp [Definitions.twoParameterDensity,modulateRaw,h]
  refine ⟨c,c,hc,hc,?_,?_⟩
  · intro s t hs ht
    obtain ⟨Ap,Bp,hAp,hBp,hPlus⟩ := hRect s t (hs.trans hca) (ht.trans hcb)
    obtain ⟨Am,Bm,hAm,hBm,hMinus⟩ := hRect (-s) (-t)
      (by simpa only [abs_neg] using hs.trans hca)
      (by simpa only [abs_neg] using ht.trans hcb)
    obtain ⟨A,B,hA,hB,hMember⟩ := hLaw s t (hs.trans hcu) (ht.trans hcu)
    have hPosG : 0 ≤ᵐ[((μ₁.prod μ₂).prod μW)]
        Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t := by
      filter_upwards [hPlus.2.1.2.1,hMinus.2.1.2.1] with x hx hy
      rcases hChoiceG s t x with heq | heq
      · rw [heq]; exact hx
      · rw [heq]; exact hy
    have hPosK : 0 ≤ᵐ[μ₁.prod μ₂]
        Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t := by
      filter_upwards [hPlus.2.2.1.2.1,hMinus.2.2.1.2.1] with x hx hy
      rcases hChoiceK s t x with heq | heq
      · rw [heq]; exact hx
      · rw [heq]; exact hy
    refine ⟨A,B,hA,hB,hMember,?_,?_,?_⟩
    · exact twoParameterDensity_represents ((μ₁.prod μ₂).prod μW) P A p
        (modulateRaw ψ d).1 (modulateRaw ψ e).1 hBase.2.1
        hdMod.1 hdMod.2.1 heMod.1 heMod.2.1 s t hPosG hA
    · exact twoParameterDensity_represents (μ₁.prod μ₂) Q B q
        (modulateRaw ψ d).2 (modulateRaw ψ e).2 hBase.2.2.1
        hdMod.2.2.1 hdMod.2.2.2.1 heMod.2.2.1 heMod.2.2.2.1 s t hPosK hB
    · filter_upwards [hPlus.2.2.2,hMinus.2.2.2] with z hzPlus hzMinus
      rcases sign_cases (ψ z) (hSign z) with hz | hz
      · simpa [Definitions.ConditionalDensitySlices,Definitions.twoParameterDensity,modulateRaw,hz] using hzPlus
      · simpa [Definitions.ConditionalDensitySlices,Definitions.twoParameterDensity,modulateRaw,hz] using hzMinus
  · intro s t hs ht
    have hDP := hDist s t (hs.trans hca) (ht.trans hcb)
    have hDM := hDist (-s) (-t)
      (by simpa only [abs_neg] using hs.trans hca)
      (by simpa only [abs_neg] using ht.trans hcb)
    exact ⟨densityDistance_of_two_choices _ _ _ _ _ _ hDP.1 hDM.1 (hChoiceG s t),
      densityDistance_of_two_choices _ _ _ _ _ _ hDP.2 hDM.2 (hChoiceK s t)⟩

/-- For [training and target direction sizes](hyp:normG,normK), under [their norm-modulation bounds](hyp:hModG,hModK), [a locally feasible finite direction](hyp:hd), [a measurable sign multiplier](hyp:hψ,hSign), and [the actual modulated-law segment condition](hyp:hLaw), [the sign-modulated direction is locally feasible and finite in the same neighborhood](goal). -/
lemma localDirection_sign_of_law
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2=1)
    (hLaw : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ) :
    LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q (modulateRaw ψ d) := by
  obtain ⟨a,ha,hSeg⟩ := hd.2
  have hR := regularRectangle_of_regularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a ha hSeg
  obtain ⟨b,hb,hLawSeg⟩ := hLaw
  have hLawRect : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some d) ψ := by
    refine ⟨b/2,by positivity,?_⟩
    intro s t hs ht
    have hst : |s+t| ≤ b := by
      have hx := abs_add_le s t
      linarith
    obtain ⟨A,B,hA,hB,hMember⟩ := hLawSeg (s+t) hst
    refine ⟨A,B,?_,?_,hMember⟩
    · rw [hA]; simp only [add_smul]; abel
    · rw [hB]; simp only [add_smul]; abel
  have hRmod := regularRectangle_sign_of_law μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK hModG hModK d d hd.1 hd.1 hR ψ hψ hSign hLawRect
  exact localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK (modulateRaw ψ d) (modulateRaw ψ d)
    (finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK d hd.1 ψ hψ hSign) hRmod

end Geometry
end Papers.GeneralFunctional.SourcePeanoFollowup

namespace Papers.GeneralFunctional.SourcePeanoFollowup
open MeasureTheory Filter Set
open SourcePeanoRepair NormedBumpedSliceScopeReviewProposal
open scoped ENNReal Topology
section Coeff
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

/-- Under [the training and target direction-norm laws](hyp:hNormG,hNormK), take [linear and symmetric bilinear coefficients for the scalar Peano expansions](hyp:hC), [two admitted directions](hyp:hd,he), and [their regular rectangle](hyp:hR). Then [the quadratic coefficient at the sum is the two diagonal coefficients plus twice the cross coefficient](goal). -/
lemma peano_quadratic_add
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (path : RawDirection (Z₁ × Z₂) W → ℝ → ℝ) (base : ℝ)
    (A : RawDirection (Z₁ × Z₂) W → ℝ)
    (B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ)
    (hC : ScalarPeanoCoefficients S R path base A B)
    (d e : RawDirection (Z₁ × Z₂) W) (hd : d∈S) (he : e∈S) (hR : R d e) :
    B (d+e) (d+e) = B d d+2*B d e+B e e := by
  obtain ⟨_,_,hSum,hSU,hSV,hSS,hUU,hVU,hUV,hVV⟩ :=
    polarization_domain_memberships μ₁ μ₂ μW M model phat qhat r P Q p q
      normG normK hNormG hNormK d e hd.1 he.1 hR
  exact bilinear_diagonal_add S R B hC.2.1 hC.2.2.1 d e hd he hSum
    hSU hSV hSS hUU hVU hUV hVV (hC.2.2.2.1 e he d hd hVU)

/-- Under [training and target norm laws](hyp:hNormG,hNormK), [bounded-modulation bounds](hyp:hModG,hModK), [scalar Peano expansions on the locally feasible domain](hyp:hPeano), [a positive number of paired cells](hyp:hm), and [a complete paired measurable partition](hyp:hcells), [each covariate has unique expansion coefficients on admitted directions and pairs, and every feasible paired-sign modulation transforms first coefficients by the sign and second coefficients by its square](goal). -/
lemma peano_sign_package
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hPeano : SourcePin101Peano μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
      ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
        ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A B ∧
        (∀ A' B', ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A' B' →
          (∀ d∈S, A' d=A d) ∧ (∀ d∈S, ∀ e∈S, R d e → B' d e=B d e)) ∧
        ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
          (∀ d∈S, RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
            modulateRaw ψ d∈S ∧
            HasDerivAt (fun t => rawEta Γ
              (Definitions.affineDensity p (modulateRaw ψ d).1 t)
              (Definitions.affineDensity q (modulateRaw ψ d).2 t) z) (ψ z.1*A d) 0 ∧
            A (modulateRaw ψ d)=ψ z.1*A d) ∧
          (∀ d∈S, ∀ e∈S, R d e →
            RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
            modulateRaw ψ d∈S ∧ modulateRaw ψ e∈S ∧
            R (modulateRaw ψ d) (modulateRaw ψ e) ∧
            B (modulateRaw ψ d) (modulateRaw ψ e)=ψ z.1^2*B d e) := by
  intro z
  obtain ⟨A,B,hC⟩ := hPeano z
  let f := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta Γ
    (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z
  have hZero (d : RawDirection (Z₁ × Z₂) W) : f d 0=rawEta Γ p q z := by
    have hp0 : Definitions.affineDensity p d.1 0=p := by
      funext x; simp [Definitions.affineDensity]
    have hq0 : Definitions.affineDensity q d.2 0=q := by
      funext x; simp [Definitions.affineDensity]
    dsimp only [f]
    rw [hp0,hq0]
  have hCompare (ψ : Z₁ → ℝ) (hSign : ∀ x, ψ x^2=1)
      (d : RawDirection (Z₁ × Z₂) W) (hd : d∈S) (hmd : modulateRaw ψ d∈S) :
      A (modulateRaw ψ d)=ψ z.1*A d ∧
      B (modulateRaw ψ d) (modulateRaw ψ d)=ψ z.1^2*B d d := by
    exact peano_diagonal_sign_comparison (f d) (f (modulateRaw ψ d))
      (rawEta Γ p q z) (A d) (B d d) (A (modulateRaw ψ d))
      (B (modulateRaw ψ d) (modulateRaw ψ d)) (ψ z.1) (hZero d) (hSign z.1)
      (fun t => modulated_alpha_path_eq Γ p d.1 q d.2 ψ t z)
      (hC.2.2.2.2 d hd) (hC.2.2.2.2 _ hmd)
  refine ⟨A,B,hC,?_,?_⟩
  · intro A' B' hC'
    have hDiag (d : RawDirection (Z₁ × Z₂) W) (hd : d∈S) :
        A' d=A d ∧ B' d d=B d d :=
      peano_coefficients_unique (f d) (rawEta Γ p q z) (A' d) (B' d d) (A d) (B d d)
        (hZero d) (hC'.2.2.2.2 d hd) (hC.2.2.2.2 d hd)
    refine ⟨fun d hd => (hDiag d hd).1,?_⟩
    intro d hd e he hR
    have hMem := polarization_domain_memberships μ₁ μ₂ μW M model phat qhat r P Q p q
      normG normK hNormG hNormK d e hd.1 he.1 hR
    have hSum : d+e∈S := hMem.2.2.1
    have hPolar : B' d e = (1 : ℝ)^2*B d e := by
      apply polarization_of_diagonal_transport B B' d e 1
      · exact peano_quadratic_add μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
          hNormG hNormK _ _ A B hC d e hd he hR
      · exact peano_quadratic_add μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
          hNormG hNormK _ _ A' B' hC' d e hd he hR
      · simpa using (hDiag d hd).2
      · simpa using (hDiag e he).2
      · simpa using (hDiag (d+e) hSum).2
    simpa using hPolar
  · intro signs
    dsimp only
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hψ : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    have hSign : ∀ x, ψ x^2=1 := PairedBumpComponents.bump_square_one hm cells hcells signs
    constructor
    · intro d hd hLaw
      have hmd := localDirection_sign_of_law μ₁ μ₂ μW M model phat qhat r P Q p q
        normG normK hModG hModK d hd ψ hψ hSign hLaw
      have hCmp := hCompare ψ hSign d hd hmd
      have hDeriv := peano_first_derivative (f (modulateRaw ψ d)) (rawEta Γ p q z)
        (A (modulateRaw ψ d)) (B (modulateRaw ψ d) (modulateRaw ψ d))
        (hZero _) (hC.2.2.2.2 _ hmd)
      rw [hCmp.1] at hDeriv
      exact ⟨hmd,hDeriv,hCmp.1⟩
    · intro d hd e he hR hLaw
      have hRmod := regularRectangle_sign_of_law μ₁ μ₂ μW M model phat qhat r P Q p q
        normG normK hModG hModK d e hd.1 he.1 hR ψ hψ hSign hLaw
      have hmdF := finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK d hd.1 ψ hψ hSign
      have hmeF := finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK e he.1 ψ hψ hSign
      have hMem := polarization_domain_memberships μ₁ μ₂ μW M model phat qhat r P Q p q
        normG normK hNormG hNormK d e hd.1 he.1 hR
      have hMemMod := polarization_domain_memberships μ₁ μ₂ μW M model phat qhat r P Q p q
        normG normK hNormG hNormK (modulateRaw ψ d) (modulateRaw ψ e) hmdF hmeF hRmod
      have hmd : modulateRaw ψ d∈S := hMemMod.1
      have hme : modulateRaw ψ e∈S := hMemMod.2.1
      have hSum : d+e∈S := hMem.2.2.1
      have hModAdd : modulateRaw ψ (d+e)=modulateRaw ψ d+modulateRaw ψ e := by
        apply Prod.ext
        · funext x
          change ψ x.1.1*(d.1 x+e.1 x)=ψ x.1.1*d.1 x+ψ x.1.1*e.1 x
          ring
        · funext x
          change ψ x.1*(d.2 x+e.2 x)=ψ x.1*d.2 x+ψ x.1*e.2 x
          ring
      have hModSum : modulateRaw ψ (d+e)∈S := by
        rw [hModAdd]
        exact hMemMod.2.2.1
      refine ⟨hmd,hme,hRmod,?_⟩
      apply polarization_of_diagonal_transport B
        (fun u v => B (modulateRaw ψ u) (modulateRaw ψ v)) d e (ψ z.1)
      · exact peano_quadratic_add μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
          hNormG hNormK _ _ A B hC d e hd he hR
      · rw [hModAdd]
        exact peano_quadratic_add μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
          hNormG hNormK _ _ A B hC _ _ hmd hme hRmod
      · exact (hCompare ψ hSign d hd hmd).2
      · exact (hCompare ψ hSign e he hme).2
      · exact (hCompare ψ hSign (d+e) hSum hModSum).2

end Coeff
end Papers.GeneralFunctional.SourcePeanoFollowup

namespace Papers.GeneralFunctional.SourcePeanoFollowup
open MeasureTheory Filter Set
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal
open scoped ENNReal Topology
section Normed
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
  (hModG : BumpPresentationComponents.Family.NormModulation
    ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
  (hModK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
    Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass A B) (rawEta Γ f g))
local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

include hModG hModK hVersion in
/-- Given [a positive number of paired cells](hyp:hm), [a complete paired measurable partition](hyp:hcells), and [the full first-order L2 differentiability condition](hyp:hFirst), [each admitted sign-modulated raw curve has its first L2 derivative and the almost-everywhere sign-multiplication identity; when the modulated actual-law path is feasible, that law curve has the same derivative](goal). -/
lemma normed_first_sign_package
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (signs : Fin m → Bool)
    (hFirst : NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ) :
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    ∀ d∈S,
      HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂)
        (rawEta Γ (Definitions.affineDensity p (modulateRaw ψ d).1 t)
          (Definitions.affineDensity q (modulateRaw ψ d).2 t)))
        (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
      l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
        (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) ∧
      (RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
        HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d))
          (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0) := by
  intro ψ d hd
  have hRaw := normed_paired_first μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
    Γ hFirst m hm cells hcells signs d hd
  refine ⟨hRaw.1,hRaw.2,?_⟩
  intro hLaw
  have hmd := localDirection_sign_of_law μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK hModG hModK d hd ψ
    (PairedBumpComponents.bump_measurable hm cells hcells signs)
    (PairedBumpComponents.bump_square_one hm cells hcells signs) hLaw
  exact law_first_of_local_direction μ₁ μ₂ μW M model phat qhat normG normK r
    P Q p q Γ ηClass hVersion (modulateRaw ψ d) hmd (hFirst.1 _ hmd)

include hModG hModK hVersion in
/-- Given [a positive number of paired cells](hyp:hm), [a complete paired measurable partition](hyp:hcells), and [the full second-order L2 differentiability condition](hyp:hSecond), [sign-modulating an admitted direction pair preserves its second L2 coefficient, yields the square-sign representative identity, and gives the corresponding iterated derivatives on feasible actual-law paths](goal). -/
lemma normed_second_sign_package
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (signs : Fin m → Bool)
    (hSecond : NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ) :
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    ∀ d∈S, ∀ e∈S, R d e →
      HasDerivAt (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
        (Definitions.affineDensity p (modulateRaw ψ d).1 s)
        (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
        (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0 ∧
      nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) (modulateRaw ψ e) =
        nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e ∧
      l2Second (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) (modulateRaw ψ e)
        =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1^2*l2Second (μ₁.prod μ₂) (rawEta Γ) p q d e z) ∧
      (RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
        ∃ a : ℝ, 0 < a ∧
          (∀ s : ℝ, |s| < a → HasDerivAt
            (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s)
            (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
              (Definitions.affineDensity p (modulateRaw ψ d).1 s)
              (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
          HasDerivAt (fun s => deriv
            (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
            (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0) := by
  intro ψ d hd e he hPair
  have hRaw := normed_paired_second μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
    Γ hSecond m hm cells hcells signs d hd e he hPair
  refine ⟨hRaw.1,hRaw.2.1,hRaw.2.2,?_⟩
  intro hLaw
  have hψ := PairedBumpComponents.bump_measurable hm cells hcells signs
  have hSign := PairedBumpComponents.bump_square_one hm cells hcells signs
  have hRmod := regularRectangle_sign_of_law μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK hModG hModK d e hd.1 he.1 hPair ψ hψ hSign hLaw
  have hmd := localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK (modulateRaw ψ d) (modulateRaw ψ e)
    (finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK d hd.1 ψ hψ hSign) hRmod
  have hme := localDirection_of_regularRectangle_left μ₁ μ₂ μW M model phat qhat r P Q p q
    normG normK (modulateRaw ψ e) (modulateRaw ψ d)
    (finiteRawDirection_sign μ₁ μ₂ μW normG normK hModG hModK e he.1 ψ hψ hSign)
    (regularRectangle_swap μ₁ μ₂ μW M model phat qhat r P Q p q _ _ hRmod)
  have hTransport := law_mixed_of_normed_reading μ₁ μ₂ μW M model phat qhat normG normK r
    P Q p q Γ ηClass hVersion hSecond _ _ hmd hme hRmod
  rw [hRaw.2.1] at hTransport
  exact hTransport

end Normed
end Papers.GeneralFunctional.SourcePeanoFollowup

section SourceBumpedSlicePeanoPacket

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourcePeanoRepair
open BumpedSliceL2ReviewProposal BumpedSlicePublicScopeReviewProposal
open NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal

-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  -- @realizes \Gamma_\eta(fixed raw slice evaluator)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

/-- For the fixed slice maps and law-indexed nuisances, assume
[convex integrable slices](hyp:h_sliceClass), [conditional slice dependence](hyp:h_slice),
[the accepted nuisance dependence](hyp:h_dependence), [the complete common-version
owner](hyp:h_owner), [the standing norm axioms](hyp:h_normG,h_normK) and
[their standing modulation bounds](hyp:h_modG,h_modK). Fix [the original feasible
joint direction](hyp:h_perturbation) and [the paired partition](hyp:m,hm,cells,hcells).
Then [the four original raw claims retain their full time ranges; the conditional
Peano clause supplies actual coefficient witnesses before signs, admits the
bumped directions and pairs, and identifies every admitted coefficient witness
by uniqueness; the genuine normed and law-L2 derivative clauses remain conditional
on their original derivative predicates](goal). The P-only raw slice map fixes
the target section to zero on the full source
comparison domain. The actual regression specialization separately retains the
same owner's selected L2-version certificate and its genuine derivative clauses. -/
lemma SourceBumpedSlicePeano
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_modK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (h_perturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d₀)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    -- Common compatible versions exist on the full supplied intervals before signs or time.
    (∀ a : ℝ, 0 < a →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      LawSegment μ₁ μ₂ μW model P Q d₀ a →
      OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d₀ a
        γClass ηClass valueγ Γ ∧
      (∀ rmod : ℝ,
        Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d₀ rmod →
        JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d₀ a rmod ∧
        OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d₀ rmod)) ∧
    ∀ signs : Fin m → Bool,
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    let path := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta Γ
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
    -- Literal identities and the three original, separately conditional claims.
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
        ψ z.1 ^ 2 * rawSecond (rawEta Γ) p q d₀ d₁ z) ∧
    -- Peano coefficients are witnesses, never totalized iterated derivatives.
    (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ →
      ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
        ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
          ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A B ∧
          (∀ A' B',
            ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A' B' →
            (∀ d ∈ S, A' d = A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
          ∀ coefficientSigns : Fin m → Bool,
            let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
            (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
              modulateRaw ψsign d ∈ S ∧
              HasDerivAt (fun t => path (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
              A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e →
              SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
              modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
              R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
              B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
    -- Genuine first and mixed L2 claims retain exactly their original domains.
    (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S,
        HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (path (modulateRaw ψ d) t))
          (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
        l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
          HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d))
            (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0)) ∧
    (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S, ∀ e ∈ S, R d e →
        HasDerivAt
          (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
            (Definitions.affineDensity p (modulateRaw ψ d).1 s)
            (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
          (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0 ∧
        nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q
          (modulateRaw ψ d) (modulateRaw ψ e) =
            nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e ∧
        l2Second (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) (modulateRaw ψ e)
          =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
            l2Second (μ₁.prod μ₂) (rawEta Γ) p q d e z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
          ∃ a : ℝ, 0 < a ∧
            (∀ s : ℝ, |s| < a → HasDerivAt
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s)
              (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
                (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
            HasDerivAt (fun s => deriv
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
              (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0)) ∧
    -- Full source comparison domain, with a constructed q-independent version.
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      let ΓP := fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0);
      (∀ z f g, f ∈ M → Integrable g μ₂ → ΓP z f g =ᵐ[μ₂] Γ z f g) ∧
      (∀ t z, rawEta ΓP (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
        rawEta ΓP (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
      (Assumptions.BumpedSliceInvarianceSubcase ΓP p q d₀ ct →
        Assumptions.BumpedSliceInvarianceSubcase ΓP p q (modulateRaw ψ d₀) ct) ∧
      (Assumptions.BumpedSliceFirstDerivative ΓP p q d₀ →
        ∀ z, rawFirst (rawEta ΓP) p q (modulateRaw ψ d₀) z =
          ψ z.1 * rawFirst (rawEta ΓP) p q d₀ z) ∧
      (Assumptions.BumpedSliceSecondDerivative ΓP p q d₀ d₁ →
        ∀ z, rawSecond (rawEta ΓP) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
          ψ z.1 ^ 2 * rawSecond (rawEta ΓP) p q d₀ d₁ z) ∧
      (let pathP := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓP
          (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
        (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q ΓP →
          ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
            ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
              ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A B ∧
              (∀ A' B',
                ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A' B' →
                (∀ d ∈ S, A' d = A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
              ∀ coefficientSigns : Fin m → Bool,
                let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
                (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
                  modulateRaw ψsign d ∈ S ∧
                  HasDerivAt (fun t => pathP (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
                  A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e →
                  SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
                  modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
                  R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
                  B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)))) ∧
    -- The actual source regression uses the same owner's q-free selected version.
    (let ΓG := fun z f (_g : Z₂ → ℝ) => valueγ z f;
     let pathG := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓG
       (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
     (∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
       Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawEta ΓG f g)) ∧
     (∀ t z, rawEta ΓG (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
       rawEta ΓG (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
     (Assumptions.BumpedSliceInvarianceSubcase ΓG p q d₀ ct →
       Assumptions.BumpedSliceInvarianceSubcase ΓG p q (modulateRaw ψ d₀) ct) ∧
     (Assumptions.BumpedSliceFirstDerivative ΓG p q d₀ →
       ∀ z, rawFirst (rawEta ΓG) p q (modulateRaw ψ d₀) z =
         ψ z.1 * rawFirst (rawEta ΓG) p q d₀ z) ∧
     (Assumptions.BumpedSliceSecondDerivative ΓG p q d₀ d₁ →
       ∀ z, rawSecond (rawEta ΓG) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
         ψ z.1 ^ 2 * rawSecond (rawEta ΓG) p q d₀ d₁ z) ∧
     (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
       normG normK r P Q p q ΓG →
       ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
         ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
           ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A B ∧
           (∀ A' B',
             ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A' B' →
             (∀ d ∈ S, A' d = A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
           ∀ coefficientSigns : Fin m → Bool,
             let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
             (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
               modulateRaw ψsign d ∈ S ∧
               HasDerivAt (fun t => pathG (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
               A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e →
               SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
               modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
               R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
               B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
     (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S,
         HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (pathG (modulateRaw ψ d) t))
           (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0 ∧
         l2First (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
           (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta ΓG) p q d z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
           HasDerivAt (lawCurve μ₁ μ₂ μW P Q (fun A _B => γClass A) (modulateRaw ψ d))
             (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0)) ∧
     (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S, ∀ e ∈ S, R d e →
         HasDerivAt
           (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
             (Definitions.affineDensity p (modulateRaw ψ d).1 s)
             (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
           (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0 ∧
         nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q
           (modulateRaw ψ d) (modulateRaw ψ e) =
             nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e ∧
         l2Second (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) (modulateRaw ψ e)
           =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
             l2Second (μ₁.prod μ₂) (rawEta ΓG) p q d e z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
           ∃ a : ℝ, 0 < a ∧
             (∀ s : ℝ, |s| < a → HasDerivAt
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s)
               (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
                 (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                 (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
             HasDerivAt (fun s => deriv
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
               (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0))) := by
  classical
  have hRawData : Measurable d₀.1 ∧ Integrable d₀.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d₀.2 ∧ Integrable d₀.2 (μ₁.prod μ₂) :=
    ⟨h_perturbation.1,h_perturbation.2.1,h_perturbation.2.2.1,h_perturbation.2.2.2.1⟩
  -- Assemble the owner's raw certificate with the source's integrable slices
  -- and conditional fibre versions, retaining the same statistical L2 classes.
  have hVersions : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ ps qs := by
    constructor
    · intro A B f g hAd
      have hAdClass : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g := by
        refine ⟨hAd.1,hAd.2.1,hAd.2.2.1,?_⟩
        filter_upwards [hAd.2.2.2] with z hz
        exact ⟨hz.1,h_sliceClass.2 _ hz.1,hz.2.2⟩
      have hGlobal := h_owner.1.raw A B f g hAdClass
      refine ⟨hGlobal.1,hGlobal.2.1,?_⟩
      filter_upwards [h_slice A B f g hAdClass] with z hz
      exact ⟨hz.1,hz.2.1⟩
    · exact h_owner.1.selected_measurable
  have hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass A B) (rawEta Γ f g) := by
    intro A B f g hAd
    exact ⟨(h_dependence.1 A B f g hAd).1,(hVersions.raw A B f g hAd).2.1.2⟩
  constructor
  · intro a ha hAd hLaw
    exact ⟨h_owner.2.1 P Q p q d₀ a hAd.1 hAd.2.1 hAd.2.2.1 hRawData ha hLaw,
      fun rmod hMod => h_owner.2.2 P Q p q d₀ a rmod hAd.1 hAd.2.1 hAd.2.2.1
        hRawData ha hLaw hMod⟩
  · intro signs
    dsimp only
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hOld := BumpedSlice Γ p q d₀ d₁ m hm cells hcells signs ct
    refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2,?_,?_,?_,?_,?_⟩
    · intro hPeano
      exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_normG h_normK h_modG h_modK Γ hPeano m hm cells hcells
    · intro hFirst
      exact SourcePeanoFollowup.normed_first_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_modG h_modK Γ ηClass hVersion m hm cells hcells signs hFirst
    · intro hSecond
      exact SourcePeanoFollowup.normed_second_sign_package μ₁ μ₂ μW M model phat qhat
        normG normK r P Q p q h_modG h_modK Γ ηClass hVersion m hm cells hcells signs hSecond
    · intro hPin
      let ΓP := fun (z : Z₁) (f : Z₂ × W → ℝ) (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)
      have hOldP := BumpedSlice ΓP p q d₀ d₁ m hm cells hcells signs ct
      refine ⟨?_,?_,hOldP.2.1,hOldP.2.2.1,hOldP.2.2.2,?_⟩
      · intro z f g hf hg
        exact hPin z f (fun _ => 0) g ⟨hf,integrable_zero Z₂ ℝ μ₂⟩ ⟨hf,hg⟩
      · intro t z
        exact modulated_alpha_path_eq ΓP p d₀.1 q d₀.2 ψ t z
      · intro hPeano
        exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_normG h_normK h_modG h_modK ΓP hPeano m hm cells hcells
    · let ΓG := fun (z : Z₁) (f : Z₂ × W → ℝ) (_g : Z₂ → ℝ) => valueγ z f
      have hVersionGamma : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
          Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawEta ΓG f g) := by
        intro A B f g hAd
        change Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A)
          (Definitions.selectedGamma valueγ f)
        exact (hVersions.raw A B f g hAd).1
      have hOldG := BumpedSlice ΓG p q d₀ d₁ m hm cells hcells signs ct
      refine ⟨hVersionGamma,?_,hOldG.2.1,hOldG.2.2.1,hOldG.2.2.2,?_,?_,?_⟩
      · intro t z
        exact modulated_alpha_path_eq ΓG p d₀.1 q d₀.2 ψ t z
      · intro hPeano
        exact SourcePeanoFollowup.peano_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_normG h_normK h_modG h_modK ΓG hPeano m hm cells hcells
      · intro hFirst
        exact SourcePeanoFollowup.normed_first_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_modG h_modK ΓG (fun A _B => γClass A)
          hVersionGamma m hm cells hcells signs hFirst
      · intro hSecond
        exact SourcePeanoFollowup.normed_second_sign_package μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q h_modG h_modK ΓG (fun A _B => γClass A)
          hVersionGamma m hm cells hcells signs hSecond

end Papers.GeneralFunctional.SourcePeanoRepair
end SourceBumpedSlicePeanoPacket

#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.peano_coefficients_unique
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.peano_sign_transport
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.bilinear_diagonal_add
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.polarization_of_diagonal_transport
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.peano_diagonal_sign_comparison
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.finiteRawDirection_add
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.finiteRawDirection_sign
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_swap
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_sum_left
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_sum_diagonal
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_first_diagonal
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.localDirection_of_regularRectangle_left
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.polarization_domain_memberships
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.sign_cases
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.representsDensity_of_signed
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.densityDistance_of_two_choices
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.twoParameterDensity_represents
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_of_regularSegment
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.regularRectangle_sign_of_law
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.localDirection_sign_of_law
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.peano_quadratic_add
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.peano_sign_package
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.normed_first_sign_package
#print axioms Papers.GeneralFunctional.SourcePeanoFollowup.normed_second_sign_package
#print axioms Papers.GeneralFunctional.SourcePeanoRepair.SourceBumpedSlicePeano


-- is enlarged. The original finite/generic predicates and checked proofs remain.
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair BumpedSlicePublicScopeReviewProposal

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [training slice class and original law-pair model](hyp:M,model), [training and target anchor laws](hyp:Phat,Qhat), [fixed raw anchor density functions](hyp:p0,q0), [fixed raw slice map](hyp:Γ). Then [at each covariate, linear first and symmetric separately linear second coefficients give a squared-time little-o expansion along every bounded compatible feasible direction, with bilinearity on every admitted rectangle](goal). -/
def FeasiblePeanoAtAnchor
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  let S := CanonicalDirections μ₁ μ₂ μW M model Phat Qhat p0 q0
  let R := CanonicalPairs μ₁ μ₂ μW M model Phat Qhat p0 q0
  ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
    ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
      ScalarPeanoCoefficients S R
        (fun d t => rawEta Γ (Definitions.affineDensity p0 d.1 t)
          (Definitions.affineDensity q0 d.2 t) z) (rawEta Γ p0 q0 z) A B

end Papers.GeneralFunctional.SupportScopeFollowup

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoFollowup BumpedSlicePublicScopeReviewProposal

/-- Fix [observation and covariate reference measures](hyp:μ,μZ), [original first raw direction](hyp:d). Then [both raw components are measurable, integrable and essentially bounded, without any finite direction-norm requirement](goal). -/
def BoundedRawPair {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z) (d : RawDirection Z W) : Prop :=
  (Measurable d.1 ∧ Integrable d.1 μ ∧ eLpNorm d.1 ⊤ μ < ⊤) ∧
  (Measurable d.2 ∧ Integrable d.2 μZ ∧ eLpNorm d.2 ⊤ μZ < ⊤)

/-- Fix [observation and covariate reference measures](hyp:μ,μZ), [original first and second raw directions](hyp:d,e), [bounded measurable integrable raw components of both directions](hyp:hd,he). Then [the componentwise sum remains measurable, integrable and essentially bounded under the same reference measures](goal). -/
lemma boundedRawPair_add {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (μZ : Measure Z) (d e : RawDirection Z W)
    (hd : BoundedRawPair μ μZ d) (he : BoundedRawPair μ μZ e) :
    BoundedRawPair μ μZ (d+e) := by
  refine ⟨⟨hd.1.1.add he.1.1,hd.1.2.1.add he.1.2.1,?_⟩,
    ⟨hd.2.1.add he.2.1,hd.2.2.1.add he.2.2.1,?_⟩⟩
  · exact lt_of_le_of_lt (eLpNorm_add_le hd.1.1.aestronglyMeasurable
      he.1.1.aestronglyMeasurable (by simp))
      (ENNReal.add_lt_top.mpr ⟨hd.1.2.2,he.1.2.2⟩)
  · exact lt_of_le_of_lt (eLpNorm_add_le hd.2.1.aestronglyMeasurable
      he.2.1.aestronglyMeasurable (by simp))
      (ENNReal.add_lt_top.mpr ⟨hd.2.2.2,he.2.2.2⟩)

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [original first raw direction](hyp:d), [measurable integrable essentially bounded first component pair](hyp:hd), [first-coordinate multiplier](hyp:ψ), [measurability of the multiplier](hyp:hψ), [pointwise squared multiplier equal to one](hyp:hSign). Then [multiplication by this sign function preserves measurable integrable essentially bounded raw components](goal). -/
lemma boundedRawPair_sign {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2=1) :
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (modulateRaw ψ d) := by
  have hAbs (z : Z₁) : |ψ z|=1 := by
    rcases sign_cases (ψ z) (hSign z) with hz | hz <;> simp [hz]
  have hG : eLpNorm (modulateRaw ψ d).1 ⊤ ((μ₁.prod μ₂).prod μW) =
      eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) := by
    apply eLpNorm_congr_norm_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp [modulateRaw,norm_mul,Real.norm_eq_abs,hAbs])
  have hK : eLpNorm (modulateRaw ψ d).2 ⊤ (μ₁.prod μ₂) =
      eLpNorm d.2 ⊤ (μ₁.prod μ₂) := by
    apply eLpNorm_congr_norm_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp [modulateRaw,norm_mul,Real.norm_eq_abs,hAbs])
  refine ⟨⟨(hψ.comp (measurable_fst.comp measurable_fst)).mul hd.1.1,?_,?_⟩,
    ⟨(hψ.comp measurable_fst).mul hd.2.1,?_,?_⟩⟩
  · exact bounded_modulation_integrable _ d.1 (fun x => ψ x.1.1) hd.1.2.1
      (hψ.comp (measurable_fst.comp measurable_fst)) 1 (fun x => (hAbs _).le)
  · rw [hG]; exact hd.1.2.2
  · exact bounded_modulation_integrable _ d.2 (fun x => ψ x.1) hd.2.2.1
      (hψ.comp measurable_fst) 1 (fun x => (hAbs _).le)
  · rw [hK]; exact hd.2.2.2

section Geometry
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
/-- Fix [original first and second raw directions](hyp:d,e), [positive actual presented rectangle for the two directions](hyp:hR). Then [the same actual presented rectangle admits the two directions in the opposite order with the two radii exchanged](goal). -/
lemma canonicalPairs_swap (d e : RawDirection (Z₁ × Z₂) W)
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q e d := by
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  have hP (s t : ℝ) : Definitions.twoParameterDensity p e.1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 t s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q e.2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 t s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    ring
  refine ⟨b,a,hb,ha,?_⟩
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect t s ht hs
    refine ⟨A,B,?_,?_,?_⟩
    · rw [hA]; abel
    · rw [hB]; abel
    · rw [hP,hQ]; exact hAd
/-- Fix [original first and second raw directions](hyp:d,e), [integrability of both training direction densities](hyp:hdG,heG), [integrability of both target direction densities](hyp:hdK,heK), [positive actual presented rectangle for the two directions](hyp:hR). Then [the sum direction and the first direction admit a positive actual presented rectangle obtained by adding its parameter coordinates](goal). -/
lemma canonicalPairs_sum_left (d e : RawDirection (Z₁ × Z₂) W)
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q (d+e) d := by
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  let c := min a b / 4
  have hc : 0 < c := div_pos (lt_min ha hb) (by norm_num)
  have hBound (s t : ℝ) (hs : |s| ≤ c) (ht : |t| ≤ c) :
      |s+t| ≤ a ∧ |s| ≤ b := by
    have habs := abs_add_le s t
    have hca := min_le_left a b
    have hcb := min_le_right a b
    dsimp only [c] at hs ht
    constructor <;> nlinarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p (d+e).1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change p x+s*(d.1 x+e.1 x)+t*d.1 x = p x+(s+t)*d.1 x+s*e.1 x
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q (d+e).2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) s := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change q x+s*(d.2 x+e.2 x)+t*d.2 x = q x+(s+t)*d.2 x+s*e.2 x
    ring
  refine ⟨c,c,hc,hc,?_⟩
  · intro s t hs ht
    have hBnd := hBound s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) s hBnd.1 hBnd.2
    refine ⟨A,B,?_,?_,?_⟩
    · change (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1)) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
      rw [withDensityᵥ_add hdG heG,hA]
      simp only [add_smul,smul_add]
      abel
    · change (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        s • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2)) +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2)
      rw [withDensityᵥ_add hdK heK,hB]
      simp only [add_smul,smul_add]
      abel
    · rw [hP,hQ]; exact hAd
/-- Fix [original first and second raw directions](hyp:d,e), [integrability of both training direction densities](hyp:hdG,heG), [integrability of both target direction densities](hyp:hdK,heK), [positive actual presented rectangle for the two directions](hyp:hR). Then [the sum direction repeated twice admits a positive actual presented rectangle, using the original diagonal parameter coordinates](goal). -/
lemma canonicalPairs_sum_diagonal (d e : RawDirection (Z₁ × Z₂) W)
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW))
    (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q (d+e) (d+e) := by
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  let c := min a b / 4
  have hc : 0 < c := div_pos (lt_min ha hb) (by norm_num)
  have hBound (s t : ℝ) (hs : |s| ≤ c) (ht : |t| ≤ c) :
      |s+t| ≤ a ∧ |s+t| ≤ b := by
    have habs := abs_add_le s t
    have hca := min_le_left a b
    have hcb := min_le_right a b
    dsimp only [c] at hs ht
    constructor <;> nlinarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p (d+e).1 (d+e).1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) (s+t) := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change p x+s*(d.1 x+e.1 x)+t*(d.1 x+e.1 x) = p x+(s+t)*d.1 x+(s+t)*e.1 x
    ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q (d+e).2 (d+e).2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) (s+t) := by
    funext x
    dsimp only [Definitions.twoParameterDensity]
    change q x+s*(d.2 x+e.2 x)+t*(d.2 x+e.2 x) = q x+(s+t)*d.2 x+(s+t)*e.2 x
    ring
  refine ⟨c,c,hc,hc,?_⟩
  · intro s t hs ht
    have hBnd := hBound s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) (s+t) hBnd.1 hBnd.2
    refine ⟨A,B,?_,?_,?_⟩
    · change (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1)) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (d.1+e.1))
      simp only [withDensityᵥ_add hdG heG]
      rw [hA]
      simp only [add_smul,smul_add]
      abel
    · change (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        s • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2)) +
        t • ((μ₁.prod μ₂).withDensityᵥ (d.2+e.2))
      simp only [withDensityᵥ_add hdK heK]
      rw [hB]
      simp only [add_smul,smul_add]
      abel
    · rw [hP,hQ]; exact hAd
/-- Fix [original first and second raw directions](hyp:d,e), [positive actual presented rectangle for the two directions](hyp:hR). Then [the first direction repeated twice admits a positive actual presented square by adding its two time parameters](goal). -/
lemma canonicalPairs_first_diagonal (d e : RawDirection (Z₁ × Z₂) W)
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q d d := by
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  have hP (s t : ℝ) : Definitions.twoParameterDensity p d.1 d.1 s t =
      Definitions.twoParameterDensity p d.1 e.1 (s+t) 0 := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q d.2 d.2 s t =
      Definitions.twoParameterDensity q d.2 e.2 (s+t) 0 := by
    funext x; dsimp only [Definitions.twoParameterDensity]; ring
  have hBound (s t : ℝ) (hs : |s| ≤ a/2) (ht : |t| ≤ a/2) : |s+t| ≤ a := by
    have hx := abs_add_le s t
    linarith
  refine ⟨a/2,a/2,by positivity,by positivity,?_⟩
  · intro s t hs ht
    obtain ⟨A,B,hA,hB,hAd⟩ := hRect (s+t) 0 (hBound s t hs ht) (by simpa using hb.le)
    refine ⟨A,B,?_,?_,?_⟩
    · rw [hA]; simp only [zero_smul,add_zero,add_smul]; abel
    · rw [hB]; simp only [zero_smul,add_zero,add_smul]; abel
    · rw [hP,hQ]; exact hAd
/-- Fix [original first and second raw directions](hyp:d,e), [measurable integrable essentially bounded first component pair](hyp:hd), [positive actual presented rectangle for the two directions](hyp:hR). Then [the first direction belongs to the complete bounded compatible feasible domain, with its positive path obtained from the rectangle axis](goal). -/
lemma canonicalDirection_of_pair_left
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q := by
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  refine ⟨hd.1,hd.2,a,ha,?_⟩
  intro t ht
  obtain ⟨A,B,hA,hB,hAd⟩ := hRect t 0 ht (by simpa using hb.le)
  have hP : Definitions.twoParameterDensity p d.1 e.1 t 0 =
      Definitions.affineDensity p d.1 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hQ : Definitions.twoParameterDensity q d.2 e.2 t 0 =
      Definitions.affineDensity q d.2 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  rw [hP,hQ] at hAd
  exact ⟨A,B,by simpa only [zero_smul,add_zero] using hA,
    by simpa only [zero_smul,add_zero] using hB,hAd⟩

/-- Fix [positive original path radius](hyp:a,ha), [original first raw direction](hyp:d), [actual presented law segment at every permitted time](hyp:h). Then [repeating the direction gives a presented square of half the original radius by adding the two signed times](goal). -/
lemma canonicalPairs_of_segment (d : RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (ha : 0 < a)
    (h : PresentedSegment μ₁ μ₂ μW M model P Q p q d a) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q d d := by
  have hBound (s t : ℝ) (hs : |s| ≤ a/2) (ht : |t| ≤ a/2) : |s+t| ≤ a := by
    have hx := abs_add_le s t
    linarith
  have hP (s t : ℝ) : Definitions.twoParameterDensity p d.1 d.1 s t =
      Definitions.affineDensity p d.1 (s+t) := by
    funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
  have hQ (s t : ℝ) : Definitions.twoParameterDensity q d.2 d.2 s t =
      Definitions.affineDensity q d.2 (s+t) := by
    funext x; dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]; ring
  refine ⟨a/2,a/2,by positivity,by positivity,?_⟩
  intro s t hs ht
  obtain ⟨A,B,hA,hB,hAd⟩ := h (s+t) (hBound s t hs ht)
  refine ⟨A,B,?_,?_,?_⟩
  · rw [hA]; simp only [add_smul]; abel
  · rw [hB]; simp only [add_smul]; abel
  · rw [hP,hQ]; exact hAd

/-- Fix [original first and second raw directions](hyp:d,e), [bounded measurable integrable raw components of both directions](hyp:hd,he), [positive actual presented rectangle for the two directions](hyp:hR), [first-coordinate multiplier](hyp:ψ), [measurability of the multiplier](hyp:hψ), [pointwise squared multiplier equal to one](hyp:hSign), [positive actual-law rectangle for the modulated pair](hyp:hLaw). Then [the two sign-modulated directions admit a positive rectangle with the same raw anchor, actual model laws and admissible literal density presentations](goal). -/
lemma canonicalPairs_sign_of_law
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2=1)
    (hLaw : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ) :
    CanonicalPairs μ₁ μ₂ μW M model P Q p q
      (modulateRaw ψ d) (modulateRaw ψ e) := by
  have hdMod := boundedRawPair_sign μ₁ μ₂ μW d hd ψ hψ hSign
  have heMod := boundedRawPair_sign μ₁ μ₂ μW e he ψ hψ hSign
  obtain ⟨a,b,ha,hb,hRect⟩ := hR
  obtain ⟨u,hu,hLaw⟩ := hLaw
  obtain ⟨A0,B0,hA0,hB0,hAd0⟩ := hRect 0 0 (by simpa using ha.le) (by simpa using hb.le)
  have hA0P : A0=P := Case1FeasibilityComponents.probability_eq_of_signed A0 P
    (by simpa only [zero_smul,add_zero] using hA0)
  have hB0Q : B0=Q := Case1FeasibilityComponents.probability_eq_of_signed B0 Q
    (by simpa only [zero_smul,add_zero] using hB0)
  subst A0 B0
  have hBase : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q := by
    have hp0 : Definitions.twoParameterDensity p d.1 e.1 0 0=p := by
      funext x; simp [Definitions.twoParameterDensity]
    have hq0 : Definitions.twoParameterDensity q d.2 e.2 0 0=q := by
      funext x; simp [Definitions.twoParameterDensity]
    rw [hp0,hq0] at hAd0
    exact hAd0
  let c := min a (min b u)
  have hc : 0 < c := lt_min ha (lt_min hb hu)
  have hca : c≤a := min_le_left _ _
  have hcb : c≤b := (min_le_right a _).trans (min_le_left b u)
  have hcu : c≤u := (min_le_right a _).trans (min_le_right b u)
  have hChoiceG (s t : ℝ) (x : (Z₁ × Z₂) × W) :
      Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t x =
        Definitions.twoParameterDensity p d.1 e.1 s t x ∨
      Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t x =
        Definitions.twoParameterDensity p d.1 e.1 (-s) (-t) x := by
    rcases sign_cases (ψ x.1.1) (hSign x.1.1) with h | h
    · left; simp [Definitions.twoParameterDensity,modulateRaw,h]
    · right; simp [Definitions.twoParameterDensity,modulateRaw,h]
  have hChoiceK (s t : ℝ) (x : Z₁ × Z₂) :
      Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t x =
        Definitions.twoParameterDensity q d.2 e.2 s t x ∨
      Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t x =
        Definitions.twoParameterDensity q d.2 e.2 (-s) (-t) x := by
    rcases sign_cases (ψ x.1) (hSign x.1) with h | h
    · left; simp [Definitions.twoParameterDensity,modulateRaw,h]
    · right; simp [Definitions.twoParameterDensity,modulateRaw,h]
  refine ⟨c,c,hc,hc,?_⟩
  · intro s t hs ht
    obtain ⟨Ap,Bp,hAp,hBp,hPlus⟩ := hRect s t (hs.trans hca) (ht.trans hcb)
    obtain ⟨Am,Bm,hAm,hBm,hMinus⟩ := hRect (-s) (-t)
      (by simpa only [abs_neg] using hs.trans hca)
      (by simpa only [abs_neg] using ht.trans hcb)
    obtain ⟨A,B,hA,hB,hMember⟩ := hLaw s t (hs.trans hcu) (ht.trans hcu)
    have hPosG : 0 ≤ᵐ[((μ₁.prod μ₂).prod μW)]
        Definitions.twoParameterDensity p (modulateRaw ψ d).1 (modulateRaw ψ e).1 s t := by
      filter_upwards [hPlus.2.1.2.1,hMinus.2.1.2.1] with x hx hy
      rcases hChoiceG s t x with heq | heq
      · rw [heq]; exact hx
      · rw [heq]; exact hy
    have hPosK : 0 ≤ᵐ[μ₁.prod μ₂]
        Definitions.twoParameterDensity q (modulateRaw ψ d).2 (modulateRaw ψ e).2 s t := by
      filter_upwards [hPlus.2.2.1.2.1,hMinus.2.2.1.2.1] with x hx hy
      rcases hChoiceK s t x with heq | heq
      · rw [heq]; exact hx
      · rw [heq]; exact hy
    refine ⟨A,B,hA,hB,hMember,?_,?_,?_⟩
    · exact twoParameterDensity_represents ((μ₁.prod μ₂).prod μW) P A p
        (modulateRaw ψ d).1 (modulateRaw ψ e).1 hBase.2.1
        hdMod.1.1 hdMod.1.2.1 heMod.1.1 heMod.1.2.1 s t hPosG hA
    · exact twoParameterDensity_represents (μ₁.prod μ₂) Q B q
        (modulateRaw ψ d).2 (modulateRaw ψ e).2 hBase.2.2.1
        hdMod.2.1 hdMod.2.2.1 heMod.2.1 heMod.2.2.1 s t hPosK hB
    · filter_upwards [hPlus.2.2.2,hMinus.2.2.2] with z hzPlus hzMinus
      rcases sign_cases (ψ z) (hSign z) with hz | hz
      · simpa [Definitions.ConditionalDensitySlices,Definitions.twoParameterDensity,modulateRaw,hz] using hzPlus
      · simpa [Definitions.ConditionalDensitySlices,Definitions.twoParameterDensity,modulateRaw,hz] using hzMinus
/-- Fix [original first raw direction](hyp:d), [bounded measurable integrable components and a positive presented segment for the original direction](hyp:hd), [first-coordinate multiplier](hyp:ψ), [measurability of the multiplier](hyp:hψ), [pointwise squared multiplier equal to one](hyp:hSign), [positive actual-law segment for the modulated direction](hyp:hLaw). Then [the sign-modulated direction belongs to the complete compatible feasible domain at the same raw anchor, without a finite direction-norm premise](goal). -/
lemma canonicalDirection_sign_of_law
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z, ψ z^2=1)
    (hLaw : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ) :
    modulateRaw ψ d ∈ CanonicalDirections μ₁ μ₂ μW M model P Q p q := by
  obtain ⟨a,ha,hSeg⟩ := hd.2.2
  have hR := canonicalPairs_of_segment μ₁ μ₂ μW M model P Q p q d a ha hSeg
  obtain ⟨b,hb,hLawSeg⟩ := hLaw
  have hLawRect : RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some d) ψ := by
    refine ⟨b/2,by positivity,?_⟩
    intro s t hs ht
    have hst : |s+t| ≤ b := by
      have hx := abs_add_le s t
      linarith
    obtain ⟨A,B,hA,hB,hMember⟩ := hLawSeg (s+t) hst
    refine ⟨A,B,?_,?_,hMember⟩
    · rw [hA]; simp only [add_smul]; abel
    · rw [hB]; simp only [add_smul]; abel
  have hRmod := canonicalPairs_sign_of_law μ₁ μ₂ μW M model P Q p q
    d d ⟨hd.1,hd.2.1⟩ ⟨hd.1,hd.2.1⟩ hR ψ hψ hSign hLawRect
  exact canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p q
    (modulateRaw ψ d) (modulateRaw ψ d)
    (boundedRawPair_sign μ₁ μ₂ μW d ⟨hd.1,hd.2.1⟩ ψ hψ hSign) hRmod

/-- Fix [original first and second raw directions](hyp:d,e), [bounded measurable integrable raw components of both directions](hyp:hd,he), [positive actual presented rectangle for the two directions](hyp:hR). Then [the two directions, their sum, and every diagonal and cross pair needed for symmetric bilinear polarization belong to the actual compatible domains](goal). -/
lemma canonical_polarization_memberships (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hR : CanonicalPairs μ₁ μ₂ μW M model P Q p q d e) :
    let S := CanonicalDirections μ₁ μ₂ μW M model P Q p q
    let R := CanonicalPairs μ₁ μ₂ μW M model P Q p q
    d∈S ∧ e∈S ∧ d+e∈S ∧ R (d+e) d ∧ R (d+e) e ∧ R (d+e) (d+e) ∧
      R d d ∧ R e d ∧ R d e ∧ R e e := by
  dsimp only
  have hSwap := canonicalPairs_swap μ₁ μ₂ μW M model P Q p q d e hR
  have hSumD := canonicalPairs_sum_left μ₁ μ₂ μW M model P Q p q d e
    hd.1.2.1 he.1.2.1 hd.2.2.1 he.2.2.1 hR
  have hSumE : CanonicalPairs μ₁ μ₂ μW M model P Q p q (d+e) e := by
    simpa only [add_comm e d] using canonicalPairs_sum_left μ₁ μ₂ μW M model P Q p q e d
      he.1.2.1 hd.1.2.1 he.2.2.1 hd.2.2.1 hSwap
  have hSum := boundedRawPair_add ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d e hd he
  exact ⟨canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p q d e hd hR,
    canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p q e d he hSwap,
    canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p q (d+e) d hSum hSumD,
    hSumD,hSumE,canonicalPairs_sum_diagonal μ₁ μ₂ μW M model P Q p q d e
      hd.1.2.1 he.1.2.1 hd.2.2.1 he.2.2.1 hR,
    canonicalPairs_first_diagonal μ₁ μ₂ μW M model P Q p q d e hR,hSwap,hR,
    canonicalPairs_first_diagonal μ₁ μ₂ μW M model P Q p q e d hSwap⟩

end Geometry
end Papers.GeneralFunctional.SupportScopeFollowup


open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup BumpedSlicePublicScopeReviewProposal
section Coeff
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
local notation "S" => CanonicalDirections μ₁ μ₂ μW M model P Q p q
local notation "R" => CanonicalPairs μ₁ μ₂ μW M model P Q p q
/-- Fix [original first and second raw directions](hyp:d,e), [admission of both directions to the bounded compatible feasible domain](hyp:hd,he), [scalar paths indexed by raw directions](hyp:path), [common scalar anchor value](hyp:base), [linear first coefficient](hyp:A), [symmetric bilinear second coefficient](hyp:B), [the Peano expansions and their domain linearity and symmetry](hyp:hC), [positive actual presented rectangle for the two directions](hyp:hR). Then [the quadratic coefficient at the sum equals the two diagonal coefficients plus twice the mixed coefficient, on these admitted directions and rectangles](goal). -/
lemma feasible_peano_quadratic_add
    (path : RawDirection (Z₁ × Z₂) W → ℝ → ℝ) (base : ℝ)
    (A : RawDirection (Z₁ × Z₂) W → ℝ)
    (B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ)
    (hC : ScalarPeanoCoefficients S R path base A B)
    (d e : RawDirection (Z₁ × Z₂) W) (hd : d∈S) (he : e∈S) (hR : R d e) :
    B (d+e) (d+e) = B d d+2*B d e+B e e := by
  obtain ⟨_,_,hSum,hSU,hSV,hSS,hUU,hVU,hUV,hVV⟩ :=
    canonical_polarization_memberships μ₁ μ₂ μW M model P Q p q
      d e ⟨hd.1,hd.2.1⟩ ⟨he.1,he.2.1⟩ hR
  exact bilinear_diagonal_add S R B hC.2.1 hC.2.2.1 d e hd he hSum
    hSU hSV hSS hUU hVU hUV hVV (hC.2.2.2.1 e he d hd hVU)

/-- Fix [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [fixed raw slice map](hyp:Γ), [full feasible Peano expansions at the fixed anchor](hyp:hPeano). Then [coefficient witnesses exist before all sign vectors, every other admitted witness agrees with them, and each actually feasible sign modulation has the first and squared-multiplier second coefficient identities](goal). -/
lemma feasible_peano_sign_package
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hPeano : FeasiblePeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
      ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
        ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A B ∧
        (∀ A' B', ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A' B' →
          (∀ d∈S, A' d=A d) ∧ (∀ d∈S, ∀ e∈S, R d e → B' d e=B d e)) ∧
        ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
          (∀ d∈S, RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
            modulateRaw ψ d∈S ∧
            HasDerivAt (fun t => rawEta Γ
              (Definitions.affineDensity p (modulateRaw ψ d).1 t)
              (Definitions.affineDensity q (modulateRaw ψ d).2 t) z) (ψ z.1*A d) 0 ∧
            A (modulateRaw ψ d)=ψ z.1*A d) ∧
          (∀ d∈S, ∀ e∈S, R d e →
            RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
            modulateRaw ψ d∈S ∧ modulateRaw ψ e∈S ∧
            R (modulateRaw ψ d) (modulateRaw ψ e) ∧
            B (modulateRaw ψ d) (modulateRaw ψ e)=ψ z.1^2*B d e) := by
  intro z
  obtain ⟨A,B,hC⟩ := hPeano z
  let f := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta Γ
    (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) z
  have hZero (d : RawDirection (Z₁ × Z₂) W) : f d 0=rawEta Γ p q z := by
    have hp0 : Definitions.affineDensity p d.1 0=p := by
      funext x; simp [Definitions.affineDensity]
    have hq0 : Definitions.affineDensity q d.2 0=q := by
      funext x; simp [Definitions.affineDensity]
    dsimp only [f]
    rw [hp0,hq0]
  have hCompare (ψ : Z₁ → ℝ) (hSign : ∀ x, ψ x^2=1)
      (d : RawDirection (Z₁ × Z₂) W) (hd : d∈S) (hmd : modulateRaw ψ d∈S) :
      A (modulateRaw ψ d)=ψ z.1*A d ∧
      B (modulateRaw ψ d) (modulateRaw ψ d)=ψ z.1^2*B d d := by
    exact peano_diagonal_sign_comparison (f d) (f (modulateRaw ψ d))
      (rawEta Γ p q z) (A d) (B d d) (A (modulateRaw ψ d))
      (B (modulateRaw ψ d) (modulateRaw ψ d)) (ψ z.1) (hZero d) (hSign z.1)
      (fun t => modulated_alpha_path_eq Γ p d.1 q d.2 ψ t z)
      (hC.2.2.2.2 d hd) (hC.2.2.2.2 _ hmd)
  refine ⟨A,B,hC,?_,?_⟩
  · intro A' B' hC'
    have hDiag (d : RawDirection (Z₁ × Z₂) W) (hd : d∈S) :
        A' d=A d ∧ B' d d=B d d :=
      peano_coefficients_unique (f d) (rawEta Γ p q z) (A' d) (B' d d) (A d) (B d d)
        (hZero d) (hC'.2.2.2.2 d hd) (hC.2.2.2.2 d hd)
    refine ⟨fun d hd => (hDiag d hd).1,?_⟩
    intro d hd e he hR
    have hMem := canonical_polarization_memberships μ₁ μ₂ μW M model P Q p q
      d e ⟨hd.1,hd.2.1⟩ ⟨he.1,he.2.1⟩ hR
    have hSum : d+e∈S := hMem.2.2.1
    have hPolar : B' d e = (1 : ℝ)^2*B d e := by
      apply polarization_of_diagonal_transport B B' d e 1
      · exact feasible_peano_quadratic_add μ₁ μ₂ μW M model P Q p q _ _ A B hC d e hd he hR
      · exact feasible_peano_quadratic_add μ₁ μ₂ μW M model P Q p q _ _ A' B' hC' d e hd he hR
      · simpa using (hDiag d hd).2
      · simpa using (hDiag e he).2
      · simpa using (hDiag (d+e) hSum).2
    simpa using hPolar
  · intro signs
    dsimp only
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hψ : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    have hSign : ∀ x, ψ x^2=1 := PairedBumpComponents.bump_square_one hm cells hcells signs
    constructor
    · intro d hd hLaw
      have hmd := canonicalDirection_sign_of_law μ₁ μ₂ μW M model P Q p q d hd ψ hψ hSign hLaw
      have hCmp := hCompare ψ hSign d hd hmd
      have hDeriv := peano_first_derivative (f (modulateRaw ψ d)) (rawEta Γ p q z)
        (A (modulateRaw ψ d)) (B (modulateRaw ψ d) (modulateRaw ψ d))
        (hZero _) (hC.2.2.2.2 _ hmd)
      rw [hCmp.1] at hDeriv
      exact ⟨hmd,hDeriv,hCmp.1⟩
    · intro d hd e he hR hLaw
      have hRmod := canonicalPairs_sign_of_law μ₁ μ₂ μW M model P Q p q
        d e ⟨hd.1,hd.2.1⟩ ⟨he.1,he.2.1⟩ hR ψ hψ hSign hLaw
      have hmdF := boundedRawPair_sign μ₁ μ₂ μW d ⟨hd.1,hd.2.1⟩ ψ hψ hSign
      have hmeF := boundedRawPair_sign μ₁ μ₂ μW e ⟨he.1,he.2.1⟩ ψ hψ hSign
      have hMem := canonical_polarization_memberships μ₁ μ₂ μW M model P Q p q
        d e ⟨hd.1,hd.2.1⟩ ⟨he.1,he.2.1⟩ hR
      have hMemMod := canonical_polarization_memberships μ₁ μ₂ μW M model P Q p q
        (modulateRaw ψ d) (modulateRaw ψ e) hmdF hmeF hRmod
      have hmd : modulateRaw ψ d∈S := hMemMod.1
      have hme : modulateRaw ψ e∈S := hMemMod.2.1
      have hSum : d+e∈S := hMem.2.2.1
      have hModAdd : modulateRaw ψ (d+e)=modulateRaw ψ d+modulateRaw ψ e := by
        apply Prod.ext
        · funext x
          change ψ x.1.1*(d.1 x+e.1 x)=ψ x.1.1*d.1 x+ψ x.1.1*e.1 x
          ring
        · funext x
          change ψ x.1*(d.2 x+e.2 x)=ψ x.1*d.2 x+ψ x.1*e.2 x
          ring
      have hModSum : modulateRaw ψ (d+e)∈S := by
        rw [hModAdd]
        exact hMemMod.2.2.1
      refine ⟨hmd,hme,hRmod,?_⟩
      apply polarization_of_diagonal_transport B
        (fun u v => B (modulateRaw ψ u) (modulateRaw ψ v)) d e (ψ z.1)
      · exact feasible_peano_quadratic_add μ₁ μ₂ μW M model P Q p q _ _ A B hC d e hd he hR
      · rw [hModAdd]
        exact feasible_peano_quadratic_add μ₁ μ₂ μW M model P Q p q _ _ A B hC _ _ hmd hme hRmod
      · exact (hCompare ψ hSign d hd hmd).2
      · exact (hCompare ψ hSign e he hme).2
      · exact (hCompare ψ hSign (d+e) hSum hModSum).2

end Coeff
end Papers.GeneralFunctional.SupportScopeFollowup

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal

section Carrier
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
local notation "S" => CanonicalDirections μ₁ μ₂ μW M model P Q p q
local notation "R" => CanonicalPairs μ₁ μ₂ μW M model P Q p q

/-- Fix [original outer and inner raw directions](hyp:d₀,d₁), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [fixed raw slice map](hyp:Γ), [full invariance time cap](hyp:ct). Then [the proposition combines all-time raw slice identities, full-cap invariance and separately conditional genuine scalar first and mixed derivatives with conditional Peano coefficient transport on the entire compatible feasible domain](goal). -/
def FeasibleBumpedSliceCarrier
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) : Prop :=
  (∀ signs : Fin m → Bool,
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    (∀ t z₁, Definitions.ConditionalDensitySlices
      (Definitions.affineDensity p (modulateRaw ψ d₀).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d₀).2 t) z₁ =
      Definitions.ConditionalDensitySlices
        (Definitions.affineDensity p d₀.1 (t*ψ z₁))
        (Definitions.affineDensity q d₀.2 (t*ψ z₁)) z₁) ∧
    (Assumptions.BumpedSliceInvarianceSubcase Γ p q d₀ ct →
      Assumptions.BumpedSliceInvarianceSubcase Γ p q (modulateRaw ψ d₀) ct) ∧
    (Assumptions.BumpedSliceFirstDerivative Γ p q d₀ →
      ∀ z, rawFirst (rawEta Γ) p q (modulateRaw ψ d₀) z = ψ z.1*rawFirst (rawEta Γ) p q d₀ z) ∧
    (Assumptions.BumpedSliceSecondDerivative Γ p q d₀ d₁ →
      ∀ z, rawSecond (rawEta Γ) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
        ψ z.1^2*rawSecond (rawEta Γ) p q d₀ d₁ z)) ∧
  (FeasiblePeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ →
    ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
      ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
        ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A B ∧
        (∀ A' B', ScalarPeanoCoefficients S R
          (fun d t => rawEta Γ (Definitions.affineDensity p d.1 t)
            (Definitions.affineDensity q d.2 t) z) (rawEta Γ p q z) A' B' →
          (∀ d∈S, A' d=A d) ∧ (∀ d∈S, ∀ e∈S, R d e → B' d e=B d e)) ∧
        ∀ signs : Fin m → Bool,
          let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
          (∀ d∈S, RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
            modulateRaw ψ d∈S ∧
            HasDerivAt (fun t => rawEta Γ
              (Definitions.affineDensity p (modulateRaw ψ d).1 t)
              (Definitions.affineDensity q (modulateRaw ψ d).2 t) z) (ψ z.1*A d) 0 ∧
            A (modulateRaw ψ d)=ψ z.1*A d) ∧
          (∀ d∈S, ∀ e∈S, R d e →
            RawCommonVersionsProposal.SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
            modulateRaw ψ d∈S ∧ modulateRaw ψ e∈S ∧
            R (modulateRaw ψ d) (modulateRaw ψ e) ∧
            B (modulateRaw ψ d) (modulateRaw ψ e)=ψ z.1^2*B d e))

/-- Fix [original outer and inner raw directions](hyp:d₀,d₁), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [fixed raw slice map](hyp:Γ), [full invariance time cap](hyp:ct). Then [all four raw clauses and the full feasible conditional coefficient assertion hold, using their separate hypotheses and preserving the complete invariance interval](goal). -/
lemma feasibleBumpedSliceCarrier
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q p q Γ d₀ d₁ m hm cells hcells ct := by
  constructor
  · intro signs
    exact BumpedSlice Γ p q d₀ d₁ m hm cells hcells signs ct
  · intro hPeano
    exact feasible_peano_sign_package μ₁ μ₂ μW M model P Q p q Γ hPeano m hm cells hcells

end Carrier
section Legacy
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
local notation "S" => NormedDirections μ₁ μ₂ μW M model phat qhat normG normK r P Q p q
local notation "R" => NormedPairs μ₁ μ₂ μW M model phat qhat r P Q p q

-- This transparent carrier retains the EXACT old conclusion, including all
-- finite/normed, genuine law-L2 and actual gamma/P-only branches. Its proof is
-- the existing closed theorem, not a copy/rewrite of that proof body.
/-- Fix [original outer and inner raw directions](hyp:d₀,d₁), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [full invariance time cap](hyp:ct). Then [the proposition retains the full compatible-version, raw, finite-domain coefficient and genuine law-L2 derivative conclusions, including both training-only specializations and all original time intervals](goal). -/
def LegacyBumpedSliceConclusion
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) : Prop :=
    -- Common compatible versions exist on the full supplied intervals before signs or time.
    (∀ a : ℝ, 0 < a →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q →
      LawSegment μ₁ μ₂ μW model P Q d₀ a →
      OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q d₀ a
        γClass ηClass valueγ Γ ∧
      (∀ rmod : ℝ,
        Assumptions.BumpModulationClosure μ₁ μ₂ μW ps qs model P Q d₀ rmod →
        JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d₀ a rmod ∧
        OriginalModulatedDensityRepresentations μ₁ μ₂ μW P Q p q d₀ rmod)) ∧
    ∀ signs : Fin m → Bool,
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    let path := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta Γ
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
    -- Literal identities and the three original, separately conditional claims.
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
        ψ z.1 ^ 2 * rawSecond (rawEta Γ) p q d₀ d₁ z) ∧
    -- Peano coefficients are witnesses, never totalized iterated derivatives.
    (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
      normG normK r P Q p q Γ →
      ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
        ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
          ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A B ∧
          (∀ A' B',
            ScalarPeanoCoefficients S R (fun d t => path d t z) (rawEta Γ p q z) A' B' →
            (∀ d ∈ S, A' d = A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
          ∀ coefficientSigns : Fin m → Bool,
            let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
            (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
              modulateRaw ψsign d ∈ S ∧
              HasDerivAt (fun t => path (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
              A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
            (∀ d ∈ S, ∀ e ∈ S, R d e →
              SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
              modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
              R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
              B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
    -- Genuine first and mixed L2 claims retain exactly their original domains.
    (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S,
        HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (path (modulateRaw ψ d) t))
          (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0 ∧
        l2First (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
          (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta Γ) p q d z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
          HasDerivAt (lawCurve μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d))
            (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d)) 0)) ∧
    (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q Γ →
      ∀ d ∈ S, ∀ e ∈ S, R d e →
        HasDerivAt
          (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
            (Definitions.affineDensity p (modulateRaw ψ d).1 s)
            (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
          (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0 ∧
        nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q
          (modulateRaw ψ d) (modulateRaw ψ e) =
            nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e ∧
        l2Second (μ₁.prod μ₂) (rawEta Γ) p q (modulateRaw ψ d) (modulateRaw ψ e)
          =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
            l2Second (μ₁.prod μ₂) (rawEta Γ) p q d e z) ∧
        (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
          ∃ a : ℝ, 0 < a ∧
            (∀ s : ℝ, |s| < a → HasDerivAt
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s)
              (nuisanceFirst (μ₁.prod μ₂) (rawEta Γ)
                (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
            HasDerivAt (fun s => deriv
              (lawSurface μ₁ μ₂ μW P Q ηClass (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
              (nuisanceSecond (μ₁.prod μ₂) (rawEta Γ) p q d e) 0)) ∧
    -- Full source comparison domain, with a constructed q-independent version.
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      let ΓP := fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0);
      (∀ z f g, f ∈ M → Integrable g μ₂ → ΓP z f g =ᵐ[μ₂] Γ z f g) ∧
      (∀ t z, rawEta ΓP (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
        rawEta ΓP (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
      (Assumptions.BumpedSliceInvarianceSubcase ΓP p q d₀ ct →
        Assumptions.BumpedSliceInvarianceSubcase ΓP p q (modulateRaw ψ d₀) ct) ∧
      (Assumptions.BumpedSliceFirstDerivative ΓP p q d₀ →
        ∀ z, rawFirst (rawEta ΓP) p q (modulateRaw ψ d₀) z =
          ψ z.1 * rawFirst (rawEta ΓP) p q d₀ z) ∧
      (Assumptions.BumpedSliceSecondDerivative ΓP p q d₀ d₁ →
        ∀ z, rawSecond (rawEta ΓP) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
          ψ z.1 ^ 2 * rawSecond (rawEta ΓP) p q d₀ d₁ z) ∧
      (let pathP := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓP
          (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
        (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
          normG normK r P Q p q ΓP →
          ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
            ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
              ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A B ∧
              (∀ A' B',
                ScalarPeanoCoefficients S R (fun d t => pathP d t z) (rawEta ΓP p q z) A' B' →
                (∀ d ∈ S, A' d = A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
              ∀ coefficientSigns : Fin m → Bool,
                let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
                (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
                  modulateRaw ψsign d ∈ S ∧
                  HasDerivAt (fun t => pathP (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
                  A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
                (∀ d ∈ S, ∀ e ∈ S, R d e →
                  SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
                  modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
                  R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
                  B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)))) ∧
    -- The actual source regression uses the same owner's q-free selected version.
    (let ΓG := fun z f (_g : Z₂ → ℝ) => valueγ z f;
     let pathG := fun (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) => rawEta ΓG
       (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t);
     (∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
       Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawEta ΓG f g)) ∧
     (∀ t z, rawEta ΓG (Definitions.affineDensity p (modulateRaw ψ d₀).1 t) q z =
       rawEta ΓG (Definitions.affineDensity p d₀.1 (t * ψ z.1)) q z) ∧
     (Assumptions.BumpedSliceInvarianceSubcase ΓG p q d₀ ct →
       Assumptions.BumpedSliceInvarianceSubcase ΓG p q (modulateRaw ψ d₀) ct) ∧
     (Assumptions.BumpedSliceFirstDerivative ΓG p q d₀ →
       ∀ z, rawFirst (rawEta ΓG) p q (modulateRaw ψ d₀) z =
         ψ z.1 * rawFirst (rawEta ΓG) p q d₀ z) ∧
     (Assumptions.BumpedSliceSecondDerivative ΓG p q d₀ d₁ →
       ∀ z, rawSecond (rawEta ΓG) p q (modulateRaw ψ d₀) (modulateRaw ψ d₁) z =
         ψ z.1 ^ 2 * rawSecond (rawEta ΓG) p q d₀ d₁ z) ∧
     (SourceBumpedSliceSecondDerivativePeano μ₁ μ₂ μW M model phat qhat
       normG normK r P Q p q ΓG →
       ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
         ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
           ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A B ∧
           (∀ A' B',
             ScalarPeanoCoefficients S R (fun d t => pathG d t z) (rawEta ΓG p q z) A' B' →
             (∀ d ∈ S, A' d = A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e → B' d e = B d e)) ∧
           ∀ coefficientSigns : Fin m → Bool,
             let ψsign := Definitions.GeneralPairedBump m hm cells hcells coefficientSigns
             (∀ d ∈ S, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψsign →
               modulateRaw ψsign d ∈ S ∧
               HasDerivAt (fun t => pathG (modulateRaw ψsign d) t z) (ψsign z.1 * A d) 0 ∧
               A (modulateRaw ψsign d) = ψsign z.1 * A d) ∧
             (∀ d ∈ S, ∀ e ∈ S, R d e →
               SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψsign →
               modulateRaw ψsign d ∈ S ∧ modulateRaw ψsign e ∈ S ∧
               R (modulateRaw ψsign d) (modulateRaw ψsign e) ∧
               B (modulateRaw ψsign d) (modulateRaw ψsign e) = ψsign z.1 ^ 2 * B d e)) ∧
     (NormedFullFirst μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S,
         HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (pathG (modulateRaw ψ d) t))
           (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0 ∧
         l2First (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) =ᵐ[μ₁.prod μ₂]
           (fun z => ψ z.1 * l2First (μ₁.prod μ₂) (rawEta ΓG) p q d z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
           HasDerivAt (lawCurve μ₁ μ₂ μW P Q (fun A _B => γClass A) (modulateRaw ψ d))
             (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d)) 0)) ∧
     (NormedFullSecond μ₁ μ₂ μW M model phat qhat normG normK r P Q p q ΓG →
       ∀ d ∈ S, ∀ e ∈ S, R d e →
         HasDerivAt
           (fun s => nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
             (Definitions.affineDensity p (modulateRaw ψ d).1 s)
             (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e))
           (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0 ∧
         nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q
           (modulateRaw ψ d) (modulateRaw ψ e) =
             nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e ∧
         l2Second (μ₁.prod μ₂) (rawEta ΓG) p q (modulateRaw ψ d) (modulateRaw ψ e)
           =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 *
             l2Second (μ₁.prod μ₂) (rawEta ΓG) p q d e z) ∧
         (SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ →
           ∃ a : ℝ, 0 < a ∧
             (∀ s : ℝ, |s| < a → HasDerivAt
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s)
               (nuisanceFirst (μ₁.prod μ₂) (rawEta ΓG)
                 (Definitions.affineDensity p (modulateRaw ψ d).1 s)
                 (Definitions.affineDensity q (modulateRaw ψ d).2 s) (modulateRaw ψ e)) 0) ∧
             HasDerivAt (fun s => deriv
               (lawSurface μ₁ μ₂ μW P Q (fun A _B => γClass A)
                 (modulateRaw ψ d) (modulateRaw ψ e) s) 0)
               (nuisanceSecond (μ₁.prod μ₂) (rawEta ΓG) p q d e) 0)))

/-- Fix [original outer and inner raw directions](hyp:d₀,d₁), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [training and target direction-norm axioms](hyp:h_normG,h_normK), [training and target bounds under bounded first-coordinate modulation](hyp:h_modG,h_modK), [convexity and integrability of the training slice class](hyp:h_sliceClass), [conditional global and fibre nuisance-class compatibility](hyp:h_slice), [AE nuisance agreement and the source training-only independence condition](hyp:h_dependence), [the complete source owner for the same nuisance classes and compatible paths](hyp:h_owner), [feasibility and measurable integrable raw densities of the original first joint direction](hyp:h_perturbation), [full invariance time cap](hyp:ct). Then [at the anchor the entire finite and genuine derivative conclusion holds, together with full feasible conditional coefficient transport for the raw map, its q-free version and the owner regression map](goal). -/
lemma SourceBumpedSliceFullFeasible
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη
      valueγ Γ ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_modK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (d₀ d₁ : RawDirection (Z₁ × Z₂) W)
    (h_perturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d₀)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (LegacyBumpedSliceConclusion (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model) (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass) (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK) (phat := phat) (qhat := qhat) (r := r) (P := P) (Q := Q) (p := phat) (q := qhat) d₀ d₁ m hm cells hcells ct) ∧
    (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat Γ d₀ d₁ m hm cells hcells ct) ∧
    (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => valueγ z f) d₀ d₁ m hm cells hcells ct) ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) d₀ d₁ m hm cells hcells ct)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact SourcePeanoRepair.SourceBumpedSlicePeano (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model) (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass) (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK) (phat := phat) (qhat := qhat) (r := r) (P := P) (Q := Q) (p := phat) (q := qhat) (h_sliceClass := h_sliceClass) (h_slice := h_slice) (h_dependence := h_dependence) (h_owner := h_owner) (h_normG := h_normG) (h_normK := h_normK) (h_modG := h_modG) (h_modK := h_modK) (d₀ := d₀) (d₁ := d₁) (h_perturbation := h_perturbation) (m := m) (hm := hm) (cells := cells) (hcells := hcells) (ct := ct)
  · exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat Γ d₀ d₁ m hm cells hcells ct
  · exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => valueγ z f)
      d₀ d₁ m hm cells hcells ct
  · intro _hPin
    exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q phat qhat (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0))
      d₀ d₁ m hm cells hcells ct

end Legacy
end Papers.GeneralFunctional.SupportScopeFollowup

-- no frame-existence assumption is added to a public source hypothesis.
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.SupportScopeFollowup

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [training slice class and original law-pair model](hyp:M,model), [training and target anchor laws](hyp:Phat,Qhat), [original raw anchor density functions](hyp:phat,qhat), [original first and second raw directions](hyp:d,e). Then [one common raw anchor and two bounded feasible direction versions agree AE with the originals and admit actual model density presentations on a positive rectangle before signs or time vary](goal). -/
structure NaturalCompatiblePairFrame
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) where
  p0 : (Z₁ × Z₂) × W → ℝ
  q0 : Z₁ × Z₂ → ℝ
  u : RawDirection (Z₁ × Z₂) W
  v : RawDirection (Z₁ × Z₂) W
  p_ae : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat
  q_ae : q0 =ᵐ[μ₁.prod μ₂] qhat
  uG_ae : u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1
  uK_ae : u.2 =ᵐ[μ₁.prod μ₂] d.2
  vG_ae : v.1 =ᵐ[((μ₁.prod μ₂).prod μW)] e.1
  vK_ae : v.2 =ᵐ[μ₁.prod μ₂] e.2
  anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0
  u_admitted : u ∈ BumpedSlicePublicScopeReviewProposal.CanonicalDirections
    μ₁ μ₂ μW M model Phat Qhat p0 q0
  v_admitted : v ∈ BumpedSlicePublicScopeReviewProposal.CanonicalDirections
    μ₁ μ₂ μW M model Phat Qhat p0 q0
  pair_admitted : BumpedSlicePublicScopeReviewProposal.CanonicalPairs
    μ₁ μ₂ μW M model Phat Qhat p0 q0 u v

end Papers.GeneralFunctional.SupportScopeFollowup

-- The arbitrary model and original statistical objects remain fixed.
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoFollowup RawCommonVersionsProposal BumpedSlicePublicScopeReviewProposal

/-- Fix [observation reference measure](hyp:μ). Then [the set of real functions that are nonnegative almost everywhere is convex](goal). -/
lemma convex_ae_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Convex ℝ {f : X → ℝ | 0 ≤ᵐ[μ] f} := by
  intro f hf g hg a b ha hb _hab
  change (0 ≤ᵐ[μ] f) at hf
  change (0 ≤ᵐ[μ] g) at hg
  change 0 ≤ᵐ[μ] (a • f+b • g)
  filter_upwards [hf,hg] with x hx hy
  change 0 ≤ a*f x+b*g x
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- Fix [positive-time training endpoint densities](hyp:fp), [negative-time training endpoint densities](hyp:fm), [real endpoint amplitude](hyp:a), [first real path time](hyp:s), [second real path time](hyp:t). Then [the common two-axis affine combination equals the literal two-parameter density built from its shared anchor and endpoint-difference directions](goal). -/
lemma common_pair_density {X : Type*} (fp fm : Fin 2 → X → ℝ)
    (a s t : ℝ) :
    commonFamily fp fm a ![s,t] = Definitions.twoParameterDensity
      (commonAnchor fp fm) (commonDirection fp fm a 0) (commonDirection fp fm a 1) s t := by
  funext x
  simp [commonFamily,Fin.sum_univ_two,Definitions.twoParameterDensity,add_assoc]

/-- Fix [coordinate projection used by the multiplier](hyp:projection), [positive-time training endpoint densities](hyp:fp), [negative-time training endpoint densities](hyp:fm), [real endpoint amplitude](hyp:a), [first real path time](hyp:s), [second real path time](hyp:t). Then [using constant-one multipliers in the common family gives that same literal two-parameter density](goal). -/
lemma common_pair_modulated_one {X Y : Type*} (projection : X → Y)
    (fp fm : Fin 2 → X → ℝ) (a s t : ℝ) :
    commonModulatedFamily projection fp fm a (fun _ _ => 1) ![s,t] =
      Definitions.twoParameterDensity (commonAnchor fp fm)
        (commonDirection fp fm a 0) (commonDirection fp fm a 1) s t := by
  funext x
  simp [commonModulatedFamily,Fin.sum_univ_two,Definitions.twoParameterDensity,add_assoc]

section Frame
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Fix [positive original path radius](hyp:a,ha), [training and target densities at the positive and negative axis endpoints](hyp:fp,fm,qp,qm), [admissible represented laws at all four signed axis endpoints](hyp:hPlus,hMinus), [AE agreement of both training endpoints with their original affine densities](hyp:hpPlus,hpMinus), [AE agreement of both target endpoints with their original affine densities](hyp:hqPlus,hqMinus), [the two anchor density representations](hyp:hp,hq), [convexity of the training slice class](hyp:hM), [anchor law-pair membership in the original model](hyp:hMember), [the two original raw directions](hyp:ds), [measurability, integrability and essential boundedness of both directions](hyp:hBounded), [actual model laws on the entire original two-parameter rectangle](hyp:hLaw). Then [the four axis endpoint certificates construct one common admissible anchor and two AE-equivalent bounded directions with a positive actual presented rectangle in the unchanged model](goal). -/
lemma naturalPairFrame_of_endpoints
    (hM : Convex ℝ M) (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (ds : Fin 2 → RawDirection (Z₁ × Z₂) W)
    (hBounded : ∀ i, BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (ds i))
    (a : ℝ) (ha : 0 < a)
    (hLaw : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q (ds 0) (ds 1) a a)
    (fp fm : Fin 2 → (Z₁ × Z₂) × W → ℝ) (qp qm : Fin 2 → Z₁ × Z₂ → ℝ)
    (hPlus : ∀ i, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) a)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) a) (fp i) (qp i))
    (hMinus : ∀ i, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) (-a))
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) (-a)) (fm i) (qm i))
    (hpPlus : ∀ i, fp i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x+a*(ds i).1 x))
    (hpMinus : ∀ i, fm i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x-a*(ds i).1 x))
    (hqPlus : ∀ i, qp i =ᵐ[μ₁.prod μ₂] (fun x => q x+a*(ds i).2 x))
    (hqMinus : ∀ i, qm i =ᵐ[μ₁.prod μ₂] (fun x => q x-a*(ds i).2 x)) :
    Nonempty (NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q (ds 0) (ds 1)) := by
  classical
  let p0 := commonAnchor fp fm
  let q0 := commonAnchor qp qm
  let es : Fin 2 → RawDirection (Z₁ × Z₂) W :=
    fun i => (commonDirection fp fm a i, commonDirection qp qm a i)
  have hpm (i) : Measurable (fp i) := (hPlus i).2.1.1
  have hmm (i) : Measurable (fm i) := (hMinus i).2.1.1
  have hqm (i) : Measurable (qp i) := (hPlus i).2.2.1.1
  have hnm (i) : Measurable (qm i) := (hMinus i).2.2.1.1
  have hpi (i) : Integrable (fp i) ((μ₁.prod μ₂).prod μW) :=
    DensityPresentationComponents.represented_density_integrable _ _ _ (hPlus i).2.1
  have hmi (i) : Integrable (fm i) ((μ₁.prod μ₂).prod μW) :=
    DensityPresentationComponents.represented_density_integrable _ _ _ (hMinus i).2.1
  have hqi (i) : Integrable (qp i) (μ₁.prod μ₂) :=
    DensityPresentationComponents.represented_density_integrable _ _ _ (hPlus i).2.2.1
  have hni (i) : Integrable (qm i) (μ₁.prod μ₂) :=
    DensityPresentationComponents.represented_density_integrable _ _ _ (hMinus i).2.2.1
  have hP0 : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] p :=
    commonAnchor_ae _ 2 (by decide) p (fun i => (ds i).1) fp fm a hpPlus hpMinus
  have hQ0 : q0 =ᵐ[μ₁.prod μ₂] q :=
    commonAnchor_ae _ 2 (by decide) q (fun i => (ds i).2) qp qm a hqPlus hqMinus
  have hEG (i) : (es i).1 =ᵐ[((μ₁.prod μ₂).prod μW)] (ds i).1 :=
    commonDirection_ae _ p (fun i => (ds i).1) fp fm a ha.ne' hpPlus hpMinus i
  have hEK (i) : (es i).2 =ᵐ[μ₁.prod μ₂] (ds i).2 :=
    commonDirection_ae _ q (fun i => (ds i).2) qp qm a ha.ne' hqPlus hqMinus i
  have hEbound (i) : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (es i) := by
    refine ⟨⟨commonDirection_measurable fp fm hpm hmm a i,
      (hBounded i).1.2.1.congr (hEG i).symm,?_⟩,
      ⟨commonDirection_measurable qp qm hqm hnm a i,
      (hBounded i).2.2.1.congr (hEK i).symm,?_⟩⟩
    · rw [eLpNorm_congr_ae (hEG i)]; exact (hBounded i).1.2.2
    · rw [eLpNorm_congr_ae (hEK i)]; exact (hBounded i).2.2.2
  have hTimes (s t : ℝ) (hs : |s|≤a/2) (ht : |t|≤a/2) :
      ∀ i : Fin 2, |(![s,t] : Fin 2 → ℝ) i| ≤ a/(2 : ℝ) := by
    intro i
    fin_cases i
    · simpa using hs
    · simpa using ht
  have hPosP (s t : ℝ) (hs : |s|≤a/2) (ht : |t|≤a/2) :
      0 ≤ᵐ[((μ₁.prod μ₂).prod μW)]
        Definitions.twoParameterDensity p0 (es 0).1 (es 1).1 s t := by
    have h := commonFamily_mem {f : (Z₁ × Z₂) × W → ℝ | 0 ≤ᵐ[((μ₁.prod μ₂).prod μW)] f}
      (convex_ae_nonnegative _) 2 (by decide) a ha fp fm
      (fun i => (hPlus i).2.1.2.1) (fun i => (hMinus i).2.1.2.1) ![s,t] (hTimes s t hs ht)
    rw [common_pair_density] at h
    exact h
  have hPosQ (s t : ℝ) (hs : |s|≤a/2) (ht : |t|≤a/2) :
      0 ≤ᵐ[μ₁.prod μ₂] Definitions.twoParameterDensity q0 (es 0).2 (es 1).2 s t := by
    have h := commonFamily_mem {f : Z₁ × Z₂ → ℝ | 0 ≤ᵐ[μ₁.prod μ₂] f}
      (convex_ae_nonnegative _) 2 (by decide) a ha qp qm
      (fun i => (hPlus i).2.2.1.2.1) (fun i => (hMinus i).2.2.1.2.1) ![s,t] (hTimes s t hs ht)
    rw [common_pair_density] at h
    exact h
  have hP0pos : 0 ≤ᵐ[((μ₁.prod μ₂).prod μW)] p0 := by
    have h := hPosP 0 0 (by simpa using (half_pos ha).le) (by simpa using (half_pos ha).le)
    have hZero : Definitions.twoParameterDensity p0 (es 0).1 (es 1).1 0 0=p0 := by
      funext x; simp [Definitions.twoParameterDensity]
    rw [hZero] at h
    exact h
  have hQ0pos : 0 ≤ᵐ[μ₁.prod μ₂] q0 := by
    have h := hPosQ 0 0 (by simpa using (half_pos ha).le) (by simpa using (half_pos ha).le)
    have hZero : Definitions.twoParameterDensity q0 (es 0).2 (es 1).2 0 0=q0 := by
      funext x; simp [Definitions.twoParameterDensity]
    rw [hZero] at h
    exact h
  have hp0 : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p0 := by
    apply representsDensity_of_signed _ P p0 (commonAnchor_measurable fp fm hpm hmm)
      (commonAnchor_integrable _ fp fm hpi hmi) hP0pos
    exact (WithDensityᵥEq.congr_ae hP0).trans
      (DensityPresentationComponents.represented_density_signed _ P p hp)
  have hq0 : RepresentsDensity (μ₁.prod μ₂) Q q0 := by
    apply representsDensity_of_signed _ Q q0 (commonAnchor_measurable qp qm hqm hnm)
      (commonAnchor_integrable _ qp qm hqi hni) hQ0pos
    exact (WithDensityᵥEq.congr_ae hQ0).trans
      (DensityPresentationComponents.represented_density_signed _ Q q hq)
  have hSlices (s t : ℝ) (hs : |s|≤a/2) (ht : |t|≤a/2) :
      ∀ᵐ z ∂μ₁,
        let f := Definitions.twoParameterDensity p0 (es 0).1 (es 1).1 s t
        let g := Definitions.twoParameterDensity q0 (es 0).2 (es 1).2 s t
        (fun zw : Z₂ × W => f ((z,zw.1),zw.2)) ∈ M ∧
        Integrable (fun zw : Z₂ × W => f ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
        Integrable (fun v : Z₂ => g (z,v)) μ₂ := by
    have h := commonModulatedFamily_slice_data μ₁ μ₂ μW M hM 2 (by decide) a ha
      fp fm qp qm (fun i => (hPlus i).2.2.2) (fun i => (hMinus i).2.2.2)
      (fun _ _ => 1) (by intros; norm_num) ![s,t] (hTimes s t hs ht)
    rw [common_pair_modulated_one,common_pair_modulated_one] at h
    exact h
  have hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p0 q0 := by
    refine ⟨hMember,hp0,hq0,?_⟩
    have h := hSlices 0 0 (by simpa using (half_pos ha).le) (by simpa using (half_pos ha).le)
    simpa only [Definitions.ConditionalDensitySlices,Definitions.twoParameterDensity,zero_mul,add_zero] using h
  have hPresented : PresentedRectangle μ₁ μ₂ μW M model P Q p0 q0 (es 0) (es 1) (a/2) (a/2) := by
    intro s t hs ht
    obtain ⟨A,B,hA,hB,hAB⟩ := hLaw s t
      (hs.trans (by linarith : a/2≤a)) (ht.trans (by linarith : a/2≤a))
    have hAs : (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (es 0).1) +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (es 1).1) := by
      rw [WithDensityᵥEq.congr_ae (hEG 0),WithDensityᵥEq.congr_ae (hEG 1)]
      exact hA
    have hBs : (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        s • ((μ₁.prod μ₂).withDensityᵥ (es 0).2) +
        t • ((μ₁.prod μ₂).withDensityᵥ (es 1).2) := by
      rw [WithDensityᵥEq.congr_ae (hEK 0),WithDensityᵥEq.congr_ae (hEK 1)]
      exact hB
    refine ⟨A,B,hAs,hBs,hAB,?_,?_,hSlices s t hs ht⟩
    · exact twoParameterDensity_represents _ P A p0 (es 0).1 (es 1).1 hp0
        (hEbound 0).1.1 (hEbound 0).1.2.1 (hEbound 1).1.1 (hEbound 1).1.2.1
        s t (hPosP s t hs ht) hAs
    · exact twoParameterDensity_represents _ Q B q0 (es 0).2 (es 1).2 hq0
        (hEbound 0).2.1 (hEbound 0).2.2.1 (hEbound 1).2.1 (hEbound 1).2.2.1
        s t (hPosQ s t hs ht) hBs
  have hPair : CanonicalPairs μ₁ μ₂ μW M model P Q p0 q0 (es 0) (es 1) :=
    ⟨a/2,a/2,half_pos ha,half_pos ha,hPresented⟩
  have hU := canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p0 q0
    (es 0) (es 1) (hEbound 0) hPair
  have hV := canonicalDirection_of_pair_left μ₁ μ₂ μW M model P Q p0 q0
    (es 1) (es 0) (hEbound 1)
    (canonicalPairs_swap μ₁ μ₂ μW M model P Q p0 q0 _ _ hPair)
  exact ⟨⟨p0,q0,es 0,es 1,hP0,hQ0,hEG 0,hEK 0,hEG 1,hEK 1,hAnchor,hU,hV,hPair⟩⟩

end Frame
section OwnerFrame
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- Fix [training and target anchor laws](hyp:P,Q), [original raw anchor density functions](hyp:p,q), [original first and second raw directions](hyp:d,e), [positive rectangle radii](hyp:a,b,ha,hb), [the two anchor density representations](hyp:hp,hq), [bounded measurable integrable raw components of both directions](hyp:hd,he), [convexity of the training slice class](hyp:hM), [the complete source owner with global, fibre and full-path compatible versions](hyp:hOwner), [anchor law-pair membership in the original model](hyp:hMember), [actual model laws on the entire original two-parameter rectangle](hyp:hLaw). Then [the existing owner and any actual law rectangle construct one common compatible two-direction frame before all multipliers and times, without direction-norm finiteness or a model substitution](goal). -/
lemma naturalPairFrame_of_actual_law_rectangle
    (hM : Convex ℝ M)
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e a b) :
    Nonempty (NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e) := by
  classical
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let ds : Fin 2 → RawDirection (Z₁ × Z₂) W := ![d,e]
  have hBounded (i : Fin 2) : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (ds i) := by
    fin_cases i
    · exact hd
    · exact he
  have hSquare : RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q (ds 0) (ds 1) c c := by
    change RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e c c
    intro s t hs ht
    exact hLaw s t (hs.trans (min_le_left a b)) (ht.trans (min_le_right a b))
  have hAxis (i : Fin 2) : RawCommonVersionsProposal.LawSegment μ₁ μ₂ μW model P Q (ds i) c := by
    intro t ht
    fin_cases i
    · obtain ⟨A,B,hA,hB,hAB⟩ := hSquare t 0 ht (by simpa using hc.le)
      exact ⟨A,B,by simpa [ds] using hA,
        by simpa [ds] using hB,hAB⟩
    · obtain ⟨A,B,hA,hB,hAB⟩ := hSquare 0 t (by simpa using hc.le) ht
      exact ⟨A,B,by simpa [ds] using hA,
        by simpa [ds] using hB,hAB⟩
  have hVersions (i : Fin 2) : OriginalPathNuisanceVersions μ₁ μ₂ μW M model P Q p q
      (ds i) c γClass ηClass valueγ Γ := by
    exact hOwner.2.1 P Q p q (ds i) c hMember hp hq
      ⟨(hBounded i).1.1,(hBounded i).1.2.1,(hBounded i).2.1,(hBounded i).2.2.1⟩
      hc (hAxis i)
  choose pv qv ev _hpv _hqv _hevG _hevK hPaths using hVersions
  let fp := fun i => Definitions.affineDensity (pv i) (ev i).1 c
  let fm := fun i => Definitions.affineDensity (pv i) (ev i).1 (-c)
  let qp := fun i => Definitions.affineDensity (qv i) (ev i).2 c
  let qm := fun i => Definitions.affineDensity (qv i) (ev i).2 (-c)
  have hPosTime : |c|≤c := le_of_eq (abs_of_pos hc)
  have hNegTime : |-c|≤c := by simpa only [abs_neg] using hPosTime
  have hPlus (i) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) c)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) c) (fp i) (qp i) :=
    (hPaths i c hPosTime).1
  have hMinus (i) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (ds i).1) (-c))
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (ds i).2) (-c)) (fm i) (qm i) :=
    (hPaths i (-c) hNegTime).1
  have hpPlus (i) : fp i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x+c*(ds i).1 x) := by
    exact represented_densities_ae _ _ _ _ (hPlus i).2.1 (hPaths i c hPosTime).2.1
  have hqPlus (i) : qp i =ᵐ[μ₁.prod μ₂] (fun x => q x+c*(ds i).2 x) := by
    exact represented_densities_ae _ _ _ _ (hPlus i).2.2.1 (hPaths i c hPosTime).2.2.1
  have hpMinus (i) : fm i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p x-c*(ds i).1 x) := by
    have h := represented_densities_ae _ _ _ _ (hMinus i).2.1 (hPaths i (-c) hNegTime).2.1
    have hf : Definitions.affineDensity p (ds i).1 (-c) = (fun x => p x-c*(ds i).1 x) := by
      funext x; simp [Definitions.affineDensity,sub_eq_add_neg]
    rw [hf] at h
    exact h
  have hqMinus (i) : qm i =ᵐ[μ₁.prod μ₂] (fun x => q x-c*(ds i).2 x) := by
    have h := represented_densities_ae _ _ _ _ (hMinus i).2.2.1 (hPaths i (-c) hNegTime).2.2.1
    have hf : Definitions.affineDensity q (ds i).2 (-c) = (fun x => q x-c*(ds i).2 x) := by
      funext x; simp [Definitions.affineDensity,sub_eq_add_neg]
    rw [hf] at h
    exact h
  exact naturalPairFrame_of_endpoints μ₁ μ₂ μW M model P Q p q hM hMember hp hq
    ds hBounded c hc hSquare fp fm qp qm hPlus hMinus hpPlus hpMinus hqPlus hqMinus

end OwnerFrame
end Papers.GeneralFunctional.SupportScopeFollowup

open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.SupportScopeFollowup
-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourceBumpedSliceSecondDerivativeAtAnchorPeano in AlignmentV2SupportComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [training slice class and original law-pair model](hyp:M,model), [training and target anchor laws](hyp:Phat,Qhat), [fixed raw anchor density functions](hyp:p0,q0), [fixed raw slice map](hyp:Γ). Then [the conditional second-order reading is exactly the anchor-only full compatible feasible Peano condition, without identifying its coefficients with iterated derivatives](goal). -/
def SourceBumpedSliceSecondDerivativeAtAnchorPeano
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  FeasiblePeanoAtAnchor μ₁ μ₂ μW M model Phat Qhat p0 q0 Γ
end Papers.GeneralFunctional.SupportScopeFollowup

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.SupportScopeFollowup
open SourcePeanoRepair SourcePeanoFollowup RawCommonVersionsProposal BumpedSlicePublicScopeReviewProposal

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [training and target anchor laws](hyp:P,Q), [AE equality of the compatible and original raw direction components](hyp:hG,hK), [original law-pair model](hyp:model), [original first raw direction](hyp:d), [first compatible raw direction](hyp:u), [first-coordinate multiplier](hyp:ψ). Then [a positive actual-law segment exists for the original modulated direction if and only if it exists for the compatible version, with the same law model and radii](goal). -/
lemma naturalBk4_first_congr_ae
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d u : RawDirection (Z₁ × Z₂) W)
    (hG : u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : u.2 =ᵐ[μ₁.prod μ₂] d.2)
    (ψ : Z₁ → ℝ) :
    SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
      SourceBk4Natural μ₁ μ₂ μW model P Q u none ψ := by
  have hMG : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ u).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hG] with x hx
    change ψ x.1.1*u.1 x=ψ x.1.1*d.1 x
    rw [hx]
  have hMK : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ u).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hK] with x hx
    change ψ x.1*u.2 x=ψ x.1*d.2 x
    rw [hx]
  change (∃ r : ℝ, 0 < r ∧ LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) r) ↔
    (∃ r : ℝ, 0 < r ∧ LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ u) r)
  unfold LawSegment
  simp only [hMG,hMK]

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [training and target anchor laws](hyp:P,Q), [original first and second raw directions](hyp:d,e), [compatible first and second raw directions](hyp:u,v), [AE equality of both compatible directions with the corresponding original components](hyp:hDG,hDK,hEG,hEK), [original law-pair model](hyp:model), [first-coordinate multiplier](hyp:ψ). Then [a positive actual-law rectangle exists for the original modulated pair if and only if it exists for the compatible pair, with the original signed laws and model preserved](goal). -/
lemma naturalBk4_pair_congr_ae
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e u v : RawDirection (Z₁ × Z₂) W)
    (hDG : u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hDK : u.2 =ᵐ[μ₁.prod μ₂] d.2)
    (hEG : v.1 =ᵐ[((μ₁.prod μ₂).prod μW)] e.1) (hEK : v.2 =ᵐ[μ₁.prod μ₂] e.2)
    (ψ : Z₁ → ℝ) :
    SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
      SourceBk4Natural μ₁ μ₂ μW model P Q u (some v) ψ := by
  have hDg : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ u).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hDG] with x hx
    change ψ x.1.1*u.1 x=ψ x.1.1*d.1 x
    rw [hx]
  have hDk : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ u).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hDK] with x hx
    change ψ x.1*u.2 x=ψ x.1*d.2 x
    rw [hx]
  have hEg : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ v).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ e).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hEG] with x hx
    change ψ x.1.1*v.1 x=ψ x.1.1*e.1 x
    rw [hx]
  have hEk : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ v).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ e).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [hEK] with x hx
    change ψ x.1*v.2 x=ψ x.1*e.2 x
    rw [hx]
  change (∃ r : ℝ, 0 < r ∧ LawRectangle μ₁ μ₂ μW model P Q
    (modulateRaw ψ d) (modulateRaw ψ e) r r) ↔
    (∃ r : ℝ, 0 < r ∧ LawRectangle μ₁ μ₂ μW model P Q
      (modulateRaw ψ u) (modulateRaw ψ v) r r)
  unfold LawRectangle
  simp only [hDg,hDk,hEg,hEk]

section Public
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Fix [original first and second raw directions](hyp:d,e), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [positive rectangle radii](hyp:a,b,ha,hb), [training and target direction-norm axioms](hyp:h_normG,h_normK), [training and target bounds under bounded first-coordinate modulation](hyp:h_modG,h_modK), [the two anchor density representations](hyp:hp,hq), [bounded measurable integrable raw components of both directions](hyp:hd,he), [convexity and integrability of the training slice class](hyp:h_sliceClass), [conditional global and fibre nuisance-class compatibility](hyp:h_slice), [AE nuisance agreement and the source training-only independence condition](hyp:h_dependence), [the complete source owner for the same nuisance classes and compatible paths](hyp:h_owner), [anchor law-pair membership in the original model](hyp:hMember), [feasibility and measurable integrable raw densities of the original first joint direction](hyp:hPerturbation), [actual model laws on the entire original two-parameter rectangle](hyp:hLaw), [full invariance time cap](hyp:ct). Then [one common frame for this original law pair retains all finite and genuine derivative claims and full time intervals, adds conditional full feasible coefficient transport including regression and q-free cases, and preserves the original single-path and pair law guards for every multiplier by equivalence](goal). -/
lemma SourceBumpedSliceAnyLawPair
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : LawRectangle μ₁ μ₂ μW model P Q d e a b)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    ∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e,
      LegacyBumpedSliceConclusion
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
        (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
        (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
        (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
        F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
      (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ) := by
  classical
  obtain ⟨F⟩ := naturalPairFrame_of_actual_law_rectangle μ₁ μ₂ μW M model ps qs
    γClass ηClass Γγ Γη valueγ Γ h_sliceClass.1 h_owner P Q p q hMember hp hq d e hd he a b ha hb hLaw
  have hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.u.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.uG_ae
  have hK : (μ₁.prod μ₂).withDensityᵥ F.u.2 =
      (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.uK_ae
  have hPertF : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q F.u := by
    refine ⟨F.u_admitted.1.1,F.u_admitted.1.2.1,
      F.u_admitted.2.1.1,F.u_admitted.2.1.2.1,?_⟩
    rw [hG,hK]
    exact hPerturbation.2.2.2.2
  have hAll := SourceBumpedSliceFullFeasible
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (normG := normG) (normK := normK) (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q)
    h_sliceClass h_slice h_dependence h_owner h_normG h_normK h_modG h_modK
    F.u F.v hPertF m hm cells hcells ct
  refine ⟨F,hAll.1,hAll.2.1,hAll.2.2.1,hAll.2.2.2,?_,?_⟩
  · intro ψ
    exact naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q d F.u F.uG_ae F.uK_ae ψ
  · intro ψ
    exact naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q d e F.u F.v
      F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ

end Public
end Papers.GeneralFunctional.SupportScopeFollowup


section LawCoveredPeanoSource25



open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- [A law direction is the pair of actual signed training and target increments](goal). -/
abbrev SignedDirection :=
  SignedMeasure ((Z₁ × Z₂) × W) × SignedMeasure (Z₁ × Z₂)

/-- Given [product reference measures](hyp:μ₁,μ₂,μW) and [raw density directions](hyp:d), [return their actual signed training and target increments](goal). -/
noncomputable def directionMeasures
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d : RawDirection (Z₁ × Z₂) W) : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) :=
  (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1,
    (μ₁.prod μ₂).withDensityᵥ d.2)

/-- For [the two covariate reference measures](hyp:μ₁,μ₂), [an outcome reference parameter](hyp:_μW), [law-indexed nuisance classes](hyp:C), [anchor laws](hyp:P,Q), [two signed direction pairs](hyp:D,E), and [an L2 coefficient](hyp:v), [the second-difference condition](goal) requires the squared-time-normalized mixed law difference to converge in L2 to that coefficient through nonzero times. -/
def LawSecondDifferenceLimit
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (_μW : Measure W)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (D E : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W))
    (v : Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
    (C (signedPathLaw P (D.1 + E.1) t) (signedPathLaw Q (D.2 + E.2) t)
      - C (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)
      - C (signedPathLaw P E.1 t) (signedPathLaw Q E.2 t) + C P Q))
    (𝓝[≠] (0 : ℝ)) (𝓝 v)

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [the unchanged law-pair model](hyp:model), and [anchor laws](hyp:P,Q). [An actual feasible rectangle request gives its original bounded density directions and positive rectangle radii with actual model laws throughout the rectangle](goal). -/
structure LawPairRequest
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂)) where
  d : RawDirection (Z₁ × Z₂) W
  e : RawDirection (Z₁ × Z₂) W
  bounded_d : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d
  bounded_e : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e
  a : ℝ
  b : ℝ
  positive_a : 0 < a
  positive_b : 0 < b
  rectangle : LawRectangle μ₁ μ₂ μW model P Q d e a b

section Domain
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- [The complete feasible law-direction domain consists of actual signed increments represented by bounded measurable integrable densities and admitting a positive actual-law path interval](goal). -/
def FeasibleLawDirections : Set (SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W)) :=
  {D | ∃ d : RawDirection (Z₁ × Z₂) W,
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d ∧
    directionMeasures μ₁ μ₂ μW d = D ∧
    ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a}

/-- For [the actual first and second signed increments](hyp:D,E), [the pair is admitted when original bounded density representatives admit a positive actual-law rectangle](goal). -/
def FeasibleLawPairs
    (D E : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W)) : Prop :=
  ∃ request : LawPairRequest μ₁ μ₂ μW model P Q,
    directionMeasures μ₁ μ₂ μW request.d = D ∧
    directionMeasures μ₁ μ₂ μW request.e = E

/-- [One compatible frame is chosen for every original feasible law-pair request before the covariate, partition signs or path time vary](goal). -/
abbrev FrameFamily :=
  (request : LawPairRequest μ₁ μ₂ μW model P Q) →
    NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q request.d request.e

variable (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- Given [the prechosen family of compatible frames](hyp:frames) and [fixed covariate point](hyp:z), [one global linear first coefficient and symmetric separately linear second coefficient on actual law directions give every chosen frame its pulled-back full scalar Peano expansion](goal). -/
structure CoherentLawCoefficients
    (frames : FrameFamily μ₁ μ₂ μW M model P Q p q) (z : Z₁ × Z₂) where
  first : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → ℝ
  second : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →
    SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → ℝ
  first_linear : LinearOnDomain (FeasibleLawDirections μ₁ μ₂ μW model P Q) first
  second_linear_right : ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    LinearOnDomain {E | E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E} (second D)
  second_linear_left : ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    LinearOnDomain {D | D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E} (fun D => second D E)
  symmetric : ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E → second D E = second E D
  frame_coefficients : ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
    let F := frames request
    ScalarPeanoCoefficients
      (CanonicalDirections μ₁ μ₂ μW M model P Q F.p0 F.q0)
      (CanonicalPairs μ₁ μ₂ μW M model P Q F.p0 F.q0)
      (fun u t => rawEta Γ (Definitions.affineDensity F.p0 u.1 t)
        (Definitions.affineDensity F.q0 u.2 t) z)
      (rawEta Γ F.p0 F.q0 z)
      (fun u => first (directionMeasures μ₁ μ₂ μW u))
      (fun u v => second (directionMeasures μ₁ μ₂ μW u)
        (directionMeasures μ₁ μ₂ μW v))

/-- For [the law-indexed nuisance classes](hyp:ηClass), [the covered expansion condition](goal) chooses one complete compatible frame family and coherent scalar coefficients at each covariate, with actual first law-L2 derivatives and mixed L2 second-difference limits whose representatives agree almost everywhere with those coefficients across the frames. -/
def CoveredLawPeanoAtAnchor
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) : Prop := -- @realizes \eta(actual law-indexed L2 nuisance)
  ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
    ∃ coefficients : (z : Z₁ × Z₂) →
      CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z,
    (∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
      ∃ v : Lp ℝ 2 (μ₁.prod μ₂),
        HasDerivAt (fun t => ηClass (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)) v 0 ∧ -- @realizes \eta_{(P,Q)}'(actual first law-L2 derivative)
        (fun z => (coefficients z).first D) =ᵐ[μ₁.prod μ₂] (v : Z₁ × Z₂ → ℝ)) ∧
    (∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
      ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
        FeasibleLawPairs μ₁ μ₂ μW model P Q D E →
        ∃ v : Lp ℝ 2 (μ₁.prod μ₂),
          -- The statistical second coefficient is the L2 second-difference
          -- limit. This is Peano data, not an iterated derivative at shifted bases.
          LawSecondDifferenceLimit μ₁ μ₂ μW ηClass P Q D E v ∧
          (fun z => (coefficients z).second D E) =ᵐ[μ₁.prod μ₂] (v : Z₁ × Z₂ → ℝ))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- SourceBumpedSliceSecondDerivativeLawPeano in AlignmentV2SupportComponents; retain
-- the existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- For [the law-indexed nuisance classes](hyp:ηClass), [the law-Peano second-order subcase](goal) is exactly the covered-frame condition combining coherent scalar expansions, actual first law-L2 derivatives and compatible L2 mixed second-difference limits. -/
def SourceBumpedSliceSecondDerivativeLawPeano
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass

end Domain

/-- For [product reference measures](hyp:μ₁,μ₂,μW), [original and versioned raw directions](hyp:d,e), assume [agreement of the training densities almost everywhere](hyp:hG) and [agreement of target densities almost everywhere](hyp:hK). [Both pairs represent exactly the same signed law increments](goal). -/
lemma directionMeasures_congr_ae
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1)
    (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) :
    directionMeasures μ₁ μ₂ μW e = directionMeasures μ₁ μ₂ μW d := by
  exact Prod.ext (WithDensityᵥEq.congr_ae hG) (WithDensityᵥEq.congr_ae hK)

/-- For [product reference measures](hyp:μ₁,μ₂,μW), [original and versioned raw directions](hyp:d,e), assume [training density agreement almost everywhere](hyp:hG) and [target density agreement almost everywhere](hyp:hK). For [a fixed outer-coordinate multiplier](hyp:ψ), [the modulated directions still represent exactly the same actual signed increments](goal). -/
lemma directionMeasures_modulate_congr_ae
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1)
    (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) (ψ : Z₁ → ℝ) :
    directionMeasures μ₁ μ₂ μW (modulateRaw ψ e) =
      directionMeasures μ₁ μ₂ μW (modulateRaw ψ d) := by
  apply directionMeasures_congr_ae μ₁ μ₂ μW _ _
  · exact hG.mono fun x hx => by change ψ x.1.1 * e.1 x = ψ x.1.1 * d.1 x; rw [hx]
  · exact hK.mono fun x hx => by change ψ x.1 * e.2 x = ψ x.1 * d.2 x; rw [hx]

section Transport
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)

/-- For [the prechosen compatible frame family](hyp:frames), [fixed covariate point](hyp:z), [global coherent Taylor coefficient maps](hyp:C), [original actual-law rectangle request](hyp:request), [paired-cell count](hyp:m), [its positivity](hyp:hm), and [paired cells](hyp:cells) with [the partition certificate](hyp:hcells), [each actual feasible sign modulation has the first multiplier and squared-multiplier second coefficient identities on the original signed law increments, with the actual scalar first derivative on the same chosen frame](goal). -/
def LawCoefficientTransportAt
    (frames : FrameFamily μ₁ μ₂ μW M model P Q p q) (z : Z₁ × Z₂)
    (C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z)
    (request : LawPairRequest μ₁ μ₂ μW model P Q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  let F := frames request
  ∀ signs : Fin m → Bool,
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    (SourceBk4Natural μ₁ μ₂ μW model P Q request.d none ψ →
      HasDerivAt (fun t => rawEta Γ
        (Definitions.affineDensity F.p0 (modulateRaw ψ F.u).1 t)
        (Definitions.affineDensity F.q0 (modulateRaw ψ F.u).2 t) z)
        (ψ z.1 * C.first (directionMeasures μ₁ μ₂ μW request.d)) 0 ∧
      C.first (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d)) =
        ψ z.1 * C.first (directionMeasures μ₁ μ₂ μW request.d)) ∧
    (SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ →
      C.second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
        (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) =
        ψ z.1 ^ 2 * C.second (directionMeasures μ₁ μ₂ μW request.d)
          (directionMeasures μ₁ μ₂ μW request.e))

/-- Assume [the full law-covered coherent source Taylor premise](hyp:hPeano). Fix [the paired-cell count](hyp:m), [its positivity](hyp:hm), [paired cells](hyp:cells), and [their partition certificate](hyp:hcells). [One frame assignment before every covariate and sign choice exposes the global coefficient maps and proves their modulation identities for every original feasible law-pair request](goal). -/
lemma covered_law_peano_transport
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hPeano : CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q Γ frames z C
              request m hm cells hcells := by
  classical
  obtain ⟨frames,Cs,_hFirst,_hSecond⟩ := hPeano
  refine ⟨frames,fun z => ⟨Cs z,?_⟩⟩
  intro request
  let F := frames request
  have hFramePeano : FeasiblePeanoAtAnchor μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ := by
    intro x
    exact ⟨fun u => (Cs x).first (directionMeasures μ₁ μ₂ μW u),
      fun u v => (Cs x).second (directionMeasures μ₁ μ₂ μW u)
        (directionMeasures μ₁ μ₂ μW v), (Cs x).frame_coefficients request⟩
  obtain ⟨A,B,_hAB,hUnique,hSigns⟩ :=
    feasible_peano_sign_package μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
      hFramePeano m hm cells hcells z
  have hCompare := hUnique
    (fun u => (Cs z).first (directionMeasures μ₁ μ₂ μW u))
    (fun u v => (Cs z).second (directionMeasures μ₁ μ₂ μW u)
      (directionMeasures μ₁ μ₂ μW v)) ((Cs z).frame_coefficients request)
  have hD := directionMeasures_congr_ae μ₁ μ₂ μW request.d F.u F.uG_ae F.uK_ae
  have hE := directionMeasures_congr_ae μ₁ μ₂ μW request.e F.v F.vG_ae F.vK_ae
  intro signs
  dsimp only
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  have hMD := directionMeasures_modulate_congr_ae μ₁ μ₂ μW request.d F.u F.uG_ae F.uK_ae ψ
  have hME := directionMeasures_modulate_congr_ae μ₁ μ₂ μW request.e F.v F.vG_ae F.vK_ae ψ
  constructor
  · intro hLaw
    have hLawF := (naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q request.d F.u
      F.uG_ae F.uK_ae ψ).mp hLaw
    obtain ⟨hmod,hDeriv,hA⟩ := (hSigns signs).1 F.u F.u_admitted hLawF
    have hAu := hCompare.1 F.u F.u_admitted
    have hAm := hCompare.1 (modulateRaw ψ F.u) hmod
    constructor
    · rw [← hAu,hD] at hDeriv
      exact hDeriv
    · calc
        (Cs z).first (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d)) =
            (Cs z).first (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.u)) :=
          congrArg (Cs z).first hMD.symm
        _ = A (modulateRaw ψ F.u) := hAm
        _ = ψ z.1 * A F.u := hA
        _ = ψ z.1 * (Cs z).first (directionMeasures μ₁ μ₂ μW request.d) := by rw [← hAu,hD]
  · intro hLaw
    have hLawF := (naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q request.d request.e F.u F.v
      F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ).mp hLaw
    obtain ⟨hmodU,hmodV,hmodR,hB⟩ :=
      (hSigns signs).2 F.u F.u_admitted F.v F.v_admitted F.pair_admitted hLawF
    have hBu := hCompare.2 F.u F.u_admitted F.v F.v_admitted F.pair_admitted
    have hBm := hCompare.2 (modulateRaw ψ F.u) hmodU
      (modulateRaw ψ F.v) hmodV hmodR
    calc
      (Cs z).second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) =
        (Cs z).second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.u))
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.v)) := by rw [hMD,hME]
      _ = B (modulateRaw ψ F.u) (modulateRaw ψ F.v) := hBm
      _ = ψ z.1 ^ 2 * B F.u F.v := hB
      _ = ψ z.1 ^ 2 * (Cs z).second (directionMeasures μ₁ μ₂ μW request.d)
          (directionMeasures μ₁ μ₂ μW request.e) := by rw [← hBu,hD,hE]


/-- For [fixed compatible frames](hyp:frames) and [their coherent coefficients](hyp:Cs),
[every request and sign partition](hyp:z,request,m,hm,cells,hcells) has
[the coefficient transport identities for those same witnesses](goal). -/
lemma coherent_coefficients_transport
    (frames : FrameFamily μ₁ μ₂ μW M model P Q p q)
    (Cs : (z : Z₁ × Z₂) →
      CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z)
    (z : Z₁ × Z₂) (request : LawPairRequest μ₁ μ₂ μW model P Q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q Γ frames z (Cs z)
      request m hm cells hcells := by
  classical
  let F := frames request
  have hFramePeano : FeasiblePeanoAtAnchor μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ := by
    intro x
    exact ⟨fun u => (Cs x).first (directionMeasures μ₁ μ₂ μW u),
      fun u v => (Cs x).second (directionMeasures μ₁ μ₂ μW u)
        (directionMeasures μ₁ μ₂ μW v), (Cs x).frame_coefficients request⟩
  obtain ⟨A,B,_hAB,hUnique,hSigns⟩ :=
    feasible_peano_sign_package μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
      hFramePeano m hm cells hcells z
  have hCompare := hUnique
    (fun u => (Cs z).first (directionMeasures μ₁ μ₂ μW u))
    (fun u v => (Cs z).second (directionMeasures μ₁ μ₂ μW u)
      (directionMeasures μ₁ μ₂ μW v)) ((Cs z).frame_coefficients request)
  have hD := directionMeasures_congr_ae μ₁ μ₂ μW request.d F.u F.uG_ae F.uK_ae
  have hE := directionMeasures_congr_ae μ₁ μ₂ μW request.e F.v F.vG_ae F.vK_ae
  intro signs
  dsimp only
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  have hMD := directionMeasures_modulate_congr_ae μ₁ μ₂ μW request.d F.u F.uG_ae F.uK_ae ψ
  have hME := directionMeasures_modulate_congr_ae μ₁ μ₂ μW request.e F.v F.vG_ae F.vK_ae ψ
  constructor
  · intro hLaw
    have hLawF := (naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q request.d F.u
      F.uG_ae F.uK_ae ψ).mp hLaw
    obtain ⟨hmod,hDeriv,hA⟩ := (hSigns signs).1 F.u F.u_admitted hLawF
    have hAu := hCompare.1 F.u F.u_admitted
    have hAm := hCompare.1 (modulateRaw ψ F.u) hmod
    constructor
    · rw [← hAu,hD] at hDeriv
      exact hDeriv
    · calc
        (Cs z).first (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d)) =
            (Cs z).first (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.u)) :=
          congrArg (Cs z).first hMD.symm
        _ = A (modulateRaw ψ F.u) := hAm
        _ = ψ z.1 * A F.u := hA
        _ = ψ z.1 * (Cs z).first (directionMeasures μ₁ μ₂ μW request.d) := by rw [← hAu,hD]
  · intro hLaw
    have hLawF := (naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q request.d request.e F.u F.v
      F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ).mp hLaw
    obtain ⟨hmodU,hmodV,hmodR,hB⟩ :=
      (hSigns signs).2 F.u F.u_admitted F.v F.v_admitted F.pair_admitted hLawF
    have hBu := hCompare.2 F.u F.u_admitted F.v F.v_admitted F.pair_admitted
    have hBm := hCompare.2 (modulateRaw ψ F.u) hmodU
      (modulateRaw ψ F.v) hmodV hmodR
    calc
      (Cs z).second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) =
        (Cs z).second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.u))
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ F.v)) := by rw [hMD,hME]
      _ = B (modulateRaw ψ F.u) (modulateRaw ψ F.v) := hBm
      _ = ψ z.1 ^ 2 * B F.u F.v := hB
      _ = ψ z.1 ^ 2 * (Cs z).second (directionMeasures μ₁ μ₂ μW request.d)
          (directionMeasures μ₁ μ₂ μW request.e) := by rw [← hBu,hD,hE]


/-- For [an actual rectangle request](hyp:request), [both signed directions
are members of the same feasible law domain](goal). -/
lemma request_directions_mem (request : LawPairRequest μ₁ μ₂ μW model P Q) :
    directionMeasures μ₁ μ₂ μW request.d ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
    directionMeasures μ₁ μ₂ μW request.e ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q := by
  constructor
  · refine ⟨request.d,request.bounded_d,rfl,request.a,request.positive_a,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := request.rectangle t 0 ht
      (by simpa only [abs_zero] using request.positive_b.le)
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hRS⟩
  · refine ⟨request.e,request.bounded_e,rfl,request.b,request.positive_b,?_⟩
    intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := request.rectangle 0 t
      (by simpa only [abs_zero] using request.positive_a.le) ht
    exact ⟨R,S,by simpa only [zero_smul,add_zero,zero_add] using hR,
      by simpa only [zero_smul,add_zero,zero_add] using hS,hRS⟩

/-- For [actual nuisance classes](hyp:ηClass) and [a measurable paired partition](hyp:m,hm,cells,hcells),
[each feasible sign-modulated pair has actual L2 second-difference coefficients
with the squared multiplier identity](goal). No tangent-gauge bound is imposed. -/
def SecondLawBumpTransport
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
    ∀ signs : Fin m → Bool,
      let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
      SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ →
      ∃ v vψ : Lp ℝ 2 (μ₁.prod μ₂),
        LawSecondDifferenceLimit μ₁ μ₂ μW ηClass P Q
          (directionMeasures μ₁ μ₂ μW request.d)
          (directionMeasures μ₁ μ₂ μW request.e) v ∧
        LawSecondDifferenceLimit μ₁ μ₂ μW ηClass P Q
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
          (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) vψ ∧
        (vψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 * v z)

/-- Use [actual nuisance classes and their full source Taylor premise](hyp:ηClass,hCovered)
and [the paired partition](hyp:m,hm,cells,hcells). Then [actual L2 mixed second
differences obey the full feasible-domain modulation identity](goal). -/
lemma covered_statistical_second_bump_transport
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hCovered : CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    SecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells := by
  classical
  obtain ⟨frames,Cs,_hFirst,hSecond⟩ := hCovered
  intro request signs
  dsimp only
  intro hBumped
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  obtain ⟨r,hr,hRect⟩ := hBumped
  have hψ : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
  have hSign (x : Z₁) : ψ x ^ 2 = 1 :=
    PairedBumpComponents.bump_square_one hm cells hcells signs x
  let bumped : LawPairRequest μ₁ μ₂ μW model P Q :=
    ⟨modulateRaw ψ request.d,modulateRaw ψ request.e,
      boundedRawPair_sign μ₁ μ₂ μW request.d request.bounded_d ψ hψ hSign,
      boundedRawPair_sign μ₁ μ₂ μW request.e request.bounded_e ψ hψ hSign,
      r,r,hr,hr,hRect⟩
  have hOriginal := request_directions_mem μ₁ μ₂ μW model P Q request
  have hModified := request_directions_mem μ₁ μ₂ μW model P Q bumped
  obtain ⟨v,hLimit,hVersion⟩ := hSecond _ hOriginal.1 _ hOriginal.2 ⟨request,rfl,rfl⟩
  obtain ⟨vψ,hLimitψ,hVersionψ⟩ := hSecond _ hModified.1 _ hModified.2 ⟨bumped,rfl,rfl⟩
  refine ⟨v,vψ,hLimit,hLimitψ,?_⟩
  filter_upwards [hVersion,hVersionψ] with z hz hzψ
  have hTransport := coherent_coefficients_transport μ₁ μ₂ μW M model P Q p q Γ
    frames Cs z request m hm cells hcells
  have hIdentity := (hTransport signs).2 (show
      SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ from ⟨r,hr,hRect⟩)
  calc
    vψ z = (Cs z).second (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
      (directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) := hzψ.symm
    _ = ψ z.1 ^ 2 * (Cs z).second (directionMeasures μ₁ μ₂ μW request.d)
      (directionMeasures μ₁ μ₂ μW request.e) := hIdentity
    _ = ψ z.1 ^ 2 * v z := by rw [hz]

end Transport
end Papers.GeneralFunctional.LawCoveredPeanoSourceRepair

















open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoFollowup

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the fixed law-pair model](hyp:model), [anchor laws](hyp:P,Q), [the law-indexed nuisance class map](hyp:C), [the original raw direction](hyp:d), and [the complete closed time cap](hyp:ct), [the original curve is well-defined in the model at every stated time and its actual nuisance L2 class is unchanged](goal). -/
def StatisticalInvariantOnClosedInterval
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      (R,S) ∈ model ∧ C R S = C P Q

/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the unchanged law-pair model](hyp:model), [anchor laws](hyp:P,Q), [the law-indexed nuisance class map](hyp:C), [the original raw direction](hyp:d), [the complete original time cap](hyp:ct), and [the fixed slicing multiplier](hyp:ψ), [every actual model-admitted bumped law pair on that same cap retains the anchor nuisance class](goal). -/
def AdmittedStatisticalBumpInvariance
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) (ψ : Z₁ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    ∀ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∀ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) →
      (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) →
      (R,S) ∈ model → C R S = C P Q

/-- [The original universal statistical invariance premise is exactly the conjunction of its full actual-law segment domain and equality of the nuisance classes along the canonical signed paths on the same complete closed interval](goal). This is a decomposition of the printed universal premise, not an added outer regularity assumption. -/
lemma statisticalInvariant_iff_segment_and_class
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) :
    StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q C d ct ↔
      LawSegment μ₁ μ₂ μW model P Q d ct ∧
      ∀ t : ℝ, |t| ≤ ct →
        C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) = C P Q := by
  have hEqual (t : ℝ)
      (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))
      (hR : (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
        t • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1))
      (hS : (S : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
        t • ((μ₁.prod μ₂).withDensityᵥ d.2)) :
      signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t = R ∧
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t = S := by
    exact ⟨Case1FeasibilityComponents.probability_eq_of_signed _ _
      ((signedPathLaw_realizes P _ t ⟨R,hR⟩).trans hR.symm),
      Case1FeasibilityComponents.probability_eq_of_signed _ _
      ((signedPathLaw_realizes Q _ t ⟨S,hS⟩).trans hS.symm)⟩
  constructor
  · intro h
    constructor
    · intro t ht
      obtain ⟨R,S,hR,hS,hMem,_hInv⟩ := h t ht
      exact ⟨R,S,hR,hS,hMem⟩
    · intro t ht
      obtain ⟨R,S,hR,hS,_hMem,hInv⟩ := h t ht
      rw [(hEqual t R S hR hS).1,(hEqual t R S hR hS).2]
      exact hInv
  · rintro ⟨hDomain,hInv⟩ t ht
    obtain ⟨R,S,hR,hS,hMem⟩ := hDomain t ht
    refine ⟨R,S,hR,hS,hMem,?_⟩
    simpa only [(hEqual t R S hR hS).1,(hEqual t R S hR hS).2] using hInv t ht

/-- Use [the original represented anchor density](hyp:hp), [integrability of the original direction density](hyp:hgi), [anchor-version agreement almost everywhere](hyp:hp0), [direction-version agreement almost everywhere](hyp:hu), [measurability of the multiplier](hyp:hψm), [its values restricted to plus or minus one](hyp:hSign), [the admitted positive-time density version](hyp:hplus), [the admitted negative-time density version](hyp:hminus), and [the actual signed identity of the bumped endpoint law](hyp:hR). [The same modulated affine raw version represents that endpoint probability law, with measurability, nonnegativity and normalization derived](goal). -/
lemma sign_modulated_density_represents {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P R Rplus Rminus : ProbabilityMeasure Ω)
    (p p0 g u ψ : Ω → ℝ) (t : ℝ)
    (hp : RepresentsDensity μ P p) (hgi : Integrable g μ)
    (hp0 : p0 =ᵐ[μ] p) (hu : u =ᵐ[μ] g)
    (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hplus : RepresentsDensity μ Rplus (Definitions.affineDensity p0 u t))
    (hminus : RepresentsDensity μ Rminus (Definitions.affineDensity p0 u (-t)))
    (hR : (R : Measure Ω).toSignedMeasure = (P : Measure Ω).toSignedMeasure +
      t • μ.withDensityᵥ (fun x => ψ x * g x)) :
    RepresentsDensity μ R (Definitions.affineDensity p0 (fun x => ψ x * u x) t) := by
  have hpI := DensityPresentationComponents.represented_density_integrable μ P p hp
  have hp0I : Integrable p0 μ := hpI.congr hp0.symm
  have huI : Integrable u μ := hgi.congr hu.symm
  have hBound (x : Ω) : |ψ x| ≤ 1 := by
    rcases hSign x with h | h <;> rw [h] <;> norm_num
  have hModI := bounded_modulation_integrable μ g ψ hgi hψm 1 hBound
  have huModI := bounded_modulation_integrable μ u ψ huI hψm 1 hBound
  have hMeasP0 : Measurable p0 := by
    convert (hplus.1.add hminus.1).div_const 2 using 1
    funext x
    change p0 x = ((p0 x+t*u x)+(p0 x+(-t)*u x))/2
    ring
  have hMeas : Measurable (Definitions.affineDensity p0 (fun x => ψ x * u x) t) := by
    by_cases ht : t = 0
    · have hz : Definitions.affineDensity p0 (fun x => ψ x * u x) 0 = p0 := by
        funext x
        simp [Definitions.affineDensity]
      rw [ht,hz]
      exact hMeasP0
    · have hMeasU : Measurable u := by
        convert (hplus.1.sub hminus.1).div_const (2*t) using 1
        funext x
        change u x = ((p0 x+t*u x)-(p0 x+(-t)*u x))/(2*t)
        field_simp [ht]
        ring
      exact hMeasP0.add (measurable_const.mul (hψm.mul hMeasU))
  have hPos : 0 ≤ᵐ[μ] Definitions.affineDensity p0 (fun x => ψ x * u x) t := by
    filter_upwards [hplus.2.1,hminus.2.1] with x hx hy
    change (0 : ℝ) ≤ p0 x + t*u x at hx
    change (0 : ℝ) ≤ p0 x + (-t)*u x at hy
    change (0 : ℝ) ≤ p0 x + t*(ψ x*u x)
    rcases hSign x with h | h
    · simpa only [h,one_mul] using hx
    · have heq : p0 x + t*(ψ x*u x) = p0 x + (-t)*u x := by rw [h]; ring
      rw [heq]
      exact hy
  have hAE : Definitions.affineDensity p0 (fun x => ψ x * u x) t =ᵐ[μ]
      (fun x => p x + t*(ψ x*g x)) := by
    filter_upwards [hp0,hu] with x hx hy
    simp only [Definitions.affineDensity,hx,hy]
  have hSigned : μ.withDensityᵥ (Definitions.affineDensity p0 (fun x => ψ x*u x) t) =
      (R : Measure Ω).toSignedMeasure := by
    calc
      _ = μ.withDensityᵥ (fun x => p x + t*(ψ x*g x)) := WithDensityᵥEq.congr_ae hAE
      _ = μ.withDensityᵥ p + t • μ.withDensityᵥ (fun x => ψ x*g x) := by
        change μ.withDensityᵥ (p + fun x => t*(ψ x*g x)) =
          μ.withDensityᵥ p + t • μ.withDensityᵥ (fun x => ψ x*g x)
        rw [withDensityᵥ_add hpI (hModI.const_mul t)]
        congr 1
        simpa only [smul_eq_mul] using withDensityᵥ_smul' (μ := μ) (fun x => ψ x*g x) t
      _ = _ := by rw [DensityPresentationComponents.represented_density_signed μ P p hp,hR]
  exact representsDensity_of_signed μ R _ hMeas (hp0I.add (huModI.const_mul t)) hPos hSigned

/-- Use [the two-valued multiplier condition](hyp:hSign), [the original positive-time admissible presentation](hyp:hplus), [the original negative-time admissible presentation](hyp:hminus), [representation of the actual bumped training law](hyp:hR), [representation of its target law](hyp:hS), and [membership of that actual law pair in the unchanged model](hyp:hMem). [The bumped raw family is itself admissible, since its slices are the corresponding original plus-time or minus-time slices on one common full-measure set](goal). -/
lemma sign_modulated_admissible
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (R Rplus Rminus : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (S Splus Sminus : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (u : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (t : ℝ)
    (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hplus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Rplus Splus
      (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t))
    (hminus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Rminus Sminus
      (Definitions.affineDensity p0 u.1 (-t)) (Definitions.affineDensity q0 u.2 (-t)))
    (hR : RepresentsDensity ((μ₁.prod μ₂).prod μW) R
      (Definitions.affineDensity p0 (modulateRaw ψ u).1 t))
    (hS : RepresentsDensity (μ₁.prod μ₂) S
      (Definitions.affineDensity q0 (modulateRaw ψ u).2 t))
    (hMem : (R,S) ∈ model) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
      (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
      (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
  refine ⟨hMem,hR,hS,?_⟩
  filter_upwards [hplus.2.2.2,hminus.2.2.2] with x hx hy
  have hP : (fun zw : Z₂ × W =>
      Definitions.affineDensity p0 (modulateRaw ψ u).1 t ((x,zw.1),zw.2)) =
      (fun zw : Z₂ × W => Definitions.affineDensity p0 u.1 (t*ψ x) ((x,zw.1),zw.2)) := by
    funext zw; dsimp only [Definitions.affineDensity,modulateRaw]; ring
  have hQ : (fun v : Z₂ => Definitions.affineDensity q0 (modulateRaw ψ u).2 t (x,v)) =
      (fun v : Z₂ => Definitions.affineDensity q0 u.2 (t*ψ x) (x,v)) := by
    funext v; dsimp only [Definitions.affineDensity,modulateRaw]; ring
  dsimp only [Definitions.ConditionalDensitySlices]
  rw [hP,hQ]
  rcases hSign x with h | h
  · simpa only [Definitions.ConditionalDensitySlices,h,mul_one] using hx
  · simpa only [Definitions.ConditionalDensitySlices,h,mul_neg,mul_one] using hy

/-- Use [the training anchor density representation](hyp:hp), [the target anchor density representation](hyp:hq), [the measurable integrable original direction components](hyp:hd), [anchor-version agreement for the training and target densities](hyp:hp0,hq0), [agreement of both common direction versions](hyp:huG,huK), [one admissible original family on the complete time interval](hyp:hAd), [selected-L2 agreement with the actual nuisance classes on every admissible presentation](hyp:hVersion), [invariance of the actual original law-class curve](hyp:hInv), [positivity of the paired-cell count](hyp:hm), and [the paired partition certificate](hyp:hcells). [Each paired sign bump retains that nuisance L2 class at every actual model-admitted time in the entire original cap, without shrinking it](goal). -/
lemma same_frame_statistical_bump_invariance
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p p0 : (Z₁ × Z₂) × W → ℝ) (q q0 : Z₁ × Z₂ → ℝ)
    (d u : RawDirection (Z₁ × Z₂) W)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (ct : ℝ)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (hd : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (hp0 : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] p) (hq0 : q0 =ᵐ[μ₁.prod μ₂] q)
    (huG : u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (huK : u.2 =ᵐ[μ₁.prod μ₂] d.2)
    (hAd : ∀ s : ℝ, |s| ≤ ct →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s)
        (Definitions.affineDensity p0 u.1 s) (Definitions.affineDensity q0 u.2 s))
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ f g))
    (hInv : ∀ s : ℝ, |s| ≤ ct →
      C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) = C P Q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    ∀ signs : Fin m → Bool,
      AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q C d ct
        (Definitions.GeneralPairedBump m hm cells hcells signs) := by
  intro signs t ht R S hR hS hMem
  let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
  have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm cells hcells signs x)
  have hψm : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
  have hBound (x : Z₁) : |ψ x| ≤ 1 := by
    rcases hSign x with h | h <;> rw [h] <;> norm_num
  have hzero : |(0 : ℝ)| ≤ ct := by simpa only [abs_zero] using (abs_nonneg t).trans ht
  have hBaseAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p0 q0 := by
    have hpZero : Definitions.affineDensity p0 u.1 0 = p0 := by
      funext x; simp [Definitions.affineDensity]
    have hqZero : Definitions.affineDensity q0 u.2 0 = q0 := by
      funext x; simp [Definitions.affineDensity]
    simpa only [Case1GapComponents.signedPathLaw_time_zero,hpZero,hqZero] using hAd 0 hzero
  have hBase := hVersion P Q p0 q0 hBaseAd
  have hRawInv (s : ℝ) (hs : |s| ≤ ct) :
      rawAlpha Γ (Definitions.affineDensity p0 u.1 s)
        (Definitions.affineDensity q0 u.2 s) =ᵐ[μ₁.prod μ₂] rawAlpha Γ p0 q0 := by
    exact (LawInvariantComponents.selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _
      (hVersion _ _ _ _ (hAd s hs)) hBase).mp (hInv s hs)
  have hRawMod : rawAlpha Γ (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
      (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) =ᵐ[μ₁.prod μ₂]
        rawAlpha Γ p0 q0 := by
    simpa only [scaleRaw,one_mul] using
      AEInvariantComponents.scaled_alpha_invariant_ae (μ₁.prod μ₂) p0 q0 Γ u ψ
        (AEInvariantComponents.paired_bump_range_finite hm cells hcells signs)
        1 t ct (by norm_num) hBound ht hRawInv
  have htneg : |(-t)| ≤ ct := by simpa only [abs_neg] using ht
  have hplus := hAd t ht
  have hminus := hAd (-t) htneg
  have hRepR : RepresentsDensity ((μ₁.prod μ₂).prod μW) R
      (Definitions.affineDensity p0 (modulateRaw ψ u).1 t) := by
    exact sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _ p p0 d.1 u.1
      (fun o => ψ o.1.1) t hp hd.2.1 hp0 huG
      (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
      hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
  have hRepS : RepresentsDensity (μ₁.prod μ₂) S
      (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
    exact sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _ q q0 d.2 u.2
      (fun z => ψ z.1) t hq hd.2.2.2 hq0 huK
      (hψm.comp measurable_fst) (fun z => hSign z.1)
      hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
  have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
    hSign hplus hminus hRepR hRepS hMem
  exact (LawInvariantComponents.selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _
    (hVersion R S _ _ hModAd) hBase).mpr hRawMod

section SourceOwner
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Use [the existing complete common-presentation and nuisance-class owner](hyp:hOwner), [anchor model membership](hyp:hMember), [the training and target anchor density representations](hyp:hp,hq), [the measurable integrable original direction components](hyp:hRaw), [positivity of the paired-cell count](hyp:hm), and [the paired partition certificate](hyp:hcells). [Original statistical invariance implies admitted bumped statistical invariance for both the auxiliary nuisance and regression, on the complete stated time cap including zero or negative caps](goal). The original universal premise itself includes its well-defined law domain. -/
lemma owner_statistical_bump_invariance
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d : RawDirection (Z₁ × Z₂) W)
    (hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂))
    (ct : ℝ) (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q ηClass d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        ηClass d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) := by
  have hGeneral
      (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
        Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
      (hInv : StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q C d ct) :
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        C d ct (Definitions.GeneralPairedBump m hm cells hcells signs) := by
    by_cases hct : 0 < ct
    · have hFull := (statisticalInvariant_iff_segment_and_class μ₁ μ₂ μW model P Q C d ct).mp hInv
      obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
        hOwner.2.1 P Q p q d ct hMember hp hq hRaw hct hFull.1
      exact same_frame_statistical_bump_invariance μ₁ μ₂ μW M model P Q p p0 q q0 d u C Γ0 ct
        hp hq hRaw hp0 hq0 huG huK (fun s hs => (hAll s hs).1) hVersion hFull.2 m hm cells hcells
    · intro signs t ht R S hR hS _hMem
      have ht0 : t = 0 := abs_nonpos_iff.mp (ht.trans (le_of_not_gt hct))
      have hRP : R = P := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by simpa [ht0] using hR)
      have hSQ : S = Q := Case1FeasibilityComponents.probability_eq_of_signed _ _ (by simpa [ht0] using hS)
      rw [hRP,hSQ]
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.1.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.1.raw R S f g hAd).1)

/-- Fix [product reference measures](hyp:μ₁,μ₂,μW), [a law-pair model](hyp:model), [anchor laws](hyp:P,Q), [law-indexed nuisance classes](hyp:C), [a positive number of cell pairs](hyp:m,hm), and [cells](hyp:cells) forming [a paired measurable partition](hyp:hcells). [First-derivative transport](goal) requires that every bounded raw direction with a feasible original law segment and an actual first L2 derivative retain a first L2 derivative under each feasible paired-sign modulation, with its representative multiplied almost everywhere by that sign. -/
def FirstLawBumpTransport
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  ∀ d : RawDirection (Z₁ × Z₂) W,
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d →
    (∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a) →
    ∀ v : Lp ℝ 2 (μ₁.prod μ₂),
      HasDerivAt (fun t : ℝ => C
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0 →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
        SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ →
        ∃ vψ : Lp ℝ 2 (μ₁.prod μ₂),
          HasDerivAt (fun t : ℝ => C
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vψ 0 ∧
          (vψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * v z)

/-- Under [the complete common-version representation](hyp:hOwner), [anchor membership in the model](hyp:hMember), [training and target density representations](hyp:hp,hq), [a positive number of cell pairs](hyp:hm), and [a paired measurable partition](hyp:hcells), [both the auxiliary nuisance and the training-only regression satisfy first actual-law L2 derivative transport under feasible paired-sign modulation](goal), for every bounded feasible direction. -/
lemma owner_statistical_first_bump_transport
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P, Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells := by
  have hGeneral
      (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
        Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g)) :
      FirstLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells := by
    intro d hd hSegment v hD
    obtain ⟨a,ha,hLaw⟩ := hSegment
    have hRaw := And.intro hd.1.1 (And.intro hd.1.2.1 (And.intro hd.2.1 hd.2.2.1))
    obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
      hOwner.2.1 P Q p q d a hMember hp hq hRaw ha hLaw
    let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
      rawAlpha Γ0 (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)
    have hAd (t : ℝ) (ht : |t| ≤ a) := (hAll t ht).1
    have hV (t : ℝ) (ht : |t| ≤ a) := hVersion _ _ _ _ (hAd t ht)
    have hEq : (fun t => presentationL2 (μ₁.prod μ₂) (F t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => C
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
      exact BumpLawComponents.Bridge.selected_class _ _ _ (hV t (abs_lt.mpr ht).le)
    have hMem : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (F t) 2 (μ₁.prod μ₂) := by
      filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
      exact (hV t (abs_lt.mpr ht).le).2.1
    have hDF : HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (F t)) v 0 :=
      hEq.hasDerivAt_iff.mpr hD
    intro signs
    dsimp only
    intro hBumped
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 :=
      sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm cells hcells signs x)
    have hψm : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    let ψS : SimpleFunc Z₁ ℝ :=
      ⟨ψ, fun c => hψm (measurableSet_singleton c),
        AEInvariantComponents.paired_bump_range_finite hm cells hcells signs⟩
    let ψZ : SimpleFunc (Z₁ × Z₂) ℝ := ψS.comp Prod.fst measurable_fst
    obtain ⟨_hModMem,vψ,hModD,hAE⟩ :=
      BumpFiniteModulationComponents.simple_time_path (μ₁.prod μ₂) F v hMem hDF ψZ
    obtain ⟨b,hb,hModLaw⟩ := hBumped
    have hModEq : (fun t => presentationL2 (μ₁.prod μ₂) (fun z => F (t*ψZ z) z))
        =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => C
            (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
            (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) := by
      have hab : 0 < min a b := lt_min ha hb
      filter_upwards [Ioo_mem_nhds (show -min a b < (0 : ℝ) by linarith) hab] with t ht
      have ht' : |t| < min a b := abs_lt.mpr ht
      have hta : |t| ≤ a := ht'.le.trans (min_le_left _ _)
      have htb : |t| ≤ b := ht'.le.trans (min_le_right _ _)
      obtain ⟨R,S,hR,hS,hRS⟩ := hModLaw t htb
      have hplus := hAd t hta
      have hminus := hAd (-t) (by simpa only [abs_neg] using hta)
      have hRepR := sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _
        p p0 d.1 u.1 (fun o => ψ o.1.1) t hp hd.1.2.1 hp0 huG
        (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
        hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
      have hRepS := sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _
        q q0 d.2 u.2 (fun z => ψ z.1) t hq hd.2.2.1 hq0 huK
        (hψm.comp measurable_fst) (fun z => hSign z.1)
        hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
      have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
        hSign hplus hminus hRepR hRepS hRS
      have hCurve : (fun z => F (t*ψZ z) z) =
          rawAlpha Γ0 (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
            (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
        funext z
        exact (modulated_alpha_path_eq Γ0 p0 u.1 q0 u.2 ψ t z).symm
      rw [hCurve]
      have hPR := signedPathLaw_realizes P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t ⟨R,hR⟩
      have hQS := signedPathLaw_realizes Q
        ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t ⟨S,hS⟩
      have hRP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
      have hSQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
      change _ = C _ _
      rw [hRP,hSQ]
      exact BumpLawComponents.Bridge.selected_class _ _ _ (hVersion R S _ _ hModAd)
    exact ⟨vψ,hModEq.hasDerivAt_iff.mp hModD,hAE⟩
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.1.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.1.raw R S f g hAd).1)

end SourceOwner

end Papers.GeneralFunctional.LawCoveredPeanoSourceRepair

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Assume [the full law-covered coherent Taylor premise](hyp:hCovered). Use [positivity of the paired-cell count](hyp:hm) and [the paired partition certificate](hyp:hcells). [One prechosen frame family gives all raw scalar and full-cap invariance clauses together with the actual global first and second law-coefficient modulation identities for every original feasible law-pair request](goal). -/
lemma covered_law_peano_with_raw_clauses
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hCovered : CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
          F.u F.v m hm cells hcells ct) ∧
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q Γ frames z C
              request m hm cells hcells := by
  obtain ⟨frames,hTransport⟩ := covered_law_peano_transport μ₁ μ₂ μW M model P Q p q Γ ηClass
    hCovered m hm cells hcells
  refine ⟨frames,?_,hTransport⟩
  intro request
  let F := frames request
  exact feasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ
    F.u F.v m hm cells hcells ct

/-- Assume [the full source Taylor subcase for the actual training-only slice map](hyp:hCovered). Use [positivity of the paired-cell count](hyp:hm) and [the paired partition certificate](hyp:hcells). [The same complete actual-law transport and raw clauses specialize to regression without a finite direction-size restriction](goal). -/
lemma covered_training_only_transport
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hCovered : CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => valueγ x f) ηClass)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct) ∧
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q
              (fun x f (_g : Z₂ → ℝ) => valueγ x f) frames z C request m hm cells hcells := by
  exact covered_law_peano_with_raw_clauses μ₁ μ₂ μW M model P Q p q
    (fun x f (_g : Z₂ → ℝ) => valueγ x f) ηClass hCovered m hm cells hcells ct

/-- Use [the complete integrable-target comparison domain and q-independence of the original slice class](hyp:hPin), [the full Taylor subcase for its actual constructed q-free version](hyp:hCovered), [positivity of the paired-cell count](hyp:hm), and [the paired partition certificate](hyp:hcells). [The q-free version agrees on the complete source comparison domain and has all raw clauses and actual global law-coefficient transport on the same full feasible domain](goal). No derivative of an arbitrary AE-equivalent family is inferred from AE agreement alone. -/
lemma covered_q_free_transport
    (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hPin : AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ)
    (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hCovered : CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) ηClass)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (∀ x f g, f ∈ M → Integrable g μ₂ →
      Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q
          (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q
              (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) frames z C request m hm cells hcells := by
  constructor
  · intro x f g hf hg
    exact hPin x f (fun _ => 0) g ⟨hf,integrable_zero Z₂ ℝ μ₂⟩ ⟨hf,hg⟩
  · exact covered_law_peano_with_raw_clauses μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) ηClass hCovered m hm cells hcells ct

end Papers.GeneralFunctional.LawCoveredPeanoSourceRepair


namespace Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open MeasureTheory Filter Set
open scoped ENNReal Topology
open SupportScopeFollowup SourcePeanoRepair SourcePeanoFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal

section CoveredPublic
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- owner_frame_coverage in AlignmentV2SupportComponents; retain the existing
-- proof/interface under the explicit old-proof preservation instruction, without
-- asserting current reachability.
/-- Use [convexity of the original raw slice class](hyp:hM), [the existing complete common-presentation owner](hyp:hOwner), [anchor membership in the unchanged model](hyp:hMember), and [the training and target anchor density representations](hyp:hp,hq). [Compatible frames for all original bounded actual-law rectangle requests are derived before any covariate, partition sign or time varies](goal). No model convexity, finite direction norm or raw-AE model closure is assumed. -/
lemma owner_frame_coverage
    (hM : Convex ℝ M)
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q) :
    Nonempty (FrameFamily μ₁ μ₂ μW M model P Q p q) := by
  classical
  exact ⟨fun request => Classical.choice (
    naturalPairFrame_of_actual_law_rectangle μ₁ μ₂ μW M model ps qs
      γClass ηClass Γγ Γη valueγ Γ hM hOwner P Q p q hMember hp hq
      request.d request.e request.bounded_d request.bounded_e
      request.a request.b request.positive_a request.positive_b request.rectangle)⟩

/-- Fix [original first and second raw directions](hyp:d,e), [positive measurable paired-cell partition](hyp:m,hm,cells,hcells), [positive rectangle radii](hyp:a,b,ha,hb), [training and target direction-norm axioms](hyp:h_normG,h_normK), [training and target bounds under bounded first-coordinate modulation](hyp:h_modG,h_modK), [the two anchor density representations](hyp:hp,hq), [bounded measurable integrable raw components of both directions](hyp:hd,he), [convexity and integrability of the training slice class](hyp:h_sliceClass), [conditional global and fibre nuisance-class compatibility](hyp:h_slice), [AE nuisance agreement and the source training-only independence condition](hyp:h_dependence), [the complete source owner for the same nuisance classes and compatible paths](hyp:h_owner), [anchor law-pair membership in the original model](hyp:hMember), [feasibility and measurable integrable raw densities of the original first joint direction](hyp:hPerturbation), [actual model laws on the entire original two-parameter rectangle](hyp:hLaw), [full invariance time cap](hyp:ct). Then [one common frame for this original law pair retains all finite and genuine derivative claims and full time intervals, adds conditional full feasible coefficient transport including regression and q-free cases, and preserves the original single-path and pair law guards for every multiplier by equivalence](goal). The result additionally [consumes the globally coherent law-covered Taylor subcase on its own chosen family, retains every legacy clause on that same family, proves actual statistical full-cap invariance for the auxiliary and regression, and exposes the complete training-only and constructed q-free coefficient transport](goal). -/
lemma SourceBumpedSliceLawCovered
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : LawRectangle μ₁ μ₂ μW model P Q d e a b)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e,
      LegacyBumpedSliceConclusion
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
        (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
        (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
        (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
        F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
      (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ)) ∧
    (CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass →
      let request : LawPairRequest μ₁ μ₂ μW model P Q := ⟨d,e,hd,he,a,b,ha,hb,hLaw⟩
      ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
        (∀ z : Z₁ × Z₂,
          ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q Γ frames z,
            ∀ req : LawPairRequest μ₁ μ₂ μW model P Q,
              LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q Γ frames z C
                req m hm cells hcells) ∧
        let F := frames request
        LegacyBumpedSliceConclusion
          (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
          (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
          (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
          (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
          F.u F.v m hm cells hcells ct ∧
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
        (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
          FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
            (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
        (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
          SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
        (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
          SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q ηClass d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        ηClass d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => valueγ x f) (fun R _S => γClass R) →
      ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) F.u F.v m hm cells hcells ct) ∧
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q
          (fun x f (_g : Z₂ → ℝ) => valueγ x f) frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q
              (fun x f (_g : Z₂ → ℝ) => valueγ x f) frames z C request m hm cells hcells) ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q
        (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) ηClass →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
      Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      (∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      ∀ z : Z₁ × Z₂,
        ∃ C : CoherentLawCoefficients μ₁ μ₂ μW M model P Q p q
          (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) frames z,
          ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
            LawCoefficientTransportAt μ₁ μ₂ μW M model P Q p q
              (fun x f (_g : Z₂ → ℝ) => Γ x f (fun _ => 0)) frames z C request m hm cells hcells) ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) ∧
    (CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass →
      SecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) ∧
    (CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => valueγ x f) (fun R _S => γClass R) →
      SecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      CoveredLawPeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ ηClass →
      SecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) := by
  have hRaw : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) :=
    ⟨hPerturbation.1,hPerturbation.2.1,hPerturbation.2.2.1,hPerturbation.2.2.2.1⟩
  have hStat := owner_statistical_bump_invariance
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (P := P) (Q := Q) (p := p) (q := q)
    h_owner hMember hp hq d hRaw ct m hm cells hcells
  have hFirst := owner_statistical_first_bump_transport
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (P := P) (Q := Q) (p := p) (q := q)
    h_owner hMember hp hq m hm cells hcells
  refine ⟨?_,?_,hStat.1,hStat.2,?_,?_,hFirst.1,hFirst.2,?_,?_,?_,?_⟩
  · exact SourceBumpedSliceAnyLawPair
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
      (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
      (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
      (normG := normG) (normK := normK) (r := r) (P := P) (Q := Q) (p := p) (q := q)
      h_sliceClass h_slice h_dependence h_owner h_normG h_normK h_modG h_modK
      hMember hp hq d e hd he hPerturbation a b ha hb hLaw m hm cells hcells ct
  · intro hCovered
    classical
    obtain ⟨frames,hCoefficients⟩ := covered_law_peano_transport μ₁ μ₂ μW M model P Q p q Γ ηClass
      hCovered m hm cells hcells
    let request : LawPairRequest μ₁ μ₂ μW model P Q := ⟨d,e,hd,he,a,b,ha,hb,hLaw⟩
    let F := frames request
    have hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.u.1 =
        ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.uG_ae
    have hK : (μ₁.prod μ₂).withDensityᵥ F.u.2 =
        (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.uK_ae
    have hPertF : Assumptions.BumpedSlicePerturbation
        ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q F.u := by
      refine ⟨F.u_admitted.1.1,F.u_admitted.1.2.1,
        F.u_admitted.2.1.1,F.u_admitted.2.1.2.1,?_⟩
      rw [hG,hK]
      exact hPerturbation.2.2.2.2
    have hAll := SourceBumpedSliceFullFeasible
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
      (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
      (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
      (normG := normG) (normK := normK) (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q)
      h_sliceClass h_slice h_dependence h_owner h_normG h_normK h_modG h_modK
      F.u F.v hPertF m hm cells hcells ct
    refine ⟨frames,hCoefficients,hAll.1,hAll.2.1,hAll.2.2.1,hAll.2.2.2,?_,?_⟩
    · intro ψ
      exact naturalBk4_first_congr_ae μ₁ μ₂ μW model P Q d F.u F.uG_ae F.uK_ae ψ
    · intro ψ
      exact naturalBk4_pair_congr_ae μ₁ μ₂ μW model P Q d e F.u F.v
        F.uG_ae F.uK_ae F.vG_ae F.vK_ae ψ

  · intro hCovered
    exact covered_training_only_transport μ₁ μ₂ μW M model P Q p q valueγ (fun R _S => γClass R)
      hCovered m hm cells hcells ct
  · intro hPin hCovered
    exact covered_q_free_transport μ₁ μ₂ μW M model P Q p q Γ hPin ηClass
      hCovered m hm cells hcells ct
  · intro hPin
    refine ⟨?_,hFirst.1⟩
    intro x f g hf hg
    exact hPin x f (fun _ => 0) g ⟨hf,integrable_zero Z₂ ℝ μ₂⟩ ⟨hf,hg⟩
  · intro hCovered
    exact covered_statistical_second_bump_transport μ₁ μ₂ μW M model P Q p q Γ
      ηClass hCovered m hm cells hcells
  · intro hCovered
    exact covered_statistical_second_bump_transport μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => valueγ x f) (fun R _S => γClass R)
      hCovered m hm cells hcells
  · intro _hPin hCovered
    exact covered_statistical_second_bump_transport μ₁ μ₂ μW M model P Q p q Γ
      ηClass hCovered m hm cells hcells

end CoveredPublic
end Papers.GeneralFunctional.LawCoveredPeanoSourceRepair



























end LawCoveredPeanoSource25


-- Direct statistical transport; legacy stronger helpers above remain available.

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.DirectLawL2Transport
open RawCommonVersionsProposal SupportScopeFollowup SourcePeanoRepair
open BumpedSlicePublicScopeReviewProposal LawCoveredPeanoSourceRepair
open BumpFiniteModulationComponents

variable {X : Type*} [MeasurableSpace X]

/-- For [a measurable set](hyp:hs), [restricting an L2 class to that set and its complement and adding the restrictions recovers the original class](goal). -/
lemma cut_complement_sum (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (v : Lp ℝ 2 μ) : cutOperator μ s hs v + cutOperator μ sᶜ hs.compl v = v := by
  change cut μ s hs v + cut μ sᶜ hs.compl v = v
  apply Lp.ext
  filter_upwards [cut_coe μ s hs v, cut_coe μ sᶜ hs.compl v,
    Lp.coeFn_add (cut μ s hs v) (cut μ sᶜ hs.compl v)] with x hx hy hsum
  rw [hsum]
  simp only [Pi.add_apply]
  rw [hx,hy]
  by_cases h : x ∈ s <;> simp [h]

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Given [product reference measures](hyp:μ₁,μ₂,μW), [a law-indexed L2 nuisance map](hyp:C), [anchor laws](hyp:P,Q), [a raw direction pair](hyp:d), and [a path time](hyp:t), [the law curve value](goal) evaluates that nuisance at the training and target signed-law paths generated by the direction's density measures. -/
noncomputable def rawCurve
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (t : ℝ) : Lp ℝ 2 (μ₁.prod μ₂) :=
  C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
    (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)

section Owner
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Under [the complete common-version representation](hyp:hOwner), [anchor model membership](hyp:hMember), [training and target density representations](hyp:hp,hq), and [raw-version agreement with the nuisance classes](hyp:hVersion), assume [a bounded raw direction](hyp:hd) with [a positive feasible original segment](hyp:hSegment), [a measurable sign multiplier](hyp:hψm,hSign), [measurability of its positive region](hyp:hS), and [a positive feasible modulated segment](hyp:hBumped). Then [near zero the modulated nuisance curve is the sum of the original curve restricted to the positive region and its negative-time curve restricted to the complement](goal). -/
lemma owner_sign_curve_eventually_eq
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : ∃ b : ℝ, 0 < b ∧
      LawSegment μ₁ μ₂ μW model P Q (modulateRaw ψ d) b) :
    (fun t => rawCurve μ₁ μ₂ μW C P Q (modulateRaw ψ d) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator (μ₁.prod μ₂) {z : Z₁ × Z₂ | ψ z.1 = 1} hS
          (rawCurve μ₁ μ₂ μW C P Q d t) +
        cutOperator (μ₁.prod μ₂) {z : Z₁ × Z₂ | ψ z.1 = 1}ᶜ hS.compl
          (rawCurve μ₁ μ₂ μW C P Q d (-t))) := by
  obtain ⟨a,ha,hLaw⟩ := hSegment
  have hRaw := And.intro hd.1.1 (And.intro hd.1.2.1 (And.intro hd.2.1 hd.2.2.1))
  obtain ⟨p0,q0,u,hp0,hq0,huG,huK,hAll⟩ :=
    hOwner.2.1 P Q p q d a hMember hp hq hRaw ha hLaw
  let F : ℝ → Z₁ × Z₂ → ℝ := fun t =>
    rawAlpha Γ0 (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)
  have hAd (t : ℝ) (ht : |t| ≤ a) := (hAll t ht).1
  have hV (t : ℝ) (ht : |t| ≤ a) := hVersion _ _ _ _ (hAd t ht)
  obtain ⟨b,hb,hModLaw⟩ := hBumped
  have hModEq : (fun t => presentationL2 (μ₁.prod μ₂) (fun z => F (t*ψ z.1) z))
      =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => C
          (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) := by
    have hab : 0 < min a b := lt_min ha hb
    filter_upwards [Ioo_mem_nhds (show -min a b < (0 : ℝ) by linarith) hab] with t ht
    have ht' : |t| < min a b := abs_lt.mpr ht
    have hta : |t| ≤ a := ht'.le.trans (min_le_left _ _)
    have htb : |t| ≤ b := ht'.le.trans (min_le_right _ _)
    obtain ⟨R,S,hR,hS,hRS⟩ := hModLaw t htb
    have hplus := hAd t hta
    have hminus := hAd (-t) (by simpa only [abs_neg] using hta)
    have hRepR := sign_modulated_density_represents ((μ₁.prod μ₂).prod μW) P R _ _
      p p0 d.1 u.1 (fun o => ψ o.1.1) t hp hd.1.2.1 hp0 huG
      (hψm.comp (measurable_fst.comp measurable_fst)) (fun o => hSign o.1.1)
      hplus.2.1 hminus.2.1 (by simpa only [modulateRaw] using hR)
    have hRepS := sign_modulated_density_represents (μ₁.prod μ₂) Q S _ _
      q q0 d.2 u.2 (fun z => ψ z.1) t hq hd.2.2.1 hq0 huK
      (hψm.comp measurable_fst) (fun z => hSign z.1)
      hplus.2.2.1 hminus.2.2.1 (by simpa only [modulateRaw] using hS)
    have hModAd := sign_modulated_admissible μ₁ μ₂ μW M model R _ _ S _ _ p0 q0 u ψ t
      hSign hplus hminus hRepR hRepS hRS
    have hCurve : (fun z => F (t*ψ z.1) z) =
        rawAlpha Γ0 (Definitions.affineDensity p0 (modulateRaw ψ u).1 t)
          (Definitions.affineDensity q0 (modulateRaw ψ u).2 t) := by
      funext z
      exact (modulated_alpha_path_eq Γ0 p0 u.1 q0 u.2 ψ t z).symm
    rw [hCurve]
    have hPR := signedPathLaw_realizes P
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t ⟨R,hR⟩
    have hQS := signedPathLaw_realizes Q
      ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t ⟨S,hS⟩
    have hRP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
    have hSQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
    change _ = C _ _
    rw [hRP,hSQ]
    exact BumpLawComponents.Bridge.selected_class _ _ _ (hVersion R S _ _ hModAd)
  filter_upwards [hModEq,
    Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht htA
  have hta : |t| ≤ a := (abs_lt.mpr htA).le
  have hPlus := BumpLawComponents.Bridge.selected_class _ _ _ (hV t hta)
  have hMinus := BumpLawComponents.Bridge.selected_class _ _ _
    (hV (-t) (by simpa only [abs_neg] using hta))
  let S : Set (Z₁ × Z₂) := {z | ψ z.1 = 1}
  have hFun : (fun z => F (t * ψ z.1) z) = S.piecewise (F t) (F (-t)) := by
    funext z
    by_cases hz : ψ z.1 = 1
    · simp [S,Set.piecewise,hz]
    · have hn : ψ z.1 = -1 := (hSign z.1).resolve_left hz
      simp only [Set.piecewise, if_neg (show z ∉ S from hz), hn, mul_neg_one]
  calc
    rawCurve μ₁ μ₂ μW C P Q (modulateRaw ψ d) t =
        presentationL2 (μ₁.prod μ₂) (fun z => F (t * ψ z.1) z) := ht.symm
    _ = cutOperator (μ₁.prod μ₂) S hS (presentationL2 (μ₁.prod μ₂) (F t)) +
        cutOperator (μ₁.prod μ₂) Sᶜ hS.compl
          (presentationL2 (μ₁.prod μ₂) (F (-t))) := by
      rw [hFun]
      exact presentation_piecewise _ S hS _ _ (hV t hta).2.1
        (hV (-t) (by simpa only [abs_neg] using hta)).2.1
    _ = _ := by rw [hPlus,hMinus]; rfl

end Owner


/-- [Negation maps convergence to zero through nonzero real times to convergence through nonzero real times](goal). -/
lemma neg_punctured_tendsto :
    Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
  change Tendsto _ _ ((𝓝 (0 : ℝ)) ⊓ 𝓟 ({0}ᶜ))
  apply tendsto_inf.2
  constructor
  · simpa only [neg_zero] using
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] using ht

/-- For [a reference measure](hyp:μ), [an L2 base value](hyp:base), [three L2-valued curves](hyp:F,G,H), and [a real time](hyp:t), [the normalized mixed difference](goal) is the first curve minus the other two plus the base value, divided by squared time. -/
noncomputable def mixedQ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (base : Lp ℝ 2 μ) (F G H : ℝ → Lp ℝ 2 μ) (t : ℝ) : Lp ℝ 2 μ :=
  (t ^ 2)⁻¹ • (F t - G t - H t + base)

/-- Given [a measurable region](hyp:hs), [three curves obtained by splicing their original positive-time and negative-time curves over that region and its complement](hyp:hF,hG,hH), and [convergence of the original normalized mixed difference](hyp:hLimit), [the spliced normalized mixed difference converges to the same L2 coefficient through nonzero times](goal). -/
lemma spliced_second_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) (hs : MeasurableSet s) (base v : Lp ℝ 2 μ)
    (F G H Fψ Gψ Hψ : ℝ → Lp ℝ 2 μ)
    (hF : Fψ =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator μ s hs (F t) + cutOperator μ sᶜ hs.compl (F (-t))))
    (hG : Gψ =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator μ s hs (G t) + cutOperator μ sᶜ hs.compl (G (-t))))
    (hH : Hψ =ᶠ[𝓝 (0 : ℝ)]
      (fun t => cutOperator μ s hs (H t) + cutOperator μ sᶜ hs.compl (H (-t))))
    (hLimit : Tendsto (mixedQ μ base F G H) (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    Tendsto (mixedQ μ base Fψ Gψ Hψ) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  have hLeft := ((cutOperator μ s hs).continuous.tendsto v).comp hLimit
  have hRight := ((cutOperator μ sᶜ hs.compl).continuous.tendsto v).comp
    (hLimit.comp neg_punctured_tendsto)
  have hSum : Tendsto
      (fun t => cutOperator μ s hs (mixedQ μ base F G H t) +
        cutOperator μ sᶜ hs.compl (mixedQ μ base F G H (-t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa only [Function.comp_def, cut_complement_sum] using hLeft.add hRight
  have hEq : mixedQ μ base Fψ Gψ Hψ =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t => cutOperator μ s hs (mixedQ μ base F G H t) +
        cutOperator μ sᶜ hs.compl (mixedQ μ base F G H (-t))) := by
    filter_upwards [hF.filter_mono nhdsWithin_le_nhds,
      hG.filter_mono nhdsWithin_le_nhds, hH.filter_mono nhdsWithin_le_nhds]
      with t htF htG htH
    dsimp only [mixedQ]
    rw [htF,htG,htH]
    have hBase := cut_complement_sum μ s hs base
    nth_rw 1 [← hBase]
    simp only [map_smul, map_add, map_sub, smul_add, smul_sub, neg_sq]
    abel
  exact hSum.congr' hEq.symm

/-- If [both raw direction pairs have bounded measurable integrable densities](hyp:hd,he), [the signed measure pair of their sum equals the sum of their signed measure pairs](goal). -/
lemma directionMeasures_add
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e) :
    LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (d+e) =
      LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d + LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW e := by
  apply Prod.ext
  · exact withDensityᵥ_add hd.1.2.1 he.1.2.1
  · exact withDensityᵥ_add hd.2.2.1 he.2.2.1

omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- [Multiplication of both raw direction densities by the same first-coordinate function distributes over addition of direction pairs](goal). -/
lemma modulateRaw_add (ψ : Z₁ → ℝ) (d e : RawDirection (Z₁ × Z₂) W) :
    modulateRaw ψ (d+e) = modulateRaw ψ d + modulateRaw ψ e := by
  apply Prod.ext <;> funext x <;> simp [modulateRaw,mul_add]

/-- For [two bounded raw direction pairs](hyp:hd,he), [positive axis radii](hyp:ha,hb), and [an actual-law rectangle on those radii](hyp:hRect), [the two axis paths are feasible law segments on their respective radii, and the sum direction is a feasible segment on the smaller radius](goal). -/
lemma rectangle_segments
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hRect : LawRectangle μ₁ μ₂ μW model P Q d e a b) :
    LawSegment μ₁ μ₂ μW model P Q d a ∧
    LawSegment μ₁ μ₂ μW model P Q e b ∧
    LawSegment μ₁ μ₂ μW model P Q (d+e) (min a b) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := hRect t 0 ht (by simpa using hb.le)
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hRS⟩
  · intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := hRect 0 t (by simpa using ha.le) ht
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hRS⟩
  · intro t ht
    obtain ⟨R,S,hR,hS,hRS⟩ := hRect t t
      (ht.trans (min_le_left _ _)) (ht.trans (min_le_right _ _))
    have hD := directionMeasures_add μ₁ μ₂ μW d e hd he
    have hDG := congrArg Prod.fst hD
    have hDK := congrArg Prod.snd hD
    dsimp only [LawCoveredPeanoSourceRepair.directionMeasures,Prod.fst_add,Prod.snd_add] at hDG hDK
    refine ⟨R,S,?_,?_,hRS⟩
    · simp only [Prod.fst_add]
      rw [hDG,smul_add,← add_assoc]; exact hR
    · simp only [Prod.snd_add]
      rw [hDK,smul_add,← add_assoc]; exact hS

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

/-- Under [the complete common-version representation](hyp:hOwner), [anchor model membership](hyp:hMember), [training and target density representations](hyp:hp,hq), and [raw-version agreement with the nuisance classes](hyp:hVersion), take [a measurable sign multiplier](hyp:hψm,hSign) with [a measurable positive region](hyp:hS), [a feasible modulated actual-law rectangle](hyp:hBumped), and [an existing L2 mixed second-difference limit](hyp:hLimit). Then [the sign-modulated direction pair has the same actual-law L2 mixed second-difference limit](goal). -/
lemma owner_second_difference_transport
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g))
    (request : LawPairRequest μ₁ μ₂ μW model P Q)
    (ψ : Z₁ → ℝ) (hψm : Measurable ψ) (hSign : ∀ x, ψ x = 1 ∨ ψ x = -1)
    (hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1})
    (hBumped : SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ)
    (v : Lp ℝ 2 (μ₁.prod μ₂))
    (hLimit : LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e) v) :
    LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) v := by
  have hsquare (x : Z₁) : ψ x ^ 2 = 1 := by rcases hSign x with h|h <;> simp [h]
  have hbd := boundedRawPair_sign μ₁ μ₂ μW request.d request.bounded_d ψ hψm hsquare
  have hbe := boundedRawPair_sign μ₁ μ₂ μW request.e request.bounded_e ψ hψm hsquare
  have hde := boundedRawPair_add _ _ request.d request.e request.bounded_d request.bounded_e
  have hOriginal := rectangle_segments μ₁ μ₂ μW model P Q request.d request.e
    request.bounded_d request.bounded_e request.a request.b request.positive_a
    request.positive_b request.rectangle
  obtain ⟨r,hr,hRect⟩ := hBumped
  have hModified := rectangle_segments μ₁ μ₂ μW model P Q
    (modulateRaw ψ request.d) (modulateRaw ψ request.e) hbd hbe r r hr hr hRect
  have hdCurve := owner_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request.d
    request.bounded_d ⟨request.a,request.positive_a,hOriginal.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.1⟩
  have heCurve := owner_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request.e
    request.bounded_e ⟨request.b,request.positive_b,hOriginal.2.1⟩ ψ hψm hSign hS
    ⟨r,hr,hModified.2.1⟩
  have hsumSegment : ∃ b : ℝ, 0 < b ∧ LawSegment μ₁ μ₂ μW model P Q
      (modulateRaw ψ (request.d+request.e)) b := by
    refine ⟨min r r,lt_min hr hr,?_⟩
    rw [modulateRaw_add]
    exact hModified.2.2
  have hsumCurve := owner_sign_curve_eventually_eq μ₁ μ₂ μW M model ps qs γClass ηClass
    Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion (request.d+request.e)
    hde ⟨min request.a request.b,lt_min request.positive_a request.positive_b,hOriginal.2.2⟩
    ψ hψm hSign hS hsumSegment
  have hNorm : Tendsto (mixedQ (μ₁.prod μ₂) (C P Q)
      (rawCurve μ₁ μ₂ μW C P Q (request.d+request.e))
      (rawCurve μ₁ μ₂ μW C P Q request.d)
      (rawCurve μ₁ μ₂ μW C P Q request.e)) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    unfold mixedQ rawCurve
    simpa only [LawSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
      mixedQ,rawCurve,Prod.fst_add,Prod.snd_add,
      withDensityᵥ_add request.bounded_d.1.2.1 request.bounded_e.1.2.1,
      withDensityᵥ_add request.bounded_d.2.2.1 request.bounded_e.2.2.1] using hLimit
  have hResult := spliced_second_limit (μ₁.prod μ₂) _ hS (C P Q) v
    _ _ _ _ _ _ hsumCurve hdCurve heCurve hNorm
  unfold mixedQ rawCurve at hResult
  simpa only [LawSecondDifferenceLimit,LawCoveredPeanoSourceRepair.directionMeasures,
    mixedQ,rawCurve,modulateRaw_add,Prod.fst_add,Prod.snd_add,
    withDensityᵥ_add hbd.1.2.1 hbe.1.2.1,
    withDensityᵥ_add hbd.2.2.1 hbe.2.2.1] using hResult

/-- For [compatible training and target density functions](hyp:p0,q0), [an admitted raw-direction set](hyp:S), [an admitted direction-pair relation](hyp:R), and [a raw slice evaluator](hyp:Γ0), [the compatible scalar expansion condition](goal) requires linear and quadratic Peano coefficients at every covariate along these affine-density paths, with the anchor and domains fixed before the covariate is evaluated. -/
def CompatibleScalarPeano
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → Prop)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
    ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
      ScalarPeanoCoefficients S R
        (fun d t => rawEta Γ0 (Definitions.affineDensity p0 d.1 t)
          (Definitions.affineDensity q0 d.2 t) z) (rawEta Γ0 p0 q0 z) A B


/-- For [compatible training and target density functions](hyp:p0,q0), [an admitted raw-direction set](hyp:S), [an admitted direction-pair relation](hyp:R), and [a raw slice evaluator](hyp:Γ0), [the operator-compatible scalar expansion condition](goal) requires Peano coefficients at each covariate that agree on admitted arguments with common linear and bilinear raw-direction operators. -/
def ScalarPeanoOperatorsOnDomains
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → Prop)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∀ z : Z₁ × Z₂, ∃ A : RawDirection (Z₁ × Z₂) W → ℝ,
    ∃ B : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → ℝ,
      ScalarPeanoCoefficients S R
        (fun d t => rawEta Γ0 (Definitions.affineDensity p0 d.1 t)
          (Definitions.affineDensity q0 d.2 t) z) (rawEta Γ0 p0 q0 z) A B ∧
      CommonDerivativeOperatorsOn S R A B

omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- [The operator-complete scalar expansion](hyp:h) supplies [the previous
selected-domain scalar profile](goal). -/
lemma CompatibleScalarPeanoWithOperators.to_legacy
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (S : Set (RawDirection (Z₁ × Z₂) W))
    (R : RawDirection (Z₁ × Z₂) W → RawDirection (Z₁ × Z₂) W → Prop)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (h : ScalarPeanoOperatorsOnDomains p0 q0 S R Γ0) :
    CompatibleScalarPeano p0 q0 S R Γ0 := by
  intro z
  obtain ⟨A,B,hPeano,_hOperators⟩ := h z
  exact ⟨A,B,hPeano⟩

/-- For [the two covariate reference measures](hyp:μ₁,μ₂), [the outcome reference measure](hyp:μW), [a model of training and target law pairs](hyp:model), [baseline training and target laws](hyp:P,Q), [their chosen density functions](hyp:p0,q0), and [a scalar slice evaluator](hyp:Γ0), [the operator-compatible scalar Peano condition](goal) requires pointwise Peano coefficients agreeing with common linear and bilinear direction operators on every bounded feasible direction and every feasible rectangle. -/
-- @node: ass:pin-101
def CompatibleScalarPeanoWithOperators
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ScalarPeanoOperatorsOnDomains p0 q0
    {d | BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d ∧
      ∃ a : ℝ, 0 < a ∧ RawCommonVersionsProposal.LawSegment μ₁ μ₂ μW model P Q d a}
    (fun d e => ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      RawCommonVersionsProposal.LawRectangle μ₁ μ₂ μW model P Q d e a b) Γ0

/-- For [the actual law-indexed L2 nuisance map](hyp:C), [second-order law data](goal) consist of linear first coefficients, separately linear symmetric second coefficients on feasible pairs, actual first path derivatives, and mixed second-difference limits realizing those second coefficients for every admitted law-pair request. -/
structure ActualLawSecondOrderData
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) where
  first : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → Lp ℝ 2 (μ₁.prod μ₂)
  second : SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) →
    SignedDirection (Z₁ := Z₁) (Z₂ := Z₂) (W := W) → Lp ℝ 2 (μ₁.prod μ₂)
  first_linear : LinearOnDomain (FeasibleLawDirections μ₁ μ₂ μW model P Q) first
  second_linear_right : ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    LinearOnDomain {E | E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E} (second D)
  second_linear_left : ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    LinearOnDomain {D | D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E} (fun D => second D E)
  symmetric : ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    ∀ E ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
      FeasibleLawPairs μ₁ μ₂ μW model P Q D E → second D E = second E D
  first_limit : ∀ D ∈ FeasibleLawDirections μ₁ μ₂ μW model P Q,
    HasDerivAt (fun t => C (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)) (first D) 0
  second_limit : ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
    LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
      (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e)
      (second (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
        (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e))

/-- For [a law-indexed L2 nuisance map](hyp:C), [a positive number of cell pairs](hyp:m,hm), and [cells](hyp:cells) with [a paired measurable partition](hyp:hcells), [direct second-order transport](goal) requires every original actual-law L2 mixed second-difference limit to remain the same under feasible paired-sign modulation, with the square-sign representative identity almost everywhere. -/
def DirectSecondLawBumpTransport
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) : Prop :=
  ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
    ∀ v : Lp ℝ 2 (μ₁.prod μ₂),
      LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
        (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
        (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e) v →
      ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
        SourceBk4Natural μ₁ μ₂ μW model P Q request.d (some request.e) ψ →
        LawSecondDifferenceLimit μ₁ μ₂ μW C P Q
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.d))
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (modulateRaw ψ request.e)) v ∧
        (v : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 ^ 2 * v z)

/-- Under [the complete common-version representation](hyp:hOwner), [anchor model membership](hyp:hMember), [training and target density representations](hyp:hp,hq), [a positive number of cell pairs](hyp:hm), and [a paired measurable partition](hyp:hcells), [the auxiliary nuisance and training-only regression both satisfy direct actual-law L2 mixed second-difference transport under feasible paired-sign modulation](goal). -/
lemma owner_statistical_second_bump_transport
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) m hm cells hcells := by
  have hGeneral (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
      (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
      (hVersion : ∀ R S f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (C R S) (rawAlpha Γ0 f g)) :
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells := by
    intro request v hLimit signs
    dsimp only
    intro hBumped
    let ψ := Definitions.GeneralPairedBump m hm cells hcells signs
    have hψ : Measurable ψ := PairedBumpComponents.bump_measurable hm cells hcells signs
    have hsquare (x : Z₁) : ψ x ^ 2 = 1 :=
      PairedBumpComponents.bump_square_one hm cells hcells signs x
    have hSign (x : Z₁) : ψ x = 1 ∨ ψ x = -1 := sq_eq_one_iff.mp (hsquare x)
    have hS : MeasurableSet {z : Z₁ × Z₂ | ψ z.1 = 1} :=
      measurableSet_eq_fun (hψ.comp measurable_fst) measurable_const
    refine ⟨owner_second_difference_transport μ₁ μ₂ μW M model ps qs γClass ηClass
      Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq C Γ0 hVersion request ψ
      hψ hSign hS hBumped v hLimit,?_⟩
    exact Filter.Eventually.of_forall (fun z => by
      change v z = ψ z.1 ^ 2 * v z
      rw [hsquare z.1,one_mul])
  constructor
  · exact hGeneral ηClass Γ (fun R S f g hAd => (hOwner.1.raw R S f g hAd).2.1)
  · exact hGeneral (fun R _S => γClass R) (fun x f (_g : Z₂ → ℝ) => valueγ x f)
      (fun R S f g hAd => (hOwner.1.raw R S f g hAd).1)

/-- Given [actual first and second statistical coefficient data](hyp:hData), [a positive number of cell pairs](hyp:hm), [a paired measurable partition](hyp:hcells), and [direct transport of actual-law L2 mixed second-difference limits](hyp:hDirect), [the nuisance satisfies the second-order law transport condition using its statistical coefficient maps](goal). -/
lemma second_order_data_transport
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hData : Nonempty (ActualLawSecondOrderData μ₁ μ₂ μW model P Q C))
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells)
    (hDirect : DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells) :
    SecondLawBumpTransport μ₁ μ₂ μW model P Q C m hm cells hcells := by
  obtain ⟨data⟩ := hData
  intro request signs
  dsimp only
  intro hBumped
  let v := data.second (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.d)
    (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW request.e)
  have hOriginal := data.second_limit request
  have hModified := hDirect request v hOriginal signs hBumped
  exact ⟨v,v,hOriginal,hModified.1,hModified.2⟩

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- compatibleScalarPeano_canonical in AlignmentV2SupportComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- [The compatible scalar Peano condition on the complete canonical direction and pair domains is exactly the full feasible scalar Peano condition at the anchor](goal). -/
lemma compatibleScalarPeano_canonical :
    CompatibleScalarPeano p q (CanonicalDirections μ₁ μ₂ μW M model P Q p q)
      (CanonicalPairs μ₁ μ₂ μW M model P Q p q) Γ ↔
      FeasiblePeanoAtAnchor μ₁ μ₂ μW M model P Q p q Γ := Iff.rfl

/-- For [a real coordinate space](hyp:E), [a raw slice evaluator](hyp:Γ0), [law-indexed L2 nuisance classes](hyp:C) with [their actual first and second coefficient data](hyp:data), [compatible density functions](hyp:p0,q0), and [a map from coordinates to raw directions](hyp:L), [the selected-coordinate condition](goal) requires scalar Peano expansions on that whole coordinate family whose first and second coefficients agree almost everywhere with the statistical coefficients of the corresponding signed law directions. -/
def SelectedCoordinateScalarStatisticalData
    (E : Type*) [AddCommGroup E] [Module ℝ E]
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (data : ActualLawSecondOrderData μ₁ μ₂ μW model P Q C)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (L : E → RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ A : (Z₁ × Z₂) → E → ℝ,
    ∃ B : (Z₁ × Z₂) → E → E → ℝ,
      (∀ z : Z₁ × Z₂, ScalarPeanoCoefficients Set.univ (fun _ _ => True)
        (fun c t => rawEta Γ0 (Definitions.affineDensity p0 (L c).1 t)
          (Definitions.affineDensity q0 (L c).2 t) z)
        (rawEta Γ0 p0 q0 z) (A z) (B z)) ∧
      (∀ c : E, (fun z => A z c) =ᵐ[μ₁.prod μ₂]
        (data.first (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L c)) :
          Z₁ × Z₂ → ℝ)) ∧
      (∀ c d : E, (fun z => B z c d) =ᵐ[μ₁.prod μ₂]
        (data.second (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L c))
          (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW (L d)) :
          Z₁ × Z₂ → ℝ))

/-- For [a raw slice evaluator](hyp:Γ0), [law-indexed nuisance classes](hyp:C) with [actual first and second statistical coefficients](hyp:data), [compatible density functions](hyp:p0,q0), and [two selected raw directions](hyp:u,v), [the frame condition](goal) requires compatible scalar expansions and statistical coefficient identities on their full real two-coordinate plane. -/
def FrameScalarStatisticalData
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (data : ActualLawSecondOrderData μ₁ μ₂ μW model P Q C)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)
    (u v : RawDirection (Z₁ × Z₂) W) : Prop :=
  SelectedCoordinateScalarStatisticalData μ₁ μ₂ μW model P Q (ℝ × ℝ) Γ0 C data p0 q0
    (fun c => c.1 • u + c.2 • v)

/-- For [a raw slice evaluator](hyp:Γ0), [law-indexed nuisance classes](hyp:C), and [actual statistical derivative and second-difference data](hyp:data), [the full single-path condition](goal) chooses one compatible density-and-direction presentation for each bounded feasible original path, before its times or optional bounded modulation vary; that presentation covers the full intervals and carries scalar expansions with the same statistical coefficients on its real coordinate line. -/
def FullSinglePathScalarStatisticalData
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (data : ActualLawSecondOrderData μ₁ μ₂ μW model P Q C) : Prop :=
  ∀ (d : RawDirection (Z₁ × Z₂) W) (a : ℝ) (rmod : Option ℝ),
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d → 0 < a →
    LawSegment μ₁ μ₂ μW model P Q d a →
    (∀ r : ℝ, rmod = some r → 0 < r ∧ ModulationAtRadius μ₁ μ₂ μW model P Q d r) →
    ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ,
    ∃ u : RawDirection (Z₁ × Z₂) W,
      p0 =ᵐ[((μ₁.prod μ₂).prod μW)] p ∧ q0 =ᵐ[μ₁.prod μ₂] q ∧
      u.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ u.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
      (∀ t : ℝ, |t| ≤ a → Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
        (Definitions.affineDensity p0 u.1 t) (Definitions.affineDensity q0 u.2 t)) ∧
      (∀ r : ℝ, rmod = some r →
        BumpPresentationComponents.Full.IsCompatibleBumpPresentation
          μ₁ μ₂ μW M model P Q p q d r p0 q0 u) ∧
      SelectedCoordinateScalarStatisticalData μ₁ μ₂ μW model P Q ℝ Γ0 C data p0 q0
        (fun c => c • u)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- full_single_path_data_preserves_stated_intervals in AlignmentV2SupportComponents;
-- retain the existing proof/interface under the explicit old-proof preservation
-- instruction, without asserting current reachability.
/-- For [full single-path scalar data](hyp:hFull) and [one feasible original path
with its stated positive modulation radius](hyp:hd,ha,hSegment,hr,hMod), [the same
witnesses satisfy exactly the existing joint original/modulation certificate on
the full original interval and every guarded modulation interval](goal). -/
lemma full_single_path_data_preserves_stated_intervals
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (data : ActualLawSecondOrderData μ₁ μ₂ μW model P Q C)
    (hFull : FullSinglePathScalarStatisticalData μ₁ μ₂ μW M model P Q p q Γ0 C data)
    (d : RawDirection (Z₁ × Z₂) W) (a r : ℝ)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (ha : 0 < a) (hSegment : LawSegment μ₁ μ₂ μW model P Q d a)
    (hr : 0 < r) (hMod : ModulationAtRadius μ₁ μ₂ μW model P Q d r) :
    JointOriginalModulationPresentation μ₁ μ₂ μW M model P Q p q d a r := by
  obtain ⟨p0,q0,u,_hp0,_hq0,_huG,_huK,hOrig,hCompatible,_hScalar⟩ :=
    hFull d a (some r) hd ha hSegment (by
      intro b hb
      cases Option.some.inj hb
      exact ⟨hr,hMod⟩)
  exact ⟨p0,q0,u,hCompatible r rfl,hOrig⟩

/-- For [the fixed slice map and actual nuisance class](hyp:Γ0,C), [statistical
second-order data is linked to scalar expansions on the same full single-path
and stated modulation families, and on the selected real-coordinate families of local compatible pair frames](goal).
Single-path witnesses are fixed before multipliers and times; each direction's
coefficient identification is almost everywhere. No full raw pair rectangle or
simultaneous independent two-axis modulation lift is required. -/
def SourceBumpedSliceSecondDerivativeActual
    (Γ0 : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  ∃ data : ActualLawSecondOrderData μ₁ μ₂ μW model P Q C,
    CommonDerivativeOperatorsOn
      (LawCoveredPeanoSourceRepair.FeasibleLawDirections μ₁ μ₂ μW model P Q)
      (LawCoveredPeanoSourceRepair.FeasibleLawPairs μ₁ μ₂ μW model P Q)
      data.first data.second ∧
    FullSinglePathScalarStatisticalData μ₁ μ₂ μW M model P Q p q Γ0 C data ∧
    ∃ frames : FrameFamily μ₁ μ₂ μW M model P Q p q,
      ∀ request : LawPairRequest μ₁ μ₂ μW model P Q,
        let F := frames request
        FrameScalarStatisticalData μ₁ μ₂ μW model P Q Γ0 C data F.p0 F.q0 F.u F.v

-- keep: Currently unused saved-checkpoint/API compatibility endpoint
-- source_second_subcase_conclusions in AlignmentV2SupportComponents; retain the
-- existing proof/interface under the explicit old-proof preservation instruction,
-- without asserting current reachability.
/-- Under [the complete common-version representation](hyp:hOwner), [anchor model membership](hyp:hMember), [training and target density representations](hyp:hp,hq), [a positive number of cell pairs](hyp:hm), and [a paired measurable partition](hyp:hcells), [the actual scalar-and-statistical second-order subcase implies the second-order law transport conclusions for the auxiliary nuisance and the training-only regression](goal). -/
lemma source_second_subcase_conclusions
    (hOwner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (hMember : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) :
    (SourceBumpedSliceSecondDerivativeActual μ₁ μ₂ μW M model P Q p q Γ ηClass →
      SecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) ∧
    (SourceBumpedSliceSecondDerivativeActual μ₁ μ₂ μW M model P Q p q
      (fun x f (_g : Z₂ → ℝ) => valueγ x f) (fun R _S => γClass R) →
      SecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells) := by
  have hDirect := owner_statistical_second_bump_transport μ₁ μ₂ μW M model ps qs
    γClass ηClass Γγ Γη valueγ Γ P Q p q hOwner hMember hp hq m hm cells hcells
  constructor
  · intro hData
    exact second_order_data_transport μ₁ μ₂ μW model P Q ηClass
      (hData.elim (fun data _ => ⟨data⟩)) m hm cells hcells hDirect.1
  · intro hData
    exact second_order_data_transport μ₁ μ₂ μW model P Q (fun R _S => γClass R)
      (hData.elim (fun data _ => ⟨data⟩)) m hm cells hcells hDirect.2

end Papers.GeneralFunctional.DirectLawL2Transport










namespace Papers.GeneralFunctional.LawCoveredPeanoSourceRepair
open DirectLawL2Transport
open SupportScopeFollowup SourcePeanoRepair SourcePeanoFollowup
open BumpedSlicePublicScopeReviewProposal NormedBumpedSliceScopeReviewProposal RawCommonVersionsProposal
section CoveredPublic
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
    ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γη : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (Γ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) (r : ℝ)
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)

-- Saved legacy API; its statement and proof remain available for interface comparison.
/-- Assume [a convex integrable slice class](hyp:h_sliceClass), [conditional slice dependence](hyp:h_slice), [the auxiliary's almost-everywhere slice-local representation](hyp:h_dependence), [the complete common-version representation](hyp:h_owner), [training and target direction-norm laws](hyp:h_normG,h_normK), and [their bounded-modulation inequalities](hyp:h_modG,h_modK). Given [anchor model membership](hyp:hMember), [training and target density representations](hyp:hp,hq), [two bounded raw direction pairs](hyp:hd,he), [a feasible original perturbation](hyp:hPerturbation), [positive axis radii](hyp:ha,hb), [an actual-law rectangle](hyp:hLaw), [a positive number of cell pairs](hyp:hm), and [a paired measurable partition](hyp:hcells), [one compatible pair frame gives the scalar feasible-bump conclusions, both statistical invariance implications, first-derivative transport and direct L2 second-difference transport for the auxiliary and regression; when the slice evaluator ignores its target-density input, the conclusion also gives that almost-everywhere independence and the same transports](goal). -/
-- keep: Legacy direct-L2 bump interface retained for checkpoint/API compatibility;
-- the linked-arity source theorem is registered separately.
lemma SourceBumpedSliceDirectL2
    (h_sliceClass : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model
      γClass ηClass Γγ Γη valueγ Γ)
    (h_dependence : AEScopeSourcePredicatesDraft.SourceBumpedSliceDependenceAE
      μ₁ μ₂ μW M model ηClass Γ)
    (h_owner : SourceOwnerComplete μ₁ μ₂ μW M model γClass ηClass Γγ Γη valueγ Γ ps qs)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_modG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_modK : BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hMember : (P,Q)∈model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P p)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q q)
    (d e : RawDirection (Z₁ × Z₂) W)
    (hd : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d)
    (he : BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) e)
    (hPerturbation : Assumptions.BumpedSlicePerturbation
      ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model P Q d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hLaw : LawRectangle μ₁ μ₂ μW model P Q d e a b)
    (m : ℕ) (hm : 0 < m) (cells : Fin m × Bool → Set Z₁)
    (hcells : Definitions.IsPairedPartition cells) (ct : ℝ) :
    (∃ F : NaturalCompatiblePairFrame μ₁ μ₂ μW M model P Q p q d e,
      LegacyBumpedSliceConclusion
        (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
        (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
        (valueγ := valueγ) (Γ := Γ) (normG := normG) (normK := normK)
        (phat := F.p0) (qhat := F.q0) (r := r) (P := P) (Q := Q) (p := F.p0) (q := F.q0)
        F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0 Γ F.u F.v m hm cells hcells ct ∧
      FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
        (fun z f (_g : Z₂ → ℝ) => valueγ z f) F.u F.v m hm cells hcells ct ∧
      (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
        FeasibleBumpedSliceCarrier μ₁ μ₂ μW M model P Q F.p0 F.q0
          (fun z f (_g : Z₂ → ℝ) => Γ z f (fun _ => 0)) F.u F.v m hm cells hcells ct) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d none ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u none ψ) ∧
      (∀ ψ : Z₁ → ℝ, SourceBk4Natural μ₁ μ₂ μW model P Q d (some e) ψ ↔
        SourceBk4Natural μ₁ μ₂ μW model P Q F.u (some F.v) ψ)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q ηClass d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        ηClass d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    (StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q (fun R _S => γClass R) d ct →
      ∀ signs : Fin m → Bool, AdmittedStatisticalBumpInvariance μ₁ μ₂ μW model P Q
        (fun R _S => γClass R) d ct (Definitions.GeneralPairedBump m hm cells hcells signs)) ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    FirstLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      FirstLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells ∧
    DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q (fun R _S => γClass R) m hm cells hcells ∧
    (AEScopeSourcePredicatesDraft.CanonicalPin67AE μ₂ M Γ →
      (∀ x f g, f ∈ M → Integrable g μ₂ →
        Γ x f (fun _ => 0) =ᵐ[μ₂] Γ x f g) ∧
      DirectSecondLawBumpTransport μ₁ μ₂ μW model P Q ηClass m hm cells hcells) := by
  have hOld := SourceBumpedSliceLawCovered
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (model := model)
    (ps := ps) (qs := qs) (γClass := γClass) (ηClass := ηClass)
    (Γγ := Γγ) (Γη := Γη) (valueγ := valueγ) (Γ := Γ)
    (normG := normG) (normK := normK) (r := r) (P := P) (Q := Q) (p := p) (q := q)
    h_sliceClass h_slice h_dependence h_owner h_normG h_normK h_modG h_modK
    hMember hp hq d e hd he hPerturbation a b ha hb hLaw m hm cells hcells ct
  obtain ⟨hFrame,_hCovered,hInv,hInvγ,_hTrain,_hQFree,hFirst,hFirstγ,hQFirst,
    _hSecond,_hSecondγ,_hQSecond⟩ := hOld
  have hSecond := DirectLawL2Transport.owner_statistical_second_bump_transport
    μ₁ μ₂ μW M model ps qs γClass ηClass Γγ Γη valueγ Γ P Q p q
    h_owner hMember hp hq m hm cells hcells
  refine ⟨hFrame,hInv,hInvγ,hFirst,hFirstγ,hQFirst,hSecond.1,hSecond.2,?_⟩
  intro hPin
  exact ⟨(hQFirst hPin).1,hSecond.1⟩

end CoveredPublic
end Papers.GeneralFunctional.LawCoveredPeanoSourceRepair




-- Actual-law source interfaces and target-density binding.
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical



namespace Papers.GeneralFunctional.LateActualFirstInvariantQ
open RawCommonVersionsProposal SupportScopeFollowup
open LawCoveredPeanoSourceRepair

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Relative to [the product reference measures](hyp:μ₁,μ₂,μW), [the law-pair model](hyp:model), [the anchor laws](hyp:P,Q), and [the two direction-size functions](hyp:normG,normK), [the finite feasible joint directions](goal) are signed increments admitting raw density components that [are measurable, integrable and finite in combined direction size](step:1), [represent those same signed increments](step:2), and [give actual model laws on a positive two-sided time interval](step:3).
-/
def FiniteActualLawDirections
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞) :
    Set (LawCoveredPeanoSourceRepair.SignedDirection
      (Z₁ := Z₁) (Z₂ := Z₂) (W := W)) :=
  {D | ∃ d : RawDirection (Z₁ × Z₂) W,
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d ∧
    LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d = D ∧
    ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a}

/-- For [the training and target direction-size functions](hyp:normG,normK), [the norm axioms and domination of density essential bounds](hyp:hG,hK) imply that [a measurable, integrable raw joint direction of finite combined size](hyp:hd) [has measurable, integrable and essentially bounded components](goal).
-/
lemma finite_raw_direction_bounded
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    BoundedRawPair ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) d := by
  have hSum := hd.2.2.2.2
  have hGfin : normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) < ⊤ :=
    lt_of_le_of_lt (le_add_of_nonneg_right zero_le) hSum
  have hKfin : normK ((μ₁.prod μ₂).withDensityᵥ d.2) < ⊤ :=
    lt_of_le_of_lt (le_add_of_nonneg_left zero_le) hSum
  exact ⟨⟨hd.1,hd.2.1,(hG.2.2.2.2 d.1 hd.2.1).trans_lt hGfin⟩,
    ⟨hd.2.2.1,hd.2.2.2.1,(hK.2.2.2.2 d.2 hd.2.2.2.1).trans_lt hKfin⟩⟩

-- keep: Currently unused compatibility/support certificate. Retain the proved
-- equivalence identifying the finite actual direction domain with bounded feasibility
-- plus finite norm; it documents compatibility of the old raw domain and new finite-
-- domain interface.
/-- For [the training and target direction-size functions](hyp:normG,normK), [the norm axioms, including domination of density essential bounds](hyp:hG,hK), imply that [a signed joint increment has a finite-size raw representation and a positive actual-law segment if and only if it has a bounded feasible raw representation and finite combined signed-measure size](goal).
-/
lemma finite_actual_iff_bounded_feasible_and_finite
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (D : LawCoveredPeanoSourceRepair.SignedDirection
      (Z₁ := Z₁) (Z₂ := Z₂) (W := W)) :
    D ∈ FiniteActualLawDirections μ₁ μ₂ μW model P Q normG normK ↔
      D ∈ LawCoveredPeanoSourceRepair.FeasibleLawDirections μ₁ μ₂ μW model P Q ∧
      normG D.1 + normK D.2 < ⊤ := by
  constructor
  · rintro ⟨d,hd,hD,a,ha,hSegment⟩
    refine ⟨⟨d,finite_raw_direction_bounded μ₁ μ₂ μW normG normK hG hK d hd,
      hD,a,ha,hSegment⟩,?_⟩
    rw [← hD]
    exact hd.2.2.2.2
  · rintro ⟨⟨d,hd,hD,a,ha,hSegment⟩,hFinite⟩
    refine ⟨d,⟨hd.1.1,hd.1.2.1,hd.2.1,hd.2.2.1,?_⟩,hD,a,ha,hSegment⟩
    change normG (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d).1 +
      normK (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d).2 < ⊤
    rw [hD]
    exact hFinite


/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the prescribed law model](hyp:model), [the anchor law pair](hyp:P,Q), [the direction-size functions](hyp:normG,normK), and [the law-indexed nuisance classes](hyp:C), [statistical first differentiability](goal) means that one linear map into the covariate reference L² space gives the derivative at zero of every finite-size feasible joint law path. The domain is defined through actual probability laws and density representations.
-/
def ActualLawFirstDifferentiability
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  ∃ L : (LawCoveredPeanoSourceRepair.SignedDirection
      (Z₁ := Z₁) (Z₂ := Z₂) (W := W)) →ₗ[ℝ] Lp ℝ 2 (μ₁.prod μ₂),
    ∀ D ∈ FiniteActualLawDirections μ₁ μ₂ μW model P Q normG normK,
      HasDerivAt (fun t => C (signedPathLaw P D.1 t) (signedPathLaw Q D.2 t)) (L D) 0

-- keep: Currently unused compatibility/support certificate. Retain the finite actual
-- segment-to-raw first-derivative transport endpoint; its proof records that raw
-- admissibility is not an additional premise for that transport.
/-- With [the training and target direction-size functions](hyp:normG,normK), if [the actual nuisance law paths have a common linear first derivative on the full finite-size feasible domain](hyp:hFirst), [the raw joint direction is measurable, integrable and finite in size](hyp:hd), and [a positive two-sided interval consists of actual model laws along that direction](hyp:hSegment), then [its simultaneous training-and-target law curve has an L² derivative at zero](goal).
-/
lemma actual_first_derivative_on_raw_segment
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂))
    (hFirst : ActualLawFirstDifferentiability μ₁ μ₂ μW model P Q normG normK C)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hSegment : ∃ a : ℝ, 0 < a ∧ LawSegment μ₁ μ₂ μW model P Q d a) :
    ∃ v : Lp ℝ 2 (μ₁.prod μ₂),
      HasDerivAt (fun t => C
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0 := by
  obtain ⟨L,hL⟩ := hFirst
  exact ⟨L (LawCoveredPeanoSourceRepair.directionMeasures μ₁ μ₂ μW d),
    hL _ ⟨d,hd,rfl,hSegment⟩⟩


/-- For [the product reference measures](hyp:μ₁,μ₂,μW), [the law-pair model](hyp:model), [the anchor laws](hyp:P,Q), [the law-indexed regression classes](hyp:γClass), [the original joint direction](hyp:d), and [the complete time cap](hyp:ct), [actual regression invariance](goal) requires actual model laws and equality with the anchor regression class at every time satisfying $|t|\le c_t$. The joint target direction is retained in the probability-law path.
-/
def ActualTargetInvariantSubcase
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  StatisticalInvariantOnClosedInterval μ₁ μ₂ μW model P Q
    (fun R _S => γClass R) d ct

/-- If [the original joint path consists of actual model laws and retains the anchor regression class throughout the complete closed time interval](hyp:hInv), then [the regression class along its signed training-law curve equals the anchor class at every time in that same interval](goal).
-/
lemma actual_target_invariant_class
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (hInv : ActualTargetInvariantSubcase μ₁ μ₂ μW model P Q γClass d ct) :
    ∀ t : ℝ, |t| ≤ ct →
      γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) =
        γClass P := by
  have hClass :=
    (statisticalInvariant_iff_segment_and_class μ₁ μ₂ μW model P Q
      (fun R _S => γClass R) d ct).mp hInv
  exact hClass.2

-- keep: Currently unused compatibility/support certificate. Retain the selected-
-- family class-invariance to timewise-AE bridge, including its explicit absence of
-- uniform-in-time or arbitrary-raw closure; it preserves the earlier profile
-- interface.
/-- If [the original actual-law path retains the anchor regression class throughout the full time interval](hyp:hInv), [each selected raw path output represents the corresponding actual regression class at that time](hyp:hVersion), and [the selected raw anchor output represents the anchor class](hyp:hAnchor), then [the raw regression output equals the raw anchor output almost everywhere at each time in the same closed interval](goal). The exceptional set may depend on time.
-/
lemma actual_target_invariant_to_selected_raw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (hInv : ActualTargetInvariantSubcase μ₁ μ₂ μW model P Q γClass d ct)
    (p0 : (Z₁ × Z₂) × W → ℝ) (g0 : (Z₁ × Z₂) × W → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (hVersion : ∀ t : ℝ, |t| ≤ ct →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
        (Definitions.selectedGamma valueγ (Definitions.affineDensity p0 g0 t)))
    (hAnchor : Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
      (Definitions.selectedGamma valueγ p0)) :
    AEScopeSourcePredicatesDraft.TargetInvariantSubcaseAE (μ₁.prod μ₂) p0 ct valueγ g0 := by
  intro t ht
  have hEq := actual_target_invariant_class μ₁ μ₂ μW model P Q γClass d ct hInv t ht
  have hPath : Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass P)
      (Definitions.selectedGamma valueγ (Definitions.affineDensity p0 g0 t)) := by
    rw [← hEq]
    exact hVersion t ht
  exact selectedVersions_ae_eq (γClass P) _ _ hPath hAnchor

/-- For [the covariate reference measure](hyp:μZ), [the target probability law](hyp:Q), and [a candidate covariate density](hyp:q), [target-density representation](goal) means that the density is measurable, is nonnegative almost everywhere, and weights that reference measure to exactly the target law.
@realizes q(target density dQ/dμZ, modulo the admitted density-version convention)
-/
def TargetDensityRepresentation
    (μZ : Measure (Z₁ × Z₂)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (q : Z₁ × Z₂ → ℝ) : Prop :=
  RepresentsDensity μZ Q q

-- keep: Currently unused compatibility/support certificate. Retain the definitional
-- equivalence between the target-density source reading and RepresentsDensity as an
-- explicit interface certificate for the same law, reference and density.
/-- For [a candidate covariate density](hyp:q), [the target probability law](hyp:Q), and [the fixed reference measure](hyp:μZ), [the target-density representation property is equivalent to measurability, almost-everywhere nonnegativity, and equality of the weighted reference measure with that same law](goal).
-/
lemma target_density_representation_iff
    (μZ : Measure (Z₁ × Z₂)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (q : Z₁ × Z₂ → ℝ) :
    TargetDensityRepresentation μZ Q q ↔ RepresentsDensity μZ Q q := Iff.rfl

-- keep: Currently unused compatibility/support certificate. Retain the exact
-- unnormalized target-section formula tied to the same represented
-- law/reference/density; it preserves the source-slice convention without asserting a
-- new proof caller.
omit [MeasurableSpace W] in
/-- Given [a representation of the target probability law by the target density](hyp:hq), [that representation is retained and the target component of its slice at the chosen first-coordinate value is exactly $z_2\mapsto q(z_1,z_2)$](goal).
-/
lemma target_density_slices
    (μZ : Measure (Z₁ × Z₂)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (q : Z₁ × Z₂ → ℝ) (hq : TargetDensityRepresentation μZ Q q)
    (p : (Z₁ × Z₂) × W → ℝ) (z₁ : Z₁) :
    TargetDensityRepresentation μZ Q q ∧
      (Definitions.ConditionalDensitySlices p q z₁).2 = (fun z₂ => q (z₁,z₂)) :=
  ⟨hq,rfl⟩

end Papers.GeneralFunctional.LateActualFirstInvariantQ



section LateF4NormalizationGeometry
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.LateF4ChoiceRepair
open RawCommonVersionsProposal

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

-- keep: Currently unused source-support certificate: retain the proved conversion
-- from an actual two-step rectangle to its two feasible axis segments, which explains
-- the source four-direction constructor inputs; no current proof caller is asserted.
/-- For [reference measures, actual model and anchors](hyp:μ₁,μ₂,μW,model,P,Q),
[two original directions and their time caps](hyp:d,e,a,b), assume
[nonnegative caps](hyp:ha,hb) and [an actual law rectangle](hyp:hRectangle).
[Each coordinate axis is an actual law segment on its original cap](goal).
Applying this to the two supplied source rectangles covers the four source directions. -/
lemma law_rectangle_axis_segments
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRectangle : LawRectangle μ₁ μ₂ μW model P Q d e a b) :
    LawSegment μ₁ μ₂ μW model P Q d a ∧ LawSegment μ₁ μ₂ μW model P Q e b := by
  constructor
  · intro t ht
    obtain ⟨R,S,hR,hS,hMem⟩ := hRectangle t 0 ht (by simpa using hb)
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hMem⟩
  · intro t ht
    obtain ⟨R,S,hR,hS,hMem⟩ := hRectangle 0 t (by simpa using ha) ht
    exact ⟨R,S,by simpa only [zero_smul,add_zero] using hR,
      by simpa only [zero_smul,add_zero] using hS,hMem⟩

/-- For [the three reference measures](hyp:μ₁,μ₂,μW), [the anchor laws](hyp:P,Q),
[the actual L2-valued nuisance class](hyp:C), [the original paired direction](hyp:d)
and [its time cap](hyp:ct), [the nuisance class equals its anchor class at every
signed-path time of absolute value at most the cap](goal). -/
def classInvariantOn
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    C (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) = C P Q

/-- Given [a scaling factor and selected/original caps](hyp:c,a,b),
[a contraction bound](hyp:hc), [the cap comparison](hyp:hab) and
[a selected time in the closed cap](hyp:ht), [the rescaled time lies in the
original closed cap](goal). -/
lemma contraction_time_bound (c a b t : ℝ) (hc : |c| ≤ 1) (hab : a ≤ b)
    (ht : |t| ≤ a) : |t*c| ≤ b := by
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left hc (abs_nonneg t)).trans (by simpa using ht)).trans hab

/-- For [the reference measures and actual law model](hyp:μ₁,μ₂,μW,model),
[anchor laws and an original direction](hyp:P,Q,d),
[a scaling factor and two caps](hyp:c,a,b), assume [contraction](hyp:hc),
[cap inclusion](hyp:hab) and [the original law segment](hyp:hOriginal).
[The scaled direction has an actual model law segment on the selected cap](goal),
using the same laws at the rescaled original time. -/
lemma law_segment_scale_to_cap
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (c a b : ℝ)
    (hc : |c| ≤ 1) (hab : a ≤ b) (hOriginal : LawSegment μ₁ μ₂ μW model P Q d b) :
    LawSegment μ₁ μ₂ μW model P Q (scaleRaw c d) a := by
  intro t ht
  obtain ⟨R,S,hR,hS,hMem⟩ := hOriginal (t*c) (contraction_time_bound c a b t hc hab ht)
  refine ⟨R,S,?_,?_,hMem⟩
  · simpa only [scaleRaw,Case1FeasibilityComponents.density_scale,smul_smul] using hR
  · simpa only [scaleRaw,Case1FeasibilityComponents.density_scale,smul_smul] using hS

/-- For [reference measures and anchors](hyp:μ₁,μ₂,μW,P,Q),
[an actual nuisance class and direction](hyp:C,d) and
[a factor and selected/original caps](hyp:c,a,b), assume
[contraction](hyp:hc), [cap inclusion](hyp:hab) and
[the original class invariance](hyp:hOriginal).
[The scaled path preserves that same nuisance class throughout the selected cap](goal). -/
lemma class_invariant_scale_to_cap
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (C : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
      Lp ℝ 2 (μ₁.prod μ₂)) (d : RawDirection (Z₁ × Z₂) W) (c a b : ℝ)
    (hc : |c| ≤ 1) (hab : a ≤ b)
    (hOriginal : classInvariantOn μ₁ μ₂ μW P Q C d b) :
    classInvariantOn μ₁ μ₂ μW P Q C (scaleRaw c d) a := by
  intro t ht
  have h := hOriginal (t*c) (contraction_time_bound c a b t hc hab ht)
  simpa only [scaleRaw,Case1FeasibilityComponents.density_scale,Case1RiskComponents.signed_path_scale] using h

/-- For [reference measures, actual model and anchors](hyp:μ₁,μ₂,μW,model,P,Q),
[an original direction, factor and caps](hyp:d,c,a,b), assume
[contraction and a nonzero factor](hyp:hc,hcn), [a positive selected cap](hyp:ha),
[cap inclusion](hyp:hab) and [original centered modulation feasibility](hyp:hOriginal).
[Every centered bounded measurable modulation of the scaled direction remains
feasible on the selected cap](goal). Centering transfers through the nonzero factor. -/
lemma modulation_scale_to_cap
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (c a b : ℝ)
    (hc : |c| ≤ 1) (hcn : c ≠ 0) (ha : 0 < a) (hab : a ≤ b)
    (hOriginal : ModulationAtRadius μ₁ μ₂ μW model P Q d b) :
    ModulationAtRadius μ₁ μ₂ μW model P Q (scaleRaw c d) a := by
  refine ⟨ha,?_⟩
  intro ψ hψ hBound hCentered t ht
  have hOldCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d) :=
    (Case1FeasibilityComponents.centered_scale_iff μ₁ μ₂ μW (modulateRaw ψ d) c hcn).mp
      (by simpa only [Case1FeasibilityComponents.modulate_scale] using hCentered)
  obtain ⟨R,S,hR,hS,hMem⟩ := hOriginal.2 ψ hψ hBound hOldCenter (t*c)
    (contraction_time_bound c a b t hc hab ht)
  refine ⟨R,S,?_,?_,hMem⟩
  · rw [Case1FeasibilityComponents.modulate_scale]
    simpa only [scaleRaw,Case1FeasibilityComponents.density_scale,smul_smul] using hR
  · rw [Case1FeasibilityComponents.modulate_scale]
    simpa only [scaleRaw,Case1FeasibilityComponents.density_scale,smul_smul] using hS

section Geometry
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- For [the finite family size and original/selected directions](hyp:k,original,normalized)
and [the invariance, modulation, two-step and selected caps](hyp:ct,rmod,rtwo,a),
[certify actual selected model law segments and preservation of the supplied original
rectangles, centered modulations, law-L2 invariant classes and nonzero mixed curvature](goal).
Only the four source two-step directions are asserted by this interface; the parametric
first-order branch retains its separate local-radius proof. -/
def NormalizationGeometry (k : ℕ)
    (original normalized : Fin k → RawDirection (Z₁ × Z₂) W)
    (ct rmod rtwo a : ℝ) : Prop :=
  (∀ i, LawSegment μ₁ μ₂ μW model P Q (normalized i) a) ∧
  (∀ i j, LawRectangle μ₁ μ₂ μW model P Q (original i) (original j) rtwo rtwo →
    LawRectangle μ₁ μ₂ μW model P Q (normalized i) (normalized j) a a) ∧
  (∀ i j (ψ : Z₁ → ℝ), Measurable ψ → (∀ x, |ψ x| ≤ 1) →
    (RawCentered μ₁ μ₂ μW (modulateRaw ψ (original i)) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ (original j)) →
      LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ (original i))
        (modulateRaw ψ (original j)) rtwo rtwo) →
    RawCentered μ₁ μ₂ μW (modulateRaw ψ (normalized i)) →
    RawCentered μ₁ μ₂ μW (modulateRaw ψ (normalized j)) →
      LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ (normalized i))
        (modulateRaw ψ (normalized j)) a a) ∧
  (∀ i, ModulationAtRadius μ₁ μ₂ μW model P Q (original i) rmod →
    ModulationAtRadius μ₁ μ₂ μW model P Q (normalized i) a) ∧
  (∀ i, classInvariantOn μ₁ μ₂ μW P Q (fun R _S => γClass R) (original i) ct →
    classInvariantOn μ₁ μ₂ μW P Q (fun R _S => γClass R) (normalized i) a) ∧
  (∀ i, classInvariantOn μ₁ μ₂ μW P Q αClass (original i) ct →
    classInvariantOn μ₁ μ₂ μW P Q αClass (normalized i) a) ∧
  (∀ i j, targetSecondRaw μ₁ μ₂ μW P Q χ (original i) (original j) ≠ 0 →
    targetSecondRaw μ₁ μ₂ μW P Q χ (normalized i) (normalized j) ≠ 0)

/-- For [the actual direction norms](hyp:normG,normK),
[a nonempty finite original family](hyp:k,original) and
[the source caps and derivative constants](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂),
[choose positively scaled directions, one common cap and the exact Ceta value,
with all numerical bounds and actual law/class/curvature preservation](goal).
Arbitrary inhabitants need no factor-at-most-one restriction; their geometry is certified. -/
def SourceGeometryNormalizationChoice
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (k : ℕ) (original : Fin k → RawDirection (Z₁ × Z₂) W)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ) : Type _ :=
  {out : (Fin k → RawDirection (Z₁ × Z₂) W) × ℝ × ℝ //
    0 < k ∧
    (∀ i, ∃ c : ℝ, 0 < c ∧ out.1 i = scaleRaw c (original i) ∧
      NormalizationBounds μ₁ μ₂ μW normG normK r b₀ ct rmod rtwo L₁ L₂
        (out.1 i,out.2.1,out.2.2)) ∧
    NormalizationGeometry μ₁ μ₂ μW model P Q γClass αClass χ k original out.1
      ct rmod rtwo out.2.1}

/-- Given [direction norms and their laws](hyp:normG,normK,hG,hK),
[a nonempty original family with finite direction norms](hyp:k,hCount,original,hFinite),
[the source caps and constants](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂),
[positive caps and nonnegative derivative constants](hyp:hr,hb₀,hct,hmod,htwo,hL₁,hL₂)
and [the original actual law segments](hyp:hOriginalPaths),
[construct a geometry-qualified choice at the existing canonical numerical values](goal).
The proof derives normalized geometry from the original paths and existing scaling
identities; it takes no desired normalized-geometry premise. -/
noncomputable def canonicalGeometryNormalizationChoice
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (k : ℕ) (hCount : 0 < k) (original : Fin k → RawDirection (Z₁ × Z₂) W)
    (hFinite : ∀ i, FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      normG normK (original i))
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct) (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hOriginalPaths : ∀ i, LawSegment μ₁ μ₂ μW model P Q (original i) rtwo) :
    SourceGeometryNormalizationChoice μ₁ μ₂ μW model P Q γClass αClass χ normG normK
      k original r b₀ ct rmod rtwo L₁ L₂ := by
  let selected (i : Fin k) := canonicalNormalizationChoice μ₁ μ₂ μW normG normK hG hK
    (original i) (hFinite i) r b₀ ct rmod rtwo L₁ L₂ hr hb₀ hct hmod htwo hL₁ hL₂
  let i0 : Fin k := ⟨0,hCount⟩
  let a := (selected i0).val.2.1
  let eta := (selected i0).val.2.2
  let normalized : Fin k → RawDirection (Z₁ × Z₂) W := fun i => (selected i).val.1
  let factors : Fin k → ℝ := fun i => (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK (original i)))⁻¹
  have hFactors (i : Fin k) : 0 < factors i ∧ factors i ≤ 1 :=
    Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK (original i)
  have hAbs (i : Fin k) : |factors i| ≤ 1 := by
    rw [abs_of_pos (hFactors i).1]
    exact (hFactors i).2
  have hNormalized (i : Fin k) : normalized i = scaleRaw (factors i) (original i) := rfl
  have hTuple (i : Fin k) : (normalized i,a,eta) = (selected i).val := rfl
  refine ⟨(normalized,a,eta),?_⟩
  obtain ⟨_c,_hc,_hd,hBaseBounds⟩ := (selected i0).property
  obtain ⟨_hFinite0,_hNorm0,_hSum0,ha,_ha1,_har,_hab,hact,hamod,hatwo,_heta,_hetaPos⟩ := hBaseBounds
  have hact' : a ≤ ct := by linarith
  refine ⟨hCount,?_,?_⟩
  · intro i
    obtain ⟨c,hc,hdir,hbounds⟩ := (selected i).property
    refine ⟨c,hc,hdir,?_⟩
    rw [hTuple i]
    exact hbounds
  · change NormalizationGeometry μ₁ μ₂ μW model P Q γClass αClass χ k original normalized
      ct rmod rtwo a
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      rw [hNormalized i]
      exact law_segment_scale_to_cap μ₁ μ₂ μW model P Q (original i) (factors i) a rtwo
        (hAbs i) hatwo (hOriginalPaths i)
    · intro i j hRect
      rw [hNormalized i,hNormalized j]
      have hScaled := natural_case1_law_rectangle_scale μ₁ μ₂ μW model P Q
        (original i) (original j) rtwo (factors i) (factors j) (hAbs i) (hAbs j) hRect
      intro s t hs ht
      exact hScaled s t (hs.trans hatwo) (ht.trans hatwo)
    · intro i j ψ _hψ _hBound hRect hCenterI hCenterJ
      have hCenterI' : RawCentered μ₁ μ₂ μW (modulateRaw ψ (original i)) :=
        (Case1FeasibilityComponents.centered_scale_iff μ₁ μ₂ μW (modulateRaw ψ (original i))
          (factors i) (hFactors i).1.ne').mp
          (by simpa only [hNormalized i,Case1FeasibilityComponents.modulate_scale] using hCenterI)
      have hCenterJ' : RawCentered μ₁ μ₂ μW (modulateRaw ψ (original j)) :=
        (Case1FeasibilityComponents.centered_scale_iff μ₁ μ₂ μW (modulateRaw ψ (original j))
          (factors j) (hFactors j).1.ne').mp
          (by simpa only [hNormalized j,Case1FeasibilityComponents.modulate_scale] using hCenterJ)
      have hScaled := natural_case1_law_rectangle_scale μ₁ μ₂ μW model P Q
        (modulateRaw ψ (original i)) (modulateRaw ψ (original j)) rtwo (factors i) (factors j)
        (hAbs i) (hAbs j) (hRect hCenterI' hCenterJ')
      rw [hNormalized i,hNormalized j,Case1FeasibilityComponents.modulate_scale,
        Case1FeasibilityComponents.modulate_scale]
      intro s t hs ht
      exact hScaled s t (hs.trans hatwo) (ht.trans hatwo)
    · intro i hMod
      rw [hNormalized i]
      exact modulation_scale_to_cap μ₁ μ₂ μW model P Q (original i) (factors i) a rmod
        (hAbs i) (hFactors i).1.ne' ha hamod hMod
    · intro i hInv
      rw [hNormalized i]
      exact class_invariant_scale_to_cap μ₁ μ₂ μW P Q (fun R _S => γClass R)
        (original i) (factors i) a ct (hAbs i) hact' hInv
    · intro i hInv
      rw [hNormalized i]
      exact class_invariant_scale_to_cap μ₁ μ₂ μW P Q αClass
        (original i) (factors i) a ct (hAbs i) hact' hInv
    · intro i j hNonzero
      change targetSecondRaw μ₁ μ₂ μW P Q χ
        (normalizedRawDirection μ₁ μ₂ μW normG normK (original i))
        (normalizedRawDirection μ₁ μ₂ μW normG normK (original j)) ≠ 0
      exact Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK P Q χ
        (original i) (original j) hNonzero

-- keep: Currently unused compatibility certificate: retain exact equality of the
-- geometry-certified canonical output with every legacy normalization tuple,
-- including cap and Ceta; no current proof caller is asserted.
/-- Under [the norm laws and finite original family](hyp:normG,normK,hG,hK,k,hCount,original,hFinite),
[the shared source scalar data](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂),
[their positivity conditions](hyp:hr,hb₀,hct,hmod,htwo,hL₁,hL₂) and
[the original law segments](hyp:hOriginalPaths),
[each row of the constructed geometry-qualified choice is exactly the old complete
normalization tuple](goal), including its cap and Ceta. -/
lemma canonicalGeometry_value_eq_legacy
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (k : ℕ) (hCount : 0 < k) (original : Fin k → RawDirection (Z₁ × Z₂) W)
    (hFinite : ∀ i, FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      normG normK (original i))
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ)
    (hr : 0 < r) (hb₀ : 0 < b₀) (hct : 0 < ct) (hmod : 0 < rmod) (htwo : 0 < rtwo)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hOriginalPaths : ∀ i, LawSegment μ₁ μ₂ μW model P Q (original i) rtwo) :
    let selected := canonicalGeometryNormalizationChoice μ₁ μ₂ μW model P Q γClass αClass χ
      normG normK hG hK k hCount original hFinite r b₀ ct rmod rtwo L₁ L₂
        hr hb₀ hct hmod htwo hL₁ hL₂ hOriginalPaths
    ∀ i, (selected.val.1 i,selected.val.2.1,selected.val.2.2) =
      Definitions.NormalizedDirectionsAndScales μ₁ μ₂ μW normG normK (original i) (hFinite i)
        r b₀ ct rmod rtwo L₁ L₂ := by
  dsimp only
  intro i
  rfl

end Geometry
end Papers.GeneralFunctional.LateF4ChoiceRepair
end LateF4NormalizationGeometry

