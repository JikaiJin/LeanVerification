module

public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.BumpLawComponents
public import Papers.GeneralFunctional.BumpPathComponents

/-!
# BumpDerivative on the actual presented probability-law paths
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

-- @env: S3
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


-- keep: Currently unused saved-checkpoint/API compatibility endpoint BumpDerivative in BumpFeasibility; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedVariables false in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [the direction gauge bound under bounded measurable modulation by the coordinate projection (`BumpPresentationComponents.Family.NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG`)](hyp:h_normModG), and [the direction gauge bound under bounded measurable modulation by the coordinate projection (`BumpPresentationComponents.Family.NormModulation (μ₁.prod μ₂) Prod.fst normK`)](hyp:h_normModK), and [representations of both anchor laws by densities between the same positive ordered lower and upper constants almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:h_directions), and [invariance of the specified regression and auxiliary paths in the designated directions (`Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`)](hyp:h_mixed), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc`)](hyp:h_parametric), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hfinite), and [feasibility and centering under the specified bounded measurable bump modulations (`Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model Phat Qhat d rmod`)](hyp:hmod), and [measurability of the bump and a positive uniform absolute-value cap (`Assumptions.BumpFunctionBounded ψ Cψ`)](hyp:hψ), and [zero mass of both modulated raw direction densities (`Assumptions.BumpCentering μ₁ μ₂ μW d ψ`)](hyp:hcenter). Then [The modulated direction is a joint perturbation and, for every |s|≤rmod/Cψ, has coupled probability-law realizations in the model with the literal affine densities and finite selected density distances. Both raw nuisances equal their unmodulated paths evaluated at time sψ(z₁). If the original raw first derivatives exist, their modulated versions equal ψ times those derivatives pointwise. The original and modulated law-indexed L2 nuisance paths all have genuine derivatives at zero, their derivative classes satisfy the same modulation identities almost everywhere with the declared selected L2 versions, and the compatible nuisance-version property holds throughout the specified path interval](goal).

Bounded modulation preserves the original feasible paths and literal raw identities.
The final clauses certify genuine derivatives of the actual law-indexed L2 nuisances
and compatible nuisance versions on the full stated interval.
The complete standing-context signature is retained even though this proof uses only
the assumptions relevant to modulation, so its unused-variable linter is scoped off.
The two explicit norm-modulation hypotheses are the manuscript's standing inequalities
in `sections/main/structure-agnostic-general.tex:324–330`.
Source: `sections/appendix/sec_technical_lemmas.tex:200–232`; author-approved L2 convention. -/
lemma BumpDerivative
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : BumpPresentationComponents.Family.NormModulation
      ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (h_normModK : BumpPresentationComponents.Family.NormModulation
      (μ₁.prod μ₂) Prod.fst normK)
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
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (Cψ rmod : ℝ)
    (hfinite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (hmod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model Phat Qhat d rmod)
    (hψ : Assumptions.BumpFunctionBounded ψ Cψ)
    (hcenter : Assumptions.BumpCentering μ₁ μ₂ μW d ψ)
    : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        p q model Phat Qhat
        (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
        ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
      (∀ s : ℝ, |s| ≤ Cψ⁻¹ * rmod →
        ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
          (P : Measure _).toSignedMeasure = (Phat : Measure _).toSignedMeasure +
            s • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
          (Q : Measure _).toSignedMeasure = (Qhat : Measure _).toSignedMeasure +
            s • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧ (P, Q) ∈ model ∧
          RepresentsDensity ((μ₁.prod μ₂).prod μW) P
            (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 s) ∧
          RepresentsDensity (μ₁.prod μ₂) Q
            (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 s) ∧
          densityDistance ((μ₁.prod μ₂).prod μW) (p P) (p Phat) < ⊤ ∧
          densityDistance (μ₁.prod μ₂) (q Q) (q Qhat) < ⊤) ∧
      (∀ s z,
        rawGamma valueγ (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 s)
          (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 s) z =
          rawGamma valueγ (Definitions.affineDensity (p Phat) d.1 (s * ψ z.1))
            (Definitions.affineDensity (q Qhat) d.2 (s * ψ z.1)) z) ∧
      (∀ s z,
        rawAlpha valueα (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 s)
          (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 s) z =
          rawAlpha valueα (Definitions.affineDensity (p Phat) d.1 (s * ψ z.1))
            (Definitions.affineDensity (q Qhat) d.2 (s * ψ z.1)) z) ∧
      (Assumptions.RawBumpDerivativeExistence (p Phat) (q Qhat) valueγ valueα d →
        (∀ z, rawFirst (rawGamma valueγ) (p Phat) (q Qhat) (modulateRaw ψ d) z =
          ψ z.1 * rawFirst (rawGamma valueγ) (p Phat) (q Qhat) d z) ∧
        (∀ z, rawFirst (rawAlpha valueα) (p Phat) (q Qhat) (modulateRaw ψ d) z =
          ψ z.1 * rawFirst (rawAlpha valueα) (p Phat) (q Qhat) d z)) ∧
      (let G := (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
       let K := ((μ₁.prod μ₂).withDensityᵥ d.2)
       let Gψ := (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1)
       let Kψ := ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2)
       let Γ0 := fun t : ℝ => γClass (signedPathLaw Phat G t)
       let Α0 := fun t : ℝ => αClass (signedPathLaw Phat G t) (signedPathLaw Qhat K t)
       let Γψ := fun t : ℝ => γClass (signedPathLaw Phat Gψ t)
       let Αψ := fun t : ℝ => αClass (signedPathLaw Phat Gψ t) (signedPathLaw Qhat Kψ t)
       HasDerivAt Γ0 (deriv Γ0 (0 : ℝ)) 0 ∧ HasDerivAt Α0 (deriv Α0 (0 : ℝ)) 0 ∧
       HasDerivAt Γψ (deriv Γψ (0 : ℝ)) 0 ∧ HasDerivAt Αψ (deriv Αψ (0 : ℝ)) 0 ∧
       ((deriv Γψ (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
         (fun z => ψ z.1 * ((deriv Γ0 (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) z) ∧
       ((deriv Αψ (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂]
         (fun z => ψ z.1 * ((deriv Α0 (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) z) ∧
       Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (deriv Γψ (0 : ℝ))
         (fun z => ψ z.1 * ((deriv Γ0 (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) z) ∧
       Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (deriv Αψ (0 : ℝ))
         (fun z => ψ z.1 * ((deriv Α0 (0 : ℝ) : Lp ℝ 2 (μ₁.prod μ₂)) : Z₁ × Z₂ → ℝ) z)) ∧
      BumpPresentationComponents.Full.CompatibleNuisanceVersions μ₁ μ₂ μW M model Phat Qhat
        (p Phat) (q Qhat) d rmod γClass αClass valueγ valueα := by
  obtain ⟨hJoint,hPaths⟩ := BumpPathComponents.original_path_prerequisites μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK h_normG h_normK h_anchor d rmod hfinite hmod ψ Cψ hψ hcenter
  refine ⟨hJoint,hPaths,?_,?_,?_,?_,?_⟩
  · intro s z
    exact modulated_gamma_path_eq valueγ (p Phat) d.1 ψ s z
  · intro s z
    exact modulated_alpha_path_eq valueα (p Phat) d.1 (q Qhat) d.2 ψ s z
  · intro hRaw
    exact BumpPathComponents.raw_derivative_modulation (p Phat) (q Qhat) valueγ valueα d ψ hRaw
  · obtain ⟨vΓ,vΑ,vΓψ,vΑψ,hDΓ,hDΑ,hDΓψ,hDΑψ,hΓ,hΑ⟩ := BumpLawComponents.source_law_derivative_modulation
      μ₁ μ₂ μW M p q coupling Phat Qhat normG normK h_normG h_normK h_normModG h_normModK
      γClass αClass r ct L₁ L₂ valueγ valueα (fun A B f g hAd => (h_owner A B f g hAd).1)
      (fun A B f g hBase => (h_owner A B f g hBase.1).2.1) h_anchor b₀ b₁ h_density
      h_neighborhood.1 h_neighborhood.2.1 h_neighborhood.2.2.1.le
      h_nuisanceC2 h_nuisanceBounds h_convex.1 d hfinite rmod hmod ψ Cψ hψ hcenter
    dsimp only
    rw [hDΓ.deriv,hDΑ.deriv,hDΓψ.deriv,hDΑψ.deriv]
    exact ⟨hDΓ,hDΑ,hDΓψ,hDΑψ,hΓ,hΑ,
      BumpLawComponents.coherent_derivative_version (μ₁.prod μ₂) Prod.fst measurable_fst ψ hψ.1 Cψ hψ.2.2 vΓ vΓψ hΓ,
      BumpLawComponents.coherent_derivative_version (μ₁.prod μ₂) Prod.fst measurable_fst ψ hψ.1 Cψ hψ.2.2 vΑ vΑψ hΑ⟩
  · have hPresentation := BumpPresentationComponents.Full.full_compatible_presentations μ₁ μ₂ μW M h_convex.1
      p q coupling Phat Qhat d hfinite.1 hfinite.2.2.1 hfinite.2.1 hfinite.2.2.2.1 h_anchor rmod hmod
    exact BumpPresentationComponents.Full.compatible_nuisance_versions_of_presentations μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (q Qhat) d rmod γClass αClass valueγ valueα
      (fun A B f g hAd => (h_owner A B f g hAd).1)
      (fun A B f g hAd => (h_owner A B f g hAd).2.1) hPresentation

end Papers.GeneralFunctional
