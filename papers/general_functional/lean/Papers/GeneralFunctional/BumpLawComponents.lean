module
public import Papers.GeneralFunctional.BumpOperatorComponents
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Case1FeasibilityComponents

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpLawComponents.Bridge

/-- For [a covariate reference](hyp:μZ), [an L2 nuisance class map indexed by the law pair](hyp:η), [base training and target laws](hyp:P,Q), and [signed directions](hyp:G,K), [the law-indexed first derivative](goal) is the derivative at zero of the class map along the actual signed probability-law paths. This definition uses the total derivative operator; derivative existence is a separate property. -/
noncomputable def lawFirst {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μZ : Measure Z) (η : ProbabilityMeasure Ω → ProbabilityMeasure Z → Lp ℝ 2 μZ)
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Z) (G : SignedMeasure Ω) (K : SignedMeasure Z) : Lp ℝ 2 μZ :=
  deriv (fun t => η (signedPathLaw P G t) (signedPathLaw Q K t)) 0

/-- For [a covariate reference](hyp:μZ), [an L2 nuisance class map](hyp:η), and [base laws](hyp:P,Q), [the law-indexed first derivative in both zero signed directions is zero](goal), since both actual law paths are constant. -/
lemma lawFirst_zero {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μZ : Measure Z) (η : ProbabilityMeasure Ω → ProbabilityMeasure Z → Lp ℝ 2 μZ)
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Z) : lawFirst μZ η P Q 0 0=0 := by
  unfold lawFirst
  simp_rw [Case1FeasibilityComponents.signedPathLaw_zero]
  exact (hasDerivAt_const (0 : ℝ) (η P Q)).deriv

/-- For [a reference measure](hyp:μZ), [an L2 class](hyp:C), [a real function](hyp:f), and [its selected-version certificate for that class](hyp:hV), [passing f through the presentation-to-L2 construction returns exactly C](goal). -/
lemma selected_class {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z) (C : Lp ℝ 2 μZ)
    (f : Z → ℝ) (hV : Assumptions.IsSelectedL2Version μZ C f) : presentationL2 μZ f=C := by
  obtain ⟨_hMeas,hF,hClass⟩ := hV
  simpa only [presentationL2,dif_pos hF] using hClass

variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
variable (M : Set (Z₂ × W → ℝ))
variable (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
variable (η : (((Z₁ × Z₂) × W) → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
variable (ηClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
variable (hVersion : ∀ R S p q,Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S p q →
  Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass R S) (η p q))
variable (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ) (r : ℝ)
variable (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
variable (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d : RawDirection (Z₁ × Z₂) W)
include hVersion

/-- Fix a raw nuisance map and a law-indexed L2 class map whose versions agree on every admissible density presentation. For [a segment cap](hyp:a), [an admitted regular segment](hyp:hSegment), and [a parameter within the closed cap](hyp:t,ht), [the class of the literal affine-density nuisance equals the nuisance class evaluated at the actual signed law paths](goal). -/
lemma admitted_curve_at (a : ℝ)
    (hSegment : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a)
    (t : ℝ) (ht : |t| ≤ a) :
    presentationL2 (μ₁.prod μ₂) (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))=
    ηClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) := by
  obtain ⟨R,S,hR,hS,hBase⟩ := hSegment t ht
  have hPR := signedPathLaw_realizes P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t ⟨R,hR⟩
  have hQS := signedPathLaw_realizes Q ((μ₁.prod μ₂).withDensityᵥ d.2) t ⟨S,hS⟩
  have hEqP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
  have hEqQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
  rw [hEqP,hEqQ]
  exact selected_class (μ₁.prod μ₂) _ _ (hVersion R S _ _ hBase.1)

/-- Fix raw and law-indexed nuisance maps with the supplied version property on every admissible presentation. Given [a positive cap](hyp:a,ha) and [a regular segment](hyp:hSegment), [the raw class-valued curve and the actual law-indexed curve agree throughout a neighborhood of parameter zero](goal). -/
lemma admitted_curve_eventually_eq (a : ℝ) (ha : 0 < a)
    (hSegment : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a) :
    (fun t => presentationL2 (μ₁.prod μ₂) (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))=ᶠ[𝓝 (0 : ℝ)]
    (fun t => ηClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
  exact admitted_curve_at μ₁ μ₂ μW M model η ηClass hVersion phat qhat r P Q p q d a hSegment t (abs_lt.mpr ht).le

/-- For fixed raw and law-indexed nuisance maps satisfying the version property on every admissible presentation, use [training and target direction gauges](hyp:normG,normK) and [an admitted local direction](hyp:hd). Then [the first derivative of the affine-density class path equals the first derivative of the actual signed probability-law path](goal). -/
lemma admitted_first_eq
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d) :
    nuisanceFirst (μ₁.prod μ₂) η p q d=
    lawFirst (μ₁.prod μ₂) ηClass P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2) := by
  obtain ⟨a,ha,hSegment⟩ := hd.2
  exact (admitted_curve_eventually_eq μ₁ μ₂ μW M model η ηClass hVersion phat qhat r P Q p q d a ha hSegment).deriv_eq

/-- Fix raw and law-indexed nuisance maps whose versions agree on admissible presentations. Given [a positive segment cap](hyp:a,ha), [a regular segment](hyp:hSegment), and [a candidate L2 derivative value](hyp:v), [having that derivative at zero is equivalent for the raw affine-density path and the actual law-indexed path](goal). -/
lemma admitted_hasDerivAt_iff (a : ℝ) (ha : 0 < a)
    (hSegment : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a) (v : Lp ℝ 2 (μ₁.prod μ₂)) :
    HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂) (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) v 0 ↔
    HasDerivAt (fun t => ηClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0 :=
  (admitted_curve_eventually_eq μ₁ μ₂ μW M model η ηClass hVersion phat qhat r P Q p q d a ha hSegment).hasDerivAt_iff

-- keep: Currently unused saved-checkpoint/API compatibility endpoint admitted_zero_first in BumpLawComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For fixed raw and law-indexed nuisance maps satisfying the version property on admissible presentations, take [training and target direction gauges](hyp:normG,normK), [an admitted local direction](hyp:hd), and [vanishing of its actual training and target signed measures](hyp:hG,hK). Then [the statistical first derivative of the raw affine-density nuisance path is zero](goal). -/
lemma admitted_zero_first
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d)
    (hG : ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1=0)
    (hK : (μ₁.prod μ₂).withDensityᵥ d.2=0) : nuisanceFirst (μ₁.prod μ₂) η p q d=0 := by
  rw [admitted_first_eq μ₁ μ₂ μW M model η ηClass hVersion phat qhat r P Q p q d normG normK hd,hG,hK,lawFirst_zero]

omit hVersion in
/-- If [raw and law-indexed nuisances represent the same square-integrable class at every regular base](hyp:hVersionLocal), then along [a regular path segment](hyp:hSegment) with [a positive cap](hyp:ha), [the raw density path has the specified derivative at zero exactly when the actual probability-law path does](goal). -/
lemma admitted_hasDerivAt_iff_local
    (hVersionLocal : ∀ R S f g,
      RegularBase μ₁ μ₂ μW M model phat qhat r R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηClass R S) (η f g))
    (a : ℝ) (ha : 0 < a)
    (hSegment : RegularSegment μ₁ μ₂ μW M model phat qhat r P Q p q d a)
    (v : Lp ℝ 2 (μ₁.prod μ₂)) :
    HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂)
      (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) v 0 ↔
    HasDerivAt (fun t => ηClass
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) v 0 := by
  have hEq :
      (fun t => presentationL2 (μ₁.prod μ₂)
        (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => ηClass
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    obtain ⟨R,S,hR,hS,hBase⟩ := hSegment t (abs_lt.mpr ht).le
    have hPR := signedPathLaw_realizes P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t ⟨R,hR⟩
    have hQS := signedPathLaw_realizes Q ((μ₁.prod μ₂).withDensityᵥ d.2) t ⟨S,hS⟩
    have hEqP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hPR.trans hR.symm)
    have hEqQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQS.trans hS.symm)
    rw [hEqP,hEqQ]
    exact selected_class (μ₁.prod μ₂) _ _ (hVersionLocal R S _ _ hBase)
  exact hEq.hasDerivAt_iff

end Papers.GeneralFunctional.BumpLawComponents.Bridge
namespace Papers.GeneralFunctional.BumpLawComponents
open BumpApproximationComponents.Uniform BumpPresentationComponents.Family BumpOperatorComponents

/-- Use [the coordinate references and convex coupled model selectors](hyp:μ₁,μ₂,μW,M,p,q,coupling), [anchor laws](hyp:P,Q), [direction gauges satisfying both norm and modulation conditions](hyp:normG,normK,hNormG,hNormK,hModG,hModK), and [both statistical class maps and raw value maps](hyp:γClass,αClass,valueγ,valueα). Assume [both version properties on every admissible presentation](hyp:hVersionΓ,hVersionΑ), [anchor admissibility and density bounds](hyp:hAnchor,b₀,b₁,hDensity), [positive neighborhood and time caps with a nonnegative first-derivative coefficient](hyp:r,ct,L₁,L₂,hr,hct,hL₁), and [the original local nuisance regularity and derivative bounds](hyp:hC2,hBounds). For [a convex slice class](hyp:hConvex), [a finite raw direction](hyp:d,hd), [modulation closure](hyp:rmod,hMod), and [a bounded centered measurable multiplier](hyp:ψ,Cψ,hψ,hCenter), [all four genuine L2 law-path derivatives exist at zero and the modulated derivatives have the original derivatives multiplied by the coefficient almost everywhere](goal). -/
lemma source_law_derivative_modulation {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (r ct L₁ L₂ : ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersionΓ : ∀ R S pr qs, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) R S pr qs →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass R) (rawGamma valueγ pr qs))
    (hVersionΑ : ∀ R S pr qs, RegularBase μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r R S pr qs →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass R S) (rawAlpha valueα pr qs))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (b₀ b₁ : ℝ) (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q) b₀ b₁)
    (hr : 0 < r) (hct : 0 < ct) (hL₁ : 0 ≤ L₁)
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r valueγ valueα)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂)
    (hConvex : Convex ℝ M) (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (rmod : ℝ) (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod)
    (ψ : Z₁ → ℝ) (Cψ : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ Cψ)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    ∃ vΓ vΑ vΓψ vΑψ : Lp ℝ 2 (μ₁.prod μ₂),
      HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)) vΓ 0 ∧
      HasDerivAt (fun t => αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)) vΑ 0 ∧
      HasDerivAt (fun t => γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)) vΓψ 0 ∧
      HasDerivAt (fun t => αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t)) vΑψ 0 ∧
      (vΓψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΓ : Z₁ × Z₂ → ℝ) z) ∧
      (vΑψ : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] (fun z => ψ z.1 * (vΑ : Z₁ × Z₂ → ℝ) z) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  obtain ⟨p0,q0,e,hpAE,hqAE,hgAE,hkAE,he,hBase,heLocal,hAllLocal⟩ :=
    common_admitted_modulation_family μ₁ μ₂ μW M p q coupling P Q normG normK
      hNormG hNormK hModG hModK hAnchor hConvex r ct hr hct d hd rmod hMod
  have hRef := BumpReferenceComponents.anchor_reference_data (μ₁.prod μ₂) μW P Q (p P) (q Q) b₀ b₁ hDensity
  let : IsFiniteMeasure (μ₁.prod μ₂) := hRef.1
  let F : CountingLinf Z₁ →L[ℝ] ℝ × ℝ :=
    (weightedIntegralCLM ((μ₁.prod μ₂).prod μW) (fun o : (Z₁ × Z₂) × W => o.1.1)
      (measurable_fst.comp measurable_fst) e.1 he.2.1).prod
    (weightedIntegralCLM (μ₁.prod μ₂) (fun z : Z₁ × Z₂ => z.1) measurable_fst e.2 he.2.2.2.1)
  have hCent (u : LinearMap.ker F.toLinearMap) :
      RawCentered μ₁ μ₂ μW (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) e) := by
    constructor
    · exact (signed_density_zero_mass_iff ((μ₁.prod μ₂).prod μW) _
        (weighted_integrable ((μ₁.prod μ₂).prod μW) (fun o : (Z₁ × Z₂) × W => o.1.1)
          (measurable_fst.comp measurable_fst) e.1 he.2.1 (u : CountingLinf Z₁))).mpr (congrArg Prod.fst u.property)
    · exact (signed_density_zero_mass_iff (μ₁.prod μ₂) _
        (weighted_integrable (μ₁.prod μ₂) (fun z : Z₁ × Z₂ => z.1) measurable_fst e.2 he.2.2.2.1
          (u : CountingLinf Z₁))).mpr (congrArg Prod.snd u.property)
  have hDomain (u : LinearMap.ker F.toLinearMap) :
      LocalDirection μ₁ μ₂ μW M model (p P) (q Q) normG normK r P Q p0 q0
        (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) e) := by
    have hPositive : 0 < ‖(u : CountingLinf Z₁)‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hBump : Assumptions.BumpFunctionBounded ((u : CountingLinf Z₁) : Z₁ → ℝ) (‖(u : CountingLinf Z₁)‖+1) := by
      refine ⟨(Lp.stronglyMeasurable (u : CountingLinf Z₁)).measurable,hPositive,?_⟩
      intro z
      have hz : |((u : CountingLinf Z₁) : Z₁ → ℝ) z| ≤ ‖(u : CountingLinf Z₁)‖ := by
        simpa only [Real.norm_eq_abs] using counting_pointwise_bound (u : CountingLinf Z₁) z
      exact hz.trans (le_add_of_nonneg_right (by norm_num))
    exact hAllLocal _ _ hBump (hCent u)
  obtain ⟨C,_hC,hUniformBound⟩ := source_derivative_norm_bounds F μ₁ μ₂ μW M model P P Q
    (p P) p0 (q Q) q0 normG normK hModG hModK r L₁ L₂ hL₁ valueγ valueα hBase hBounds hRef.2 e he hDomain
  let S : Set (RawDirection (Z₁ × Z₂) W) :=
    {δ | LocalDirection μ₁ μ₂ μW M model (p P) (q Q) normG normK r P Q p0 q0 δ}
  let R := RegularRectangle μ₁ μ₂ μW M model (p P) (q Q) r P Q p0 q0
  have hC2Pair := hC2 P Q p0 q0 hBase
  have hRaw := paired_uniform_derivative_identity F μ₁ μ₂ p0 q0 valueγ valueα e S R heLocal
    hC2Pair.1 hC2Pair.2 hDomain C C (fun u => (hUniformBound u).1) (fun u => (hUniformBound u).2)
  have hEG : ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 = ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae hgAE
  have hEK : (μ₁.prod μ₂).withDensityᵥ e.2 = (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae hkAE
  have hMG : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ e).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 :=
    WithDensityᵥEq.congr_ae (hgAE.mono fun o ho => by change ψ o.1.1*e.1 o=ψ o.1.1*d.1 o; rw [ho])
  have hMK : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ e).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 :=
    WithDensityᵥEq.congr_ae (hkAE.mono fun z hz => by change ψ z.1*e.2 z=ψ z.1*d.2 z; rw [hz])
  have hCentψ : RawCentered μ₁ μ₂ μW (modulateRaw ψ e) := by
    constructor
    · rw [hMG]
      exact hCenter.1
    · rw [hMK]
      exact hCenter.2
  have hψLp : MemLp ψ ∞ (Measure.count : Measure Z₁) := memLp_top_of_bound hψ.1.aestronglyMeasurable Cψ
    (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hψ.2.2 z)
  let ψU : CountingLinf Z₁ := hψLp.toLp ψ
  have hψFun : (ψU : Z₁ → ℝ) = ψ := funext (Measure.ae_count_iff.mp hψLp.coeFn_toLp)
  have hFψ : F ψU = 0 := by
    apply Prod.ext
    · change (∫ o, (ψU : Z₁ → ℝ) o.1.1*e.1 o ∂(μ₁.prod μ₂).prod μW)=0
      rw [hψFun]
      exact (signed_density_zero_mass_iff ((μ₁.prod μ₂).prod μW) _
        (bounded_modulation_integrable _ e.1 (fun o => ψ o.1.1) he.2.1
          (hψ.1.comp (measurable_fst.comp measurable_fst)) Cψ (fun o => hψ.2.2 o.1.1))).mp hCentψ.1
    · change (∫ z, (ψU : Z₁ → ℝ) z.1*e.2 z ∂μ₁.prod μ₂)=0
      rw [hψFun]
      exact (signed_density_zero_mass_iff (μ₁.prod μ₂) _
        (bounded_modulation_integrable _ e.2 (fun z => ψ z.1) he.2.2.2.1
          (hψ.1.comp measurable_fst) Cψ (fun z => hψ.2.2 z.1))).mp hCentψ.2
  let u : LinearMap.ker F.toLinearMap := ⟨ψU,hFψ⟩
  have hUFun : ((u : CountingLinf Z₁) : Z₁ → ℝ) = ψ := hψFun
  let eψ := modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) e
  have hMUG : ((μ₁.prod μ₂).prod μW).withDensityᵥ eψ.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 := by
    change ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) e).1 = _
    rw [hUFun]
    exact hMG
  have hMUK : (μ₁.prod μ₂).withDensityᵥ eψ.2 = (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 := by
    change (μ₁.prod μ₂).withDensityᵥ (modulateRaw ((u : CountingLinf Z₁) : Z₁ → ℝ) e).2 = _
    rw [hUFun]
    exact hMK
  have hTransfer (η : (((Z₁ × Z₂) × W) → ℝ) → (Z₁ × Z₂ → ℝ) → Z₁ × Z₂ → ℝ)
      (ηC : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
      (hVersion : ∀ A B f g, RegularBase μ₁ μ₂ μW M model (p P) (q Q) r A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (ηC A B) (η f g))
      (δ : RawDirection (Z₁ × Z₂) W)
      (hLocal : LocalDirection μ₁ μ₂ μW M model (p P) (q Q) normG normK r P Q p0 q0 δ)
      (hD : HasDerivAt (fun t => presentationL2 (μ₁.prod μ₂)
        (η (Definitions.affineDensity p0 δ.1 t) (Definitions.affineDensity q0 δ.2 t)))
        (nuisanceFirst (μ₁.prod μ₂) η p0 q0 δ) 0) :
      HasDerivAt (fun t => ηC (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ δ.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ δ.2) t)) (nuisanceFirst (μ₁.prod μ₂) η p0 q0 δ) 0 := by
    obtain ⟨a,ha,hSegment⟩ := hLocal.2
    exact (BumpLawComponents.Bridge.admitted_hasDerivAt_iff_local μ₁ μ₂ μW M model η ηC
      (p P) (q Q) r P Q p0 q0 δ hVersion a ha hSegment _).mp hD
  let vΓ := nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 e
  let vΑ := nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 e
  let vΓψ := nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 eψ
  let vΑψ := nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 eψ
  refine ⟨vΓ,vΑ,vΓψ,vΑψ,?_,?_,?_,?_,?_,?_⟩
  · have h := hTransfer (rawGamma valueγ) (fun A _ => γClass A) (fun A B f g hBase => hVersionΓ A B f g hBase.1) e heLocal (hC2Pair.1.2.1 e heLocal).2
    simpa only [hEG,hEK] using h
  · have h := hTransfer (rawAlpha valueα) αClass hVersionΑ e heLocal (hC2Pair.2.2.1 e heLocal).2
    simpa only [hEG,hEK] using h
  · have h := hTransfer (rawGamma valueγ) (fun A _ => γClass A) (fun A B f g hBase => hVersionΓ A B f g hBase.1) eψ (hDomain u) (hC2Pair.1.2.1 eψ (hDomain u)).2
    simpa only [hMUG,hMUK] using h
  · have h := hTransfer (rawAlpha valueα) αClass hVersionΑ eψ (hDomain u) (hC2Pair.2.2.1 eψ (hDomain u)).2
    simpa only [hMUG,hMUK] using h
  · have hAE := multiplierL2_coe (μ₁.prod μ₂) Prod.fst measurable_fst vΓ (u : CountingLinf Z₁)
    rw [← (hRaw u).1] at hAE
    simpa only [vΓψ,eψ,hUFun] using hAE
  · have hAE := multiplierL2_coe (μ₁.prod μ₂) Prod.fst measurable_fst vΑ (u : CountingLinf Z₁)
    rw [← (hRaw u).2] at hAE
    simpa only [vΑψ,eψ,hUFun] using hAE

/-- For [a reference measure](hyp:μ), [a measurable projection](hyp:projection,hProjection), [a measurable multiplier and pointwise absolute bound](hyp:ψ,hψ,C,hBound), and [two L2 classes](hyp:v,w), assume [the class w has the multiplier-product representative almost everywhere](hyp:hAE). Then [that literal product is a valid selected function version of w](goal), with its L2 membership and almost-everywhere strong measurability certified. -/
lemma coherent_derivative_version {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (hProjection : Measurable projection)
    (ψ : X → ℝ) (hψ : Measurable ψ) (C : ℝ) (hBound : ∀ x, |ψ x| ≤ C)
    (v w : Lp ℝ 2 μ)
    (hAE : (w : Ω → ℝ) =ᵐ[μ] (fun o => ψ (projection o) * (v : Ω → ℝ) o)) :
    Assumptions.IsSelectedL2Version μ w (fun o => ψ (projection o) * (v : Ω → ℝ) o) := by
  have hm := (hψ.comp hProjection).mul (Lp.stronglyMeasurable v).measurable
  have hi : MemLp (fun o => ψ (projection o) * (v : Ω → ℝ) o) 2 μ := by
    apply (Lp.memLp v).of_le_mul (c := C) hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun o => by
      change ‖ψ (projection o) * (v : Ω → ℝ) o‖ ≤ C * ‖(v : Ω → ℝ) o‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound (projection o)) (norm_nonneg _)
  refine ⟨hm.aestronglyMeasurable,hi,?_⟩
  apply Lp.ext
  filter_upwards [hi.coeFn_toLp,hAE] with o ho hw
  exact ho.trans hw.symm

end Papers.GeneralFunctional.BumpLawComponents
