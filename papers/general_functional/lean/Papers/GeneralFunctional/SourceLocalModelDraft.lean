module

public import Papers.GeneralFunctional.CompactUniformReferenceComponents
public import Papers.GeneralFunctional.ExampleWitnessComponents
public import Papers.GeneralFunctional.WadC1RateComponents
public import Papers.GeneralFunctional.EqdVerificationComponents

/-!
# SourceLocalModelDraft

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

/-!
Actual anchor density locality and identical law/slice boxes, with complete application results at the stated positive source radii. The half-anchor cap alone records density positivity; application regularity is supplied by the proved frameworks.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.SourceLocalModelDraft

/-- [The local law and slice certificate combines an actual positive anchor lower bound, a positive radius at most half that bound, represented local laws and the identical positive density box for every slice](goal). Slice bounds hold almost everywhere under the supplied product slice reference. This certifies density locality and the shared box; application regularity requires the separate application results. Use [the law space](hyp:E), [the slice-coordinate type](hyp:V), [the outcome type](hyp:W), [the law reference](hyp:μ), [the slice-coordinate reference](hyp:μV), [the outcome reference](hyp:μW), [the fixed anchor density](hyp:phat), [the candidate laws](hyp:laws), [the raw slice class](hyp:slices), [the actual anchor lower bound](hyp:anchorLower), [the locality radius](hyp:r), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u). -/
def AnchorLocalSliceCertificate {E V W : Type*}
    [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure E) (μV : Measure V) (μW : Measure W) (phat : E → ℝ)
    (laws : Set (ProbabilityMeasure E)) (slices : Set (V × W → ℝ))
    (anchorLower r l u : ℝ) : Prop :=
  0 < anchorLower ∧ (∀ᵐ o ∂μ, anchorLower ≤ phat o) ∧
  r ≤ anchorLower / 2 ∧ Assumptions.ExamplesLocalModel μ phat laws r l u ∧
  ∀ h ∈ slices, ∀ᵐ s ∂μV.prod μW, l ≤ h s ∧ h s ≤ u

/-- [The actual application law class satisfies the existing local-model predicate at its supplied positive radius and positive density box](goal). Each law already carries a density witness, locality bound and that same box. Use [the law space](hyp:E), [the law reference](hyp:μ), [the density regularity predicate](hyp:regular), [the fixed anchor density](hyp:phat), [the locality radius](hyp:r), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the positive radius](hyp:hr), [the positive lower bound](hyp:hl), [the ordered density box](hyp:hlu). -/
lemma application_local_model {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (phat : E → ℝ)
    (r l u : ℝ) (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u) :
    Assumptions.ExamplesLocalModel μ phat
      (applicationLawClass μ regular phat r l u) r l u := by
  refine ⟨hr, hl, hlu, ?_⟩
  rintro P ⟨p, hp, _hregular, hdist, hbox⟩
  exact ⟨p, hp, hdist, hbox⟩

/-- [An actual anchor lower bound, its half-radius cap and the stated same-box slice bounds give the local law-and-slice certificate for the application class](goal). No further regularity conclusion is inferred from the density cap. Use [the law space](hyp:E), [the slice-coordinate type](hyp:V), [the outcome type](hyp:W), [the law reference](hyp:μ), [the slice-coordinate reference](hyp:μV), [the outcome reference](hyp:μW), [the density regularity predicate](hyp:regular), [the fixed anchor density](hyp:phat), [the raw slice class](hyp:slices), [the actual anchor lower bound](hyp:anchorLower), [the locality radius](hyp:r), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the positive anchor bound](hyp:ha), [the almost-everywhere anchor lower bound](hyp:hanchor), [the half-anchor radius cap](hyp:hcap), [the positive radius](hyp:hr), [the positive lower bound](hyp:hl), [the ordered density box](hyp:hlu), [the identical slice density box](hyp:hslices). -/
lemma certificate_of_application_class {E V W : Type*}
    [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace W]
    (μ : Measure E) (μV : Measure V) (μW : Measure W)
    (regular : (E → ℝ) → Prop) (phat : E → ℝ)
    (slices : Set (V × W → ℝ)) (anchorLower r l u : ℝ)
    (ha : 0 < anchorLower) (hanchor : ∀ᵐ o ∂μ, anchorLower ≤ phat o)
    (hcap : r ≤ anchorLower / 2) (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u)
    (hslices : ∀ h ∈ slices, ∀ᵐ s ∂μV.prod μW, l ≤ h s ∧ h s ≤ u) :
    AnchorLocalSliceCertificate μ μV μW phat
      (applicationLawClass μ regular phat r l u) slices anchorLower r l u := by
  exact ⟨ha, hanchor, hcap,
    application_local_model μ regular phat r l u hr hl hlu, hslices⟩

/-- [Every binary slice has the same lower and upper density bounds l/2 and 2u almost everywhere under the product counting reference](goal). Use [the lower density parameter](hyp:l), [the upper density parameter](hyp:u). -/
lemma binary_slice_same_box (l u : ℝ) :
    ∀ h ∈ binarySliceClass l u,
      ∀ᵐ s ∂(Measure.count : Measure Bool).prod (Measure.count : Measure Bool),
        l/2 ≤ h s ∧ h s ≤ 2*u := by
  intro h hh
  exact Filter.Eventually.of_forall hh

/-- [Every continuous-treatment binary-outcome slice has bounds l/2 and 2u almost everywhere under interval reference times counting measure](goal). The interval reference restricts the treatment coordinate to [0,1]. Use [the lower density parameter](hyp:l), [the upper density parameter](hyp:u). -/
lemma continuous_slice_same_box (l u : ℝ) :
    ∀ h ∈ continuousSliceClass l u,
      ∀ᵐ s ∂intervalReference.prod (Measure.count : Measure Bool),
        l/2 ≤ h s ∧ h s ≤ 2*u := by
  intro h hh
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1 := by
    unfold intervalReference
    exact MeasureTheory.ae_restrict_mem measurableSet_Icc
  have hProd : ∀ᵐ s ∂intervalReference.prod (Measure.count : Measure Bool),
      s.1 ∈ Set.Icc (0 : ℝ) 1 := by
    exact (Measure.quasiMeasurePreserving_fst
      (μ := intervalReference) (ν := (Measure.count : Measure Bool))).ae hI
  exact hProd.mono fun s hs => hh.2 s.1 hs s.2


/-- [The ATE candidate laws and binary slices satisfy the same-box local certificate at the exact radius lX*c²/2](goal). The positive anchor lower bound lX*c² is derived from the actual anchor overlap and covariate-marginal bounds. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the fixed anchor density](hyp:phat), [the overlap margin](hyp:c), [the anchor marginal lower bound](hyp:lX), [the anchor marginal upper bound](hyp:uX), [the source overlap-margin range](hyp:hc), [the actual anchor overlap](hyp:hoverlap), [the anchor marginal bounds](hyp:hmarginal). -/
lemma ate_pinned_certificate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × Bool) × Bool → ℝ) (c lX uX : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) :
    AnchorLocalSliceCertificate (binaryReference μX)
      (Measure.count : Measure Bool) (Measure.count : Measure Bool) phat
      (binaryLocalLaws μX phat ((lX*c^2)/2) (lX*c^2) uX)
      (binarySliceClass (lX*c^2) uX) (lX*c^2) ((lX*c^2)/2) ((lX*c^2)/2) (2*uX) := by
  have hl : 0 < lX*c^2 := mul_pos hmarginal.1 (sq_pos_of_pos hc.1)
  have hCells := AteApplicationComponents.anchor_binary_cell_bounds
    phat c lX uX hc hoverlap hmarginal
  obtain ⟨x, hx⟩ := (ae_of_all μX (fun x => hCells x false false)).exists
  have hlu : (lX*c^2)/2 ≤ 2*uX := by linarith [hx.1, hx.2, hmarginal.2.1]
  exact certificate_of_application_class (binaryReference μX)
    (Measure.count : Measure Bool) (Measure.count : Measure Bool) (fun _ => True) phat
    (binarySliceClass (lX*c^2) uX) (lX*c^2) ((lX*c^2)/2) ((lX*c^2)/2) (2*uX)
    hl (ae_of_all _ fun o => (hCells o.1.1 o.1.2 o.2).1) le_rfl
    (half_pos hl) (half_pos hl) hlu (binary_slice_same_box _ _)

/-- [The APE candidate laws and continuous slices satisfy the same-box local certificate at the exact radius l/2](goal). The actual anchor lower bound is l, and both candidate and slice boxes are l/2 through 2u. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the fixed anchor density](hyp:phat), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the anchor density bounds](hyp:hb). -/
lemma ape_pinned_certificate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat : (X × ℝ) × Bool → ℝ) (l u : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX phat l u) :
    AnchorLocalSliceCertificate (continuousReference μX)
      intervalReference (Measure.count : Measure Bool) phat
      (applicationLawClass (continuousReference μX) (fun _ => True) phat (l/2) (l/2) (2*u))
      (continuousSliceClass l u) l (l/2) (l/2) (2*u) := by
  exact certificate_of_application_class (continuousReference μX)
    intervalReference (Measure.count : Measure Bool) (fun _ => True) phat
    (continuousSliceClass l u) l (l/2) (l/2) (2*u) hb.1
    (hb.2.2.mono fun _ ho => ho.1) le_rfl (half_pos hb.1) (half_pos hb.1)
    (by linarith [hb.1, hb.2.1]) (continuous_slice_same_box l u)

/-- [On the literal compact-uniform covariate support, the complete ATE application framework and original minimax lower rate hold at the exact radius lX*c²/2](goal). The model is the full boxed local binary law class and uses the original nuisance selectors and no-shift experiment. Existing smaller selected-radius results remain separate valid results. Use [the source covariate dimension](hyp:K), [the literal source support](hyp:S), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the overlap margin](hyp:c), [the anchor marginal lower bound](hyp:lX), [the anchor marginal upper bound](hyp:uX), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the source overlap-margin range](hyp:hc), [the actual anchor overlap](hyp:hoverlap), [the anchor marginal bounds](hyp:hmarginal), [the source slicing nondegeneracy](hyp:hnondeg), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
-- @node: thm:ate
theorem SourceAtePinned (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : CompactUniformReferenceComponents.SourceAteSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let l := lX * c ^ 2
    let u := uX
    let r := l / 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    -- @realizes \chi_{\ate}(candidate arm contrast under the actual no-shift law)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat (trainingMarginal Phat) p q
      binaryGammaSlice binaryAlphaSlice armContrastMap binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hr : 0 < (lX*c^2)/2 :=
    half_pos (mul_pos hmarginal.1 (sq_pos_of_pos hc.1))
  exact AteConcreteApplicationComponents.concrete_binary_application_and_lower_rate
    μX Phat phat hp c lX uX ((lX*c^2)/2) ξ cmin hc hoverlap hmarginal hr
    (CompactUniformReferenceComponents.ate_source_to_generic S μX hnondeg) hξ hfloor

/-- [The complete APE framework, both policy-inverse identities and original-selector minimax lower rate hold at the exact radius l/2](goal). The bookkeeping condition is derived from the anchor bounds; it is not an added input. The full boxed local law class and actual transported-density target are retained. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the policy transformation](hyp:τ), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the policy derivative lower bound](hyp:τlower), [the policy derivative upper bound](hyp:τupper), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the anchor density bounds](hyp:hbound), [the source slicing nondegeneracy](hyp:hnondeg), [the source policy regularity](hyp:hpolicy), [the policy nonidentity](hyp:hnotid), [the nonzero auxiliary or curvature quantity](hyp:hnonzero), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
theorem ApePinned {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hbound : Assumptions.ApeAnchorBounded μX phat l u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let r := l / 2
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool)
      (continuousSliceClass l u) model Phat (trainingMarginal Phat)
      (ApeBoundedApplication.BoundedPresentation.presentation μX Phat phat l u) q
      continuousGammaSlice (apeAlphaSlice τ) (apeLinearMap τ) binaryMeanScore χ false ∧
    (∀ d ∈ Set.Icc (0 : ℝ) 1, τ (policyInverse τ d) = d ∧
      policyInverse τ (τ d) = d) ∧
    ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hr : 0 < l/2 := half_pos hbound.1
  have hBk : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      Phat (l/2) l u :=
    ExampleWitnessComponents.bk7_of_anchor_bounds μX Phat phat
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      l u hbound (by simp [anchoredApplicationDensity])
  refine ⟨?_, ?_, ?_⟩
  · exact ApeBoundedApplication.Application.bounded_ape_application_framework
      μX Phat phat hp l u (l/2) hbound hr hpolicy hnotid hnonzero 0
  · exact ApeBoundedApplication.Policy.original_inverse_conjunct hpolicy
  · exact ApeBoundedApplication.Rate.actual_lower_rate_original_selector
      μX Phat phat hp l u (l/2) hbound hr hpolicy hnotid hnonzero
      hnondeg hBk ξ cmin hξ hfloor

/-- [The original-selector WAD minimax lower rate holds on the full locally intersected C1 density law class at radius l/2](goal). The candidate box is l/2 through 2u and the original statistical selectors and complete rate quantifiers are retained. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:Cd), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the WAD weight](hyp:ω), [its source weight conditions](hyp:hω), [the source slicing nondegeneracy](hyp:hNondeg), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hFloor). -/
theorem WadLocalC1Pinned {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let r := l / 2
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  exact WadC1RateComponents.c1_lower_rate_source_assumptions
    μX Phat phat hp l u Cd (l/2) (half_pos hb.1) hb hd ω hω hNondeg ξ cmin hξ hFloor

/-- [The original-selector WAD lower rate holds on the local weak-density class intersected with the compatible C1 law class at radius l/2](goal). The conclusion keeps its actual target, candidate box, nuisance selectors and full rate quantifiers. Use [the covariate type](hyp:X), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:Cd), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the WAD weight](hyp:ω), [its source weight conditions](hyp:hω), [the source slicing nondegeneracy](hyp:hNondeg), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hFloor). -/
theorem WadLocalCompatibleC1Pinned {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let r := l / 2
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ WadC1RateComponents.compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  obtain ⟨G, hGM, hG, hAnchorSlice⟩ :=
    WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  exact WadC1RateComponents.compatible_c1_original_lower_rate
    μX Phat phat hp l u Cd (l/2) (half_pos hb.1) hb hd G hGM hG hAnchorSlice
    ω hω hNondeg ξ cmin hξ hFloor

open AEGeneration in
/-- [At the exact EQD radius l/4, the complete smooth application framework, inclusion of its smooth laws in the weak class and the full weak-uncertainty minimax lower bound hold](goal). The lower bound keeps the squared regression, mixed-product and inverse-square-root sample terms. It does not assert that every weak-class density is classically smooth. Use [the covariate type](hyp:X), [the source covariate dimension](hyp:K), [the source dimension condition](hyp:hK), [the covariate reference](hyp:μX), [the anchor training law](hyp:Phat), [the fixed anchor density](hyp:phat), [the density representation](hyp:hp), [the EQD weight](hyp:w), [the source weight bound](hyp:W), [the weight derivative budget](hyp:CW), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u), [the treatment-derivative budget](hyp:CX), [the first outcome-derivative budget](hyp:CY₁), [the second outcome-derivative budget](hyp:CY₂), [the interior quantile level](hyp:q), [the quantile level](hyp:ξ), [the nuisance-radius floor coefficient](hyp:cmin), [the interior quantile level](hyp:hq), [the source weight smoothness and bounds](hyp:hw), [the joint weight measurability](hyp:hwmeas), [the weight boundary condition](hyp:hboundary), [the source density differentiability condition](hyp:hc), [the anchor density bounds](hyp:hb), [the source derivative-budget condition](hyp:hd), [the source mixed-density derivatives](hyp:hmixed), [the actual anchor derivative slack](hyp:hslack), [the source slicing nondegeneracy](hyp:hnondeg), [the nonzero auxiliary or curvature quantity](hyp:hnonzero), [the nonzero target curvature condition](hyp:hcurvature), [the source quantile range](hyp:hξ), [the positive floor coefficient](hyp:hfloor). -/
theorem EqdPinnedQuarter {X : Type*} [MeasurableSpace X]
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K)
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (phat : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : X × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
    ApplicationFramework μX intervalReference intervalReference (eqdSliceClass l u CX CY₁ CY₂)
      model Phat (trainingMarginal Phat) p qdens
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) (eqdLinearMap w)
      (fun o a => (if o.2 < a then 1 else 0) - q) χ true ∧
    (∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l / 2) (2 * u)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n))) := by
  have _source_dimension := hK
  have _source_derivative_slack := hslack
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
  let r := l/4
  have hr : 0 < r := div_pos hb.1 (by norm_num)
  let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
    (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
    (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l/2) (2*u)
  let model := noShiftLocalModel smooth
  let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel P)
  let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel P) (qSel Q)
  let χ := fun P (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX Phat phat l u CX CY₁ CY₂ r hp hc hb hd hmixed
  have hpa := hData.1
  have hs := hData.2.1
  have hFrame := EqdFrameworkDraft.original_application_framework μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hnonzero hcurvature
  have hSubset : ∀ P ∈ smooth, P ∈ applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdWeakDomain μX l u CX CY₁ CY₂) pa r (l/2) (2*u) := by
    intro P hP
    obtain ⟨p,hp,hs,hDist,hBox⟩ := hP
    exact ⟨p,hp,eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ p hp.1 hs,hDist,hBox⟩
  refine ⟨hFrame,hSubset,?_⟩
  obtain ⟨C,hC,hRate⟩ := EqdRateDraft.original_smooth_lower_rate μX Phat phat l u CX CY₁ CY₂ W CW q r w hr hq hp hc hb hd hmixed hw hwmeas hboundary hnonzero hcurvature hnondeg ξ cmin hξ hfloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  let small := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
  let large := noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n))
  have hSub : small ⊆ large := EqdWeakClassDraft.smooth_fitted_subset_weak μX Phat pa hpa w l u CX CY₁ CY₂ W CW q r hs hb.1 hq hw hwmeas (εγ n) (εα n)
  have hMono : csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n small ≤
      csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n large := by
    simp only [csRiskAt,dif_pos hN]
    exact MainRateComponents.cs_minimax_mono_class χ n hN ξ _ small large hSub
  apply le_trans _ hMono
  simpa only [ite_true,add_comm ((εγ n : ℝ)*(εα n : ℝ)) ((εγ n : ℝ)^2)] using hBound


/-- [The source local-model predicate uses the full law reference (μ₁×μ₂)×μW and the corresponding slice reference μ₂×μW](goal). It fixes the actual positive anchor lower bound, half-anchor radius cap and identical law/slice density box through the local certificate; it does not itself prove application regularity. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the fixed anchor density](hyp:phat), [the candidate laws](hyp:laws), [the raw slice class](hyp:slices), [the actual anchor lower bound](hyp:anchorLower), [the locality radius](hyp:r), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u). -/
def SourceExamplesLocalModel {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (phat : (Z₁ × Z₂) × W → ℝ)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W)))
    (slices : Set (Z₂ × W → ℝ)) (anchorLower r l u : ℝ) : Prop :=
  AnchorLocalSliceCertificate ((μ₁.prod μ₂).prod μW) μ₂ μW phat laws slices anchorLower r l u

/-- [The source local-model predicate is equivalent to its local law-and-slice certificate on the same product geometry](goal). Every law, slice, anchor bound, radius and box parameter is unchanged. Use [the slicing-coordinate type](hyp:Z₁), [the second-coordinate type](hyp:Z₂), [the outcome type](hyp:W), [the slicing reference](hyp:μ₁), [the second-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the fixed anchor density](hyp:phat), [the candidate laws](hyp:laws), [the raw slice class](hyp:slices), [the actual anchor lower bound](hyp:anchorLower), [the locality radius](hyp:r), [the lower density parameter](hyp:l), [the upper density parameter](hyp:u). -/
lemma source_local_product_iff {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (phat : (Z₁ × Z₂) × W → ℝ)
    (laws : Set (ProbabilityMeasure ((Z₁ × Z₂) × W)))
    (slices : Set (Z₂ × W → ℝ)) (anchorLower r l u : ℝ) :
    SourceExamplesLocalModel μ₁ μ₂ μW phat laws slices anchorLower r l u ↔
      AnchorLocalSliceCertificate ((μ₁.prod μ₂).prod μW) μ₂ μW phat laws slices anchorLower r l u :=
  Iff.rfl

end Papers.GeneralFunctional.SourceLocalModelDraft

#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.AnchorLocalSliceCertificate
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.application_local_model
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.certificate_of_application_class
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.binary_slice_same_box
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.continuous_slice_same_box
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.SourceAtePinned
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.ApePinned
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.WadLocalC1Pinned
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.WadLocalCompatibleC1Pinned
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.EqdPinnedQuarter

#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.ate_pinned_certificate
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.ape_pinned_certificate
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.SourceExamplesLocalModel
#print axioms Papers.GeneralFunctional.SourceLocalModelDraft.source_local_product_iff
