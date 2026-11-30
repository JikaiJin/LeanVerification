module
public import Papers.GeneralFunctional.WadPresentationRepair
public import Papers.GeneralFunctional.WadC1PresentationComponents
public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadC1RateComponents
open WadNormalizedVersionDraft WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft WadNormalizedTargetRegularitiesDraft WadNormalizedRateDraft

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [the quantified membership requirements `∀ x ∈ G, (fun dy => phat ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice). Then [The normalized WAD model is a subset of the declared local C1 no-shift model](goal).

In notation: `WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r ⊆ noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l / 2) (2 * u))`. -/
lemma normalized_model_subset_c1 {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (G : Set X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    normalizedModel μX l u Cd G Phat phat r ⊆
      noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)) := by
  intro PQ hPQ
  have hLaw := hPQ.1.1
  obtain ⟨w,hw,_⟩ := hLaw
  let p := normalizedSelector μX l u Cd G Phat phat PQ.1
  have hpP : RepresentsDensity (continuousReference μX) PQ.1 p := selector_represents μX l u Cd G Phat phat hp PQ.1 w hw
  have hReg := selector_regular_on_smooth μX l u Cd G Phat phat hp.1
    (WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd) hG hAnchorSlice PQ.1 ⟨p,hpP,hPQ.1.2⟩
  exact ⟨WadC1PresentationComponents.c1_application_of_good_slices μX phat l u Cd r hb.1 hd.1 G hGM hG PQ.1 hPQ.1.1 p hpP hReg.2.1,hPQ.2⟩

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`r` is positive](hyp:hr); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [`G` is measurable](hyp:hGM); [for almost every `x ∂μX`, `x` belongs to `G`](hyp:hG); [for every `x ∈ G`, `(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hAnchorSlice); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [There is one positive constant such that every permitted pair of tolerance sequences eventually has actual WAD minimax quantile risk at least that constant times the tolerance product plus inverse square-root sample size, on the local C1 no-shift class with the normalized selector and anchor nuisance fits](goal). -/
lemma c1_actual_lower_rate_new_selector {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let model := normalizedModel μX l u Cd G Phat phat r
  let full := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))
  have hIntegral := integral_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  have hEq := (target_representation μX l u Cd hb.1 G Phat phat hp r ω hω).2
  have hActual : ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false :=
    concrete_rate_congr_on_model model γ α Phat (trainingMarginal Phat) ξ cmin _ false χ
      (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq hIntegral
  exact concrete_rate_mono_model model full (normalized_model_subset_c1 μX l u Cd G Phat phat hp r hb hd hGM hG hAnchorSlice) χ γ α Phat (trainingMarginal Phat) ξ cmin _ false hActual

/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`Cd` is positive](hyp:hCd); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the nonnegative radiuss `εγ εα`](hyp:εγ,εα). Then [On the local C1 model, the original and normalized selectors give identical fitted uncertainty classes for the stated fits and tolerances](goal). -/
lemma fitted_class_eq_c1 {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (G : Set X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (hCd : 0 < Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (r : ℝ)
    (q q' : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (γhat αhat : X × ℝ → ℝ) (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let new := normalizedSelector μX l u Cd G Phat phat
    let model := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα =
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q' Q)) γhat αhat εγ εα := by
  let small := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))
  let large := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
  have hSub : small ⊆ large := fun PQ hPQ => ⟨WadC1PresentationComponents.c1_application_subset_weak μX phat r (l/2) (2*u) Cd hCd hPQ.1,hPQ.2⟩
  have hEq := full_weak_fitted_class_eq μX l u Cd G Phat phat hp ω hω r q q' γhat αhat εγ εα
  ext PQ
  by_cases hM : PQ ∈ small
  · have hL := hSub hM
    dsimp only [small] at hM
    dsimp only [large] at hL
    have hMem := Set.ext_iff.mp hEq PQ
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hL,true_and] at hMem
    simpa only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,true_and] using hMem
  · dsimp only [small] at hM
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,false_and]

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The actual WAD target and original selected nuisances satisfy the concrete lower-rate property on the C1-presentation no-shift local model, with the quadratic flag false](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := fun P _Q => Definitions.WadTarget μX P ω; ConcreteLowerRate χ γ α (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l / 2) (2 * u))) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma c1_original_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let pNew := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γOld := fun P => Definitions.selectedGamma continuousGammaSlice (pOld P)
  let γNew := fun P => Definitions.selectedGamma continuousGammaSlice (pNew P)
  let αOld := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pOld P) (q Q)
  let αNew := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pNew P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let full := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))
  have hγAnchor : γOld Phat=γNew Phat := by simp [γOld,γNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hαAnchor : αOld Phat (trainingMarginal Phat)=αNew Phat (trainingMarginal Phat) := by
    simp [αOld,αNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  obtain ⟨C,hC,hLarge⟩ := c1_actual_lower_rate_new_selector μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hClass : fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)=
      fittedUncertaintyClass full γNew αNew (γNew Phat) (αNew Phat (trainingMarginal Phat)) (εγ n) (εα n) := by
    have heq := fitted_class_eq_c1 μX l u Cd G Phat phat hp hd.1 ω hω r q q
      (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)
    simpa only [hγAnchor,hαAnchor] using heq
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤
    csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n
      (fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n))
  rw [hClass]
  exact h

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [positivity of `r`](hyp:hr); [the WAD anchor density lower and upper bounds (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb); [the WAD anchor dose differentiability and derivative bound (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [a nondegenerate covariate function family of order ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg); [the confidence level lying strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ); [positivity of `cmin`](hyp:hFloor). Then [The original WAD source assumptions give the concrete nonquadratic minimax lower rate on the full declared local C1 law model with the original weak-selector nuisances](goal). -/
lemma c1_lower_rate_source_assumptions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  obtain ⟨G,hGM,hG,hAnchorSlice⟩ := WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  exact c1_original_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor

/-- For [the measure `μX` on `X`](hyp:μX); [the real parameter `Cd`](hyp:Cd), [The law class consists of all laws with a represented nonnegative C1 density version satisfying the paper treatment-derivative budget, with no local density box or density-distance restriction](goal). -/
def c1Laws {X : Type*} [MeasurableSpace X] (μX : Measure X) (Cd : ℝ) :
    Set (ProbabilityMeasure ((X × ℝ) × Bool)) :=
  {P | ∃ p : (X × ℝ) × Bool → ℝ, RepresentsDensity (continuousReference μX) P p ∧
    WadC1PresentationComponents.c1Domain Cd p}

/-- [Every law in the local C1 density class belongs to the C1 law collection](goal). -/
lemma local_c1_class_subset {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (phat : (X × ℝ) × Bool → ℝ) (Cd r lo hi : ℝ) :
    applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r lo hi ⊆ c1Laws μX Cd := by
  rintro P ⟨p,hp,hC1,_hDist,_hBox⟩
  exact ⟨p,hp,hC1⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The actual WAD target and original selected nuisances satisfy the concrete lower-rate property on the full no-shift model indexed by c1Laws, with the quadratic flag false](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := fun P _Q => Definitions.WadTarget μX P ω; ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma full_c1_law_rate_source_assumptions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (c1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false  := by
  dsimp only
  let small := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat 1 (l/2) (2*u))
  let large := noShiftLocalModel (c1Laws μX Cd)
  have hSub : small ⊆ large := fun PQ hPQ => ⟨local_c1_class_subset μX phat Cd 1 (l/2) (2*u) hPQ.1,hPQ.2⟩
  have hRate := c1_lower_rate_source_assumptions μX Phat phat hp l u Cd 1 (by norm_num) hb hd ω hω hNondeg ξ cmin hξ hFloor
  exact concrete_rate_mono_model small large hSub _ _ _ Phat (trainingMarginal Phat) ξ cmin _ false hRate

/-- With [strict positivity of `l`](hyp:hl); [for every `x ∈ G`, membership of `(fun dy => p ((x, dy.1), dy.2))` in `wadSliceClass l u Cd`](hyp:hSlice), [The same cleared physical density has a C1 outcome regression at every covariate, including exceptional fibres](goal). -/
lemma clear_regression_c1 {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∀ x, ContDiffOn ℝ 1 (continuousRegression (WadC1PresentationComponents.clearBadFibres G p) x) (Set.Icc (0 : ℝ) 1) := by
  classical
  intro x
  by_cases hx : x ∈ G
  · have hF : continuousRegression (WadC1PresentationComponents.clearBadFibres G p) x =
        continuousGammaSlice x (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) := by
      funext d
      simp only [continuousRegression,continuousGammaSlice,WadC1PresentationComponents.clear_apply_of_mem G p x hx]
    rw [hF]
    exact WadSliceComponents.gamma_slice_c1 x _ l u Cd hl (hSlice x hx)
  · have hF : continuousRegression (WadC1PresentationComponents.clearBadFibres G p) x = (fun _ : ℝ => (0 : ℝ)) := by
      funext d
      simp only [continuousRegression,WadC1PresentationComponents.clear_apply_of_not_mem G p x hx,add_zero,div_zero]
    rw [hF]
    exact contDiffOn_const

/-- For [the covariate reference measure `μX`](hyp:μX), [the dose-derivative budget `Cd`](hyp:Cd), define [the class of laws admitting one represented physical density satisfying the C1 density domain and a C1 conditional regression at every covariate](goal).

A single represented physical density supplies both the paper C1 density condition and a C1 conditional regression at every covariate. -/
def compatibleC1Laws {X : Type*} [MeasurableSpace X] (μX : Measure X) (Cd : ℝ) :
    Set (ProbabilityMeasure ((X × ℝ) × Bool)) :=
  {P | ∃ p : (X × ℝ) × Bool → ℝ, RepresentsDensity (continuousReference μX) P p ∧
    WadC1PresentationComponents.c1Domain Cd p ∧
    ∀ x, ContDiffOn ℝ 1 (continuousRegression p x) (Set.Icc (0 : ℝ) 1)}

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice). Then [The normalized model is contained in the compatible-C1 no-shift local model](goal).

The conclusion in notation is `WadNormalizedAdmissibilityDraft.normalizedModel μX l u Cd G Phat phat r ⊆ noShiftLocalModel {P | P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u) ∧ P ∈ WadC1RateComponents.compatibleC1Laws μX Cd}`. -/
lemma normalized_model_subset_compatible_c1 {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (G : Set X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (r : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    normalizedModel μX l u Cd G Phat phat r ⊆
      noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd} := by
  intro PQ hPQ
  have hLaw := hPQ.1.1
  obtain ⟨w,hw,_⟩ := hLaw
  let p := normalizedSelector μX l u Cd G Phat phat PQ.1
  have hpP : RepresentsDensity (continuousReference μX) PQ.1 p := selector_represents μX l u Cd G Phat phat hp PQ.1 w hw
  have hReg := selector_regular_on_smooth μX l u Cd G Phat phat hp.1
    (WadAnchorComponents.anchor_weak_domain μX phat hp.1 Cd hd) hG hAnchorSlice PQ.1 ⟨p,hpP,hPQ.1.2⟩
  refine ⟨⟨hPQ.1.1,?_⟩,hPQ.2⟩
  exact ⟨WadC1PresentationComponents.clearBadFibres G p,
    WadC1PresentationComponents.clear_represents μX G hGM hG PQ.1 p hpP,
    WadC1PresentationComponents.clear_c1_domain G p l u Cd hb.1 hd.1 hReg.2.1,
    clear_regression_c1 G p l u Cd hb.1 hReg.2.1⟩

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The actual WAD target and normalized selected nuisances satisfy the concrete lower-rate property on the local weak WAD laws also admitting a compatible C1 presentation, with the quadratic flag false](goal).

The conclusion in notation is `have p := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := fun P _Q => Definitions.WadTarget μX P ω; ConcreteLowerRate χ γ α (noShiftLocalModel {P | P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u) ∧ P ∈ WadC1RateComponents.compatibleC1Laws μX Cd}) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma compatible_c1_actual_lower_rate_new_selector {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let model := normalizedModel μX l u Cd G Phat phat r
  let full := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
  have hIntegral := integral_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  have hEq := (target_representation μX l u Cd hb.1 G Phat phat hp r ω hω).2
  have hActual : ConcreteLowerRate χ γ α model Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false :=
    concrete_rate_congr_on_model model γ α Phat (trainingMarginal Phat) ξ cmin _ false χ
      (Definitions.CsTargetFunctional (wadLinearMap ω) γ) hEq hIntegral
  exact concrete_rate_mono_model model full (normalized_model_subset_compatible_c1 μX l u Cd G Phat phat hp r hb hd hGM hG hAnchorSlice) χ γ α Phat (trainingMarginal Phat) ξ cmin _ false hActual

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) Phat phat`)](hyp:hp); [continuous differentiability of the weight on the unit interval, unit-interval density normalization, and zero endpoint values (`WadWeight ω`)](hyp:hω); [the nonnegative error-radius parameters `εγ, εα`](hyp:εγ,εα). Then [The old and normalized selectors define exactly the same fitted uncertainty class on the model of weak laws admitting compatible C1 presentations, at every fit and both radii](goal).

In notation: `have old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have new := WadNormalizedSelectorDraft.normalizedSelector μX l u Cd G Phat phat; have model := noShiftLocalModel {P | P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u) ∧ P ∈ WadC1RateComponents.compatibleC1Laws μX Cd}; fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα = fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P)) (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q' Q)) γhat αhat εγ εα`. -/
lemma fitted_class_eq_compatible_c1 {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (l u Cd : ℝ) (G : Set X) (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (r : ℝ)
    (q q' : ProbabilityMeasure (X × ℝ) → X × ℝ → ℝ)
    (γhat αhat : X × ℝ → ℝ) (εγ εα : ℝ≥0) :
    let old := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let new := normalizedSelector μX l u Cd G Phat phat
    let model := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (old P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (old P) (q Q)) γhat αhat εγ εα =
    fittedUncertaintyClass model (fun P => Definitions.selectedGamma continuousGammaSlice (new P))
      (fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (new P) (q' Q)) γhat αhat εγ εα := by
  let small := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
  let large := noShiftLocalModel (applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
  have hSub : small ⊆ large := fun PQ hPQ => ⟨hPQ.1.1,hPQ.2⟩
  have hEq := full_weak_fitted_class_eq μX l u Cd G Phat phat hp ω hω r q q' γhat αhat εγ εα
  ext PQ
  by_cases hM : PQ ∈ small
  · have hL := hSub hM
    dsimp only [small] at hM
    dsimp only [large] at hL
    have hMem := Set.ext_iff.mp hEq PQ
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hL,true_and] at hMem
    simpa only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,true_and] using hMem
  · dsimp only [small] at hM
    simp only [fittedUncertaintyClass,Set.mem_ofPred_eq,hM,false_and]

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positivity `0 < r`](hyp:hr), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX,x ∈ G`](hyp:hG), and [the quantified identities and implications `∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd`](hyp:hAnchorSlice), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The actual WAD target and original anchored selected nuisances satisfy the concrete lower-rate property on the local weak law class restricted to laws with a compatible C1 presentation, with quadratic flag false Explicitly, one positive C works for every pair of vanishing radii eventually bounded below by cmin/√n, with a sequence-dependent threshold after which the fitted-class minimax quantile risk is at least C(εγ(n)εα(n)+1/√n)](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := fun P _Q => Definitions.WadTarget μX P ω; ConcreteLowerRate χ γ α (noShiftLocalModel {P | P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u) ∧ P ∈ WadC1RateComponents.compatibleC1Laws μX Cd}) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma compatible_c1_original_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX,x ∈ G)
    (hAnchorSlice : ∀ x ∈ G,(fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let pNew := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γOld := fun P => Definitions.selectedGamma continuousGammaSlice (pOld P)
  let γNew := fun P => Definitions.selectedGamma continuousGammaSlice (pNew P)
  let αOld := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pOld P) (q Q)
  let αNew := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pNew P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let full := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
  have hγAnchor : γOld Phat=γNew Phat := by simp [γOld,γNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hαAnchor : αOld Phat (trainingMarginal Phat)=αNew Phat (trainingMarginal Phat) := by
    simp [αOld,αNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  obtain ⟨C,hC,hLarge⟩ := compatible_c1_actual_lower_rate_new_selector μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hN⟩ := hLarge εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hClass : fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)=
      fittedUncertaintyClass full γNew αNew (γNew Phat) (αNew Phat (trainingMarginal Phat)) (εγ n) (εα n) := by
    have heq := fitted_class_eq_compatible_c1 μX l u Cd G Phat phat hp ω hω r q q
      (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n)
    simpa only [hγAnchor,hαAnchor] using heq
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤
    csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n
      (fittedUncertaintyClass full γOld αOld (γOld Phat) (αOld Phat (trainingMarginal Phat)) (εγ n) (εα n))
  rw [hClass]
  exact h

/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the covariate reference admitting the specified nondegeneracy structure with parameter ten (`Assumptions.WadSlicingNondegeneracy μX`)](hyp:hNondeg), and [the confidence level strictly between one half and one (`Assumptions.ExamplesQuantileLevel ξ`)](hyp:hξ), and [positivity `0 < cmin`](hyp:hFloor). Then [The actual WAD target and original selected nuisances satisfy the concrete lower-rate property on the full no-shift model of laws admitting compatible C1 presentations, with quadratic flag false Explicitly, one positive C works for every pair of vanishing radii eventually bounded below by cmin/√n, with a sequence-dependent threshold after which the fitted-class minimax quantile risk is at least C(εγ(n)εα(n)+1/√n)](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q); have χ := fun P _Q => Definitions.WadTarget μX P ω; ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.compatibleC1Laws μX Cd)) Phat (trainingMarginal Phat) ξ cmin ⋯ false`. -/
lemma full_compatible_c1_law_rate_source_assumptions {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRate χ γ α
      (noShiftLocalModel (compatibleC1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false   := by
  dsimp only
  obtain ⟨G,hGM,hG,hAnchorSlice⟩ := WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  let small := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat 1 (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
  let large := noShiftLocalModel (compatibleC1Laws μX Cd)
  have hSub : small ⊆ large := fun PQ hPQ => ⟨hPQ.1.2,hPQ.2⟩
  have hRate := compatible_c1_original_lower_rate μX Phat phat hp l u Cd 1 (by norm_num) hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ cmin hξ hFloor
  exact concrete_rate_mono_model small large hSub _ _ _ Phat (trainingMarginal Phat) ξ cmin _ false hRate


-- keep: Currently unused saved-checkpoint/API compatibility endpoint represented_regression_version_ae in WadC1RateComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With [`phat` representing the density of `Phat` relative to `(continuousReference μX)`](hyp:hAnchor); [`p` representing the density of `P` relative to `(continuousReference μX)`](hyp:hp), [The physical regression from any represented density is an AE version of the original statistical regression selector](goal). -/
lemma represented_regression_version_ae {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hAnchor : RepresentsDensity (continuousReference μX) Phat phat) (Cd : ℝ)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    Definitions.selectedGamma continuousGammaSlice
      (anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P) =ᵐ[μX.prod intervalReference]
        (fun z => continuousRegression p z.1 z.2) := by
  let : SigmaFinite intervalReference := by unfold intervalReference; infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference; infer_instance
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat P
  have hOld := AteApplicationComponents.anchored_application_density_represents
    (continuousReference μX) (WadWeakDomain μX Cd) Phat phat hAnchor P p hp
  have hEq : pOld =ᵐ[continuousReference μX] p :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ P pOld hOld).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ P p hp)
  exact (WadOwnerComponents.nuisance_congr_ae μX pOld p (fun _ => 0) (fun _ => 0) (fun _ => 0) hEq).1

-- keep: Currently unused saved-checkpoint/API compatibility endpoint cleared_classical_derivative_ibp in WadC1RateComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`l` is positive](hyp:hl); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω). Then [The same physical regression satisfies the classical weighted derivative identity at every covariate, using the original boundary-zero weight](goal). -/
lemma cleared_classical_derivative_ibp {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ) (hl : 0 < l)
    (hSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (x : X) :
    (∫ d in (0 : ℝ)..1, ω d * derivWithin
      (continuousRegression (WadC1PresentationComponents.clearBadFibres G p) x) (Set.Icc 0 1) d) =
      ∫ d in (0 : ℝ)..1, -derivWithin ω (Set.Icc 0 1) d *
        continuousRegression (WadC1PresentationComponents.clearBadFibres G p) x d := by
  have hf := clear_regression_c1 G p l u Cd hl hSlice x
  have hEq := WeakSmoothComponents.c1_operator_ae hf
  have hI := ApplicationDensityComponents.interval_integral_eq_of_interval_ae
    ((EventuallyEq.rfl : ω =ᵐ[intervalReference] ω).fun_mul hEq) 1 (by norm_num)
  exact hI.trans (WadAnchorComponents.weighted_weak_integration_by_parts hf hω)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint compatible_c1_class_subset_c1 in WadC1RateComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- [A compatible C1 density and regression witness also satisfies the literal C1 density criterion](goal). -/
lemma compatible_c1_class_subset_c1 {X : Type*} [MeasurableSpace X] (μX : Measure X) (Cd : ℝ) :
    compatibleC1Laws μX Cd ⊆ c1Laws μX Cd := by
  rintro P ⟨p,hp,hC1,_hRegression⟩
  exact ⟨p,hp,hC1⟩

end Papers.GeneralFunctional.WadC1RateComponents