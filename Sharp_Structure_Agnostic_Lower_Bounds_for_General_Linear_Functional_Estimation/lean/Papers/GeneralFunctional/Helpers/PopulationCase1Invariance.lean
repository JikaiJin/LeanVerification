module
public import Papers.GeneralFunctional.AEInvariantComponents
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.PopulationInvariance

/-! Regression invariance on an admitted common frame and its finite sign bumps. -/
public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationCase1Ports
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Suppose [raw regressions represent the reference regression classes on all admissible presentations](hyp:hVersions), [the anchor presentation is admissible](hyp:hAnchor), and [the two directions span an admissibly presented rectangle](hyp:hRect). With [training and target direction sizes](hyp:normG,normK), if [the regression class is constant on the entire first axis](hyp:hClass), [the comparison measure is absolutely continuous with respect to the reference](hyp:hν), [the cell-pair count is positive](hyp:hm), [the cells form a paired partition](hyp:hB), and [the time lies within the path cap](hyp:ha), then [normalizing the first direction and multiplying it by any paired sign bump leaves the raw regression equal to its anchor almost everywhere under the comparison measure](goal). -/
-- @node: population_case1_gamma_axis_invariance
lemma population_case1_gamma_axis_invariance
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (hVersions : ∀ R S f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γC R) (rawGamma valueγ f g))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (hClass : ∀ t : ℝ, |t| ≤ ct →
      γC (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = γC P)
    (ν : Measure (Z₁ × Z₂)) (hν : ν ≪ μ₁.prod μ₂)
    {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (a : ℝ) (ha : |a| ≤ ct) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let d₀ := normalizedRawDirection μ₁ μ₂ μW normG normK d
    rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ d₀).1 a)
      (Definitions.affineDensity q (modulateRaw ψ d₀).2 a) =ᵐ[ν] rawGamma valueγ p q := by
  have hRaw (t : ℝ) (ht : |t| ≤ ct) :
      rawGamma valueγ (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) =ᵐ[μ₁.prod μ₂] rawGamma valueγ p q := by
    have hAd := LawInvariantComponents.first_axis_admissible
      μ₁ μ₂ μW M model P Q p q d e ct hRect t ht
    have hAt := hVersions _ _ _ _ hAd
    rw [hClass t ht] at hAt
    exact selectedVersions_ae_eq (γC P) _ _ hAt (hVersions P Q p q hAnchor)
  have hBound (x : Z₁) : |Definitions.GeneralPairedBump m hm B hB signs x| ≤ 1 := by
    have h := PairedBumpComponents.bump_square_one hm B hB signs x
    nlinarith [sq_abs (Definitions.GeneralPairedBump m hm B hB signs x),
      abs_nonneg (Definitions.GeneralPairedBump m hm B hB signs x)]
  exact (AEInvariantComponents.normalized_gamma_invariant_ae
    μ₁ μ₂ μW normG normK p q valueγ d _
    (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
    a ct hBound ha hRaw).filter_mono hν.ae_le


/-- If [the interval cap is nonnegative](hyp:hct), [the anchor training marginal is absolutely continuous with respect to the reference measure](hyp:hAC), and [the regression has an anchor-invariant path with compatible versions](hyp:hInv), then [the anchor reference regression representative is square integrable under the anchor training marginal](goal). -/
-- @node: population_case1_anchor_gamma_memLp
lemma population_case1_anchor_gamma_memLp
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) (hct : 0 ≤ ct)
    (hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂)
    (hInv : PopulationModelRestriction.AnchorInvariantPath μ₁ μ₂ μW M model P Q p q
      (fun _ => μ₁.prod μ₂) (fun R _ => γC R) (fun z f _ => valueγ z f) d ct) :
    MemLp (γC P : Z₁ × Z₂ → ℝ) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) := by
  obtain ⟨p0,q0,e,v,_hp,_hq,_hg,_hk,hAll⟩ := hInv.1
  have hZero := hAll 0 (by simpa only [abs_zero] using hct)
  simp only [Definitions.affineDensity, zero_mul, add_zero,
    Case1GapComponents.signedPathLaw_time_zero] at hZero
  have hMem := hZero.2.1.2.choose
  have hEq := (selectedVersion_ae_eq _ _ hZero.2.2.2).filter_mono hAC.ae_le
  exact (memLp_congr_ae hEq).mp hMem

/-- Suppose [raw regressions represent their reference classes on all admissible presentations](hyp:hVersions), [the anchor presentation is admissible](hyp:hAnchor), and [the directions span an admissibly presented rectangle](hyp:hRect). With [training and target direction sizes](hyp:normG,normK), [a comparison measure absolutely continuous with respect to the reference](hyp:hν), [regression representatives equal to the anchor almost everywhere under that measure along the full first axis](hyp:hClass), [a positive cell-pair count](hyp:hm), [a paired partition](hyp:hB), and [a time within the cap](hyp:ha), [the raw regression along the normalized, sign-modulated first direction equals the anchor raw regression almost everywhere under the comparison measure](goal). -/
-- @node: population_case1_gamma_axis_invariance_anchor
lemma population_case1_gamma_axis_invariance_anchor
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (γC : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (hVersions : ∀ R S f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γC R) (rawGamma valueγ f g))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d e : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
    (hRect : PresentedRectangle μ₁ μ₂ μW M model P Q p q d e ct ct)
    (ν : Measure (Z₁ × Z₂)) (hν : ν ≪ μ₁.prod μ₂)
    (hClass : ∀ t : ℝ, |t| ≤ ct →
      (γC (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) :
        Z₁ × Z₂ → ℝ) =ᵐ[ν] (γC P : Z₁ × Z₂ → ℝ))
    {m : ℕ} (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B) (signs : Fin m → Bool)
    (a : ℝ) (ha : |a| ≤ ct) :
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let d₀ := normalizedRawDirection μ₁ μ₂ μW normG normK d
    rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ d₀).1 a)
      (Definitions.affineDensity q (modulateRaw ψ d₀).2 a) =ᵐ[ν] rawGamma valueγ p q := by
  have hRaw (t : ℝ) (ht : |t| ≤ ct) :
      rawGamma valueγ (Definitions.affineDensity p d.1 t)
        (Definitions.affineDensity q d.2 t) =ᵐ[ν] rawGamma valueγ p q := by
    have hAd := LawInvariantComponents.first_axis_admissible
      μ₁ μ₂ μW M model P Q p q d e ct hRect t ht
    exact ((selectedVersion_ae_eq _ _ (hVersions _ _ _ _ hAd)).filter_mono hν.ae_le).trans
      ((hClass t ht).trans
        ((selectedVersion_ae_eq _ _ (hVersions P Q p q hAnchor)).symm.filter_mono hν.ae_le))
  have hBound (x : Z₁) : |Definitions.GeneralPairedBump m hm B hB signs x| ≤ 1 := by
    have h := PairedBumpComponents.bump_square_one hm B hB signs x
    nlinarith [sq_abs (Definitions.GeneralPairedBump m hm B hB signs x),
      abs_nonneg (Definitions.GeneralPairedBump m hm B hB signs x)]
  have hc := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  exact AEInvariantComponents.scaled_alpha_invariant_ae ν p q (fun x f _ => valueγ x f)
    d _ (AEInvariantComponents.paired_bump_range_finite hm B hB signs) _ a ct
    (by simpa only [abs_of_pos hc.1] using hc.2) hBound ha hRaw

end Papers.GeneralFunctional.PopulationCase1Ports
