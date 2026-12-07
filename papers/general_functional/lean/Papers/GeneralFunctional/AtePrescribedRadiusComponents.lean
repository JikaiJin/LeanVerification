module
public import Papers.GeneralFunctional.Helpers.ExamplesModel
public import Papers.GeneralFunctional.AteApplicationComponents
public import Papers.GeneralFunctional.Case1FeasibilityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AtePrescribedRadiusComponents

/-- For [anchor arm masses](hyp:s₀,s₁), [candidate arm masses](hyp:t₀,t₁), [a cell lower bound](hyp:l), and [an overlap margin](hyp:c), assume [positive lower bound](hyp:hl), [the source margin range](hyp:hc), [both anchor masses at least twice the cell lower bound](hyp:hs₀,hs₁), [anchor overlap](hyp:hOverlap), and [both arm-mass errors at most l](hyp:he₀,he₁). [The candidate propensity lies between c/2 and 1-c/2](goal). Candidate arm masses and their sum are proved positive; weighted numerator bounds preserve the exact half-margin at the full prescribed error size. -/
lemma two_mass_overlap_half (s₀ s₁ t₀ t₁ l c : ℝ)
    (hl : 0 < l) (hc : Assumptions.AteConstant c)
    (hs₀ : 2 * l ≤ s₀) (hs₁ : 2 * l ≤ s₁)
    (hOverlap : c ≤ s₁ / (s₀ + s₁) ∧ s₁ / (s₀ + s₁) ≤ 1 - c)
    (he₀ : |t₀ - s₀| ≤ l) (he₁ : |t₁ - s₁| ≤ l) :
    c / 2 ≤ t₁ / (t₀ + t₁) ∧ t₁ / (t₀ + t₁) ≤ 1 - c / 2 := by
  have hs : 0 < s₀ + s₁ := by linarith
  have ht₀ : 0 < t₀ := by linarith [(abs_le.mp he₀).1]
  have ht₁ : 0 < t₁ := by linarith [(abs_le.mp he₁).1]
  have ht : 0 < t₀ + t₁ := add_pos ht₀ ht₁
  have hLower := (le_div_iff₀ hs).mp hOverlap.1
  have hUpper : c * (s₀ + s₁) ≤ s₀ := by
    have h := (div_le_iff₀ hs).mp hOverlap.2
    nlinarith
  have hc₀ : 0 ≤ c / 2 := by linarith [hc.1]
  have hc₁ : 0 ≤ 1 - c / 2 := by linarith [hc.2]
  have hw₀ : 0 ≤ (c / 2) * (s₀ + l - t₀) :=
    mul_nonneg hc₀ (by linarith [(abs_le.mp he₀).2])
  have hw₁ : 0 ≤ (1 - c / 2) * (t₁ - (s₁ - l)) :=
    mul_nonneg hc₁ (by linarith [(abs_le.mp he₁).1])
  have hw₂ : 0 ≤ (c / 2) * (s₁ + l - t₁) :=
    mul_nonneg hc₀ (by linarith [(abs_le.mp he₁).2])
  have hw₃ : 0 ≤ (1 - c / 2) * (t₀ - (s₀ - l)) :=
    mul_nonneg hc₁ (by linarith [(abs_le.mp he₀).1])
  constructor
  · apply (le_div_iff₀ ht).2
    nlinarith
  · apply (div_le_iff₀ ht).2
    nlinarith


/-- For [anchor and candidate binary joint densities](hyp:phat,p), [a covariate](hyp:x), [a cell lower bound](hyp:l), and [a margin](hyp:c), assume [positive lower bound](hyp:hl), [the source margin range](hyp:hc), [the lower bound on every anchor cell](hyp:hLower), [error at most l/2 in every candidate cell](hyp:hError), and [anchor propensity overlap](hyp:hOverlap). [The candidate propensity has overlap margin c/2](goal). Each two-cell arm sum changes by at most l, so the exact two-mass bound applies. -/
lemma propensity_overlap_of_cell_errors {X : Type*}
    (phat p : (X × Bool) × Bool → ℝ) (x : X) (l c : ℝ)
    (hl : 0 < l) (hc : Assumptions.AteConstant c)
    (hLower : ∀ d y : Bool, l ≤ phat ((x,d),y))
    (hError : ∀ d y : Bool, |p ((x,d),y) - phat ((x,d),y)| ≤ l / 2)
    (hOverlap : c ≤ binaryPropensity phat x ∧ binaryPropensity phat x ≤ 1 - c) :
    c / 2 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - c / 2 := by
  have hMassLower (d : Bool) : 2*l ≤ binaryTreatmentMass phat x d := by
    dsimp only [binaryTreatmentMass]
    linarith [hLower d false,hLower d true]
  have hMassError (d : Bool) :
      |binaryTreatmentMass p x d - binaryTreatmentMass phat x d| ≤ l := by
    dsimp only [binaryTreatmentMass]
    calc
      |p ((x,d),false) + p ((x,d),true) - (phat ((x,d),false) + phat ((x,d),true))| =
          |(p ((x,d),false)-phat ((x,d),false)) + (p ((x,d),true)-phat ((x,d),true))| := by
            congr 1
            ring
      _ ≤ |p ((x,d),false)-phat ((x,d),false)| + |p ((x,d),true)-phat ((x,d),true)| := abs_add_le _ _
      _ ≤ l := by linarith [hError d false,hError d true]
  exact two_mass_overlap_half
    (binaryTreatmentMass phat x false) (binaryTreatmentMass phat x true)
    (binaryTreatmentMass p x false) (binaryTreatmentMass p x true) l c hl hc
    (hMassLower false) (hMassLower true) hOverlap (hMassError false) (hMassError true)

/-- For [a covariate reference](hyp:μX), [anchor and candidate density functions](hyp:phat,p), [a lower bound](hyp:l), and [a margin](hyp:c), assume [positive l](hyp:hl), [the source margin range](hyp:hc), [almost-everywhere anchor cell lower bounds](hyp:hLower), [almost-everywhere anchor overlap](hyp:hOverlap), and [density-supremum error at most l/2](hyp:hDist). [Candidate propensity overlap c/2 holds almost everywhere under the covariate reference](goal). Existing essential-supremum bounds and the two finite Boolean sections place all four cell comparisons on one full-measure set for this candidate. -/
lemma ae_overlap_at_half_density_lower_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat p : (X × Bool) × Bool → ℝ) (l c : ℝ)
    (hl : 0 < l) (hc : Assumptions.AteConstant c)
    (hLower : ∀ᵐ o ∂binaryReference μX, l ≤ phat o)
    (hOverlap : ∀ᵐ x ∂μX, c ≤ binaryPropensity phat x ∧ binaryPropensity phat x ≤ 1 - c)
    (hDist : densityDistance (binaryReference μX) p phat ≤ ENNReal.ofReal (l / 2)) :
    ∀ᵐ x ∂μX, c / 2 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - c / 2 := by
  have hDiff := Case1FeasibilityComponents.ae_abs_of_top_bound (binaryReference μX)
    (fun o => p o - phat o) (l / 2) (half_pos hl).le hDist
  have hNestedLower := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hLower)
  have hNestedDiff := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hDiff)
  filter_upwards [hNestedLower,hNestedDiff,hOverlap] with x hxLower hxDiff hxOverlap
  apply propensity_overlap_of_cell_errors phat p x l c hl hc
  · intro d y
    exact Measure.ae_count_iff.mp (Measure.ae_count_iff.mp hxLower d) y
  · intro d y
    exact Measure.ae_count_iff.mp (Measure.ae_count_iff.mp hxDiff d) y
  · exact hxOverlap


/-- For [a covariate reference](hyp:μX), [an anchor law and raw density](hyp:Phat,phat) with [its representation certificate](hyp:_hp), [a joint cell lower bound](hyp:l), and [an overlap margin](hyp:c), assume [positive l](hyp:hl), [the source margin range](hyp:hc), [anchor lower bounds](hyp:hLower), and [anchor overlap](hyp:hOverlap), both almost everywhere. [Every represented candidate law within density distance l/2 has propensity between c/2 and 1-c/2 almost everywhere](goal). The radius is the source prescribed half lower bound, not an arbitrary supplied radius. The statement ranges over all valid density versions of every candidate, with no model subclass restriction. -/
theorem prescribed_radius_overlap {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool))
    (phat : (X × Bool) × Bool → ℝ)
    (_hp : RepresentsDensity (binaryReference μX) Phat phat)
    (l c : ℝ) (hl : 0 < l) (hc : Assumptions.AteConstant c)
    (hLower : ∀ᵐ o ∂binaryReference μX, l ≤ phat o)
    (hOverlap : ∀ᵐ x ∂μX, c ≤ binaryPropensity phat x ∧ binaryPropensity phat x ≤ 1 - c) :
    ∀ (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ),
      RepresentsDensity (binaryReference μX) P p →
      densityDistance (binaryReference μX) p phat ≤ ENNReal.ofReal (l / 2) →
      ∀ᵐ x ∂μX, c / 2 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - c / 2 := by
  intro _P p _hpCandidate hDist
  exact ae_overlap_at_half_density_lower_bound μX phat p l c hl hc hLower hOverlap hDist

/-- For [a covariate reference](hyp:μX), [a law-indexed raw density selection](hyp:p), [an anchor law](hyp:Phat), [a lower bound](hyp:l), and [a margin](hyp:c), assume [positive l](hyp:hl), [the source margin range](hyp:hc), [almost-everywhere lower bounds at the selected anchor](hyp:hLower), and [anchor overlap](hyp:hOverlap). [The existing Bk1 property is proved at radius l/2](goal). This retains the complete old selector-based clause while fixing its radius to the source value; no old ATE rate theorem is used. -/
lemma selector_bk1_at_prescribed_radius {X : Type*} [MeasurableSpace X]
    (μX : Measure X)
    (p : ProbabilityMeasure ((X × Bool) × Bool) → (X × Bool) × Bool → ℝ)
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (l c : ℝ)
    (hl : 0 < l) (hc : Assumptions.AteConstant c)
    (hLower : ∀ᵐ o ∂binaryReference μX, l ≤ p Phat o)
    (hOverlap : ∀ᵐ x ∂μX, c ≤ binaryPropensity (p Phat) x ∧
      binaryPropensity (p Phat) x ≤ 1 - c) :
    Assumptions.Bk1 μX p Phat (l / 2) c := by
  intro P hDist
  exact ae_overlap_at_half_density_lower_bound μX (p Phat) (p P) l c hl hc
    hLower hOverlap hDist

/-- For [a covariate reference](hyp:μX), [an anchor law and density](hyp:Phat,phat) with [representation](hyp:hp), [the source margin and marginal bounds](hyp:c,lX,uX), assume [the source margin range](hyp:hc), [the original anchor overlap conditions](hyp:hoverlap), and [the original anchor marginal bounds](hyp:hmarginal). [Every represented candidate within density distance lX*c^2/2 has propensity overlap c/2 almost everywhere](goal). The existing anchor-cell bound supplies lX*c^2 as a positive joint-density lower bound. The source full-radius overlap certificate is derived from the same existing ATE inputs, without altering the smaller radius used for its application and rate proof. -/
theorem ate_anchor_data_prescribed_overlap {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (Phat : ProbabilityMeasure ((X × Bool) × Bool))
    (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX : ℝ) (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX) :
    ∀ (P : ProbabilityMeasure ((X × Bool) × Bool)) (p : (X × Bool) × Bool → ℝ),
      RepresentsDensity (binaryReference μX) P p →
      densityDistance (binaryReference μX) p phat ≤ ENNReal.ofReal ((lX * c^2) / 2) →
      ∀ᵐ x ∂μX, c / 2 ≤ binaryPropensity p x ∧ binaryPropensity p x ≤ 1 - c / 2 := by
  have hl : 0 < lX*c^2 := mul_pos hmarginal.1 (sq_pos_of_pos hc.1)
  have hCells := AteApplicationComponents.anchor_binary_cell_bounds phat c lX uX
    hc hoverlap hmarginal
  apply prescribed_radius_overlap μX Phat phat hp (lX*c^2) c hl hc
  · exact ae_of_all _ (fun o => (hCells o.1.1 o.1.2 o.2).1)
  · exact ae_of_all _ hoverlap.1

end Papers.GeneralFunctional.AtePrescribedRadiusComponents

#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.two_mass_overlap_half
#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.propensity_overlap_of_cell_errors
#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.ae_overlap_at_half_density_lower_bound
#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.prescribed_radius_overlap
#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.selector_bk1_at_prescribed_radius
#print axioms Papers.GeneralFunctional.AtePrescribedRadiusComponents.ate_anchor_data_prescribed_overlap
