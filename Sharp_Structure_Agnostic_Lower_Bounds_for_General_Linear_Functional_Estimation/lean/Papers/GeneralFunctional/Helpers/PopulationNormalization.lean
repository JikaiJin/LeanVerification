module
public import Papers.GeneralFunctional.AlignmentV2SupportComponents
public import Papers.GeneralFunctional.Helpers.PopulationDirectionPackage

/-! Normalization with globally population-valued auxiliary nuisances. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationNormalization
open RawCommonVersionsProposal Case1FeasibilityComponents LateF4ChoiceRepair
open LawCoveredPeanoSourceRepair
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- For [the three reference measures](hyp:μ₁,μ₂,μW), [the training and target laws](hyp:P,Q),
[a population-square-integrable auxiliary nuisance assigned to each pair of laws](hyp:α),
[a pair of density perturbations](hyp:d) and [a time cap](hyp:ct),
[population invariance](goal) means that, at every time whose absolute value is at most the cap,
[the training law follows its signed density perturbation](step:1),
[the target law follows its signed density perturbation](step:2), and
[the auxiliary function at these perturbed laws agrees with its anchor value almost everywhere
under the perturbed training marginal](step:3). -/
def populationInvariantOn
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (α : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R) -- @realizes \alpha(population L2 carrier)
    (d : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct →
    let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
    let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
    (α R S : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
      (α P Q : Z₁ × Z₂ → ℝ)

/-- If [the scaling factor has absolute value at most one](hyp:hc),
[the new time cap is no larger than the old cap](hyp:hab), and
[the auxiliary nuisance is invariant along the original perturbation up to the old cap](hyp:h),
then [it is invariant along the scaled perturbation up to the new cap](goal). -/
lemma population_invariant_scale_to_cap
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (α : (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 R) -- @realizes \alpha(population L2 carrier)
    (d : RawDirection (Z₁ × Z₂) W) (c a b : ℝ)
    (hc : |c| ≤ 1) (hab : a ≤ b)
    (h : populationInvariantOn μ₁ μ₂ μW P Q α d b) :
    populationInvariantOn μ₁ μ₂ μW P Q α (scaleRaw c d) a := by
  intro t ht
  have hOld := h (t*c) (contraction_time_bound c a b t hc hab ht)
  have hP : signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw c d).1) t =
      signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (t*c) := by
    simp only [scaleRaw,density_scale,Case1RiskComponents.signed_path_scale]
  have hQ : signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (scaleRaw c d).2) t =
      signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) (t*c) := by
    simp only [scaleRaw,density_scale,Case1RiskComponents.signed_path_scale]
  have transport (R R' : ProbabilityMeasure ((Z₁ × Z₂) × W))
      (S S' : ProbabilityMeasure (Z₁ × Z₂)) (hR : R = R') (hS : S = S')
      (hh : (α R' S' : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R' : Measure (Z₁ × Z₂))]
        (α P Q : Z₁ × Z₂ → ℝ)) :
      (α R S : Z₁ × Z₂ → ℝ) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
        (α P Q : Z₁ × Z₂ → ℝ) := by
    subst R'; subst S'; exact hh
  exact transport _ _ _ _ hP hQ hOld

section Geometry
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) →
    ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P) -- @realizes \alpha(population L2 carrier)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- For [the finite family size and original/selected directions](hyp:k,original,normalized)
and [the invariance, modulation, two-step and selected caps](hyp:ct,rmod,rtwo,a),
[certify actual selected model law segments and preservation of the supplied original
rectangles, centered modulations, law-L2 invariant classes and nonzero mixed curvature](goal).
Only the four source two-step directions are asserted by this interface; the parametric
first-order branch retains its separate local-radius proof. -/
def PopulationNormalizationGeometry (k : ℕ)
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
  (∀ i, populationInvariantOn μ₁ μ₂ μW P Q αClass (original i) ct →
    populationInvariantOn μ₁ μ₂ μW P Q αClass (normalized i) a) ∧
  (∀ i j, targetSecondRaw μ₁ μ₂ μW P Q χ (original i) (original j) ≠ 0 →
    targetSecondRaw μ₁ μ₂ μW P Q χ (normalized i) (normalized j) ≠ 0)

/-- For [the actual direction norms](hyp:normG,normK),
[a nonempty finite original family](hyp:k,original) and
[the source caps and derivative constants](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂),
[choose positively scaled directions, one common cap and the exact Ceta value,
with all numerical bounds and actual law/class/curvature preservation](goal).
Arbitrary inhabitants need no factor-at-most-one restriction; their geometry is certified. -/
-- @node: def:normalized-directions-and-scales
def PopulationGeometryNormalizationChoice
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (k : ℕ) (original : Fin k → RawDirection (Z₁ × Z₂) W)
    (r b₀ ct rmod rtwo L₁ L₂ : ℝ) : Type _ :=
  {out : (Fin k → RawDirection (Z₁ × Z₂) W) × ℝ × ℝ //
    0 < k ∧
    (∀ i, ∃ c : ℝ, 0 < c ∧ out.1 i = scaleRaw c (original i) ∧
      NormalizationBounds μ₁ μ₂ μW normG normK r b₀ ct rmod rtwo L₁ L₂
        (out.1 i,out.2.1,out.2.2)) ∧
    PopulationNormalizationGeometry μ₁ μ₂ μW model P Q γClass αClass χ k original out.1
      ct rmod rtwo out.2.1}

/-- Given [direction norms and their laws](hyp:normG,normK,hG,hK),
[a nonempty original family with finite direction norms](hyp:k,hCount,original,hFinite),
[the source caps and constants](hyp:r,b₀,ct,rmod,rtwo,L₁,L₂),
[positive caps and nonnegative derivative constants](hyp:hr,hb₀,hct,hmod,htwo,hL₁,hL₂)
and [the original actual law segments](hyp:hOriginalPaths),
[construct a geometry-qualified choice at the existing canonical numerical values](goal).
The proof derives normalized geometry from the original paths and existing scaling
identities; it takes no desired normalized-geometry premise. -/
-- keep: Earlier canonical normalization-choice constructor retained for finite
-- direction-geometry API compatibility.
noncomputable def canonicalPopulationGeometryNormalizationChoice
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
    PopulationGeometryNormalizationChoice μ₁ μ₂ μW model P Q γClass αClass χ normG normK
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
  · change PopulationNormalizationGeometry μ₁ μ₂ μW model P Q γClass αClass χ k original normalized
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
      exact population_invariant_scale_to_cap μ₁ μ₂ μW P Q αClass
        (original i) (factors i) a ct (hAbs i) hact' hInv
    · intro i j hNonzero
      change targetSecondRaw μ₁ μ₂ μW P Q χ
        (normalizedRawDirection μ₁ μ₂ μW normG normK (original i))
        (normalizedRawDirection μ₁ μ₂ μW normG normK (original j)) ≠ 0
      exact Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK P Q χ
        (original i) (original j) hNonzero

end Geometry
end Papers.GeneralFunctional.PopulationNormalization
