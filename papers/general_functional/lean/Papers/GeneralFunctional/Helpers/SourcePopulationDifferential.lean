module

public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents
public import Papers.GeneralFunctional.Helpers.AENuisanceVersions

/-! First, mixed and diagonal target formulas using the required regression-version agreement. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.SourcePopulationDifferential
open RieszExtensionSourceComputeRepair RieszExtensionCalculusRepair RieszExtensionTargetBackend
open NaturalDifferentialProposal TargetDifferentialComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)
    (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
    (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
    (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (H : Set (Z₁ × Z₂ → ℝ))
    (Γ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (r : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun A => Definitions.selectedGamma valueγ (p A))
local notation "α" => (fun A B => Definitions.selectedAlpha valueα (p A) (q B))


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [the chosen densities give an admissible anchor presentation](hyp:hAnchor),
[the anchor densities are bounded](hyp:hDensity), [the gauges satisfy the direction-norm axioms](hyp:hG,hK),
[the nuisance maps are twice L2 differentiable](hyp:hC2), [weak kernel and Riesz representation holds](hyp:hWeak),
[the domain moments are integrable](hyp:hMom), [the target agrees with its extension on available classes](hyp:hValues),
and [the regression versions agree with the law-indexed L2 classes](hyp:hGammaVersions).
For two raw directions with [a common compatible local law and density presentation](hyp:F),
[the first and mixed target derivative formulas hold, and when the directions coincide, regression invariance on a positive time interval forces zero diagonal target curvature](goal). -/
lemma source_compute_on_compatible_frame_gamma_versions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hGammaVersions : ∀ A B f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A)
          (Definitions.selectedGamma valueγ f))
    (d e : RawDirection (Z₁ × Z₂) W)
    (F : CompatibleLawPairFrame μ₁ μ₂ μW M p q coupling P Q normG normK r d e) :
    NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d ∧
    NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e ∧
    (e = d → ∀ ct : ℝ, 0 < ct →
      (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  classical
  have hC := hC2
  rw [← RawCommonVersionsProposal.nuisanceTwiceDifferentiable_anchor_congr
    μ₁ μ₂ μW M model (p P) F.p0 (q Q) F.q0 r F.p_ae F.q_ae normG normK valueγ valueα] at hC
  have hBase : RegularBase μ₁ μ₂ μW M model F.p0 F.q0 r P Q F.p0 F.q0 :=
    ⟨F.anchor, (ParametricPathComponents.density_distance_zero_of_ae _ F.p0 F.p0
      Filter.EventuallyEq.rfl).trans_le bot_le,
      (ParametricPathComponents.density_distance_zero_of_ae _ F.q0 F.q0
        Filter.EventuallyEq.rfl).trans_le bot_le⟩
  have hGamma := (hC P Q F.p0 F.q0 hBase).1
  have hVersion : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A) (rawGamma valueγ f g) := by
    intro A B f g hAd
    exact hGammaVersions A B f g hAd
  have hFirst := law_regression_first_of_compatible_direction μ₁ μ₂ μW M model F.p0 F.q0
    normG normK r P Q F.p0 F.q0 valueγ Γ hVersion F.d0 F.local_d (hGamma.2.1 F.d0 F.local_d)
  obtain ⟨aDeriv,haDeriv,hInner,hOuter⟩ := law_regression_mixed_of_compatible_rectangle
    μ₁ μ₂ μW M model F.p0 F.q0 normG normK r P Q F.p0 F.q0 valueγ Γ hVersion
    hGamma F.d0 F.e0 F.local_d F.local_e F.rectangle
  obtain ⟨a,b,ha,hb,hRect,_hDistance⟩ := F.rectangle
  obtain ⟨b₀,b₁,hDens⟩ := hDensity
  have hLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ F.p0 o := by
    filter_upwards [hDens.2.2.2.2.1,F.p_ae] with o ho heq
    simpa only [heq] using ho.1
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model P Q F.p0 F.q0 F.anchor
    normG normK hG hK F.d0 F.e0 F.local_d.1 F.local_e.1 b₀ hDens.2.2.1 hLower a b ha hb hRect
  obtain ⟨c,hc,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW P Q
    (p P) (q Q) hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 P := Lp.LpToLpOfMeasureLeSMul hc hBound
  let surface := fun s t => Γ (R.Ppath s t)
  let g := fun s t => T (surface s t)
  let inner := fun s => deriv (surface s) 0
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ (R.Ppath s t)) (γ (R.Ppath s t)) := by
    exact (hGammaVersions _ _ _ _ (Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      _ _ (R.in_model s t hs ht)))
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ Γ α
    νm νρ m₁ ρ H hWeak hMom χ hValues P Q R c hc hBound hVersions
  obtain ⟨O,hAffine⟩ := weak_local_continuous_target_operators (μ₁.prod μ₂) model κ γ α
    νm νρ m₁ ρ H hWeak hMom P Q R (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hTarget
  have hDG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.d0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := WithDensityᵥEq.congr_ae F.d_ae.1
  have hDK : (μ₁.prod μ₂).withDensityᵥ F.d0.2 =
      (μ₁.prod μ₂).withDensityᵥ d.2 := WithDensityᵥEq.congr_ae F.d_ae.2
  have hEG : ((μ₁.prod μ₂).prod μW).withDensityᵥ F.e0.1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 := WithDensityᵥEq.congr_ae F.e_ae.1
  have hEK : (μ₁.prod μ₂).withDensityᵥ F.e0.2 =
      (μ₁.prod μ₂).withDensityᵥ e.2 := WithDensityᵥEq.congr_ae F.e_ae.2
  have hFirstActual : HasDerivAt (fun s => surface s 0)
      (lawRegressionFirst (μ₁.prod μ₂) Γ P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)) 0 := by
    have hh := hFirst
    rw [← hFirst.deriv] at hh
    simpa only [surface,R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
      Case1GapComponents.signedPathLaw_time_zero,hDG,lawRegressionFirst] using hh
  have hInnerActual (s : ℝ) (hs : |s| < aDeriv) : HasDerivAt (surface s) (inner s) 0 := by
    exact (hInner s hs).differentiableAt.hasDerivAt
  have hOuterActual : HasDerivAt inner
      (lawRegressionSecond (μ₁.prod μ₂) Γ P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)) 0 := by
    have hh := hOuter
    rw [← hOuter.deriv] at hh
    simpa only [inner,surface,R,localRieszLawRectangle_of_presented_finite,hDG,hEG,lawRegressionSecond] using hh
  let v := lawRegressionFirst (μ₁.prod μ₂) Γ P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
  let du := lawRegressionSecond (μ₁.prod μ₂) Γ P
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1)
  have hFirstPop := reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
    (fun s => surface s 0) v hFirstActual
  have hInnerPop (s : ℝ) (hs : |s| < min R.a aDeriv) : HasDerivAt (g s) (T (inner s)) 0 :=
    reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
      (surface s) (inner s) (hInnerActual s (hs.trans_le (min_le_right _ _)))
  have hOuterPop := reference_class_derivative_to_population (μ₁.prod μ₂) P c hc hBound
    inner du hOuterActual
  have hFirstχ := local_continuous_target_first (μ₁.prod μ₂) model P Q R H m₁ O
    (fun s t => χ (R.Ppath s t) (R.Qpath s t)) g hAffine (T v) hFirstPop
  -- The mixed calculus only needs the smaller positive inner-derivative neighborhood.
  have hMixedχ : HasDerivAt (fun s => deriv (fun t => χ (R.Ppath s t) (R.Qpath s t)) 0)
      (O.A (T du) + O.B (T (inner 0)) + O.C (T v)) 0 := by
    have hProxy := TargetDifferentialComponents.affine_functional_mixed O.A O.B O.C g
      (fun s => T (inner s)) (T du) (T v) (min R.a aDeriv)
      (lt_min R.positive_a haDeriv) hInnerPop hOuterPop hFirstPop
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -R.a < (0:ℝ) by linarith [R.positive_a]) R.positive_a] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -R.b < (0:ℝ) by linarith [R.positive_b]) R.positive_b] with t ht
    exact hAffine s t (abs_lt.mpr hs).le (abs_lt.mpr ht).le
  have hDense := ((hWeak (P,Q) hAnchor.1).1).dense
  have hB : ExtendsDomainIntegral P H (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂) O.B := by
    intro f hf hF
    rw [O.first_direction_agreement f hf hF]
    apply integral_congr_ae
    filter_upwards [F.d_ae.2] with z hz
    change m₁ z f * F.d0.2 z = m₁ z f * d.2 z
    rw [hz]
  have hCext : ExtendsDomainIntegral P H (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂) O.C := by
    intro f hf hF
    rw [O.second_direction_agreement f hf hF]
    apply integral_congr_ae
    filter_upwards [F.e_ae.2] with z hz
    change m₁ z f * F.e0.2 z = m₁ z f * e.2 z
    rw [hz]
  have hEvalA (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f ∂(Q : Measure _)) hDense O.A O.anchor_agreement (μ₁.prod μ₂) c hc hBound x
  have hEvalB (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f * d.2 z ∂μ₁.prod μ₂) hDense O.B hB (μ₁.prod μ₂) c hc hBound x
  have hEvalC (x : Lp ℝ 2 (μ₁.prod μ₂)) := extended_integral_ref_class P H
    (fun f => ∫ z, m₁ z f * e.2 z ∂μ₁.prod μ₂) hDense O.C hCext (μ₁.prod μ₂) c hc hBound x
  refine ⟨?_,?_,?_⟩
  · unfold NaturalExtendedFirstFormula targetFirstRaw Definitions.TargetFirstDerivativeNotation
    rw [hEvalA,hEvalB]
    simpa only [R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
      Case1GapComponents.signedPathLaw_time_zero,hDG,hDK,g,surface,T,v,
      ContinuousLinearMap.comp_apply] using hFirstχ.deriv
  · unfold NaturalMixedFormula targetSecondRaw Definitions.MixedSecondDerivativeNotation
    rw [hEvalA,hEvalB,hEvalC]
    simpa only [R,localRieszLawRectangle_of_presented_finite,hDG,hDK,hEG,hEK,g,surface,inner,
      lawRegressionFirst,signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero,
      T,v,du,ContinuousLinearMap.comp_apply] using hMixedχ.deriv

  · intro hed ct hct hInv
    let cap := min R.a ct
    have hcap : 0 < cap := lt_min R.positive_a hct
    have hAffineAxis (s : ℝ) (hs : |s| ≤ cap) :
        χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) =
          O.B (T (Γ P)) * s + O.A (T (Γ P)) := by
      have hsR : |s| ≤ R.a := hs.trans (min_le_left _ _)
      have hsct : |s| ≤ ct := hs.trans (min_le_right _ _)
      have hh := hAffine s 0 hsR (by simpa using R.positive_b.le)
      have hClass : g s 0 = T (Γ P) := by
        dsimp only [g,surface,R,localRieszLawRectangle_of_presented_finite]
        simpa only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero,hDG]
          using congrArg T (hInv s hsct)
      rw [hClass] at hh
      have hh' : χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) s) =
          O.A (T (Γ P)) + s * O.B (T (Γ P)) := by
        simpa only [R,localRieszLawRectangle_of_presented_finite,signedTwoParameterLaw,
          Case1GapComponents.signedPathLaw_time_zero,hDG,hDK,zero_mul,add_zero] using hh
      rw [hh']; ring
    have hP (s : ℝ) (hs : |s| ≤ cap) : ∃ A : ProbabilityMeasure ((Z₁ × Z₂) × W),
        (A : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure +
          s • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 := by
      obtain ⟨A,B,hA,_hB,_hAd⟩ := hRect s 0 (hs.trans (min_le_left _ _)) (by simpa using hb.le)
      exact ⟨A,by simpa only [zero_smul,add_zero,hDG] using hA⟩
    have hQ (s : ℝ) (hs : |s| ≤ cap) : ∃ B : ProbabilityMeasure (Z₁ × Z₂),
        (B : Measure _).toSignedMeasure = (Q : Measure _).toSignedMeasure +
          s • (μ₁.prod μ₂).withDensityᵥ d.2 := by
      obtain ⟨A,B,_hA,hB,_hAd⟩ := hRect s 0 (hs.trans (min_le_left _ _)) (by simpa using hb.le)
      exact ⟨B,by simpa only [zero_smul,add_zero,hDK] using hB⟩
    have hSecond : HasDerivAt (fun s => deriv (fun t => χ
        (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) s t)
        (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2)
          ((μ₁.prod μ₂).withDensityᵥ d.2) s t)) 0)
        (targetSecondRaw μ₁ μ₂ μW P Q χ d d) 0 := by
      have hh := hMixedχ
      rw [← hMixedχ.deriv] at hh
      simpa only [R,localRieszLawRectangle_of_presented_finite,hDG,hDK,hEG,hEK,hed,
        targetSecondRaw,Definitions.MixedSecondDerivativeNotation] using hh
    exact diagonal_second_zero_of_affine P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ((μ₁.prod μ₂).withDensityᵥ d.2)
      χ cap (O.B (T (Γ P))) (O.A (T (Γ P))) _ hcap hP hQ hAffineAxis hSecond

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- For [the source anchor and density bounds](hyp:hAnchor,hDensity),
[the gauges satisfying the direction-norm axioms](hyp:hG,hK), [positive local and invariant caps](hyp:hr,ct,hct),
[convexity of the slice class](hyp:hConvex), [the source nuisance regularity](hyp:hC2),
[the weak Riesz/kernel data and domain moments](hyp:hWeak,hMom),
[the available-class definition of this same target](hyp:hValues), and
[the law-indexed regression-version agreement](hyp:hGammaVersions), [all finite feasible law directions have
first and diagonal formulas, all admitted finite pairs have the mixed formula,
and source-cap regression invariance gives zero diagonal target curvature](goal).
Only the first formula changes its off-domain target-direction term to the continuous extension.
The legacy mixed and diagonal formulas and their direction quantifiers are retained. -/
theorem SourceCompute2ndOrderDifferentialExtendedGammaVersions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (p P) (q Q))
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hDensity : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) P Q (p P) (q Q))
    (hC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p P) (q Q)
      normG normK r valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ H)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ H, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ H hWeak hMom χ)
    (hGammaVersions : ∀ A B f g,
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
        Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (Γ A)
          (Definitions.selectedGamma valueγ f))
    (hr : 0 < r) (hConvex : Convex ℝ M) (ct : ℝ) (hct : 0 < ct) :
    let S := {d | FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d}
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d} →
      NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S, ∀ e ∈ S, FeasibleLawPair μ₁ μ₂ μW model P Q d e →
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d,e} →
      NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e) ∧
    (∀ d ∈ S,
      Assumptions.TargetDerivativeSupport μ₁ μ₂ Q (marginalDensity μW (p P)) {d} →
      NaturalDiagonalFormula μ₁ μ₂ μW P Q χ Γ m₁ H d) ∧
    (∀ d ∈ S,
      (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
      targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
  have hPair (d e : RawDirection (Z₁ × Z₂) W)
      (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
      (he : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e)
      (hp : FeasibleLawPair μ₁ μ₂ μW model P Q d e) :
      NaturalExtendedFirstFormula μ₁ μ₂ μW P Q χ Γ m₁ H d ∧
      NaturalMixedFormula μ₁ μ₂ μW P Q χ Γ m₁ H d e ∧
      (e = d → ∀ ct : ℝ, 0 < ct →
        (∀ t : ℝ, |t| ≤ ct → Γ (signedPathLaw P
          (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) = Γ P) →
        targetSecondRaw μ₁ μ₂ μW P Q χ d d = 0) := by
    obtain ⟨F⟩ := compatible_frame_of_natural_pair μ₁ μ₂ μW M hConvex p q coupling
      P Q hAnchor.1 normG normK hG hK r hr d e hd he hp
    exact source_compute_on_compatible_frame_gamma_versions
      (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
      (p := p) (q := q) (coupling := coupling) (P := P)
      (Q := Q) (normG := normG) (normK := normK) (κ := κ)
      (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ)
      (H := H) (Γ := Γ)
      (valueγ := valueγ) (valueα := valueα) (χ := χ)
      (r := r)
      (hAnchor := hAnchor) (hG := hG) (hK := hK) (hDensity := hDensity)
      (hC2 := hC2) (hWeak := hWeak) (hMom := hMom) (hValues := hValues)
      (hGammaVersions := hGammaVersions) (d := d) (e := e) (F := F)
  have hDiagPair (d : RawDirection (Z₁ × Z₂) W)
      (hd : FiniteLawDirection μ₁ μ₂ μW model P Q normG normK d) :
      FeasibleLawPair μ₁ μ₂ μW model P Q d d := by
    obtain ⟨a,ha,hPath⟩ := hd.2
    exact law_path_diagonal_pair μ₁ μ₂ μW model P Q d a ha hPath
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd _hSupport
    exact (hPair d d hd.1 hd.1 (hDiagPair d hd)).1
  · intro d hd e he hp _hSupport
    exact (hPair d e hd.1 he.1 hp).2.1
  · intro d hd _hSupport
    exact diagonal_formula_of_mixed μ₁ μ₂ μW P Q χ Γ m₁ H d
      (hPair d d hd.1 hd.1 (hDiagPair d hd)).2.1
  · intro d hd hInv
    exact (hPair d d hd.1 hd.1 (hDiagPair d hd)).2.2 rfl ct hct hInv

end Papers.GeneralFunctional.SourcePopulationDifferential
