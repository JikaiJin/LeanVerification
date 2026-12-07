module

public import Papers.GeneralFunctional.Helpers.AENuisanceVersions
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.AlignmentV2CommonMainComponents
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-!
# Law and raw invariance with almost-everywhere output versions

Only the owner signature changes in these bridges. All common presentations,
full closed intervals, density identities and fixed-time a.e. agreements remain.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AERawInvariance
open LawInvariantComponents RawCommonVersionsProposal RieszExtensionTargetBackend

section Generic
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) →
    Lp ℝ 2 (μ₁.prod μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)


/-- For first (μ₁) and second (μ₂) covariate references and an outcome reference (μW), fix the slice class (M), law model (model), training (Phat) and target (Qhat) anchors, training (p) and target (q) density selectors, and supplied training (phat) and target (qhat) anchor presentations. The [anchor admissibility](hyp:hAnchor), [a.e. owner version certificate](hyp:hOwner), [shared feasible-direction data](hyp:hDirs), and [two-step rectangle condition](hyp:hRect) establish [equivalence of law-class invariance and fixed-time raw almost-everywhere invariance](goal). The comparison connects the statistical classes γClass and αClass with slice classes Γγ and Γα and raw value maps valueγ and valueα. It retains the prescribed training and target size functions normG and normK and the same four directions d₀, d₁, e₀ and e₁. The equivalence holds on the complete common closed interval (ct), including its endpoints, with an almost-everywhere equality at each fixed time. -/
lemma law_invariance_iff_raw_ae
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat phat qhat)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK
      d₀ d₁ e₀ e₁ ct)
    (hRect : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat
      d₀ d₁ e₀ e₁ ct) :
    LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct ↔
      AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) phat qhat
        valueγ valueα d₀ e₀ ct := by
  have hRects := original_rectangles μ₁ μ₂ μW M model Phat Qhat p q phat qhat
    normG normK d₀ d₁ e₀ e₁ ct hDirs hRect
  have hAdG := first_axis_admissible μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ ct hRects.1
  have hAdE := first_axis_admissible μ₁ μ₂ μW M model Phat Qhat phat qhat e₀ e₁ ct hRects.2
  have hBase := hOwner Phat Qhat phat qhat hAnchor
  constructor
  · intro hLaw t ht
    have hG := hOwner _ _ _ _ (hAdG t ht)
    have hE := hOwner _ _ _ _ (hAdE t ht)
    exact ⟨(selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hG.1 hBase.1).mp (hLaw t ht).1,
      (selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hE.2.1 hBase.2.1).mp (hLaw t ht).2⟩
  · intro hAE t ht
    have hG := hOwner _ _ _ _ (hAdG t ht)
    have hE := hOwner _ _ _ _ (hAdE t ht)
    exact ⟨(selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hG.1 hBase.1).mpr (hAE t ht).1,
      (selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hE.2.1 hBase.2.1).mpr (hAE t ht).2⟩
end Generic

section Common
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M ps qs coupling


variable [SigmaFinite μ₁] [SigmaFinite μ₂]


/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw), [the global/fibre a.e. L2-version compatibility](hyp:hOwner), [the statistical nuisance-class invariances](hyp:hInv). [On the internal quarter-sized time cap, the common raw regression is invariant almost everywhere along the first common direction and the raw auxiliary along the third common direction](goal). -/
lemma commonMain_raw_invariance
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hInv : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) C.p0 C.q0 valueγ valueα
      (C.e 0) (C.e 2) (ct/4) := by
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hD := commonMain_directions μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hR := commonMain_rectangles μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hI := commonMain_law_invariance μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw γClass αClass hInv
  exact (law_invariance_iff_raw_ae
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (Phat := Phat) (Qhat := Qhat) (p := ps) (q := qs) (phat := C.p0) (qhat := C.q0)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (ct := ct/4)
    C.anchor_admissible hOwner hD hR).mp hI
end Common

section Axis
open Filter ProbabilityTheory
open scoped NNReal Topology
open RieszExtensionCalculusRepair RawCommonVersionsProposal
open Case1FeasibilityComponents Case1GapComponents Case1RiskComponents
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

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- From [the admissible anchor and density bounds](hyp:hAnchor,hDensity),
[direction norm and modulation laws](hyp:hG,hK,hModG,hModK),
[finite feasible directions and their actual centered rectangles](hyp:hDirections,hRectangle),
[the source regression invariance and nonzero mixed curvature](hyp:hInvariant,hMixed),
[the a.e. selected-version owner](hyp:hOwner),
[the weak Riesz family and on-domain moment integrability](hyp:hWeak,hMom),
[the same target's available-class VALUE definition](hyp:hValues),
and [a positive balanced paired partition](hyp:m,hm,B,hB,hPart),
[derive full-source-cap target affinity for every source sign vector](goal).
No target-affinity or rate assumption is supplied. -/
lemma source_gamma_axis_affine_for_partitions
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (hDensity : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      Phat Qhat p0 q0 b₀ b₁)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ g : (Z₁ × Z₂) × W → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) →
        normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * g o)) ≤
          ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (hModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) →
      ∀ k : Z₁ × Z₂ → ℝ, Integrable k (μ₁.prod μ₂) →
        normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
          ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (hDirections : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q
      normG normK d₀ d₁ e₀ e₁ ct)
    (hRectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (hInvariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0
      valueγ valueα d₀ e₀ ct)
    (hMixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (hOwner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (hWeak : WeakFixedKernelRieszObjects model κ γ α νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γ α νm νρ m₁ ρ domain hWeak hMom χ)
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁)
    (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B) :
    ∀ signs : Fin m → Bool,
      let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let ψ := Definitions.GeneralPairedBump m hm B hB signs
      let u := modulateRaw ψ dd.1
      ∃ A B : ℝ, ∀ t : ℝ, |t| ≤ ct →
        χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
          (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = A * t + B := by
  intro signs
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  have hct : 0 < ct := hDirections.1
  have hI : 0 < targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2 :=
    oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ hMixed.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one hm B hB signs z
    change ψ z ^ 2 = 1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hfd₀ := (hDirections.2 d₀ (by simp)).1
  have hfd₁ := (hDirections.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK hG hK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK hG hK hModG hModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hCenters := case1_partition_centered μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 hm B hB hPart signs
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct :=
    oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ψ ct
      ((hRectangle ψ hmψ hbψ).1) hCenters hI
  let R := localRieszLawRectangle_of_presented_finite μ₁ μ₂ μW M model Phat Qhat p0 q0
    hAnchor normG normK hG hK u₀ u₁ hu₀.1 hu₁.1 b₀ hDensity.2.2.1
      (hDensity.2.2.2.2.1.mono fun _ hx => hx.1) ct ct hct hct hRect
  obtain ⟨c₀,hc₀,hBound₀⟩ := TargetDifferentialComponents.anchor_marginal_reference_domination
    (μ₁.prod μ₂) μW Phat Qhat p0 q0 hAnchor.2.1 hAnchor.2.2.1 b₀ b₁ hDensity.2.2.1
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.1)
    (hDensity.2.2.2.2.1.mono fun _ hx => hx.2)
  have hVersions (s t : ℝ) (hs : |s| ≤ R.a) (ht : |t| ≤ R.b) :
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass (R.Ppath s t)) (γ (R.Ppath s t)) := by
    have hSelected := feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (R.Ppath s t) (R.Qpath s t) (R.in_model s t hs ht)
    exact (hOwner _ _ _ _ hSelected).1
  have hTarget := local_identification_of_available_extension_values (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom χ hValues Phat Qhat R c₀ hc₀ hBound₀ hVersions
  have hClassInvariant (s : ℝ) (hs : |s| ≤ R.a) : γClass (R.Ppath s 0) = γClass Phat := by
    have hAd := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁
      ct ct s 0 hRect hs (by simpa using hct.le)
    have hLocal := (hOwner _ _ _ _ hAd).1
    have hOrigin := (hOwner _ _ _ _ hAnchor).1
    have hDensity : Definitions.twoParameterDensity p0 u₀.1 u₁.1 s 0 =
        Definitions.affineDensity p0 u₀.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    rw [hDensity] at hLocal
    apply (LawInvariantComponents.selected_class_eq_iff (μ₁.prod μ₂) _ _ _ _ hLocal hOrigin).2
    exact AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK p0 q0 valueγ
      d₀ ψ (AEInvariantComponents.paired_bump_range_finite hm B hB signs) s ct hbψ hs
      (fun t ht => (hInvariant t ht).1)
  obtain ⟨A,B,hAffine⟩ := local_axis_affine_from_reference_identification (μ₁.prod μ₂) model κ γ γClass
    α νm νρ m₁ ρ domain hWeak hMom Phat Qhat R c₀ hc₀ hBound₀ χ hTarget hClassInvariant
  refine ⟨A,B,?_⟩
  intro t ht
  have h := hAffine t ht
  change χ (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1)
      (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) t 0)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2)
      ((μ₁.prod μ₂).withDensityᵥ u₁.2) t 0) = A * t + B at h
  simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using h

end Axis

end Papers.GeneralFunctional.AERawInvariance
