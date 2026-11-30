module

public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.AECase1GapComponents
public import Papers.GeneralFunctional.Helpers.Parametric
public import Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
public import Papers.GeneralFunctional.Case2SourceInvariantBindingDraft
public import Papers.GeneralFunctional.LawMixedBias
public import Papers.GeneralFunctional.LawMain
public import Papers.GeneralFunctional.T4
public import Papers.GeneralFunctional.Helpers.OverviewUpper
public import Papers.GeneralFunctional.FixedKernelSourceComponents

/-!
# GroundedStatementComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

-- BEGIN formalization/checks/grounded_statement_source_repairs/GroundedOwnerClassBridges.lean
section GroundedPacketPart0
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.GroundedOwnerClassBridges
/-- For [the fixed reference for L2 classes](hyp:μ), [the designated L2 class](hyp:c), [the raw selected version](hyp:f), [the selected-L2-version certificate](hyp:h), [the selected raw version equals the canonical representative of its designated L2 class almost everywhere under μ](goal). -/
lemma selected_version_ae_class {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : Lp ℝ 2 μ) (f : X → ℝ)
    (h : Assumptions.IsSelectedL2Version μ c f) : f =ᵐ[μ] (c : X → ℝ) := by
  obtain ⟨hf, heq⟩ := h.2
  have he := hf.coeFn_toLp
  rw [heq] at he
  exact he.symm
end Papers.GeneralFunctional.GroundedOwnerClassBridges
namespace Papers.GeneralFunctional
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

omit [SigmaFinite μW] in
/-- For [the original global and fibre selected-version owner condition](hyp:hOwner), [the training law](hyp:P), [the target covariate law](hyp:Q), [membership of the actual pair in the model](hyp:hmem), [the selected regression and auxiliary equal their owner-designated L2 representatives almost everywhere under the product covariate reference](goal). -/
lemma selected_nuisances_are_owner_classes
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hmem : (P,Q) ∈ model) :
    γ P =ᵐ[μ₁.prod μ₂] (γClass P : Z₁ × Z₂ → ℝ) ∧
    α P Q =ᵐ[μ₁.prod μ₂] (αClass P Q : Z₁ × Z₂ → ℝ) := by
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling P Q hmem
  obtain ⟨hg, ha, _⟩ := hOwner.raw P Q (p P) (q Q) hSel
  exact ⟨GroundedOwnerClassBridges.selected_version_ae_class _ _ _ hg,
    GroundedOwnerClassBridges.selected_version_ae_class _ _ _ ha⟩

/-- For [the original global and fibre selected-version owner condition](hyp:hOwner), [the training law](hyp:P), [the target covariate law](hyp:Q), [membership of the actual pair in the model](hyp:hmem), [the same selected regression and auxiliary equal their owner-designated representatives almost everywhere under the actual training marginal](goal). -/
lemma selected_nuisances_are_owner_classes_training_ae
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model
      γClass αClass Γγ Γα valueγ valueα p q)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hmem : (P,Q) ∈ model) :
    γ P =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))] (γClass P : Z₁ × Z₂ → ℝ) ∧
    α P Q =ᵐ[(trainingMarginal P : Measure (Z₁ × Z₂))] (αClass P Q : Z₁ × Z₂ → ℝ) := by
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling P Q hmem
  have hm := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (p P) hSel.2.1
  have hAC : (trainingMarginal P : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  have h := selected_nuisances_are_owner_classes μ₁ μ₂ μW M p q coupling
    γClass αClass Γγ Γα valueγ valueα hOwner P Q hmem
  exact ⟨h.1.filter_mono hAC.ae_le, h.2.filter_mono hAC.ae_le⟩
end Papers.GeneralFunctional

end GroundedPacketPart0
-- END formalization/checks/grounded_statement_source_repairs/GroundedOwnerClassBridges.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Case1FunctionalValueGapGrounded.lean
section GroundedPacketPart1
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

-- keep: Currently unused saved-checkpoint/API compatibility endpoint Case1FunctionalValueGapGrounded in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [anchor model membership, joint/target density representations and admitted raw slices](hyp:h_anchor), [the training signed-measure direction norm](hyp:h_normG), [the target signed-measure direction norm](hyp:h_normK), [bounded measurable outer multiplication controlling the training direction norm](hyp:h_normModG), [bounded measurable outer multiplication controlling the target direction norm](hyp:h_normModK), [the positive finite anchor joint and target density bounds](hyp:h_density), [positive finite neighborhood, time and derivative-bound constants with their radius constraints](hyp:h_neighborhood), [first and mixed nuisance L2 differentiability on the original finite feasible directions and rectangles](hyp:h_nuisanceC2), [the original uniform first and mixed nuisance derivative norm bounds](hyp:h_nuisanceBounds), [the quadratic nuisance L2 Taylor remainder bounds](hyp:h_remainder), [the first nuisance derivative variation bound](hyp:h_change), [first and mixed target differentiability on the original feasible domain](hyp:h_targetC2), [the target second-derivative magnitude and third-order variation bounds](hyp:h_hessian), [the ten-function nondegeneracy of the outer slicing reference](hyp:h_nontrivial), [convexity and integrability of the original slice class](hyp:h_convex), [the fixed global/fibre L2 nuisance-slice identities](hyp:h_slice), [the complete legacy raw-density linear Riesz and conditional derivative objects](hyp:h_riesz), [the original absolute-integrability clauses for every used target moment and weighted cross-law score](hyp:h_integrable), [the actual integrable target-slice representation](hyp:h_representation), [the dominated slice differentiation property on admitted direction rectangles](hyp:h_dominated), [one common tuple of normalized finite jointly feasible directions at the stated cap](hyp:h_directions), [timewise reference-almost-everywhere regression and auxiliary invariance along the designated directions](hyp:h_invariant), [the original two-step feasible direction rectangles](hyp:h_rectangle), [the nonzero prescribed mixed target curvatures](hyp:h_mixed), [the feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the original global/fibre selected L2 version and statistical measurability owner condition](hyp:h_owner), [the fixed level strictly between one half and one](hyp:h_quantile), [positivity of the common eventual radius-floor coefficient](hyp:h_floorConstant), [the original mixed-bias bounded modulation identities](hyp:h_modulation), [the positive target-gap scale cap](hyp:a₀), [strict positivity of the gap scale cap](hyp:ha₀), [the gap cap below 1, r/4, b₀/4 and ct/4](hyp:hcap), [the regression radius sequence](hyp:εγ), [the auxiliary radius sequence](hyp:εα), [both tolerance sequences tending to zero](hyp:hvanish), [the original Case1 ordering of both radius sequences at every index](hyp:horder), [the paired-block count sequence](hyp:m), [a positive number of paired blocks at every index](hyp:hm), [the sequence of paired partition cells](hyp:B), [the measurable disjoint paired cells covering the outer space at every applicable index](hyp:hB), [the selected curvature/moment partition conditions for the same oriented directions at every index](hyp:hpartition), [the gap cap at most oriented mixed curvature divided by 16(Lχ₃+1)](hyp:hbalance), [at all sufficiently large indices, every sign vector gives an actual oriented Case1 alternative whose target exceeds the anchor target by at least one quarter of the oriented curvature times the two computed perturbation scales](goal). -/
lemma Case1FunctionalValueGapGrounded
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
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  have hOwnerClasses := selected_nuisances_are_owner_classes
    μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  have hOwnerTrainingClasses := selected_nuisances_are_owner_classes_training_ae
    μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  exact Case1FunctionalValueGapAE (εγ := εγ) (εα := εα) (ha₀ := ha₀) (hm := hm)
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
    (a₀ := a₀)
    (hcap := hcap)
    (hvanish := hvanish)
    (horder := horder)
    (m := m)
    (B := B)
    (hB := hB)
    (hpartition := hpartition)
    (hbalance := hbalance)
end Papers.GeneralFunctional

end GroundedPacketPart1
-- END formalization/checks/grounded_statement_source_repairs/Case1FunctionalValueGapGrounded.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/ParametricRootnGrounded.lean
section GroundedPacketPart2
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

-- keep: Currently unused saved-checkpoint/API compatibility endpoint ParametricRootnGrounded in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [anchor model membership, joint/target density representations and admitted raw slices](hyp:h_anchor), [the training signed-measure direction norm](hyp:h_normG), [the target signed-measure direction norm](hyp:h_normK), [convexity and integrability of the original slice class](hyp:h_convex), [the positive finite anchor joint and target density bounds](hyp:h_density), [positive finite neighborhood, time and derivative-bound constants with their radius constraints](hyp:h_neighborhood), [first and mixed nuisance L2 differentiability on the original finite feasible directions and rectangles](hyp:h_nuisanceC2), [the original uniform first and mixed nuisance derivative norm bounds](hyp:h_nuisanceBounds), [the quadratic nuisance L2 Taylor remainder bounds](hyp:h_remainder), [the first nuisance derivative variation bound](hyp:h_change), [first and mixed target differentiability on the original feasible domain](hyp:h_targetC2), [the target second-derivative magnitude and third-order variation bounds](hyp:h_hessian), [the feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed level strictly between one half and one](hyp:h_quantile), [positivity of the common eventual radius-floor coefficient](hyp:h_floorConstant), [the original global/fibre selected L2 version and statistical measurability owner condition](hyp:h_owner), [one positive constant, chosen before the nuisance-radius sequences, gives the inverse-square-root-sample minimax lower bound eventually for every pair satisfying the common mixed-bias radius floor](goal). -/
lemma ParametricRootnGrounded
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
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
    (h_parametric : Assumptions.ParametricDirectionNonzero μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)

    (h_owner : Assumptions.BkOwner2 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  have hOwnerClasses := selected_nuisances_are_owner_classes
    μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  have hOwnerTrainingClasses := selected_nuisances_are_owner_classes_training_ae
    μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
  exact ParametricRootn
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_convex := h_convex)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_parametric := h_parametric)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_owner := h_owner)
end Papers.GeneralFunctional

end GroundedPacketPart2
-- END formalization/checks/grounded_statement_source_repairs/ParametricRootnGrounded.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Case2RecapPrimitives.lean
section GroundedPacketPart3
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
/-- For [the first-coordinate reference](hyp:μ₁), [the fibre-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw training-slice class](hyp:M), [the law-pair model](hyp:model), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the actual target functional](hyp:χ), [the actual raw training/target direction pair](hyp:d), [the outer-coordinate modulation](hyp:ψ), [the old regression-error budget](hyp:εold), [the regression-error tolerance](hyp:εγ), [the first-derivative bound coefficient](hyp:L₁), [the second-derivative or remainder bound coefficient](hyp:L₂), [the old positive time cap](hyp:oldCap), [the new time cap](hyp:t₀), [the complete old certified alternative](hyp:A), [equality of the old and new clipped actual perturbation times](hyp:hTime), [the same certified alternative is returned with the new regression tolerance and cap that realize exactly the same actual time, retaining its laws, density path and feasibility/separation certificate](goal). -/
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

-- keep: Currently unused saved-checkpoint/API compatibility endpoint smaller_cap_time_identity in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the positive scalar scaling constant](hyp:C), [the scalar tolerance](hyp:ε), [the new time cap](hyp:t₀), [the old positive time cap](hyp:oldCap), [strict positivity of the scalar normalization](hyp:hC), [the new cap no greater than the old cap](hyp:hcap), [rescaling a radius already clipped at the smaller cap gives exactly the original minimum of ε/C and that smaller cap](goal). -/
lemma smaller_cap_time_identity (C ε t₀ oldCap : ℝ)
    (hC : 0 < C) (hcap : t₀ ≤ oldCap) :
    min ((C * min (ε / C) t₀) / C) oldCap = min (ε / C) t₀ := by
  have hCancel : (C * min (ε / C) t₀) / C = min (ε / C) t₀ := by
    exact mul_div_cancel_left₀ _ (ne_of_gt hC)
  rw [hCancel]
  exact min_eq_left ((min_le_right _ _).trans hcap)
end Papers.GeneralFunctional.CertifiedCase2AlternativesDraft

end GroundedPacketPart3
-- END formalization/checks/grounded_statement_source_repairs/Case2RecapPrimitives.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Case2CertificateAtAnySmallCap.lean
section GroundedPacketPart4
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
-- keep: Currently unused saved-checkpoint/API compatibility endpoint case2CertificateAtAnySmallCap in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the first-coordinate reference](hyp:μ₁), [the fibre-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw training-slice class](hyp:M), [the law-pair model](hyp:model), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the actual auxiliary-invariant raw direction](hyp:e₀), [the actual target functional](hyp:χ), [the fixed target slice integrand](hyp:Φ), [the density-neighborhood radius](hyp:r), [the original closed feasible time cap](hyp:ct), [the first-derivative bound coefficient](hyp:L₁), [the second-derivative or remainder bound coefficient](hyp:L₂), [the target third-order variation bound](hyp:Lχ₃), [the positive anchor density lower bound](hyp:b₀), [the complete original Case2 source factory](hyp:F), [the new time cap](hyp:t₀), [strict positivity of the new time cap](hyp:ht₀), [the chosen smaller cap lying below the certified cap](hyp:hcap), [strict positivity of 8(L₁+L₂+1)](hyp:hC), [the number of paired blocks](hyp:m), [a positive number of paired blocks at every index](hyp:hm), [the paired partition cells](hyp:B), [the measurable disjoint paired cells covering the outer space at every applicable index](hyp:hB), [the two training-density and direction-density cell balances](hyp:hTraining), [the two target-density and direction-density cell balances](hyp:hTarget), [the slice first-target-derivative cell balance](hyp:hSlice), [the regression-error tolerance](hyp:εγ), [the Boolean paired-block signs](hyp:signs), [the source factory gives a certified Case2 alternative at the chosen smaller positive cap, with the actual five balance integrals, paired sign bump, original direction and regression-error scale](goal). -/
noncomputable def case2CertificateAtAnySmallCap
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (r ct L₁ L₂ Lχ₃ b₀ : ℝ)
    (F : CertifiedCase2SourceFactory μ₁ μ₂ μW M model P Q p q normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (hcap : t₀ ≤ F.cap)
    (hC : 0 < 8 * (L₁ + L₂ + 1))
    (m : ℕ) (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hTraining : ∀ f ∈ ({p, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget : ∀ f ∈ ({q, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (hSlice : ∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p q F.direction z₁ ∂μ₁) =
      ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ p q F.direction z₁ ∂μ₁)
    (εγ : ℝ≥0) (signs : Fin m → Bool) :
    CertifiedCase2Alternative μ₁ μ₂ μW M model P Q p q χ F.direction
      (Definitions.GeneralPairedBump m hm B hB signs) εγ L₁ L₂ t₀ := by
  let C := 8 * (L₁ + L₂ + 1)
  let t := min ((εγ : ℝ) / C) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg hC.le) ht₀.le
  let εold : ℝ≥0 := ⟨C * t, mul_nonneg hC.le ht⟩
  let A := F.build m hm B hB hTraining hTarget hSlice εold signs
  have hTime : min ((εold : ℝ) / (8 * (L₁ + L₂ + 1))) F.cap =
      min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀ := by
    change min ((C * t) / C) F.cap = t
    have hCancel : (C * t) / C = t := by exact mul_div_cancel_left₀ t (ne_of_gt hC)
    rw [hCancel]
    exact min_eq_left ((min_le_right _ _).trans hcap)
  exact recapCertifiedAlternative (A := A) (hTime := hTime)
end Papers.GeneralFunctional.CertifiedCase2AlternativesDraft

end GroundedPacketPart4
-- END formalization/checks/grounded_statement_source_repairs/Case2CertificateAtAnySmallCap.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Case2AnySmallCapConstruction.lean
section GroundedPacketPart5
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.CertifiedCase2AlternativesDraft
-- keep: Currently unused saved-checkpoint/API compatibility endpoint case2ConstructionAtAnySmallCap in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the first-coordinate reference](hyp:μ₁), [the fibre-coordinate reference](hyp:μ₂), [the outcome reference](hyp:μW), [the raw training-slice class](hyp:M), [the law-pair model](hyp:model), [the training law](hyp:P), [the target covariate law](hyp:Q), [the raw training density](hyp:p), [the raw target density](hyp:q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the actual auxiliary-invariant raw direction](hyp:e₀), [the actual target functional](hyp:χ), [the fixed target slice integrand](hyp:Φ), [the density-neighborhood radius](hyp:r), [the original closed feasible time cap](hyp:ct), [the first-derivative bound coefficient](hyp:L₁), [the second-derivative or remainder bound coefficient](hyp:L₂), [the target third-order variation bound](hyp:Lχ₃), [the positive anchor density lower bound](hyp:b₀), [the complete original Case2 source factory](hyp:F), [the new time cap](hyp:t₀), [strict positivity of the new time cap](hyp:ht₀), [the chosen smaller cap lying below the certified cap](hyp:hcap), [the number of paired blocks](hyp:m), [a positive number of paired blocks at every index](hyp:hm), [the paired partition cells](hyp:B), [the measurable disjoint paired cells covering the outer space at every applicable index](hyp:hB), [the two training-density and direction-density cell balances](hyp:hTraining), [the two target-density and direction-density cell balances](hyp:hTarget), [the slice first-target-derivative cell balance](hyp:hSlice), [the regression-error tolerance](hyp:εγ), [the Boolean paired-block signs](hyp:signs), [the returned pair consists of the displayed Case2 alternatives object and the actual raw alternative law pair, using the same factory direction, paired sign bump and time min(εγ/(8(L₁+L₂+1)),t₀)](goal). -/
noncomputable def case2ConstructionAtAnySmallCap
    {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (e₀ : RawDirection (Z₁ × Z₂) W)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (r ct L₁ L₂ Lχ₃ b₀ : ℝ)
    (F : CertifiedCase2SourceFactory μ₁ μ₂ μW M model P Q p q normG normK e₀ χ Φ r ct L₁ L₂ Lχ₃ b₀)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (hcap : t₀ ≤ F.cap)
    (m : ℕ) (hm : 0 < m)
    (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hTraining : ∀ f ∈ ({p, F.direction.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
      (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW)
    (hTarget : ∀ f ∈ ({q, F.direction.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
      (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
        ((2*m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂)
    (hSlice : ∀ j, (∫ z₁ in B j, sliceTargetFirst Φ p q F.direction z₁ ∂μ₁) =
      ((2*m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ p q F.direction z₁ ∂μ₁)
    (εγ : ℝ≥0) (signs : Fin m → Bool)
 :=
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
  (Definitions.Case2Alternatives μ₁ μ₂ μW P Q χ p q F.direction ψ εγ L₁ L₂ t₀,
    rawAlternativeLaws μ₁ μ₂ μW P Q F.direction F.direction ψ t 0)
end Papers.GeneralFunctional.CertifiedCase2AlternativesDraft

end GroundedPacketPart5
-- END formalization/checks/grounded_statement_source_repairs/Case2AnySmallCapConstruction.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Case2EndToEndAnySmallCap.lean
section GroundedPacketPart6
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.Case2SourceInvariantBindingDraft
open CertifiedCase2AlternativesDraft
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

-- keep: Currently unused saved-checkpoint/API compatibility endpoint sourceCase2AtAnySmallCap in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [anchor model membership, joint/target density representations and admitted raw slices](hyp:h_anchor), [the training signed-measure direction norm](hyp:h_normG), [the target signed-measure direction norm](hyp:h_normK), [bounded measurable outer multiplication controlling the training direction norm](hyp:h_normModG), [bounded measurable outer multiplication controlling the target direction norm](hyp:h_normModK), [the original common positive anchor bounds b₀ and b₁](hyp:h_density), [positive finite neighborhood, time and derivative-bound constants with their radius constraints](hyp:h_neighborhood), [first and mixed nuisance L2 differentiability on the original finite feasible directions and rectangles](hyp:h_nuisanceC2), [the original uniform first and mixed nuisance derivative norm bounds](hyp:h_nuisanceBounds), [the quadratic nuisance L2 Taylor remainder bounds](hyp:h_remainder), [the first nuisance derivative variation bound](hyp:h_change), [first and mixed target differentiability on the original feasible domain](hyp:h_targetC2), [the target second-derivative magnitude and third-order variation bounds](hyp:h_hessian), [the ten-function nondegeneracy of the outer slicing reference](hyp:h_nontrivial), [convexity and integrability of the original slice class](hyp:h_convex), [the fixed global/fibre L2 nuisance-slice identities](hyp:h_slice), [the complete legacy raw-density linear Riesz and conditional derivative objects](hyp:h_riesz), [the original absolute-integrability clauses for every used target moment and weighted cross-law score](hyp:h_integrable), [the actual integrable target-slice representation](hyp:h_representation), [the dominated slice differentiation property on admitted direction rectangles](hyp:h_dominated), [one common tuple of normalized finite jointly feasible directions at the stated cap](hyp:h_directions), [timewise reference-almost-everywhere regression and auxiliary invariance along the designated directions](hyp:h_invariant), [the original two-step feasible direction rectangles](hyp:h_rectangle), [the nonzero prescribed mixed target curvatures](hyp:h_mixed), [the feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the original global/fibre selected L2 version and statistical measurability owner condition](hyp:h_owner), [the fixed level strictly between one half and one](hyp:h_quantile), [positivity of the common eventual radius-floor coefficient](hyp:h_floorConstant), [the original mixed-bias bounded modulation identities](hyp:h_modulation), [the designated nonzero diagonal target curvature](hyp:hpure), [the constructed source factory supplies a certified actual alternative for every smaller positive cap, paired sign partition satisfying the five balances and both nuisance tolerances; its literal raw auxiliary equals the anchor auxiliary almost everywhere and its law pair lies in the original fitted uncertainty class at those tolerances](goal). -/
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
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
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
    let S := sourceCase2AlternativesFactoryWithInvariant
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
  let S := sourceCase2AlternativesFactoryWithInvariant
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

end Papers.GeneralFunctional.Case2SourceInvariantBindingDraft

end GroundedPacketPart6
-- END formalization/checks/grounded_statement_source_repairs/Case2EndToEndAnySmallCap.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/MixedBiasSupplyingHypotheses.lean
section GroundedPacketPart7
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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


end Papers.GeneralFunctional

end GroundedPacketPart7
-- END formalization/checks/grounded_statement_source_repairs/MixedBiasSupplyingHypotheses.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/NonaffineSupplyingHypotheses.lean
section GroundedPacketPart8
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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


end Papers.GeneralFunctional

end GroundedPacketPart8
-- END formalization/checks/grounded_statement_source_repairs/NonaffineSupplyingHypotheses.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/UpperSupplyingHypotheses.lean
section GroundedPacketPart9
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.GroundedUpperInputs
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
  (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
  (γ γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
  (extension : StrongDual ℝ (PopulationL2 P))


/-- For [the population weight function](hyp:alpha), [the uniform population/fitted weight bound](hyp:A), [the fitted moment bound coefficient](hyp:Cm), [the fitted score second-moment coefficient](hyp:Cρ₀), [the conditional-mean Lipschitz coefficient](hyp:Cρ₁), [the conditional second-order remainder coefficient](hyp:Cρ₂), [the local regression comparison radius](hyp:rρ₂), [the regression-error tolerance](hyp:εγ), [the auxiliary-error tolerance](hyp:εα), [the legacy density-based upper-input condition requires a dense linear nuisance domain containing true and fitted functions, moment linearity and extension agreement, the nonzero genuine raw conditional derivative, an integrable true score with zero conditional mean, fitted measurability, uniform moment/weight and second-moment bounds, conditional-mean Lipschitz and local remainder bounds, a local error-radius cap and the two nuisance-accuracy bounds](goal). -/
structure UpperSupplyingHypotheses (alpha : Z → ℝ) (A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ : ℝ) (εγ εα : ℝ≥0) : Prop where
  h_alpha_version : ∀ᵐ z ∂(trainingMarginal P : Measure Z),
        alpha z = -(Definitions.RieszRepresenter P extension : Z → ℝ) z /
          conditionalScoreDerivative μW p ρ γ z
  h_domain : Assumptions.IsDenseFunctionDomain P domain
  h_true : γ ∈ domain
  h_fit : γhat ∈ domain
  h_linear : ∀ z, LinearOnDomain domain (m₁ z)
  h_extension : ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal P : Measure Z),
          extension (hh.toLp h) = ∫ z, m₁ z h ∂(Q : Measure Z)
  h_nonzero : Assumptions.ScoreDerivativeNonzero P μZ μW p hp ρ γ
  h_score : Integrable (fun o => ρ o (γ o.1)) (P : Measure (Z × W)) ∧
        Definitions.ScoreMoment P (fun _ => γ) ρ
  h_measurable : Measurable (fun o => ρ o (γhat o.1)) ∧ Measurable αhat ∧
        Measurable (fun z => m₁ z γhat)
  h_uniform : Assumptions.UpperUniformBounds m₁ γhat αhat alpha A Cm
  h_moment : Assumptions.UpperScoreSecondMoment P ρ γhat Cρ₀
  h_lipschitz : Assumptions.UpperScoreMeanLipschitz P μW p ρ γ γhat Cρ₁
  h_remainder : Assumptions.UpperScoreSecondOrderRemainder P μW p ρ γ domain Cρ₂ rρ₂
  h_radius : Assumptions.UpperErrorRadius εγ rρ₂
  h_accuracy : Assumptions.UpperNuisanceAccuracy P γ alpha γhat αhat εγ εα

end Papers.GeneralFunctional.GroundedUpperInputs

end GroundedPacketPart9
-- END formalization/checks/grounded_statement_source_repairs/UpperSupplyingHypotheses.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/CandidateUniformUpperInputs.lean
section GroundedPacketPart10
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.GroundedUpperInputs
/-- For [the sigma-finite covariate reference](hyp:μZ), [the sigma-finite outcome reference](hyp:μW), [the actual candidate law-pair class](hyp:candidates), [the law-indexed training raw density selector](hyp:p), [the observation score with scalar nuisance argument](hyp:ρ), [the moment map acting on a whole nuisance function](hyp:m₁), [the law-indexed true regression family](hyp:γ), [the fixed fitted regression](hyp:γhat), [the fixed fitted weight](hyp:αhat), [the raw nuisance-function domain](hyp:domain), [the regression-error tolerance](hyp:εγ), [the auxiliary-error tolerance](hyp:εα), [the minimax quantile level](hyp:ξ), [one candidate-uniform input object stores six real constants and the level in (1/2,1) before the law-pair quantifier, with represented candidate densities, actual population-L2 extensions and population weights, and all legacy upper supplying conditions for each actual candidate at the same fixed fits and radii](goal). -/
structure CandidateUniformUpperInputs {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
    (εγ εα : ℝ≥0) (ξ : ℝ) where
  A : ℝ
  Cm : ℝ
  Cρ₀ : ℝ
  Cρ₁ : ℝ
  Cρ₂ : ℝ
  rρ₂ : ℝ
  quantile : 1 / 2 < ξ ∧ ξ < 1
  density : ∀ PQ ∈ candidates, RepresentsDensity (μZ.prod μW) PQ.1 (p PQ.1)
  extension : ∀ PQ : ProbabilityMeasure (Z × W) × ProbabilityMeasure Z,
    StrongDual ℝ (PopulationL2 PQ.1)
  alpha : (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) → Z → ℝ
  per_candidate : ∀ PQ, ∀ hPQ : PQ ∈ candidates,
    UpperSupplyingHypotheses
      (μZ := μZ) (μW := μW) (P := PQ.1) (Q := PQ.2)
      (p := p PQ.1) (hp := density PQ hPQ)
      (ρ := ρ) (m₁ := m₁) (γ := γ PQ.1) (γhat := γhat) (αhat := αhat)
      (domain := domain) (extension := extension PQ) (alpha PQ)
      A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ εγ εα
end Papers.GeneralFunctional.GroundedUpperInputs

end GroundedPacketPart10
-- END formalization/checks/grounded_statement_source_repairs/CandidateUniformUpperInputs.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/UniformUpperGroundedEndpoint.lean
section GroundedPacketPart11
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.GroundedUpperInputs
/-- For [the outcome reference](hyp:μW), [the raw training density](hyp:p), [the raw nuisance-function domain](hyp:domain), [the training law](hyp:P), [the target covariate law](hyp:Q), [the observation score with scalar nuisance argument](hyp:ρ), [the moment map acting on a whole nuisance function](hyp:m₁), [the true regression function](hyp:γ), [the fixed fitted regression](hyp:γhat), [the fixed fitted weight](hyp:αhat), [the uniform population/fitted weight bound](hyp:A), [the fitted moment bound coefficient](hyp:Cm), [the fitted score second-moment coefficient](hyp:Cρ₀), [the conditional-mean Lipschitz coefficient](hyp:Cρ₁), [the conditional second-order remainder coefficient](hyp:Cρ₂), [the common training and target sample count](hyp:N), [the strict positive sample-count certificate](hyp:hN), [the regression-error tolerance](hyp:εγ), [the auxiliary-error tolerance](hyp:εα), [the failure-probability tolerance](hyp:δ), [the conclusion requires positive Cδ = √(2/δ) and probability at least 1−δ that the independent-two-sample DML error is at most Cδ times Cρ₁ εγ εα + A Cρ₂ εγ² + (Cm + A Cρ₀)/√N, and at every level strictly between zero and one the absolute-error quantile is at most √(2/(1−ξ)) times that expression; an affine score additionally gives zero conditional Taylor remainder on the admitted L2 domain and both bounds with the squared-regression term removed](goal). -/
def ActualUpperGuarantee {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μW : Measure W) (p : Z × W → ℝ) (domain : Set (Z → ℝ))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ γhat αhat : Z → ℝ) (A Cm Cρ₀ Cρ₁ Cρ₂ : ℝ)
    (N : ℕ) (hN : 0 < N) (εγ εα : ℝ≥0) (δ : ℝ) : Prop :=
(    let Cδ := Real.sqrt (2 / δ)
    (0 < Cδ ∧ (jointSampleLaw P Q N).real
      {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
        Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
          Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + A * Cρ₂ * (εγ : ℝ) ^ 2 +
            (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ) ∧
    (Assumptions.UpperAffineSubcase ρ →
      (∀ g ∈ domain, MemLp g 2 (trainingMarginal P : Measure Z) →
        ∀ᵐ o ∂(P : Measure (Z × W)),
          (P : Measure (Z × W))[fun x => ρ x (g x.1) - ρ x (γ x.1)-
            conditionalScoreDerivative μW p ρ γ x.1 * (g x.1 - γ x.1) |
              MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Z)] o = 0) ∧
      (jointSampleLaw P Q N).real
        {sample | |Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2 -
          Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q| ≤
            Cδ * (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)} ≥ 1 - δ)) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (1 - ξ)) *
        (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + A * Cρ₂ * (εγ : ℝ) ^ 2+
          (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹))) ∧
    (Assumptions.UpperAffineSubcase ρ → ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
      ENNReal.ofReal (absoluteErrorQuantile (jointSampleLaw P Q N)
        (fun sample => Definitions.DmlEstimator N hN m₁ ρ γhat αhat sample.1 sample.2)
        (Definitions.CsTargetFunctional m₁ (fun _ => γ) P Q) ξ) ≤
      ENNReal.ofReal (Real.sqrt (2 / (1 - ξ)) *
        (Cρ₁ * (εγ : ℝ) * (εα : ℝ) + (Cm + A * Cρ₀) * (Real.sqrt N)⁻¹)))

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
  (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
  (p : Z × W → ℝ) (hp : RepresentsDensity (μZ.prod μW) P p)
  (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
  (γ γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
  (extension : StrongDual ℝ (PopulationL2 P))



/-- For [the population weight function](hyp:alpha), [the uniform population/fitted weight bound](hyp:A), [the fitted moment bound coefficient](hyp:Cm), [the fitted score second-moment coefficient](hyp:Cρ₀), [the conditional-mean Lipschitz coefficient](hyp:Cρ₁), [the conditional second-order remainder coefficient](hyp:Cρ₂), [the local regression comparison radius](hyp:rρ₂), [the regression-error tolerance](hyp:εγ), [the auxiliary-error tolerance](hyp:εα), [the complete legacy density-based upper supplying-hypothesis package](hyp:H), [the common training and target sample count](hyp:N), [the strict positive sample-count certificate](hyp:hN), [the failure-probability tolerance](hyp:δ), [strict positivity of the failure tolerance](hyp:hδ), [the legacy supplying conditions imply the complete DML probability/quantile conclusion, including the conditional-remainder and improved affine subcase, at the same actual laws, fits and target](goal). -/
lemma upper_inputs_imply_actual_guarantee
    (alpha : Z → ℝ) (A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ : ℝ) (εγ εα : ℝ≥0)
    (H : UpperSupplyingHypotheses μZ μW P Q p hp ρ m₁ γ γhat αhat domain extension alpha
      A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂ εγ εα)
    (N : ℕ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    ActualUpperGuarantee μW p domain P Q ρ m₁ γ γhat αhat A Cm Cρ₀ Cρ₁ Cρ₂ N hN εγ εα δ := by
  exact overviewUpperStatement (Z := Z) (W := W) μZ μW P Q p hp ρ m₁ γ γhat αhat alpha domain extension
    H.h_alpha_version H.h_domain H.h_true H.h_fit H.h_linear H.h_extension
    H.h_nonzero H.h_score H.h_measurable A Cm Cρ₀ Cρ₁ Cρ₂ rρ₂
    H.h_uniform H.h_moment H.h_lipschitz H.h_remainder N hN εγ εα
    H.h_radius H.h_accuracy δ hδ
end Papers.GeneralFunctional.GroundedUpperInputs

namespace Papers.GeneralFunctional.GroundedUpperInputs
/-- For [the sigma-finite covariate reference](hyp:μZ), [the sigma-finite outcome reference](hyp:μW), [the actual candidate law-pair class](hyp:candidates), [the law-indexed training raw density selector](hyp:p), [the observation score with scalar nuisance argument](hyp:ρ), [the moment map acting on a whole nuisance function](hyp:m₁), [the law-indexed true regression family](hyp:γ), [the fixed fitted regression](hyp:γhat), [the fixed fitted weight](hyp:αhat), [the raw nuisance-function domain](hyp:domain), [the regression-error tolerance](hyp:εγ), [the auxiliary-error tolerance](hyp:εα), [the minimax quantile level](hyp:ξ), [the fixed six-constant candidate-uniform legacy upper-input object](hyp:U), [every actual candidate and every positive sample count and failure tolerance satisfy the complete DML probability/quantile guarantee with the same six constants and fixed fits; the affine improvement is retained](goal). -/
theorem candidate_uniform_upper_guarantees
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (candidates : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (ρ : Z × W → ℝ → ℝ) (m₁ : Z → (Z → ℝ) → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (γhat αhat : Z → ℝ) (domain : Set (Z → ℝ))
    (εγ εα : ℝ≥0) (ξ : ℝ)
    (U : CandidateUniformUpperInputs μZ μW candidates p ρ m₁ γ γhat αhat domain εγ εα ξ) :
    ∀ PQ ∈ candidates, ∀ N : ℕ, ∀ hN : 0 < N, ∀ δ : ℝ, 0 < δ →
      ActualUpperGuarantee μW (p PQ.1) domain PQ.1 PQ.2 ρ m₁ (γ PQ.1) γhat αhat
        U.A U.Cm U.Cρ₀ U.Cρ₁ U.Cρ₂ N hN εγ εα δ := by
  intro PQ hPQ N hN δ hδ
  exact upper_inputs_imply_actual_guarantee
    (μZ := μZ) (μW := μW) (P := PQ.1) (Q := PQ.2)
    (p := p PQ.1) (hp := U.density PQ hPQ) (ρ := ρ) (m₁ := m₁)
    (γ := γ PQ.1) (γhat := γhat) (αhat := αhat)
    (domain := domain) (extension := U.extension PQ)
    (U.alpha PQ) U.A U.Cm U.Cρ₀ U.Cρ₁ U.Cρ₂ U.rρ₂ εγ εα
    (U.per_candidate PQ hPQ) N hN δ hδ
end Papers.GeneralFunctional.GroundedUpperInputs

end GroundedPacketPart11
-- END formalization/checks/grounded_statement_source_repairs/UniformUpperGroundedEndpoint.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/pin70_affine_supplied_overview.lean
section GroundedPacketPart12
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

/-- For [the complete legacy affine mixed-bias lower supplying-hypothesis package](hyp:H), [the fixed regression-error radius](hyp:εg), [the fixed auxiliary-error radius](hyp:εa), [the fixed six-constant candidate-uniform legacy upper-input object](hyp:U), [the legacy affine supplying conditions give positive δ and C before the tolerance sequences and the eventual radius-product plus inverse-square-root minimax lower bound, and every candidate at the fixed radii satisfies the complete uniform upper guarantee for every positive sample count and failure tolerance](goal). -/
theorem pin70_affine_supplied_overview
    (H : MixedBiasSupplyingHypotheses
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ))
    (εg εa : ℝ≥0)
    (U : GroundedUpperInputs.CandidateUniformUpperInputs (μ₁.prod μ₂) μW
      (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa) p ρ m₁ γ
      (γ Phat) (α Phat Qhat) domain εg εa ξ) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) H.h_quantile.1, H.h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧
    (∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa, ∀ N : ℕ, ∀ hN : 0 < N, ∀ δ : ℝ, 0 < δ →
      GroundedUpperInputs.ActualUpperGuarantee μW (p PQ.1) domain PQ.1 PQ.2 ρ m₁ (γ PQ.1) (γ Phat) (α Phat Qhat)
        U.A U.Cm U.Cρ₀ U.Cρ₁ U.Cρ₂ N hN εg εa δ) := by
  constructor
  · exact MainMixedBiasLaw
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ)
      (h_anchor := H.h_anchor)
      (h_normG := H.h_normG)
      (h_normK := H.h_normK)
      (h_normModG := H.h_normModG)
      (h_normModK := H.h_normModK)
      (h_density := H.h_density)
      (h_nontrivial := H.h_nontrivial)
      (h_convex := H.h_convex)
      (h_slice := H.h_slice)
      (h_riesz := H.h_riesz)
      (h_integrable := H.h_integrable)
      (h_representation := H.h_representation)
      (h_dominated := H.h_dominated)
      (h_neighborhood := H.h_neighborhood)
      (h_nuisanceC2 := H.h_nuisanceC2)
      (h_nuisanceBounds := H.h_nuisanceBounds)
      (h_remainder := H.h_remainder)
      (h_change := H.h_change)
      (h_targetC2 := H.h_targetC2)
      (h_hessian := H.h_hessian)
      (h_directions := H.h_directions)
      (h_owner := H.h_owner)
      (h_quantile := H.h_quantile)
      (h_floorConstant := H.h_floorConstant)
      (h_affine := H.h_affine)
      (h_score := H.h_score)

  · exact GroundedUpperInputs.candidate_uniform_upper_guarantees
      (μ₁.prod μ₂) μW
      (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa) p ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa ξ U

end Papers.GeneralFunctional

end GroundedPacketPart12
-- END formalization/checks/grounded_statement_source_repairs/pin70_affine_supplied_overview.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/pin70_nonaffine_supplied_overview.lean
section GroundedPacketPart13
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

/-- For [the complete legacy nonaffine lower supplying-hypothesis package](hyp:H), [the fixed regression-error radius](hyp:εg), [the fixed auxiliary-error radius](hyp:εa), [the fixed six-constant candidate-uniform legacy upper-input object](hyp:U), [the legacy nonaffine supplying conditions give positive δ and C before the tolerance sequences and the eventual squared-regression plus radius-product plus inverse-square-root minimax lower bound, and every candidate at the fixed radii satisfies the complete uniform upper guarantee](goal). -/
theorem pin70_nonaffine_supplied_overview
    (H : NonaffineSupplyingHypotheses
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ))
    (εg εa : ℝ≥0)
    (U : GroundedUpperInputs.CandidateUniformUpperInputs (μ₁.prod μ₂) μW
      (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa) p ρ m₁ γ
      (γ Phat) (α Phat Qhat) domain εg εa ξ) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) H.h_quantile.1, H.h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∧
    (∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa, ∀ N : ℕ, ∀ hN : 0 < N, ∀ δ : ℝ, 0 < δ →
      GroundedUpperInputs.ActualUpperGuarantee μW (p PQ.1) domain PQ.1 PQ.2 ρ m₁ (γ PQ.1) (γ Phat) (α Phat Qhat)
        U.A U.Cm U.Cρ₀ U.Cρ₁ U.Cρ₂ N hN εg εa δ) := by
  constructor
  · exact MainLaw
      (μ₁ := μ₁)
      (μ₂ := μ₂)
      (μW := μW)
      (M := M)
      (p := p)
      (q := q)
      (coupling := coupling)
      (Phat := Phat)
      (Qhat := Qhat)
      (normG := normG)
      (normK := normK)
      (m₁ := m₁)
      (ρ := ρ)
      (νm := νm)
      (νρ := νρ)
      (domain := domain)
      (γClass := γClass)
      (αClass := αClass)
      (Γγ := Γγ)
      (Γα := Γα)
      (valueγ := valueγ)
      (valueα := valueα)
      (Φ := Φ)
      (r := r)
      (ct := ct)
      (L₁ := L₁)
      (L₂ := L₂)
      (Lχ₂ := Lχ₂)
      (Lχ₃ := Lχ₃)
      (cmin := cmin)
      (ξ := ξ)
      (h_anchor := H.h_anchor)
      (h_normG := H.h_normG)
      (h_normK := H.h_normK)
      (h_normModG := H.h_normModG)
      (h_normModK := H.h_normModK)
      (h_density := H.h_density)
      (h_nontrivial := H.h_nontrivial)
      (h_convex := H.h_convex)
      (h_slice := H.h_slice)
      (h_riesz := H.h_riesz)
      (h_integrable := H.h_integrable)
      (h_representation := H.h_representation)
      (h_dominated := H.h_dominated)
      (h_neighborhood := H.h_neighborhood)
      (h_nuisanceC2 := H.h_nuisanceC2)
      (h_nuisanceBounds := H.h_nuisanceBounds)
      (h_remainder := H.h_remainder)
      (h_change := H.h_change)
      (h_targetC2 := H.h_targetC2)
      (h_hessian := H.h_hessian)
      (h_directions := H.h_directions)
      (h_owner := H.h_owner)
      (h_quantile := H.h_quantile)
      (h_floorConstant := H.h_floorConstant)

  · exact GroundedUpperInputs.candidate_uniform_upper_guarantees
      (μ₁.prod μ₂) μW
      (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa) p ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa ξ U

end Papers.GeneralFunctional

end GroundedPacketPart13
-- END formalization/checks/grounded_statement_source_repairs/pin70_nonaffine_supplied_overview.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Pin70SupplyingInputs.lean
section GroundedPacketPart14
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

/-- For [the fixed regression-error radius](hyp:εg), [the fixed auxiliary-error radius](hyp:εa), [the legacy overview-input object contains either the affine or the nonaffine lower supplying package together with actual candidate-uniform upper inputs for the same target, anchor fits, fixed radii, experiment and quantile; it contains no rate conclusion](goal). -/
structure Pin70SupplyingInputs (εg εa : ℝ≥0) where
  lower : MixedBiasSupplyingHypotheses (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) ∨
    NonaffineSupplyingHypotheses (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ)
  upper : GroundedUpperInputs.CandidateUniformUpperInputs (μ₁.prod μ₂) μW
    (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa)
    p ρ m₁ γ (γ Phat) (α Phat Qhat) domain εg εa ξ
end Papers.GeneralFunctional

end GroundedPacketPart14
-- END formalization/checks/grounded_statement_source_repairs/Pin70SupplyingInputs.lean

-- BEGIN formalization/checks/grounded_statement_source_repairs/Pin70GroundedOverview.lean
section GroundedPacketPart15
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional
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

-- keep: Currently unused saved-checkpoint/API compatibility endpoint pin70_supplied_overview in GroundedStatementComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the fixed regression-error radius](hyp:εg), [the fixed auxiliary-error radius](hyp:εa), [the legacy supplying object for the selected lower branch and uniform upper inputs](hyp:S), [the appropriate legacy affine or nonaffine eventual minimax lower-rate conclusion holds, together with every candidate’s complete uniform DML upper guarantee at the fixed radii and every positive sample count and failure tolerance](goal). -/
theorem pin70_supplied_overview
    (εg εa : ℝ≥0)
    (S : Pin70SupplyingInputs (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M)
      (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
      (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ)
      (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
      (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct)
      (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) εg εa) :
    ((∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) S.upper.quantile.1, S.upper.quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))) ∨ (∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) S.upper.quantile.1, S.upper.quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)))) ∧
    (∀ PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) εg εa,
      ∀ N : ℕ, ∀ hN : 0 < N, ∀ δ : ℝ, 0 < δ →
      GroundedUpperInputs.ActualUpperGuarantee μW (p PQ.1) domain PQ.1 PQ.2 ρ m₁ (γ PQ.1) (γ Phat) (α Phat Qhat)
        S.upper.A S.upper.Cm S.upper.Cρ₀ S.upper.Cρ₁ S.upper.Cρ₂ N hN εg εa δ) := by
  rcases S.lower with h | h
  · have hResult := pin70_affine_supplied_overview (H := h) (εg := εg) (εa := εa) (U := S.upper)
    exact ⟨Or.inl hResult.1, hResult.2⟩
  · have hResult := pin70_nonaffine_supplied_overview (H := h) (εg := εg) (εa := εa) (U := S.upper)
    exact ⟨Or.inr hResult.1, hResult.2⟩
end Papers.GeneralFunctional

end GroundedPacketPart15
-- END formalization/checks/grounded_statement_source_repairs/Pin70GroundedOverview.lean

-- Exact requests, once per new named declaration. Compilation has NOT run.
