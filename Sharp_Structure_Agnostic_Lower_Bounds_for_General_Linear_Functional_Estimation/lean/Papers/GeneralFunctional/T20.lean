module

public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures

/-!
# CorBumpInvariance on the actual presented probability-law paths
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


-- keep: Currently unused saved-checkpoint/API compatibility endpoint CorBumpInvariance in T20; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [positivity of ct and finite raw size plus joint-perturbation feasibility for each of the four designated main directions](hyp:h_directions), and [invariance of the specified regression and auxiliary paths in the designated directions (`Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [measurability of the modulation and boundedness above of its absolute-value range (`Assumptions.BumpInvariantFunction ψ`)](hyp:hψ), and [feasibility of the stated modulated direction throughout the specified common radius (`ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d₀ rmod`)](hyp:hmod). Then [An identically zero modulation preserves the raw regression for every real path time; for a nonzero modulation centering the designated raw direction, the same pointwise invariance holds whenever absolute time is at most the reciprocal modulation supremum times min(ct,rmod)](goal).

The conclusion in notation is `((∀ (z₁ : Z₁), ψ z₁ = 0) → ∀ (s : ℝ) (z : Z₁ × Z₂), rawGamma valueγ (Definitions.affineDensity (p Phat) (modulateRaw ψ d₀).1 s) (Definitions.affineDensity (q Qhat) (modulateRaw ψ d₀).2 s) z = (fun P => Definitions.selectedGamma valueγ (p P)) Phat z) ∧ ((∃ z₁, ψ z₁ ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) → ∀ (s : ℝ), |s| ≤ (sSup (Set.range fun z₁ => |ψ z₁|))⁻¹ * min ct rmod → ∀ (z : Z₁ × Z₂), rawGamma valueγ (Definitions.affineDensity (p Phat) (modulateRaw ψ d₀).1 s) (Definitions.affineDensity (q Qhat) (modulateRaw ψ d₀).2 s) z = (fun P => Definitions.selectedGamma valueγ (p P)) Phat z)`. -/
theorem CorBumpInvariance
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : Assumptions.InvariantDirections (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (ψ : Z₁ → ℝ) (hψ : Assumptions.BumpInvariantFunction ψ)
    (rmod : ℝ) (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d₀ rmod)
    : ((∀ z₁, ψ z₁ = 0) → ∀ s z,
        rawGamma valueγ (Definitions.affineDensity (p Phat) (modulateRaw ψ d₀).1 s)
          (Definitions.affineDensity (q Qhat) (modulateRaw ψ d₀).2 s) z = γ Phat z) ∧
      ((∃ z₁, ψ z₁ ≠ 0) → RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) →
        ∀ s : ℝ, |s| ≤ (sSup (Set.range (fun z₁ => |ψ z₁|)))⁻¹ * min ct rmod →
          ∀ z, rawGamma valueγ
            (Definitions.affineDensity (p Phat) (modulateRaw ψ d₀).1 s)
            (Definitions.affineDensity (q Qhat) (modulateRaw ψ d₀).2 s) z = γ Phat z) := by
  constructor
  · intro hzero s z
    simp only [rawGamma, Definitions.selectedGamma, Definitions.affineDensity, modulateRaw,
      hzero, zero_mul, mul_zero, add_zero]
  · intro hnonzero _hcenter s hs z
    let C := sSup (Set.range (fun z₁ => |ψ z₁|))
    have hval (x : Z₁) : |ψ x| ≤ C := le_csSup hψ.2 (Set.mem_range_self x)
    obtain ⟨x, hx⟩ := hnonzero
    have hC : 0 < C := (abs_pos.mpr hx).trans_le (hval x)
    have hscaled : |s * ψ z.1| ≤ ct := by
      apply (SlicePathComponents.rescaled_parameter_bound s (ψ z.1) (min ct rmod) C hC (hval z.1) ?_).trans (min_le_left _ _)
      simpa only [C, div_eq_mul_inv, mul_comm] using hs
    exact (modulated_gamma_path_eq valueγ (p Phat) d₀.1 ψ s z).trans
      ((h_invariant (s * ψ z.1) hscaled).1 z)

end Papers.GeneralFunctional
