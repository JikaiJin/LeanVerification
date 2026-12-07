module

public import Papers.GeneralFunctional.WadPresentationRepair
public import Papers.GeneralFunctional.WadC1RateComponents

/-!
# Weighted average derivative with C1 density and regression versions
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


-- keep: Currently unused saved-checkpoint/API compatibility endpoint WadWeakPresentation in T10; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`(⨆ x : X, ⨆ d : Set.Icc (0 : ℝ) 1, ⨆ y : Bool, ENNReal.ofReal |derivWithin (fun t => phat ((x, t), y)) (Set.Icc 0 1) d.val|)` is strictly less than `ENNReal.ofReal Cd`](hyp:hslack); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hnondeg); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hfloor). Then [There exists a positive radius at most `l/2` for which the selected smooth-section WAD model satisfies the full affine-score application framework; moreover, one positive constant bounds the actual minimax quantile risk below by the tolerance product plus inverse square-root sample size eventually for every permitted tolerance sequence on the full weak no-shift class](goal). -/
theorem WadWeakPresentation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hslack : (⨆ x : X, ⨆ d : Set.Icc (0 : ℝ) 1, ⨆ y : Bool, ENNReal.ofReal
      |derivWithin (fun t => phat ((x, t), y)) (Set.Icc 0 1) d.val|) < ENNReal.ofReal Cd)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := WadPresentationProposal.presentation μX l u Cd Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd)
      phat r (l / 2) (2 * u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,
      (fun dy => p P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) p q
      continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α (noShiftLocalModel laws) Phat (trainingMarginal Phat) ξ cmin
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false  := by
  have hCd : 0 < Cd := ENNReal.ofReal_pos.mp (lt_of_le_of_lt (by exact bot_le) hslack)
  have hdSource : Assumptions.WadAnchorDensityDerivative phat Cd := ⟨hCd,hd.2⟩
  let G := WadPresentationProposal.goodSet μX phat l u Cd
  have hG := WadPresentationProposal.goodSet_spec μX phat l u Cd hb hdSource
  refine ⟨l/2,half_pos hb.1,le_rfl,?_⟩
  dsimp only
  constructor
  · exact WadNormalizedFrameworkDraft.normalized_framework μX Phat phat hp l u Cd (l/2) (half_pos hb.1)
      hb hdSource G hG.1 hG.2.1 hG.2.2 ω hω 0
  · exact WadNormalizedRateDraft.full_weak_actual_lower_rate_new_selector μX Phat phat hp l u Cd (l/2) (half_pos hb.1)
      hb hdSource G hG.1 hG.2.1 hG.2.2 ω hω hnondeg ξ cmin hξ hfloor


-- keep: Currently unused saved-checkpoint/API compatibility endpoint Wad in T10; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [`phat` represents the density of `Phat` relative to `(continuousReference μX)`](hyp:hp); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [`phat` has C1 dose sections with absolute derivative bounded by the positive constant `Cd`](hyp:hd); [the positive lower and upper constants `l u` bound `phat` almost everywhere under the continuous reference based on `μX`](hyp:hb); [`μX` admits the specified ten-dimensional nondegenerate slicing object](hyp:hnondeg); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hfloor). Then [The original non-strict anchor derivative bound supplies the WAD framework through its normalized presentation. The two complete lower rates use the original statistical selectors on the full C1 density class and its compatible C1 regression subclass. Both rate terms and all nuisance-radius and sample regimes are retained; the compatible class has an explicit single physical density witness](goal). -/
theorem Wad {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let pFramework := WadPresentationProposal.presentation μX l u Cd Phat phat
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd)
      phat r (l / 2) (2 * u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,
      (fun dy => pFramework P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ApplicationFramework μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model Phat (trainingMarginal Phat) pFramework q
      continuousGammaSlice (wadAlphaSlice ω) (wadLinearMap ω) binaryMeanScore χ false ∧
    ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.c1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRate χ γ α (noShiftLocalModel (WadC1RateComponents.compatibleC1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false  := by
  let G := WadPresentationProposal.goodSet μX phat l u Cd
  have hG := WadPresentationProposal.goodSet_spec μX phat l u Cd hb hd
  refine ⟨l/2,half_pos hb.1,le_rfl,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact WadNormalizedFrameworkDraft.normalized_framework μX Phat phat hp l u Cd (l/2) (half_pos hb.1)
      hb hd G hG.1 hG.2.1 hG.2.2 ω hω 0
  · exact WadC1RateComponents.full_c1_law_rate_source_assumptions μX Phat phat hp l u Cd
      hb hd ω hω hnondeg ξ cmin hξ hfloor
  · exact WadC1RateComponents.full_compatible_c1_law_rate_source_assumptions μX Phat phat hp l u Cd
      hb hd ω hω hnondeg ξ cmin hξ hfloor

end Papers.GeneralFunctional
