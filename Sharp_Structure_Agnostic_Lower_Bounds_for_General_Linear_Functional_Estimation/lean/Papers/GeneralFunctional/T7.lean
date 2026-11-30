module

public import Papers.GeneralFunctional.MainRateComponents
public import Papers.GeneralFunctional.Helpers.Case1Risk
public import Papers.GeneralFunctional.Helpers.Case2Risk
public import Papers.GeneralFunctional.Helpers.GeneralReadings
public import Papers.GeneralFunctional.Helpers.PartitionModel

/-!
# The general-score lower bound

Source: `sections/main/main-result-general.tex`. Constants precede every
admissible radius sequence. The target, candidate class and independent
experiment are the actual constructions in MeasureModel and Risk.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.GeneralFunctional
open MainRateComponents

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
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ

set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw training density by ψ on that coordinate gives a signed measure whose normG size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModG), and [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw target density by ψ on that coordinate gives a signed measure whose normK size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModK), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [on every model pair, a dense linear domain containing the regression and supporting moment linearity, a measurable score-derivative version that agrees with the density-defined derivative and is nonzero almost everywhere under the training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer giving a continuous extension of all domain target pairings](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [one common five-direction tuple with finite feasible main paths, pointwise raw-nuisance invariance, two centered-modulation rectangles, nonzero mixed target curvatures, and a finite feasible nonzero first target derivative, with the modulation and diagonal-curvature requirements activated by their respective flags (`Assumptions.MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ valueγ valueα true true`)](hyp:h_directions), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant). Then [There are positive constants δ and C such that every pair of vanishing nuisance-radius sequences satisfying the main tolerance floor has an eventual positive-sample threshold beyond which the minimax quantile risk is at least C times the sum of the radius product, the squared regression radius and the reciprocal square root of sample size](goal).

The full eventual lower rate on the anchored law class. New proof
obligations are explicit; no testing or separation premise is introduced.

The conclusion in notation is `∃ δ, 0 < δ ∧ ∃ C, 0 < C ∧ ∀ (εγ εα : ℕ → NNReal), (Assumptions.TolerancesVanish (fun N => ↑(εγ N)) fun N => ↑(εα N)) → (Assumptions.MainToleranceFloor cmin (fun N => ↑(εγ N)) fun N => ↑(εα N)) → ∃ N₀, ∀ N ≥ N₀, ∀ (hN : 0 < N), ENNReal.ofReal (C * (↑(εγ N) * ↑(εα N) + ↑(εγ N) ^ 2 + (√↑N)⁻¹)) ≤ Definitions.CsMinimaxRisk (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) N hN ξ ⋯ (fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) ((fun P => Definitions.selectedGamma valueγ (p P)) Phat) ((fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) Phat Qhat) (εγ N) (εα N))`. -/
theorem Main
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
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
    (h_directions : Assumptions.MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα true true)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct',hct,hDir,hInv,hRect,hCurv,hParam,hMod,hPure⟩ :=
    Assumptions.main_directions_bounded_radius μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat)
      normG normK χ valueγ valueα true true h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₂ hct h_remainder
  have hChange := first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₁ hct h_change
  have hHessian := target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    χ Lχ₂ Lχ₃ hct h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := Case1AsymptoticSeparation
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := hMod rfl)
  obtain ⟨C₂,hC₂,hRate₂⟩ := Case2AsymptoticSeparation (cmin := cmin/2)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := hD)
    (h_neighborhood := hNeighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := hTaylor)
    (h_change := hChange)
    (h_targetC2 := h_targetC2)
    (h_hessian := hHessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := hDir)
    (h_invariant := hInv)
    (h_rectangle := hRect)
    (h_mixed := hCurv)
    (h_parametric := hParam)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := half_pos h_floorConstant)
    (h_modulation := hMod rfl)
    (hpure := hPure rfl)
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨ct',hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := strict_case2_regime cmin εγ εα hV hF
  obtain ⟨N₂,hN₂⟩ := hRate₂ g₂ a₂ hReg₂ hOrder₂
  refine ⟨max N₁ (max N₂ cut),?_⟩
  intro N hNN hN
  have hNB : N₁ ≤ N ∧ N₂ ≤ N ∧ cut ≤ N := by simpa only [max_le_iff] using hNN
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSub₁ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (min (εγ N) (εα N)) (εα N) (εγ N) (εα N) (min_le_left _ _) le_rfl
  have hRisk₁ := (hN₁ N hNB.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₁)
  have hMatchN := hMatch N hNB.2.2
  have hSub₂ := fitted_class_mono model γ α (γ Phat) (α Phat Qhat)
    (g₂ N) (a₂ N) (εγ N) (εα N) (le_of_eq hMatchN.1) hMatchN.2
  have hRisk₂ := (hN₂ N hNB.2.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₂)
  rw [hMatchN.1] at hRisk₂
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := merge_clipped_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w hC₁.le hC₂.le
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hSup : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)^2+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+(εγ N : ℝ)^2+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional
