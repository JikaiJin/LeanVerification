module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEAffineCase2RateComponents
public import Papers.GeneralFunctional.AECase1RateComponents
public import Papers.GeneralFunctional.AEModel

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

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
/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK); [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw training density by ψ on that coordinate gives a signed measure whose normG size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModG); [for every measurable first-coordinate multiplier ψ and real bound C with |ψ|≤C everywhere, multiplying any integrable raw target density by ψ on that coordinate gives a signed measure whose normK size is at most ENNReal.ofReal C times the original signed-density size](hyp:h_normModK); [existence of valid anchor density representations with a common positive lower bound and finite upper bound almost everywhere (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density); [the conditional-space nontriviality condition (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial); [convexity of the raw conditional density slice class (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [almost-everywhere agreement of global nuisance classes with their conditional-slice constructions (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice); [the common dense function domain, continuous linear moment extension, its Riesz representation, and the score-derivative identity (`Assumptions.LinearRieszObjects μW (feasibleModel μ₁ μ₂ μW M p q coupling) p (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm νρ m₁ ρ domain`)](hyp:h_riesz); [integrability of the domain target moments, Riesz products, true score, and cross-law auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm m₁ ρ domain`)](hyp:h_integrable); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) m₁ (fun P => Definitions.selectedGamma valueγ (p P)) Φ`)](hyp:h_representation); [one common almost-everywhere set, parameter neighborhood, and integrable derivative envelopes for each fixed admissible slice path (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [positivity of the regularity radii and derivative-bound constants (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood); [existence of both nuisance statistical L2 directional derivatives, with first-derivative linearity and mixed-derivative bilinearity on the admitted directions and rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2); [uniform first and mixed second nuisance derivative bounds with their direction-norm factors (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds); [the two nuisance L2 Taylor remainder bounds along admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder); [the nuisance first-derivative change bounds along admitted paths (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change); [twice differentiability of the target along admissible density paths (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r`)](hyp:h_targetC2); [the target second derivative bounds and their change bounds (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r ct Lχ₂ Lχ₃`)](hyp:h_hessian); [existence of the full feasible main-direction tuple with almost-everywhere nuisance invariance and the indicated modulation and extra-curvature clauses (`Assumptions.MainDirectionsWithAE μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat p q (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) valueγ valueα true false`)](hyp:h_directions); [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner); [the numerical bounds `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile); [positivity of `cmin`](hyp:h_floorConstant); [affineness of the score in its regression argument (`Assumptions.MixedBiasAffineScore ρ`)](hyp:h_affine); [the score moment equation at every model law (`∀ PQ ∈ feasibleModel μ₁ μ₂ μW M p q coupling, Definitions.ScoreMoment PQ.1 (fun P => Definitions.selectedGamma valueγ (p P)) ρ`)](hyp:h_score). Then [There exist positive numbers δ and C, chosen before the nuisance-radius sequences, such that every pair of vanishing sequences satisfying the common mixed-bias tolerance floor eventually has fitted-class minimax risk at least C times the radius product plus the inverse square root of sample size](goal). -/
theorem MainMixedBiasAE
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
    (h_directions : Assumptions.MainDirectionsWithAE μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα true false)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin
        (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hD⟩ := h_density
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct',hct,hDir,hInv,hRect,hCurv,hParam,hMod,hPure⟩ :=
    Assumptions.main_directions_bounded_radius_ae μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat)
      normG normK χ valueγ valueα true false h_directions ct h_neighborhood.2.1
  have hNeighborhood : Assumptions.RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hDir.1,h_neighborhood.2.2⟩
  have hTaylor := nuisance_taylor_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₂ hct h_remainder
  have hChange := first_change_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    Phat valueγ valueα L₁ hct h_change
  have hHessian := target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r ct' ct
    χ Lχ₂ Lχ₃ hct h_hessian
  obtain ⟨C₁,hC₁,hRate₁⟩ := Case1AsymptoticSeparationAE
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
  obtain ⟨C₂,hC₂,hRate₂⟩ := AEAffineCase2RateComponents.case2_affine_product_rate (cmin := cmin/2)
    (h_affine := h_affine) (h_score := h_score)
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
  let C := min C₁ C₂/4
  have hC : 0 < C := div_pos (lt_min hC₁ hC₂) (by norm_num)
  refine ⟨ct',hDir.1,C,hC,?_⟩
  intro εγ εα hV hF
  obtain ⟨hReg₁,hOrder₁⟩ := clipped_case1_regime cmin εγ εα hV hF
  obtain ⟨N₁,hN₁⟩ := hRate₁ (fun N => min (εγ N) (εα N)) εα hReg₁ hOrder₁
  obtain ⟨cut,g₂,a₂,hReg₂,hOrder₂,hMatch⟩ := AffineRateComponents.strict_case2_product_regime cmin εγ εα hV hF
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
    (g₂ N) (a₂ N) (εγ N) (εα N) (le_of_eq hMatchN.1) (hMatchN.2.le.trans (min_le_left _ _))
  have hRisk₂ := (hN₂ N hNB.2.1 hN).trans (cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ classN hSub₂)
  rw [hMatchN.1,hMatchN.2] at hRisk₂
  let w := (Real.sqrt (N : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hMerge := AffineRateComponents.merge_affine_product_rates C₁ C₂ (εγ N : ℝ) (εα N : ℝ) w hC₁.le hC₂.le
    (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hw
  have hSup : max (ENNReal.ofReal (C₁*(min (εγ N : ℝ) (εα N : ℝ)*(εα N : ℝ)+w)))
      (ENNReal.ofReal (C₂*((εγ N : ℝ)*min (εα N : ℝ) ((εγ N : ℝ)/2)+w))) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [NNReal.coe_min,w] using hRisk₁) (by simpa only [w,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat] using hRisk₂)
  change ENNReal.ofReal (C*((εγ N : ℝ)*(εα N : ℝ)+w)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hMerge).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional

