module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AECase1FeasibilityComponents
public import Papers.GeneralFunctional.AECase1GapComponents
public import Papers.GeneralFunctional.AECase1HellingerComponents
public import Papers.GeneralFunctional.AEInvariantComponents

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional
open Case1RiskComponents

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


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μ₁.prod μ₂).prod μW)`](hyp:h_normG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μ₁.prod μ₂)`](hyp:h_normK); [every integrable training signed density obeying the norm-modulation inequality: multiplication by a measurable first-coordinate function bounded by C gives size at most ofReal C times its original size](hyp:h_normModG); [every integrable target signed density obeying the norm-modulation inequality: multiplication by a measurable first-coordinate function bounded by C gives size at most ofReal C times its original size](hyp:h_normModK); [the anchor densities representing both laws and lying almost everywhere between the same positive lower bound b₀ and real upper bound b₁, with b₀≤b₁](hyp:h_density); [strict positivity of the density radius, path radius and four derivative-control constants for `r ct L₁ L₂ Lχ₂ Lχ₃`](hyp:h_neighborhood); [L2 membership and genuine first and mixed second L2 path derivatives of both nuisances at every regular base, with linear first derivatives and separate linearity of second derivatives on admitted direction pairs](hyp:h_nuisanceC2); [bounds on the sums of both first-derivative essential norms by the first coefficient times direction size and both second-derivative essential norms by the second coefficient times the two direction sizes, under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`](hyp:h_nuisanceBounds); [a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`](hyp:h_remainder); [an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`](hyp:h_change); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`](hyp:h_targetC2); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`](hyp:h_hessian); [a bounded measurable order-ten family whose nonzero linear combinations have null zero sets for `μ₁`](hyp:h_nontrivial); [the raw slice class is convex and every member is integrable under the product reference (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [selected raw slice values representing the fixed fibre L2 maps and agreeing with the global nuisance-class restrictions almost everywhere for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`](hyp:h_slice); [on every model pair, a dense linear domain containing the regression and supporting moment linearity, a measurable score-derivative version that agrees with the density-defined derivative and is nonzero almost everywhere under the training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer giving a continuous extension of all domain target pairings](hyp:h_riesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ domain`](hyp:h_integrable); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [a positive ct and finiteness of each of the four named raw directions, each with its own jointly feasible local probability-law path](hyp:h_directions); [constancy of the regression along d₀ and of the auxiliary along e₀ almost everywhere under the reference covariate measure at each time in the cap, with a separate exceptional set allowed for each time](hyp:h_invariant); [both direction pairs admitting the prescribed common two-step probability-law rectangles after each measurable first-coordinate modulation bounded by one whose modulated signed densities are centered](hyp:h_rectangle); [nonzero actual mixed target derivatives for both d₀,d₁ and e₀,e₁](hyp:h_mixed); [the named direction dc having finite size, a feasible joint affine path and nonzero first target derivative](hyp:h_parametric); [selected versions of the global and fibre L2 nuisance classes at every admissible raw presentation and measurability at statistical density choices for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`](hyp:h_owner); [`1 / 2` is strictly less than `ξ` and `ξ` is strictly less than `1`](hyp:h_quantile); [`cmin` is positive](hyp:h_floorConstant); [all five named directions admitting centered first-coordinate modulation paths, each with a positive radius uniform over its admissible bounded multipliers](hyp:h_modulation), [One positive constant C is chosen before the radius sequences. For every vanishing pair obeying the example lower floor and the Case1 ordering, all sufficiently large positive sample counts have full two-population minimax quantile risk at least C times the product of the two radii plus the inverse square root of sample count, over the original fitted uncertainty class](goal). -/
lemma Case1AsymptoticSeparationAE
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

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hI : 0 < I := oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ h_mixed.1
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hb₀ : 0 < b₀ := h_density.2.2.1
  let a₀ := min 1 (min (r/4) (min (b₀/4) (min (ct/4) (I/(16*(Lχ₃+1))))))
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (div_pos hr (by norm_num))
    (lt_min (div_pos hb₀ (by norm_num)) (lt_min (div_pos hct (by norm_num)) (div_pos hI (by positivity)))))
  have ha01 : a₀ ≤ 1 := min_le_left _ _
  have ha0r : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha0b : a₀ ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0ct : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbalance : a₀ ≤ I/(16*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))) := le_min ha01 (le_min ha0r (le_min ha0b ha0ct))
  have hr4 : 4*a₀ ≤ r := by linarith
  have hct4 : 4*a₀ ≤ ct := by linarith
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := Case1FeasibilityComponents.oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW _ _ (Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) d.1 e.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial (p Phat) (q Qhat) Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change) (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩) (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cnp := I*K/8
  let C := min Cnp Cp/2
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  have hC : 0 < C := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εγ εα hReg.2.2.1 hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (example_floor_for_parametric cmin εγ εα hReg)
  obtain ⟨Nf,hFeas⟩ := Case1BumpPerturbationsFeasibleAE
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  obtain ⟨Nh,hHell⟩ := Case1HellingerBoundEventualAE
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := Case1FunctionalValueGapAE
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
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  let N₀ := max Nf (max Nh (max Ng (max Nprod Np)))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N ∧ Np ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hMeas := h_owner.selected_measurable Phat Qhat h_anchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2.1
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εγ N : ℝ)*(εα N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  have hRiskParam := hParamN N hNBounds.2.2.2.2 hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombination := combine_product_and_rootn Cnp Cp u v hu hv
  have hSup : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ classN :=
    max_le (by simpa only [u,mul_assoc] using hRiskProd) (by simpa only [v,div_eq_mul_inv] using hRiskParam)
  change ENNReal.ofReal (C*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombination).trans
  rw [ENNReal.ofReal_max]
  exact hSup

end Papers.GeneralFunctional




