module
public import Papers.GeneralFunctional.ParametricPathComponents
public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.ParametricRateComponents
open ParametricPathComponents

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
set_option linter.style.haveILetI false in
set_option maxHeartbeats 8000000 in
/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μ₁.prod μ₂).prod μW)`](hyp:h_normG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μ₁.prod μ₂)`](hyp:h_normK); [the raw slice class is convex and every member is integrable under the product reference (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [density representations for both anchor laws with one common positive lower bound and finite upper bound almost everywhere](hyp:h_density); [strict positivity of the density radius, path radius and four derivative-control constants for `r ct L₁ L₂ Lχ₂ Lχ₃`](hyp:h_neighborhood); [L2 membership and genuine first and mixed second L2 path derivatives of both nuisances at every regular base, with linear first derivatives and separate linearity of second derivatives on admitted direction pairs](hyp:h_nuisanceC2); [bounds on the sums of both first-derivative essential norms by the first coefficient times direction size and both second-derivative essential norms by the second coefficient times the two direction sizes, under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`](hyp:h_nuisanceBounds); [a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`](hyp:h_remainder); [an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`](hyp:h_change); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`](hyp:h_targetC2); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`](hyp:h_hessian); [existence of a finite jointly feasible raw direction with nonzero first target derivative](hyp:h_parametric); [`1 / 2` is strictly less than `ξ` and `ξ` is strictly less than `1`](hyp:h_quantile); [`cmin` is positive](hyp:h_floorConstant); [compatibility of selected global and fibre nuisance versions with their fixed L2 classes at admissible presentations, and measurability at admissible statistical density choices](hyp:h_owner), [One positive C is chosen before the radius sequences. For every nonnegative pair satisfying the eventual root-sample lower floor, all sufficiently large positive sample counts have minimax quantile risk at least C divided by the square root of sample count over the original fitted uncertainty class; convergence of the radii to zero is not required here](goal). -/
lemma parametric_rootn_convex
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
  classical
  obtain ⟨dc,hFinite,hJoint,hNonzero⟩ := h_parametric
  obtain ⟨b₀,b₁,hDensity⟩ := h_density
  have hb₀ : 0 < b₀ := hDensity.2.2.1
  have hpLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p Phat x := hDensity.2.2.2.2.1.mono (fun _ hx => hx.1)
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ q Qhat z := hDensity.2.2.2.2.2.mono (fun _ hz => hz.1)
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1
  let H := (μ₁.prod μ₂).withDensityᵥ dc.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK dc
  let B := n+1
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hBound := finite_norm_density_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK h_normG h_normK dc hFinite
  have hB : 0 < B := hBound.1
  have hgBound : eLpNorm dc.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := hBound.2.1
  have hkBound : eLpNorm dc.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := hBound.2.2
  obtain ⟨a,ha,hpMidAE,hqMidAE,hgcAE,hkcAE,hAdFamily⟩ := actual_convex_chord_path μ₁ μ₂ μW M h_convex.1 p q coupling Phat Qhat
    dc.1 dc.2 hFinite.1 hFinite.2.2.1 hFinite.2.1 hFinite.2.2.2.1 h_anchor hJoint
  let Pp := signedPathLaw Phat G a
  let Pm := signedPathLaw Phat G (-a)
  let Qp := signedPathLaw Qhat H a
  let Qm := signedPathLaw Qhat H (-a)
  let pMid := fun x => (p Pp x+p Pm x)/2
  let qMid := fun x => (q Qp x+q Qm x)/2
  let e : RawDirection (Z₁ × Z₂) W :=
    (fun x => (p Pp x-p Pm x)/(2*a),fun x => (q Qp x-q Qm x)/(2*a))
  have hpAE : pMid =ᵐ[((μ₁.prod μ₂).prod μW)] p Phat := hpMidAE
  have hqAE : qMid =ᵐ[μ₁.prod μ₂] q Qhat := hqMidAE
  have heG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] dc.1 := hgcAE
  have heK : e.2 =ᵐ[μ₁.prod μ₂] dc.2 := hkcAE
  have haa : |a| ≤ a := by rw [abs_of_pos ha]
  have hma : |-a| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hSelPlus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pp Qp (hAdFamily a haa).1
  have hSelMinus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pm Qm (hAdFamily (-a) hma).1
  have heMeasG : Measurable e.1 := (hSelPlus.2.1.1.sub hSelMinus.2.1.1).div_const (2*a)
  have heMeasK : Measurable e.2 := (hSelPlus.2.2.1.1.sub hSelMinus.2.2.1.1).div_const (2*a)
  have heFinite := finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dc e hFinite heMeasG heMeasK heG heK
  have heNorm : rawDirectionNorm μ₁ μ₂ μW normG normK e=n := by
    unfold rawDirectionNorm
    rw [heFinite.2.1,heFinite.2.2]
    rfl
  have heGBound : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heG]
    exact hgBound
  have heKBound : eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heK]
    exact hkBound
  have heNormB : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ B := by rw [heNorm]; dsimp only [B]; linarith
  have hAd (t : ℝ) (ht : |t| ≤ a) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t) (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ e.2) t)
      (Definitions.affineDensity pMid e.1 t) (Definitions.affineDensity qMid e.2 t) := by
    rw [heFinite.2.1,heFinite.2.2]
    exact hAdFamily t ht
  obtain ⟨b,hb,hba,hBase,hDom⟩ := regular_domain_of_affine_admissible_path μ₁ μ₂ μW M model Phat Qhat
    (p Phat) pMid (q Qhat) qMid normG normK e heFinite.1 a r ct B ha hr hct hB.le hpAE hqAE heGBound heKBound heNormB hAd
  have hpMidLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ pMid x := by
    filter_upwards [hpAE,hpLower] with x hx h0
    rw [hx]
    exact h0
  haveI hμFinite : IsFiniteMeasure ((μ₁.prod μ₂).prod μW) :=
    reference_finite_of_positive_density ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1 b₀ hb₀ hpLower
  haveI hνFinite : IsFiniteMeasure (μ₁.prod μ₂) :=
    reference_finite_of_positive_density (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1 b₀ hb₀ hqLower
  have hgSquare : Integrable (fun x => dc.1 x^2) ((μ₁.prod μ₂).prod μW) :=
    bounded_direction_square_integrable ((μ₁.prod μ₂).prod μW) dc.1 hFinite.1 (hgBound.trans_lt ENNReal.ofReal_lt_top)
  have hkSquare : Integrable (fun x => dc.2 x^2) (μ₁.prod μ₂) :=
    bounded_direction_square_integrable (μ₁.prod μ₂) dc.2 hFinite.2.2.1 (hkBound.trans_lt ENNReal.ofReal_lt_top)
  let CLC := (4/b₀)*((∫ x, dc.1 x^2 ∂(μ₁.prod μ₂).prod μW)+(∫ z, dc.2 z^2 ∂μ₁.prod μ₂))
  have hCLC : 0 ≤ CLC := mul_nonneg (div_nonneg (by norm_num) hb₀.le)
    (add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))
  let A := L₁*n+L₂*n^2
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hL₁.le hn) (mul_nonneg hL₂.le (sq_nonneg n))
  let cap := min b (min 1 (min (b₀/(2*(B+1))) (cmin/(4*(A+1)))))
  have hcap : 0 < cap := lt_min hb (lt_min (by norm_num) (lt_min (div_pos hb₀ (by positivity)) (div_pos h_floorConstant (by positivity))))
  let δ := (2*ξ-1)^2/4
  have hδ : 0 < δ := (RateArithmeticComponents.testing_budget_range ξ h_quantile).1
  obtain ⟨c,hc,hcCap,hc1,hcBudget⟩ := positive_confidence_amplitude CLC δ cap hCLC hδ hcap
  have hcBounds : c ≤ b ∧ c ≤ 1 ∧ c ≤ b₀/(2*(B+1)) ∧ c ≤ cmin/(4*(A+1)) := by
    simpa only [cap,le_min_iff] using hcCap
  let f := fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
  have hfNonzero : deriv f 0 ≠ 0 := hNonzero
  obtain ⟨Nsep,hSep⟩ := rootn_target_separation f hfNonzero c hc
  let C := |deriv f 0| *c/2
  have hC : 0 < C := div_pos (mul_pos (abs_pos.mpr hfNonzero) hc) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα hFloor
  obtain ⟨_hcmin,Nfloor,hFloor⟩ := hFloor
  refine ⟨max Nfloor Nsep,?_⟩
  intro N hNN hN
  have hFloorN := hFloor N ((le_max_left Nfloor Nsep).trans hNN)
  have hSepN := hSep N ((le_max_right Nfloor Nsep).trans hNN) hN
  let t := c/Real.sqrt (N : ℝ) -- @realizes t_N(the positive parametric step at positive sample size, proved by hAmp)
  have hAmp := rootn_confidence_budget N hN CLC c δ cap hc hcCap hcBudget
  have ht : 0 < t := hAmp.1
  have htCap : t ≤ cap := hAmp.2.1
  have htLimits : t ≤ b ∧ t ≤ 1 ∧ t ≤ b₀/(2*(B+1)) ∧ t ≤ cmin/(4*(A+1)) := by
    simpa only [cap,le_min_iff] using htCap
  have htHalf : t*B ≤ b₀/2 := by
    have hprod := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp htLimits.2.2.1
    nlinarith
  have hFit (s : ℝ) (hs : |s|=t) :
      (signedPathLaw Phat G s,signedPathLaw Qhat H s) ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) := by
    have hsB : |s| ≤ b := hs ▸ htLimits.1
    have hSmall : |s| *B ≤ b₀ := by rw [hs]; linarith
    have hNum := rootn_numeric_accuracy_budget N hN L₁ L₂ n c cmin s hL₁.le hL₂.le hn hc hc1 hcBounds.2.2.2 hs
    have hNumG := hNum.trans hFloorN.1
    have hNumA := hNum.trans hFloorN.2
    have hh := actual_candidate_fitted_of_small_step μ₁ μ₂ μW M p q coupling Phat Qhat pMid qMid normG normK
      γClass αClass Γγ Γα valueγ valueα r ct L₁ L₂ b s b₀ B hL₁.le hL₂.le hb₀ e h_owner hBase (hDom s hsB)
      h_nuisanceBounds h_remainder hpMidLower heGBound hSmall (εγ N) (εα N)
      (by rw [heNorm]; exact hNumG) (by rw [heNorm]; exact hNumA)
    rw [heFinite.2.1,heFinite.2.2] at hh
    exact hh
  have hFitPlus := hFit t (abs_of_pos ht)
  have hFitMinus := hFit (-t) (by rw [abs_neg,abs_of_pos ht])
  have hOrigP (s : ℝ) (hs : |s| ≤ b) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s)
      (Definitions.affineDensity (p Phat) dc.1 s) := by
    have hA := (hAdFamily s (hs.trans hba)).2.1
    apply represents_density_congr_ae ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s) _ _ hA
    · change Measurable (fun x => p Phat x+s*dc.1 x)
      exact h_anchor.2.1.1.add (measurable_const.mul hFinite.1)
    · filter_upwards [hpAE,heG] with x hx he
      change p Phat x+s*dc.1 x=pMid x+s*e.1 x
      rw [hx,he]
  have hOrigQ (s : ℝ) (hs : |s| ≤ b) : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H s)
      (Definitions.affineDensity (q Qhat) dc.2 s) := by
    have hA := (hAdFamily s (hs.trans hba)).2.2.1
    apply represents_density_congr_ae (μ₁.prod μ₂) (signedPathLaw Qhat H s) _ _ hA
    · change Measurable (fun x => q Qhat x+s*dc.2 x)
      exact h_anchor.2.2.1.1.add (measurable_const.mul hFinite.2.2.1)
    · filter_upwards [hqAE,heK] with x hx he
      change q Qhat x+s*dc.2 x=qMid x+s*e.2 x
      rw [hx,he]
  have hPlusP := hOrigP t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hPlusQ := hOrigQ t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hMinusP : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G (-t)) (fun x => p Phat x-t*dc.1 x) := by
    have heq : Definitions.affineDensity (p Phat) dc.1 (-t)=(fun x => p Phat x-t*dc.1 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigP (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hMinusQ : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H (-t)) (fun x => q Qhat x-t*dc.2 x) := by
    have heq : Definitions.affineDensity (q Qhat) dc.2 (-t)=(fun x => q Qhat x-t*dc.2 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigQ (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hpPositive : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, 0 < p Phat x+t*dc.1 x := by
    have hh := positive_two_sided_shift ((μ₁.prod μ₂).prod μW) (p Phat) dc.1 b₀ B t hB.le hpLower hgBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun x hx => lt_of_lt_of_le (by positivity : 0 < b₀/2) hx.1)
  have hqPositive : ∀ᵐ z ∂μ₁.prod μ₂, 0 < q Qhat z+t*dc.2 z := by
    have hh := positive_two_sided_shift (μ₁.prod μ₂) (q Qhat) dc.2 b₀ B t hB.le hqLower hkBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun z hz => lt_of_lt_of_le (by positivity : 0 < b₀/2) hz.1)
  have hH := two_sided_full_sample_hellinger_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    (p Phat) dc.1 (q Qhat) dc.2 t b₀ hb₀ hpLower hqLower hPlusP hMinusP hPlusQ hMinusQ hpPositive hqPositive hgSquare hkSquare N
  have hHbudget : Causalean.Stat.Minimax.hellingerSqMeasure
      (jointSampleLaw (signedPathLaw Phat G t) (signedPathLaw Qhat H t) N)
      (jointSampleLaw (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t)) N) ≤ (2*ξ-1)^2/4 :=
    hH.trans hAmp.2.2
  have hTargetGap : 2*(C/Real.sqrt (N : ℝ)) ≤ |χ (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t))-
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)| := by
    rw [abs_sub_comm]
    change 2*(C/Real.sqrt (N : ℝ)) ≤ |f t-f (-t)|
    have heq : 2*(C/Real.sqrt (N : ℝ))=|deriv f 0| *c/Real.sqrt (N : ℝ) := by dsimp only [C]; ring
    rw [heq]
    simpa only [neg_div] using hSepN
  exact cs_risk_ge_of_two_points χ N hN ξ h_quantile
    (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    hFitPlus hFitMinus (C/Real.sqrt (N : ℝ)) hTargetGap hHbudget


end Papers.GeneralFunctional.ParametricRateComponents

