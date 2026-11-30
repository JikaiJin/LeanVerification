module

public import Papers.GeneralFunctional.T1
public import Papers.GeneralFunctional.AEInvariantComponents

/-!
# Law-class invariance proof supplement

Checked proof bodies are retained up to the recorded namespace renames.
This supplement adds results without replacing any existing theorem or gate.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AEAffineAxisComponents
open Case1FeasibilityComponents Case1GapComponents Case2RiskComponents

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
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [multiplication of any integrable training direction density by a measurable covariate multiplier of absolute value at most `C` increases its signed-direction size by at most the factor `ENNReal.ofReal C`](hyp:h_normModG), and [multiplication of any integrable target direction density by a measurable covariate multiplier of absolute value at most `C` increases its signed-direction size by at most the factor `ENNReal.ofReal C`](hyp:h_normModK), and [representations of both anchor laws by densities between the same positive ordered lower and upper constants almost everywhere (`Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:h_nontrivial), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [a dense linear nuisance domain containing the regression, pointwise linear moment maps, a measurable nonzero conditional-score derivative, the auxiliary as the negative Riesz-to-score-derivative ratio, and the continuous L2 Riesz extension of every target-domain pairing (`Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain`)](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [one positive common path cap and finite, feasible perturbations for each of the four designated raw directions (`Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct`)](hyp:h_directions), and [almost-everywhere invariance of the designated raw nuisances at each fixed allowed path time (`AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) (p Phat) (q Qhat) valueγ valueα d₀ e₀ ct`)](hyp:h_invariant), and [presented rectangles for both designated pairs under every unit-bounded measurable modulation that centers both members of the pair (`Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) d₀ d₁ e₀ e₁ ct`)](hyp:h_rectangle), and [nonzero actual target mixed derivatives for both designated direction pairs (`Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁`)](hyp:h_mixed), and [finiteness and feasibility of the fixed fifth direction and a nonzero first derivative of the actual target (`Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc`)](hyp:h_parametric), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [the quantitative bound `1 / 2 < ξ ∧ ξ < 1`](hyp:h_quantile), and [positivity `0 < cmin`](hyp:h_floorConstant), and [for each of the five fixed raw direction pairs, a positive radius realizing coupled probability paths for every unit-bounded measurable covariate modulation whose two signed components are centered (`Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc`)](hyp:h_modulation), and [the score affine in its scalar argument at every observation (`Assumptions.MixedBiasAffineScore ρ`)](hyp:h_affine), and [the quantified membership and closure requirements `∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ`](hyp:h_score), and [positivity `0 < a₀`](hyp:ha₀), and [the quantitative bound `a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4)))`](hyp:hcap), and [the quantitative bound `let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ a₀ ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2/(16*(Lχ₃+1))`](hyp:hbalance), and [positivity `0 < m`](hyp:hm), and [the measurable paired-cell partition with its prescribed disjointness and coverage (`Definitions.IsPairedPartition B`)](hyp:hB), and [paired partitions balancing the base densities, oriented raw direction densities and first target-slice derivatives with the locally defined oriented direction pair (`let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁ Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B`)](hyp:hPart). Then [Along the paired-bump modulation of the first oriented auxiliary-invariant direction, the actual target equals its anchor value for every signed path time with absolute value at most a₀](goal).

The conclusion in notation is `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) e₀ e₁; have ψ := Definitions.GeneralPairedBump m hm B hB signs; have u := modulateRaw ψ dd.1; ∀ (t : ℝ), |t| ≤ a₀ → Definitions.CsTargetFunctional m₁ (fun P => Definitions.selectedGamma valueγ (p P)) (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t) (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t) = Definitions.CsTargetFunctional m₁ (fun P => Definitions.selectedGamma valueγ (p P)) Phat Qhat`. -/
lemma alpha_invariant_axis_constant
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
    (h_affine : Assumptions.MixedBiasAffineScore ρ)
    (h_score : ∀ PQ ∈ model, Definitions.ScoreMoment PQ.1 γ ρ)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      a₀ ≤ targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2/(16*(Lχ₃+1)))
    (m : ℕ) (hm : 0 < m) (B : Fin m × Bool → Set Z₁) (hB : Definitions.IsPairedPartition B)
    (hPart : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 B)
    (signs : Fin m → Bool) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
    let ψ := Definitions.GeneralPairedBump m hm B hB signs
    let u := modulateRaw ψ dd.1
    ∀ t : ℝ, |t| ≤ a₀ → χ
      (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t)
      (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t)=χ Phat Qhat := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₁
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ dd.1
  let v := modulateRaw ψ dd.2
  let PF := fun t => signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) t
  let QF := fun t => signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) t
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hCaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hCaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hCaps.2.2.2]
  have hct₀ : 0 ≤ ct := by linarith
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ e₀ e₁ hd₀.1 hd₁.1
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hv := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ e₀ e₁ ct Lχ₃ a₀
    hL₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).2) Φ hm B hB hPart signs).2
  have hAd (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF t) (QF t)
      (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) := by
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u v ct ct t 0 hRect
      (ht.trans (by linarith)) (by simpa using hct₀)
    have heqp : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
      funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have heqq : Definitions.twoParameterDensity (q Qhat) u.2 v.2 t 0=Definitions.affineDensity (q Qhat) u.2 t := by
      funext z; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [heqp,heqq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hFixed : ∀ t : ℝ, |t| ≤ a₀ → Integrable (fun o => ρ o (γ Phat o.1)) (PF t : Measure ((Z₁ × Z₂) × W)) := by
    intro t ht
    have hDist : densityDistance ((μ₁.prod μ₂).prod μW) (Definitions.affineDensity (p Phat) u.1 t) (p Phat) ≤ ENNReal.ofReal |t| := by
      have hh := two_parameter_distance ((μ₁.prod μ₂).prod μW) (p Phat) u.1 v.1 hu.1.1 hv.1.1 hu.2.2.1 hv.2.2.1 t 0
      have heq : Definitions.twoParameterDensity (p Phat) u.1 v.1 t 0=Definitions.affineDensity (p Phat) u.1 t := by
        funext o; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
      rw [heq] at hh
      simpa only [abs_zero,add_zero] using hh
    have hTrain := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat) (Definitions.affineDensity (p Phat) u.1 t)
      h_density.1 (hAd t ht).2.1 b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1)
      (hDist.trans (ENNReal.ofReal_le_ofReal (by linarith [hCaps.2.2.1,h_density.2.2.1])))
    have hF₀ := (h_integrable (Phat,Qhat) h_anchor.1).2.1
    exact (hF₀.smul_measure (c := (2 : ℝ≥0∞)) (by norm_num)).mono_measure hTrain
  have hAlpha (t : ℝ) (ht : |t| ≤ a₀) : α (PF t) (QF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] α Phat Qhat := by
    have hRaw := AEInvariantComponents.normalized_alpha_invariant_ae μ₁ μ₂ μW normG normK
      (p Phat) (q Qhat) valueα e₀ ψ
      (AEInvariantComponents.paired_bump_range_finite hm B hB signs)
      t ct hbψ (ht.trans (by linarith)) (fun s hs => (h_invariant s hs).2)
    have hOwn := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity (p Phat) u.1 t) (Definitions.affineDensity (q Qhat) u.2 t) (hAd t ht)
    have hMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (PF t) (Definitions.affineDensity (p Phat) u.1 t) (hAd t ht).2.1
    have hAC : (trainingMarginal (PF t) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hMarg.2.2]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hOwn.2.2.2.2.2.filter_mono hAC.ae_le, hRaw.filter_mono hAC.ae_le] with z hz hraw
    rw [← hz]
    exact hraw
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  obtain ⟨A,B₀,hAff⟩ := AffineScoreComponents.target_affine_on_alpha_invariant_path (μ₁.prod μ₂) μW model p γ α νm νρ m₁ ρ domain
    h_riesz h_integrable h_affine PF QF (p Phat) u.1 (q Qhat) u.2 a₀ ha₀
    (fun t ht => (hAd t ht).1)
    (fun t ht => (feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling (PF t) (QF t) (hAd t ht).1).2.1)
    (fun t ht => (hAd t ht).2.1) (fun t ht => (hAd t ht).2.2.1)
    (fun t ht => h_score (PF t,QF t) (hAd t ht).1) (γ Phat) hγAnchor hFixed (α Phat Qhat) hAlpha
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u v hu.1 hv.1 hu.2.2 hv.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext o; simp [Definitions.twoParameterDensity]
  have hq00 : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext z; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δ,hδ,hSeg⟩ := hAt.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δ hδ hSeg
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiag]
    have hh := hPart.2.2.2.2 dd.1 (by left; rfl)
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) dd.1 hm B hB signs hh.1 hh.2
  have hD : HasDerivAt (fun t => χ (PF t) (QF t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hAt.1).1 u hAt.2.1
    simpa only [hFirst] using hh
  have hConst := constant_of_local_affine_zero_derivative (fun t => χ (PF t) (QF t)) A B₀ a₀ ha₀ hAff hD
  change ∀ t : ℝ, |t| ≤ a₀ → χ (PF t) (QF t)=χ Phat Qhat
  intro t ht
  simpa only [PF,QF,signedPathLaw_time_zero] using hConst t ht

end Papers.GeneralFunctional.AEAffineAxisComponents

