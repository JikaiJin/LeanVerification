module

public import Papers.GeneralFunctional.Helpers.MainDirections

/-!
# Regularity of the statistical target

The derivative and Hessian are the scalar derivatives of the actual signed
probability-law paths from Regularity. Bounds refer to these objects, with
finite norm and local feasibility checked before real norm conversion.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.GeneralFunctional.Assumptions

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

section Local

variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
  (r ct : ℝ)

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor densities](hyp:phat,qhat), [direction-size functions](hyp:normG,normK), [the target functional](hyp:χ), and [the density-distance cap](hyp:r), [target directional regularity](goal) requires actual first derivatives of the simultaneous signed probability-law paths at every regular base. Every admitted mixed pair also has the indicated iterated derivative, with direction d0 outermost and d1 innermost. Local directions and regular rectangles specify the feasible finite-size domain. -/
def TargetTwiceDifferentiable : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    (∀ d ∈ S, HasDerivAt (fun t =>
      χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
      (targetFirstRaw μ₁ μ₂ μW P Q χ d) 0) ∧
    (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
      HasDerivAt (fun s => deriv (fun t =>
        χ (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
              (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
          (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2)
              ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0)
        (targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁) 0)

/-- For [the same target and finite feasible domains](hyp:χ,μ₁,μ₂,μW,M,model,phat,qhat,normG,normK,r),
[target differentiability has common algebraic linear first and bilinear second
operators at each regular base](goal). This implements the appendix-wide Gateaux
convention without adding continuity or values on inadmissible directions. -/
-- @node: ass:target-twice-differentiable
def TargetTwiceDifferentiableWithOperators : Prop :=
  TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK χ r ∧
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    CommonDerivativeOperatorsOn S R
      (targetFirstRaw μ₁ μ₂ μW P Q χ) (targetSecondRaw μ₁ μ₂ μW P Q χ)

/-- [The complete target condition](hyp:h) supplies [the existing actual-path
existence profile](goal), retaining the closed target-calculus proofs. -/
lemma TargetTwiceDifferentiableWithOperators.to_legacy
    (h : TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model phat qhat normG normK χ r) :
    TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK χ r := h.1

-- @node: ass:target-hessian-bounds
/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor densities](hyp:phat,qhat), [direction-size functions](hyp:normG,normK), [the target functional](hyp:χ), and [the density-distance cap](hyp:r), use [a path cap](hyp:ct) and [Hessian magnitude and variation coefficients](hyp:Lχ₂,Lχ₃). Then [the target Hessian condition](goal) bounds the absolute mixed derivative by Lχ₂ times the two direction sizes. Its change along an admitted shift is bounded by Lχ₃ times absolute time and all three direction sizes. The comparison pair has the required regular rectangles at both bases. -/
def TargetHessianBounds (Lχ₂ Lχ₃ : ℝ) : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    (∀ d₀ d₁,
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀ →
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
      RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁ →
      |targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁| ≤
        Lχ₂ * rawDirectionNorm μ₁ μ₂ μW normG normK d₀ *
          rawDirectionNorm μ₁ μ₂ μW normG normK d₁) ∧
    (∀ d d₀ d₁ a t,
      RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct
        P Q p q d a t →
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₀ →
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d₁ →
      RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d₀ d₁ →
      let Pt := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
      let Qt := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
      RegularRectangle μ₁ μ₂ μW M model phat qhat r Pt Qt
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) d₀ d₁ →
      |targetSecondRaw μ₁ μ₂ μW Pt Qt χ d₀ d₁ -
          targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁| ≤
        Lχ₃ * |t| * rawDirectionNorm μ₁ μ₂ μW normG normK d *
          rawDirectionNorm μ₁ μ₂ μW normG normK d₀ *
            rawDirectionNorm μ₁ μ₂ μW normG normK d₁)

-- @node: ass:target-derivative-support
/-- For [the covariate reference measures](hyp:μ₁,μ₂), [an anchor target law](hyp:Qhat), [an anchor covariate-density function](hyp:pZ), and [a direction set](hyp:directions), [the support condition](goal) requires pZ to be positive almost everywhere under Qhat. Each designated target-direction density vanishes almost everywhere under the covariate reference where pZ is nonpositive. This predicate concerns the target component of the raw direction. -/
def TargetDerivativeSupport
    (Qhat : ProbabilityMeasure (Z₁ × Z₂)) (pZ : Z₁ × Z₂ → ℝ)
    (directions : Set (RawDirection (Z₁ × Z₂) W)) : Prop :=
  (∀ᵐ z ∂(Qhat : Measure (Z₁ × Z₂)), 0 < pZ z) ∧
    ∀ d ∈ directions, ∀ᵐ z ∂(μ₁.prod μ₂), pZ z ≤ 0 → d.2 z = 0

/-- For [an anchor raw training density](hyp:phat), [a time cap](hyp:ct), [the regression slice-value map](hyp:valueγ), and [a training density direction](hyp:g), [the regression-invariant subcase](goal) asserts equality of the selected regression at every covariate for every signed time within the cap. The equality is pointwise and uses the literal affine training density. Any resulting target-curvature statement is a separate implication. -/
def TargetInvariantSubcase
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (g : (Z₁ × Z₂) × W → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ct → ∀ z,
    Definitions.selectedGamma valueγ (Definitions.affineDensity phat g t) z =
      Definitions.selectedGamma valueγ phat z

/-- For [the reference measures](hyp:μ₁,μ₂,μW), [raw slice class and model](hyp:M,model), [anchor densities](hyp:phat,qhat), [direction-size functions](hyp:normG,normK), [the target functional](hyp:χ), and [the density-distance cap](hyp:r), [the pinned target-derivative reading](goal) repeats the actual signed-law first and mixed derivative requirements of TargetTwiceDifferentiable. The outer direction is d0 and the inner direction is d1 on the same feasible finite-size domain. -/
def Pin34 : Prop :=
  ∀ P Q p q, RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q →
    let S := {d | LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d}
    let R := RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q
    (∀ d ∈ S, HasDerivAt (fun t =>
      χ (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
      (targetFirstRaw μ₁ μ₂ μW P Q χ d) 0) ∧
    (∀ d₀ ∈ S, ∀ d₁ ∈ S, R d₀ d₁ →
      HasDerivAt (fun s => deriv (fun t =>
        χ (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d₀.1)
              (((μ₁.prod μ₂).prod μW).withDensityᵥ d₁.1) s t)
          (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d₀.2)
              ((μ₁.prod μ₂).withDensityᵥ d₁.2) s t)) 0)
        (targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁) 0)

variable (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (L₁ L₂ Lχ₂ Lχ₃ : ℝ)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint regularity_path_mono in TargetRegularity; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Given [a new path cap no larger than the old cap](hyp:hct) and [membership in the path domain for the new cap](hyp:h), [the same laws, raw densities, direction, segment and time belong to the original path domain](goal). Only the final norm-scaled time inequality is relaxed. -/
lemma regularity_path_mono (ct' : ℝ) (hct : ct' ≤ ct)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (a t : ℝ)
    (h : RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct' P Q p q d a t) :
    RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct P Q p q d a t := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hct⟩

/-- Given [a positive replacement path cap](hyp:hct') and [the original six-constant positivity condition](hyp:h), [the regularity-neighborhood condition holds after replacing the path cap](goal). The density radius and four derivative constants remain unchanged. This positivity lemma requires no comparison between the two path caps. -/
lemma regularity_neighborhood_shrink (ct' : ℝ) (hct' : 0 < ct')
    (h : RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃) :
    RegularityNeighborhood r ct' L₁ L₂ Lχ₂ Lχ₃ := by
  exact ⟨h.1, hct', h.2.2⟩

/-- For [a path cap no larger than the original cap](hyp:hct), [the original nuisance Taylor condition](hyp:h) implies [the same remainder estimates on the restricted path domain](goal). The raw presentations, fixed anchor marginal, coefficient and direction sizes are unchanged. -/
lemma nuisance_remainders_shrink (ct' : ℝ) (hct : ct' ≤ ct)
    (h : NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂) :
    NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct' valueγ valueα L₂ := by
  intro P Q p q hbase d a t hdom
  exact h P Q p q hbase d a t ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.trans hct⟩

/-- For [a path cap no larger than the original cap](hyp:hct), [the original first-derivative variation condition](hyp:h) implies [the same estimates on the restricted path domain](goal). The comparison direction retains the original local feasibility requirements at both endpoints. -/
lemma first_derivative_changes_shrink (ct' : ℝ) (hct : ct' ≤ ct)
    (h : FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₁) :
    FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct' valueγ valueα L₁ := by
  intro P Q p q hbase d₀ d₁ a t hdom hl₀ hl₁
  exact h P Q p q hbase d₀ d₁ a t
    ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.trans hct⟩ hl₀ hl₁

/-- For [a path cap no larger than the original cap](hyp:hct), [the original target Hessian condition](hyp:h) implies [the same magnitude and variation estimates on the restricted path domain](goal). Both regular rectangles and all other domain conditions and coefficients are retained. -/
lemma target_hessian_bounds_shrink (ct' : ℝ) (hct : ct' ≤ ct)
    (h : TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct Lχ₂ Lχ₃) :
    TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct' Lχ₂ Lχ₃ := by
  intro P Q p q hbase
  refine ⟨(h P Q p q hbase).1, ?_⟩
  intro d d₀ d₁ a t hdom hl₀ hl₁ hrect
  dsimp only
  intro hrectt
  exact (h P Q p q hbase).2 d d₀ d₁ a t
    ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.trans hct⟩ hl₀ hl₁ hrect hrectt


-- keep: Currently unused saved-checkpoint/API compatibility endpoint main_directions_common_radius in TargetRegularity; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the direction-existence package with its modulation and quadratic flags](hyp:hm), [positive regularity constants](hyp:hn), [nuisance Taylor bounds](hyp:ht), [first-derivative variation bounds](hyp:hc), and [target Hessian bounds](hyp:hh). Then [one positive path cap no larger than the original cap and one extracted direction tuple satisfy all displayed regularity and main-direction conditions](goal). The same witnesses retain their pointwise invariance, mixed-curvature and parametric properties. Modulation and additional diagonal curvature are included only when their respective flags are true. -/
lemma main_directions_common_radius
    (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (pLaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qLaw : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (modulated quadratic : Bool)
    (hm : MainDirectionsWith μ₁ μ₂ μW M model Phat Qhat pLaw qLaw phat qhat
      normG normK χ valueγ valueα modulated quadratic)
    (hn : RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (ht : NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₂)
    (hc : FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat
      normG normK r ct valueγ valueα L₁)
    (hh : TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct Lχ₂ Lχ₃) :
    ∃ (ctCommon : ℝ) (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W),
      ctCommon ≤ ct ∧ RegularityNeighborhood r ctCommon L₁ L₂ Lχ₂ Lχ₃ ∧
      NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat
        normG normK r ctCommon valueγ valueα L₂ ∧
      FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat
        normG normK r ctCommon valueγ valueα L₁ ∧
      TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ctCommon Lχ₂ Lχ₃ ∧
      MainDirectionsAt μ₁ μ₂ μW model Phat Qhat pLaw qLaw normG normK d₀ d₁ e₀ e₁ ctCommon ∧
      InvariantDirections phat qhat valueγ valueα d₀ e₀ ctCommon ∧
      TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat phat qhat d₀ d₁ e₀ e₁ ctCommon ∧
      MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
      ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat pLaw qLaw normG normK χ dc ∧
      (modulated = true → MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
      (quadratic = true → NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀) := by
  obtain ⟨d₀, d₁, e₀, e₁, dc, ctCommon, hct, hd, hi, hr, hcurv, hp, hmod, hquad⟩ :=
    main_directions_bounded_radius μ₁ μ₂ μW M model Phat Qhat pLaw qLaw phat qhat
      normG normK χ valueγ valueα modulated quadratic hm ct hn.2.1
  refine ⟨ctCommon, d₀, d₁, e₀, e₁, dc, hct, ?_, ?_, ?_, ?_, hd, hi, hr, hcurv, hp, hmod, hquad⟩
  · apply regularity_neighborhood_shrink
    · exact hd.1
    · exact hn
  · apply nuisance_remainders_shrink
    · exact hct
    · exact ht
  · apply first_derivative_changes_shrink
    · exact hct
    · exact hc
  · apply target_hessian_bounds_shrink
    · exact hct
    · exact hh


end Local
end Papers.GeneralFunctional.Assumptions
