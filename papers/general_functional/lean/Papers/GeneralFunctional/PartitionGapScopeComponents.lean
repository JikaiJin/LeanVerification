module
public import Papers.GeneralFunctional.Helpers.ModulationAssumptions
public import Papers.GeneralFunctional.BumpPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.MainRateComponents
public import Papers.GeneralFunctional.Helpers.BumpedSlices
public import Papers.GeneralFunctional.Helpers.ModulationMeasures
public import Papers.GeneralFunctional.Helpers.PartitionModel
public import Papers.GeneralFunctional.Case1HellingerComponents
public import Causalean.Stat.Minimax.HellingerAffinity
public import Papers.GeneralFunctional.Case2GapComponents
public section

set_option autoImplicit false
open MeasureTheory
namespace Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation

/-- Assume [the modulation takes only the values one and minus one](hyp:hSign). The [positive-time raw presentations](hyp:hPlus) and [negative-time raw presentations](hyp:hMinus) are admissible. Let [the candidate law pair belong to the model](hyp:hPQ), with [its modulated training density representing the training law](hyp:hp) and [its modulated target density representing the target law](hyp:hq). Then [the sign-modulated raw presentation is admissible](goal). On each covariate fibre it equals one of the two endpoint presentations, so raw slice membership follows by literal equality. -/
lemma admissible_sign_modulation_of_two_presentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (t : ℝ)
    (hSign : ∀ z,ψ z=1 ∨ ψ z=-1)
    (Pplus Pminus P : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Qplus Qminus Q : ProbabilityMeasure (Z₁ × Z₂))
    (hPlus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus
      (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (hMinus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus
      (Definitions.affineDensity p d.1 (-t)) (Definitions.affineDensity q d.2 (-t)))
    (hPQ : (P,Q) ∈ model)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.affineDensity p (modulateRaw ψ d).1 t))
    (hq : RepresentsDensity (μ₁.prod μ₂) Q
      (Definitions.affineDensity q (modulateRaw ψ d).2 t)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.affineDensity p (modulateRaw ψ d).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d).2 t) := by
  refine ⟨hPQ,hp,hq,?_⟩
  filter_upwards [hPlus.2.2.2,hMinus.2.2.2] with z₁ hPos hNeg
  rcases hSign z₁ with hz | hz
  · simpa [Definitions.ConditionalDensitySlices,Definitions.affineDensity,modulateRaw,hz] using hPos
  · have hP : (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) =
        (fun zw : Z₂ × W => Definitions.affineDensity p d.1 (-t) ((z₁,zw.1),zw.2)) := by
      funext zw
      dsimp only [Definitions.affineDensity,modulateRaw]
      rw [hz]
      ring
    have hQ : (fun z₂ => Definitions.affineDensity q (modulateRaw ψ d).2 t (z₁,z₂)) =
        (fun z₂ => Definitions.affineDensity q d.2 (-t) (z₁,z₂)) := by
      funext z₂
      dsimp only [Definitions.affineDensity,modulateRaw]
      rw [hz]
      ring
    change (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => Definitions.affineDensity p (modulateRaw ψ d).1 t ((z₁,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun z₂ => Definitions.affineDensity q (modulateRaw ψ d).2 t (z₁,z₂)) μ₂
    rw [hP,hQ]
    exact hNeg

/-- Assume [every affine time with absolute value at most r has represented admissible endpoint laws and the exact signed-path identities](hyp:hSegment). Then [the same direction used on both axes has a presented rectangle with both parameter radii equal to r divided by two](goal). The law at parameters s and t is the law from the original segment at their sum. No positivity of r is part of this algebraic implication. -/
lemma presented_diagonal_rectangle_of_affine_segment {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hSegment : ∀ u : ℝ,|u| ≤ r → ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + u • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + u • ((μ₁.prod μ₂).withDensityᵥ d.2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model R S
        (Definitions.affineDensity p d.1 u) (Definitions.affineDensity q d.2 u)) :
    PresentedRectangle μ₁ μ₂ μW M model P Q p q d d (r/2) (r/2) := by
  intro s t hs ht
  have hst : |s+t| ≤ r := (abs_add_le s t).trans (by linarith)
  obtain ⟨R,S,hR,hS,hA⟩ := hSegment (s+t) hst
  refine ⟨R,S,?_,?_,?_⟩
  · simpa only [add_smul,add_assoc] using hR
  · simpa only [add_smul,add_assoc] using hS
  · have hpEq : Definitions.twoParameterDensity p d.1 d.1 s t = Definitions.affineDensity p d.1 (s+t) := by
      funext o
      dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]
      ring
    have hqEq : Definitions.twoParameterDensity q d.2 d.2 s t = Definitions.affineDensity q d.2 (s+t) := by
      funext z
      dsimp only [Definitions.twoParameterDensity,Definitions.affineDensity]
      ring
    rw [hpEq,hqEq]
    exact hA

/-- Let [the anchor training density](hyp:hp) and [anchor target density](hyp:hq) represent their laws, and assume [all model members have the selected density representations](hyp:hrep). Use [a positive original segment radius](hyp:hr), [a measurable integrable training direction with finite essential norm](hyp:hdg), and [the corresponding target direction certificate](hyp:hdk). Assume [the original raw affine endpoints are admissible throughout that segment](hyp:hOriginal) and [law-level modulation closure holds at radius rmod](hyp:hmod). For [a measurable modulation](hyp:hψ) with [values one or minus one](hyp:hSign) and [a centered modulated raw direction](hyp:hCenter), [the diagonal presented rectangle has both radii equal to half the positive minimum of r and rmod](goal). Only the two unmodulated endpoint presentations are used to verify raw slice membership. -/
lemma presented_sign_diagonal_rectangle {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat (p Phat))
    (hq : RepresentsDensity (μ₁.prod μ₂) Qhat (q Qhat))
    (hrep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2))
    (d : RawDirection (Z₁ × Z₂) W) (r rmod : ℝ) (hr : 0 < r)
    (hdg : Measurable d.1 ∧ Integrable d.1 ((μ₁.prod μ₂).prod μW) ∧
      eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) < ⊤)
    (hdk : Measurable d.2 ∧ Integrable d.2 (μ₁.prod μ₂) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) < ⊤)
    (hOriginal : ∀ u : ℝ,|u| ≤ r → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 u) (Definitions.affineDensity (q Qhat) d.2 u))
    (hmod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (hSign : ∀ z,ψ z=1 ∨ ψ z=-1)
    (hCenter : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
    0 < min r rmod ∧ PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      (modulateRaw ψ d) (modulateRaw ψ d) ((min r rmod)/2) ((min r rmod)/2) := by
  have hBound : Assumptions.BumpFunctionBounded ψ 1 := by
    refine ⟨hψ,by norm_num,?_⟩
    intro z
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hSeg : ∀ u : ℝ,|u| ≤ min r rmod → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + u • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Qhat : Measure (Z₁ × Z₂)).toSignedMeasure + u • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) (modulateRaw ψ d).1 u)
        (Definitions.affineDensity (q Qhat) (modulateRaw ψ d).2 u) := by
    intro u hu
    have hru : |u| ≤ r := hu.trans (min_le_left _ _)
    obtain ⟨Pplus,Qplus,hPlus⟩ := hOriginal u hru
    obtain ⟨Pminus,Qminus,hMinus⟩ := hOriginal (-u) (by simpa only [abs_neg] using hru)
    obtain ⟨P,Q,hP,hQ,hPQ,hpP,hqQ,_hFiniteP,_hFiniteQ⟩ :=
      BumpPathComponents.full_modulated_endpoint_laws μ₁ μ₂ μW model p q Phat Qhat hp hq hrep d rmod
        hdg hdk hmod ψ 1 hBound hCenter u (by simpa using hu.trans (min_le_right _ _))
    exact ⟨P,Q,hP,hQ,admissible_sign_modulation_of_two_presentations μ₁ μ₂ μW M model
      (p Phat) (q Qhat) d ψ u hSign Pplus Pminus P Qplus Qminus Q hPlus hMinus hPQ hpP hqQ⟩
  exact ⟨lt_min hr hmod.1,presented_diagonal_rectangle_of_affine_segment μ₁ μ₂ μW M model
    Phat Qhat (p Phat) (q Qhat) (modulateRaw ψ d) (min r rmod) hSeg⟩

/-- From [the standing law-level path condition for the direction](hyp:hPath), [one positive radius satisfies the ModulationAtRadius interface](goal). The same radius works for every measurable unit-bounded modulation whose training and target densities are centered, and every signed time within the interval. The original model-membership and signed-law identities are retained. -/
lemma modulation_at_radius_of_standing_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W)
    (hPath : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat d.1 d.2) :
    ∃ rmod : ℝ,ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod := by
  obtain ⟨rmod,hr,h⟩ := hPath
  refine ⟨rmod,hr,?_⟩
  intro ψ hMeas hBound hCentered t ht
  exact h ψ hMeas hBound hCentered.1 hCentered.2 t ht

/-- Given [a scalar with absolute value at most one](hyp:hc) and [modulation closure for the original direction at radius rmod](hyp:hMod), [the scaled direction has the same modulation radius](goal). This includes zero and negative scalars. A unit-bounded modulation of the scaled direction is written as a unit-bounded modulation of the original direction, with the same centering and signed-law identities. -/
lemma modulation_radius_preserved_by_small_scaling {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W) (rmod c : ℝ) (hc : |c| ≤ 1)
    (hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod) :
    ModulationAtRadius μ₁ μ₂ μW model Phat Qhat (scaleRaw c d) rmod := by
  refine ⟨hMod.1,?_⟩
  intro ψ hMeas hBound hCentered t ht
  have hEq : modulateRaw (fun z => ψ z*c) d = modulateRaw ψ (scaleRaw c d) := by
    apply Prod.ext
    · funext o
      dsimp only [modulateRaw,scaleRaw]
      ring
    · funext z
      dsimp only [modulateRaw,scaleRaw]
      ring
  have hB : ∀ z,|ψ z*c| ≤ 1 := by
    intro z
    simpa only [abs_mul,one_mul] using mul_le_mul (hBound z) hc (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 1)
  have hC : RawCentered μ₁ μ₂ μW (modulateRaw (fun z => ψ z*c) d) := by
    rw [hEq]
    exact hCentered
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := hMod.2 (fun z => ψ z*c) (hMeas.mul measurable_const) hB hC t ht
  rw [hEq] at hP hQ
  exact ⟨P,Q,hP,hQ,hPQ⟩

end Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation
namespace Papers.GeneralFunctional.PartitionGapScopeComponents
open Filter
open scoped ENNReal NNReal Topology
open Case2GapComponents Case1FeasibilityComponents Case1GapComponents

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



-- Retain the original sigma-finite reference assumptions while removing partition construction.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [an admissible anchor training and target presentation](hyp:h_anchor). The [training and target norm axioms include essential-density domination](hyp:h_normG,h_normK), with [the two norm bounds under measurable bounded first-coordinate modulation](hyp:h_normModG,h_normModK). Require [anchor density bounds](hyp:h_density) and [positive neighborhood radii and derivative constants](hyp:h_neighborhood). The nuisances satisfy [twice differentiability on admitted raw neighborhoods](hyp:h_nuisanceC2), [first and second derivative bounds](hyp:h_nuisanceBounds), [Taylor remainder estimates](hyp:h_remainder), and [control of first-derivative changes](hyp:h_change). The target has [two derivatives](hyp:h_targetC2) with [bounded Hessian and Hessian variation](hyp:h_hessian). Assume [order-ten nondegeneracy of the first-coordinate reference](hyp:h_nontrivial), [a convex integrable raw slice class](hyp:h_convex), and [conditional-slice dependence of the nuisance classes and values](hyp:h_slice). Use [linear moment maps and their Riesz and score representations](hyp:h_riesz), [integrability of the moment, score and cross-law score products](hyp:h_integrable), [the integrated target-slice formula](hyp:h_representation), and [differentiation under the slice integral](hyp:h_dominated). Require [the centered feasible direction tuple](hyp:h_directions), [modulated two-step feasible rectangles](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), and [a feasible parametric direction with nonzero target derivative](hyp:h_parametric). The [nuisance maps are measurable selected L2 versions](hyp:h_owner). Finally, [the quantile lies strictly between one half and one](hyp:h_quantile), [the floor constant is positive](hyp:h_floorConstant), and [the named directions obey law-level modulation closure](hyp:h_modulation). Assume [the diagonal target Hessian along e0 is nonzero](hyp:hpure). Then [one positive amplitude cap works for every supplied paired partition satisfying exactly the five displayed balances, every nonnegative regression radius and every sign vector](goal). The cap precedes the partition, radius and signs. For the sign-modulated normalized e0 alternative at the prescribed capped amplitude t, the curvature-oriented target gap is at least the absolute diagonal curvature times t squared divided by four. The balances concern the anchor training density, its direction density, the anchor target density, its direction density and the first target-slice derivative. -/
lemma case2_gap_any_partition_without_invariance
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
    let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ m : ℕ, ∀ hm : 0 < m,
      ∀ B : Fin m × Bool → Set Z₁, ∀ hB : Definitions.IsPairedPartition B,
      (∀ f ∈ ({p Phat, d.1} : Set (((Z₁ × Z₂) × W) → ℝ)), ∀ j,
        (∫ o in {o | o.1.1 ∈ B j}, f o ∂(μ₁.prod μ₂).prod μW) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ o, f o ∂(μ₁.prod μ₂).prod μW) →
      (∀ f ∈ ({q Qhat, d.2} : Set ((Z₁ × Z₂) → ℝ)), ∀ j,
        (∫ z in {z | z.1 ∈ B j}, f z ∂μ₁.prod μ₂) =
          ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z, f z ∂μ₁.prod μ₂) →
      (∀ j, (∫ z₁ in B j, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) =
        ((2 * m : ℕ) : ℝ)⁻¹ * ∫ z₁, sliceTargetFirst Φ (p Phat) (q Qhat) d z₁ ∂μ₁) →
      ∀ εγ : ℝ≥0, ∀ signs : Fin m → Bool,
        let ψ := Definitions.GeneralPairedBump m hm B hB signs
        let t := min ((εγ : ℝ) / (8 * (L₁ + L₂ + 1))) t₀
        let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat d d ψ t 0
        Real.sign I * (χ PQ.1 PQ.2 - χ Phat Qhat) ≥ |I| *t ^ 2 / 4 := by
  classical
  let d := normalizedRawDirection μ₁ μ₂ μW normG normK e₀
  let e := normalizedRawDirection μ₁ μ₂ μW normG normK e₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d
  have hI : I ≠ 0 := Case1RiskComponents.normalized_mixed_nonzero μ₁ μ₂ μW normG normK Phat Qhat χ e₀ e₀ hpure
  have hIpos : 0 < |I| := abs_pos.mpr hI
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hL₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hd₀ := h_directions.2 e₀ (by simp)
  have hd₁ := h_directions.2 e₁ (by simp)
  have hd := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₀ hd₀.1
  have he := normalized_finite μ₁ μ₂ μW normG normK h_normG h_normK e₁ hd₁.1
  have hnd := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₀
  have hne := normalized_raw_norm_le_one μ₁ μ₂ μW normG normK h_normG h_normK e₁
  have hnD := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK d hd hnd
  have hnE := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK e he hne
  have hc₀ : RawCentered μ₁ μ₂ μW e₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW e₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd : RawCentered μ₁ μ₂ μW d := raw_centered_scale μ₁ μ₂ μW e₀ _ hc₀
  have hce : RawCentered μ₁ μ₂ μW e := raw_centered_scale μ₁ μ₂ μW e₁ _ hc₁
  have hConstRect := normalized_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK e₀ e₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).2
    (by simpa only [modulateRaw_one] using hcd) (by simpa only [modulateRaw_one] using hce)
  simp only [modulateRaw_one] at hConstRect
  have hp00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (p Phat) u.1 v.1 0 0=p Phat := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (u v : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity (q Qhat) u.2 v.2 0 0=q Qhat := by funext x; simp [Definitions.twoParameterDensity]
  obtain ⟨rmod,hModOriginal⟩ := Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.modulation_at_radius_of_standing_path
    μ₁ μ₂ μW model Phat Qhat e₀ (h_modulation e₀ (by simp))
  let c := (max 1 (rawDirectionNorm μ₁ μ₂ μW normG normK e₀))⁻¹
  have hc : |c| ≤ 1 := by
    rw [abs_of_pos (normalization_factor μ₁ μ₂ μW normG normK e₀).1]
    exact (normalization_factor μ₁ μ₂ μW normG normK e₀).2
  have hMod : ModulationAtRadius μ₁ μ₂ μW model Phat Qhat d rmod :=
    Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.modulation_radius_preserved_by_small_scaling
      μ₁ μ₂ μW model Phat Qhat e₀ rmod c hc hModOriginal
  have hOriginal : ∀ s : ℝ, |s| ≤ ct → ∃ P : ProbabilityMeasure ((Z₁ × Z₂) × W),
      ∃ Q : ProbabilityMeasure (Z₁ × Z₂),Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) := by
    intro s hs
    obtain ⟨P,Q,_hP,_hQ,hA⟩ := hConstRect s 0 hs (by simpa using h_directions.1.le)
    have hpEq : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0 = Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqEq : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0 = Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0)
      (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0) at hA
    rw [hpEq,hqEq] at hA
    exact ⟨P,Q,hA⟩
  have hRep : ∀ PQ ∈ model,RepresentsDensity ((μ₁.prod μ₂).prod μW) PQ.1 (p PQ.1) ∧
      RepresentsDensity (μ₁.prod μ₂) PQ.2 (q PQ.2) := by
    rintro PQ ⟨hp,hq,_hPair,_hCoupling⟩
    exact ⟨hp,hq⟩
  let ctSmall := (min ct rmod)/2
  have hctSmall : 0 < ctSmall := half_pos (lt_min h_directions.1 hMod.1)
  have hctLe : ctSmall ≤ ct := (half_le_self (lt_min h_directions.1 hMod.1).le).trans (min_le_left _ _)
  have hHSmall := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model (p Phat) (q Qhat)
    normG normK r ctSmall ct χ Lχ₂ Lχ₃ hctLe h_hessian
  let t₀ := min 1 (min (r/4) (min (ctSmall/4) (|I|/(2*(Lχ₃+1)))))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (lt_min (by linarith [h_neighborhood.1])
    (lt_min (by linarith [h_directions.1]) (div_pos hIpos (by positivity))))
  have hr4 : 4*t₀ ≤ r := by
    have hh : t₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hct4 : 4*t₀ ≤ ctSmall := by
    have hh : t₀ ≤ ctSmall/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hSmall : Lχ₃*t₀ ≤ |I|/2 := by
    have hh : t₀ ≤ |I|/(2*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0 < 2*(Lχ₃+1))).mp hh
    nlinarith
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK d e hd he hnD hnE
    r ct t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 (hct4.trans hctLe) hConstRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  obtain ⟨δ,hδ,hSeg⟩ := hDom.2.1.2
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hCurvOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvD := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d d hDom.1 hDom.2.1 hDom.2.1 hDiag
  have hvE := Case1RiskComponents.slice_first_integrable_of_dominated μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ h_dominated
    Phat Qhat (p Phat) (q Qhat) d e hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1
  refine ⟨t₀,ht₀,?_⟩
  intro m hm B hB hTraining hTarget hSlice εγ signs
  let ψ := Definitions.GeneralPairedBump m hm B hB signs
  let u := modulateRaw ψ d
  let t := min ((εγ : ℝ)/(8*(L₁+L₂+1))) t₀
  have ht : 0 ≤ t := le_min (div_nonneg εγ.coe_nonneg (by positivity)) ht₀.le
  have htt : t ≤ t₀ := min_le_right _ _
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable hm B hB signs
  have hSign (z : Z₁) : ψ z=1 ∨ ψ z=-1 :=
    sq_eq_one_iff.mp (PairedBumpComponents.bump_square_one hm B hB signs z)
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    rcases hSign z with hz | hz <;> rw [hz] <;> norm_num
  have hu := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK d hd hnd ψ hmψ hbψ
  have hc : RawCentered μ₁ μ₂ μW u := partition_direction_centered μ₁ μ₂ μW d hm B hB signs
    hd.2.1 hd.2.2.2.1 (hTraining d.1 (by right; rfl)) (hTarget d.2 (by right; rfl))
  have hRectData := Papers.GeneralFunctional.PartitionGapScopeComponents.SignPresentation.presented_sign_diagonal_rectangle
    μ₁ μ₂ μW M model p q Phat Qhat h_anchor.2.1 h_anchor.2.2.1 hRep d ct rmod h_directions.1
    ⟨hd.1,hd.2.1,hnD.1.trans_lt (by norm_num)⟩ ⟨hd.2.2.1,hd.2.2.2.1,hnD.2.trans_lt (by norm_num)⟩
    hOriginal hMod ψ hmψ hSign hc
  have hRect : PresentedRectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) u u ctSmall ctSmall := hRectData.2
  have hAt := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u hu.1 hu.1 hu.2.2 hu.2.2
    r ctSmall t₀ 0 0 ht₀ (by simpa using ht₀.le) (by simpa using ht₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hAt
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hAt
  obtain ⟨δu,hδu,hSegu⟩ := hAt.2.1.2
  have hDiagu := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat (p Phat) (p Phat) (q Qhat) (q Qhat) u r δu hδu hSegu
  have hFirst : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    exact paired_slice_first_integral_zero μ₁ Φ (p Phat) (q Qhat) d hm B hB signs hvD hSlice
  have hSecond : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u u=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat (p Phat) (q Qhat) u u hAt.1 hAt.2.1 hAt.2.1 hDiagu]
    change (∫ z, sliceTargetSecond Φ (p Phat) (q Qhat) (modulateRaw ψ d) (modulateRaw ψ d) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one hm B hB signs z
    simp_rw [hsq,one_mul]
    exact hCurvOriginal.symm
  let f := fun s => χ (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s)
  let H := fun s => targetSecondRaw μ₁ μ₂ μW
    (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u.1) s)
    (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u.2) s) χ u u
  have hData := actual_axis_derivative_data μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK u u
    hu.1 hu.1 hu.2.2 hu.2.2 hu.2.1 hu.2.1 r ctSmall t₀ t ht₀ htt hr4 hct4 hRect χ Lχ₂ Lχ₃ hL₃.le h_targetC2 hHSmall
  have hz : deriv f 0=0 := by
    have hh := (hData 0 ⟨le_rfl,ht⟩).1.deriv
    simpa only [signedPathLaw_time_zero,hFirst] using hh
  have hLower := signed_quadratic_lower f (deriv f) H t I ht hI
    (fun s hs => (hData s hs).1.differentiableAt.hasDerivAt)
    (fun s hs => (hData s hs).2.1) hz
    (fun s hs => by
      have hh := (hData s hs).2.2
      rw [hSecond] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hs.2.trans htt) hL₃.le).trans hSmall))
  have hZero : f 0=χ Phat Qhat := by simp only [f,signedPathLaw_time_zero]
  rw [hZero] at hLower
  dsimp only
  simp only [rawAlternativeLaws,signedTwoParameterLaw,signedPathLaw_time_zero]
  change |I| *t^2/4 ≤ Real.sign I*(f t-χ Phat Qhat)
  exact hLower

end Papers.GeneralFunctional.PartitionGapScopeComponents

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.PartitionGapScopeComponents.Case1
open Case1FeasibilityComponents Case1HellingerComponents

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
set_option maxHeartbeats 1600000 in
/-- Assume [an admissible anchor training and target presentation](hyp:h_anchor). The [training and target norm axioms include essential-density domination](hyp:h_normG,h_normK), with [the two norm bounds under measurable bounded first-coordinate modulation](hyp:h_normModG,h_normModK). Require [anchor density bounds](hyp:h_density) and [positive neighborhood radii and derivative constants](hyp:h_neighborhood). The nuisances satisfy [twice differentiability on admitted raw neighborhoods](hyp:h_nuisanceC2), [first and second derivative bounds](hyp:h_nuisanceBounds), [Taylor remainder estimates](hyp:h_remainder), and [control of first-derivative changes](hyp:h_change). The target has [two derivatives](hyp:h_targetC2) with [bounded Hessian and Hessian variation](hyp:h_hessian). Assume [order-ten nondegeneracy of the first-coordinate reference](hyp:h_nontrivial), [a convex integrable raw slice class](hyp:h_convex), and [conditional-slice dependence of the nuisance classes and values](hyp:h_slice). Use [linear moment maps and their Riesz and score representations](hyp:h_riesz), [integrability of the moment, score and cross-law score products](hyp:h_integrable), [the integrated target-slice formula](hyp:h_representation), and [differentiation under the slice integral](hyp:h_dominated). Require [the centered feasible direction tuple](hyp:h_directions), [modulated two-step feasible rectangles](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), and [a feasible parametric direction with nonzero target derivative](hyp:h_parametric). The [nuisance maps are measurable selected L2 versions](hyp:h_owner). Finally, [the quantile lies strictly between one half and one](hyp:h_quantile), [the floor constant is positive](hyp:h_floorConstant), and [the named directions obey law-level modulation closure](hyp:h_modulation). Take [a positive common amplitude a0](hyp:ha₀), with [a0 below the neighborhood, density and path caps](hyp:hcap), and [two nonnegative nuisance-radius sequences](hyp:εγ,εα). The [number of cell pairs is positive at each sample count](hyp:hm), and [the cells form paired partitions](hyp:hB). Assume [the partitions satisfy the eight-weight balancing and integrability certificate for the oriented directions](hyp:hpartition), [a0 is bounded by the oriented curvature divided by the Hessian control factor](hyp:hbalance), and [the cell count matches the testing parameter at every positive sample count](hyp:hsize). Then [the displayed squared Hellinger density integral between the anchor joint sample law and the uniform sign mixture is at most (2ξ - 1)^2/4 at every positive sample count](goal). The alternatives use the actual paired training and target laws and the prescribed Case1 scales. -/
lemma case1_hellinger_without_invariance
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
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∀ N : ℕ, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      -- @realizes \hat\Pi(uniform sign-vector probability measure for the whole sample)
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  dsimp only
  intro N hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW (p Phat) (q Qhat) Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 (p Phat) (by simp)).2
  have hqB := (hpart.2.2.2.1 (q Qhat) (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,false)).symm
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat) normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p Phat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives (p Phat) (q Qhat) dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q Qhat x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    (p Phat) d (q Qhat) e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal




end Papers.GeneralFunctional.PartitionGapScopeComponents.Case1
