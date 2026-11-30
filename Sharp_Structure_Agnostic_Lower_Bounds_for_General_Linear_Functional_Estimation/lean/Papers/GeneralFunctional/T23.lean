module

public import Papers.GeneralFunctional.Helpers.EQDQuantile
public import Papers.GeneralFunctional.EqdFeasibilityComponents

/-!
# Two-sided feasibility in the full weak-derivative density class
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional


/-- Assume [the density representation `RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p`](hyp:hp), and [the specified weak derivative witnesses and a positive exact essential infimum of the five density and derivative slacks (`Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ`)](hyp:hslack), and [positivity `0 < l ∧ 0 < u ∧ 0 < CX ∧ 0 < CY₁ ∧ 0 < CY₂`](hyp:hbudgets), and [measurability of `h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧ ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H`](hyp:hh). Then [For every density-direction derivative representation with budget LH, the radius Δ/MH is positive, where MH=max(1,max(the real essential norm of h,LH)), and every signed time |t|≤Δ/MH gives an actual probability law with signed measure P+tH, literal density p+t h and the full weak EQD density constraints. Conversely, any positive radius r realizing all those endpoints supplies genuine weak treatment and first two outcome derivatives of h whose maximum essential norm is at most ofReal(4r⁻¹ max(CX,max(CY₁,CY₂)))](goal).

The conclusion in notation is `(∀ (hx hy hyy : (X × ℝ) × ℝ → ℝ) (LH : ℝ), Assumptions.EqdDirectionDensity μX H h hx hy hyy LH → have MH := max 1 (max (eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference)).toReal LH); 0 < Δ / MH ∧ ∀ (t : ℝ), |t| ≤ Δ / MH → ∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + t • H ∧ (RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R fun o => p o + t * h o) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ fun o => p o + t * h o) ∧ ∀ (r : ℝ), 0 < r → (∀ (t : ℝ), |t| ≤ r → ∃ R, (↑R).toSignedMeasure = (↑P).toSignedMeasure + t • H ∧ (RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R fun o => p o + t * h o) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ fun o => p o + t * h o) → ∃ hx hy hyy, EqdWeakDerivatives μX h hx hy hyy ∧ max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference)) (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference)) (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤ ENNReal.ofReal (4 * r⁻¹ * max CX (max CY₁ CY₂))`. -/
theorem EqdFeasiblePerturbation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (p px py pyy : (X × ℝ) × ℝ → ℝ) (l u CX CY₁ CY₂ Δ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hslack : Assumptions.EqdFeasibilitySlack μX p px py pyy l u CX CY₁ CY₂ Δ)
    (hbudgets : 0 < l ∧ 0 < u ∧ 0 < CX ∧ 0 < CY₁ ∧ 0 < CY₂)
    (H : SignedMeasure ((X × ℝ) × ℝ)) (h : (X × ℝ) × ℝ → ℝ)
    (hh : Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H) :
    (∀ hx hy hyy LH,
      Assumptions.EqdDirectionDensity μX H h hx hy hyy LH →
      -- @realizes M_H(maximum of one, density essential norm and derivative norm)
      let MH := max 1 (max (eLpNorm h ⊤
        ((μX.prod intervalReference).prod intervalReference)).toReal LH)
      -- @realizes r_H(positive feasible radius equal to Delta_P divided by M_H)
      0 < Δ / MH ∧ ∀ t : ℝ, |t| ≤ Δ / MH →
        ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
          (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure + t • H ∧
          RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R
            (fun o => p o + t * h o) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ (fun o => p o + t * h o)) ∧
    (∀ r : ℝ, 0 < r →
      (∀ t : ℝ, |t| ≤ r → ∃ R : ProbabilityMeasure ((X × ℝ) × ℝ),
        (R : Measure _).toSignedMeasure = (P : Measure _).toSignedMeasure + t • H ∧
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference) R
          (fun o => p o + t * h o) ∧ EqdWeakDomain μX l u CX CY₁ CY₂ (fun o => p o + t * h o)) →
      ∃ hx hy hyy, EqdWeakDerivatives μX h hx hy hyy ∧
        max (eLpNorm hx ⊤ ((μX.prod intervalReference).prod intervalReference))
          (max (eLpNorm hy ⊤ ((μX.prod intervalReference).prod intervalReference))
            (eLpNorm hyy ⊤ ((μX.prod intervalReference).prod intervalReference))) ≤
          ENNReal.ofReal (4 * r⁻¹ * max CX (max CY₁ CY₂))) := by
  constructor
  · intro hx hy hyy LH hDir
    have hDir' := hDir
    rw [← hh.2.2] at hDir'
    simpa only [hh.2.2] using EqdFeasibilityComponents.forward_endpoint μX P p px py pyy h hx hy hyy l u CX CY₁ CY₂ Δ LH
      hp hslack hbudgets.1 hDir'
  · intro r hr hEnds
    obtain ⟨R,hSigned,hRep,hRW⟩ := hEnds r (by simpa only [abs_of_pos hr] using le_refl r)
    have hSlack := EqdFeasibilityComponents.slack_bounds μX p px py pyy l u CX CY₁ CY₂ Δ hslack
    have hPB : ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
        |px o| ≤ 2 * CX ∧ |py o| ≤ 2 * CY₁ ∧ |pyy o| ≤ 2 * CY₂ := by
      filter_upwards [hSlack] with o hs
      exact ⟨by linarith [hs.2.2.1,hslack.2.2],by linarith [hs.2.2.2.1,hslack.2.2],
        by linarith [hs.2.2.2.2,hslack.2.2]⟩
    exact EqdFeasibilityComponents.direction_of_positive_endpoint μX p px py pyy h l u CX CY₁ CY₂ r hr hslack.1 hPB hRW

end Papers.GeneralFunctional
