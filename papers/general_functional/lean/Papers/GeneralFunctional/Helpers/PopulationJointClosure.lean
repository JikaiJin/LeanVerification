module
public import Papers.GeneralFunctional.Helpers.PopulationTubeGeometry

/-! Actual fixed-source perturbations remain in the internal law neighborhood on a proved positive interval. -/
@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.PopulationModelRestriction

/-- For [the references, source model and density choices](hyp:μ,ν,full,pStat,qStat),
[the actual anchor laws and valid densities](hyp:P₀,Q₀,p₀,q₀,hp₀,hq₀),
[positive anchor floors and a narrow positive neighborhood](hyp:b₀,B,η,hb₀,hB,hη,hsmall,hpLower,hqLower),
and [a measurable integrable bounded direction](hyp:d,hgm,hgi,hkm,hki,hgb,hkb),
[the original feasible perturbation](hyp:hJoint) yields [a feasible perturbation in the internal local model](goal).
Its density and selected-distance conditions are retained on one positive interval fixed before tolerances. -/
lemma jointPerturbation_local {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z)
    (full : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (pStat : ProbabilityMeasure (Z × W) → Z × W → ℝ)
    (qStat : ProbabilityMeasure Z → Z → ℝ)
    (P₀ : ProbabilityMeasure (Z × W)) (Q₀ : ProbabilityMeasure Z)
    (p₀ : Z × W → ℝ) (q₀ : Z → ℝ)
    (hp₀ : RepresentsDensity μ P₀ p₀) (hq₀ : RepresentsDensity ν Q₀ q₀)
    (b₀ B η : ℝ) (hb₀ : 0 < b₀) (hB : 0 ≤ B) (hη : 0 < η) (hsmall : η ≤ b₀ / 2)
    (hpLower : ∀ᵐ o ∂μ, b₀ ≤ p₀ o) (hqLower : ∀ᵐ z ∂ν, b₀ ≤ q₀ z)
    (d : RawDirection Z W)
    (hgm : Measurable d.1) (hgi : Integrable d.1 μ)
    (hkm : Measurable d.2) (hki : Integrable d.2 ν)
    (hgb : eLpNorm d.1 ⊤ μ ≤ ENNReal.ofReal B)
    (hkb : eLpNorm d.2 ⊤ ν ≤ ENNReal.ofReal B)
    (hJoint : Definitions.JointPerturbation μ ν pStat qStat full P₀ Q₀
      (μ.withDensityᵥ d.1) (ν.withDensityᵥ d.2)) :
    Definitions.JointPerturbation μ ν pStat qStat (LocalModel μ ν full p₀ q₀ η) P₀ Q₀
      (μ.withDensityᵥ d.1) (ν.withDensityᵥ d.2) := by
  obtain ⟨a,ha,hPath⟩ := hJoint.path
  obtain ⟨τ,hτ,hτa,hBudget⟩ := positive_two_parameter_time a η B ha hη hB
  refine { density := hJoint.density, path := ?_ }
  refine ⟨τ,hτ,?_⟩
  intro t ht
  obtain ⟨P,Q,hP,hQ,hFull,hDP,hDQ⟩ := hPath t (ht.trans hτa)
  have hbudget : (|t| + |(0 : ℝ)|) * B ≤ η :=
    hBudget t 0 ht (by simpa only [abs_zero] using hτ.le)
  have hTube := lawTube_of_two_parameter_signed μ ν P₀ Q₀ p₀ q₀ hp₀ hq₀
    b₀ B η hb₀ hB hη.le hsmall hpLower hqLower d (0 : RawDirection Z W)
    hgm hgi hkm hki measurable_zero (by simp)
    measurable_zero (by simp) hgb hkb (by simp) (by simp)
    t 0 hbudget P Q
    (by simpa only [zero_smul,add_zero] using hP)
    (by simpa only [zero_smul,add_zero] using hQ)
  exact ⟨P,Q,hP,hQ,⟨hFull,hTube⟩,hDP,hDQ⟩
end Papers.GeneralFunctional.PopulationModelRestriction
