module
public import Papers.GeneralFunctional.ExtendedHellingerComponents

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.DensityTransportComponents
variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]

/-- With [the function `M` with input and output type `A → ENNReal`](hyp:M); [measurability of `M`](hyp:hM); [the equality `∫⁻ (x : A), M x ∂↑P = 1`](hyp:hmass), [The exact identity `Causalean.Stat.Minimax.hellingerSqMeasure (↑P) ((↑P).withDensity M) = ∫ (x : A), (1 - √(M x).toReal) ^ 2 ∂↑P` holds](goal). -/
lemma normalized_density_hellinger_eq (P : ProbabilityMeasure A)
    (M : A → ℝ≥0∞) (hM : Measurable M)
    (hmass : (∫⁻ x, M x ∂(P : Measure A)) = 1) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure A)
      ((P : Measure A).withDensity M) =
      ∫ x, (1 - Real.sqrt ((M x).toReal)) ^ 2 ∂(P : Measure A) := by
  have hf : (∫⁻ x, M x ∂(P : Measure A)) ≠ ∞ := by rw [hmass]; simp
  have hAE := ae_lt_top hM hf
  have heq : (fun x => ENNReal.ofReal ((M x).toReal)) =ᵐ[(P : Measure A)] M := by
    filter_upwards [hAE] with x hx
    exact ENNReal.ofReal_toReal (ne_of_lt hx)
  have hprob : IsProbabilityMeasure ((P : Measure A).withDensity M) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ]
    simpa only [Measure.restrict_univ] using hmass
  let Q : ProbabilityMeasure A := ⟨(P : Measure A).withDensity M, hprob⟩
  have hQ : (Q : Measure A) = (P : Measure A).withDensity
      (fun x => ENNReal.ofReal ((M x).toReal)) := withDensity_congr_ae heq.symm
  have h := HellingerDensityBridge.hellinger_measure_eq_likelihood_density P Q
    (fun x => (M x).toReal) hM.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) hQ
  calc
    _ = Causalean.Stat.hellingerSqDensity (P : Measure A) (fun _ => 1)
        (fun x => (M x).toReal) := h
    _ = _ := by simp only [Causalean.Stat.hellingerSqDensity, Real.sqrt_one]

/-- Assume [measure preservation expressed by `MeasurePreserving e (P : Measure A) (Q : Measure C)`](hyp:he), and [the quantitative bound `C → ℝ≥0∞`](hyp:M), and [measurability of `M`](hyp:hM), and [the identity `(∫⁻ x, M (e x) ∂(P : Measure A)) = 1`](hyp:hsource), and [the identity `(∫⁻ y, M y ∂(Q : Measure C)) = 1`](hyp:htarget). Then [Transport by the measure-preserving map preserves the Hellinger square of the base law and the displayed density-tilted law](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure (↑P) ((↑P).withDensity fun x => M (e x)) = Causalean.Stat.Minimax.hellingerSqMeasure (↑Q) ((↑Q).withDensity M)`. -/
lemma hellinger_withDensity_transport
    (P : ProbabilityMeasure A) (Q : ProbabilityMeasure C) (e : A → C)
    (he : MeasurePreserving e (P : Measure A) (Q : Measure C))
    (M : C → ℝ≥0∞) (hM : Measurable M)
    (hsource : (∫⁻ x, M (e x) ∂(P : Measure A)) = 1)
    (htarget : (∫⁻ y, M y ∂(Q : Measure C)) = 1) :
    Causalean.Stat.Minimax.hellingerSqMeasure (P : Measure A)
      ((P : Measure A).withDensity (fun x => M (e x))) =
    Causalean.Stat.Minimax.hellingerSqMeasure (Q : Measure C)
      ((Q : Measure C).withDensity M) := by
  have hMs : Measurable (fun x : A => M (e x)) := hM.comp he.measurable
  rw [normalized_density_hellinger_eq P (fun x => M (e x)) hMs hsource,
    normalized_density_hellinger_eq Q M hM htarget]
  exact CoordinateGramComponents.integral_comp_of_measurePreserving he
    (fun y => (1 - Real.sqrt ((M y).toReal)) ^ 2)
    ((measurable_const.sub hM.ennreal_toReal.sqrt).pow_const 2)

end Papers.GeneralFunctional.DensityTransportComponents
