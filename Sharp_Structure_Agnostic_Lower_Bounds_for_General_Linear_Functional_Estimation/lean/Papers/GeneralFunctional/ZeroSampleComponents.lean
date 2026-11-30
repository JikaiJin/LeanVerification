module
public import Papers.GeneralFunctional.Helpers.TestingModel

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.ZeroSampleComponents
variable {S m : ℕ} {Ω : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ω s)] [∀ j, MeasurableSpace (Λ j)]

/-- [Independent empty samples have the same experiment measure under either family of population laws](goal). For the fixed population spaces, use [the two measure families](hyp:P,Q). Every sample count is zero. -/
lemma independentSamples_zero_eq (P Q : ∀ s, Measure (Ω s)) :
    independentSamples (fun _ => 0) P = independentSamples (fun _ => 0) Q := by
  unfold independentSamples
  congr 1
  funext s
  rw [Measure.pi_of_empty, Measure.pi_of_empty]

/-- [The shared-parameter mixture experiment equals the baseline when every sample count is zero](goal). For the fixed population and coordinate spaces, use [the baseline probability laws](hyp:P), [the alternative law family](hyp:Q), and [the coordinate probability priors](hyp:π). -/
lemma hypercube_mixture_zero_eq
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (π : ∀ j, ProbabilityMeasure (Λ j)) :
    (Definitions.HypercubeJointLaws P Q π (fun _ => 0)).2.2 =
      (Definitions.HypercubeJointLaws P Q π (fun _ => 0)).1 := by
  change (Measure.pi (fun j => (π j : Measure (Λ j)))).bind
    (fun a => independentSamples (fun _ => 0) (fun s => (Q a s : Measure (Ω s)))) =
    independentSamples (fun _ => 0) (fun s => (P s : Measure (Ω s)))
  have h : (fun a => independentSamples (fun _ => 0) (fun s => (Q a s : Measure (Ω s)))) =
      (fun _ => independentSamples (fun _ => 0) (fun s => (P s : Measure (Ω s)))) := by
    funext a
    exact independentSamples_zero_eq _ _
  rw [h, Measure.bind_const]
  simp

/-- [The actual unhalved squared Hellinger discrepancy is zero when all sample counts are zero](goal). Use [the baseline probability laws](hyp:P), [the parameterized alternatives](hyp:Q), and [arbitrary coordinate probability priors](hyp:π) on the fixed spaces. No finite-divergence restriction is needed. -/
lemma hypercube_hellinger_zero
    (P : ∀ s, ProbabilityMeasure (Ω s))
    (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ω s))
    (π : ∀ j, ProbabilityMeasure (Λ j)) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      (Definitions.HypercubeJointLaws P Q π (fun _ => 0)).1
      (Definitions.HypercubeJointLaws P Q π (fun _ => 0)).2.2 = 0 := by
  rw [hypercube_mixture_zero_eq]
  simp [Causalean.Stat.Minimax.hellingerSqMeasure, Causalean.Stat.hellingerSqDensity]

/-- [The occupancy inequality forces finite cell divergence when sample count and cell mass are positive](goal). Use [the positive sample count](hyp:n,hn), [the positive cell mass bound](hyp:p,hp), [the real occupancy budget](hyp:A), [the extended divergence bound](hyp:b), and [the occupancy inequality](hyp:hocc). -/
lemma divergence_ne_top_of_positive_occupancy
    (n : ℕ) (hn : 0 < n) (p A : ℝ) (hp : 0 < p) (b : ℝ≥0∞)
    (hocc : Assumptions.HypercubeOccupancy n p b A) : b ≠ ∞ := by
  intro htop
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have h := hocc.2
  simp [htop, hn0, hp0] at h

end Papers.GeneralFunctional.ZeroSampleComponents
