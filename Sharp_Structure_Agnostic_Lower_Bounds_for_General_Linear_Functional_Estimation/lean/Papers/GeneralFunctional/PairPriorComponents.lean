module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public section
open MeasureTheory MeasureTheory.Measure Set
namespace Papers.GeneralFunctional.PairPriorComponents
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)]

/-- With [the function `π, ρ` with input and output type `(i : ι) → ProbabilityMeasure (E i)`](hyp:π,ρ), [Grouping two independent product-prior draws by coordinate preserves the
measure, including dependent coordinate spaces and an empty index set.
The generating-rectangle argument extends Mathlib's nondependent
measurePreserving_arrowProdEquivProdArrow](goal). -/
theorem coordinate_pair_prior_transport
    (π ρ : ∀ i, ProbabilityMeasure (E i)) :
    MeasurePreserving (fun x : ∀ i, E i × E i =>
      ((fun i => (x i).1), (fun i => (x i).2)))
      (Measure.pi (fun i => (π i : Measure (E i)).prod (ρ i : Measure (E i))))
      ((Measure.pi (fun i => (π i : Measure (E i)))).prod
        (Measure.pi (fun i => (ρ i : Measure (E i))))) := by
  classical
  let μ := fun i => (π i : Measure (E i))
  let ν := fun i => (ρ i : Measure (E i))
  let e : (∀ i, E i × E i) ≃ᵐ ((∀ i, E i) × (∀ i, E i)) :=
    { toFun := fun x => ((fun i => (x i).1), (fun i => (x i).2))
      invFun := fun x i => (x.1 i, x.2 i)
      left_inv := fun x => by funext i; rfl
      right_inv := fun x => by cases x; rfl
      measurable_toFun := (measurable_pi_lambda _ fun i =>
        (measurable_pi_apply i).fst).prodMk
          (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)
      measurable_invFun := measurable_pi_lambda _ fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd) }
  change MeasurePreserving e (Measure.pi (fun i => (μ i).prod (ν i)))
    ((Measure.pi μ).prod (Measure.pi ν))
  refine ⟨e.measurable, ?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    rw [e.map_apply]
    have he : e ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi (fun i => s i ×ˢ t i) := by
      ext x
      simp [e, Set.mem_pi, forall_and]
    rw [he]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

end Papers.GeneralFunctional.PairPriorComponents
