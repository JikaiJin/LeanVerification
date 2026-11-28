module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.UniformSpace.Defs

/-!
# Independent identically distributed observations and the product law

Independent observations with a common distribution have the canonical finite product
distribution as their joint law. Consequently expectations of measurable statistics and
probabilities of measurable events can be computed on the canonical product sample space,
without imposing additional structure on the observation space.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Toolkit.Foundations.Probability.Independence

/-- If [each observation is measurable](hyp:hX), [the observations are independent](hyp:hIndep),
and [each observation has the same population distribution](hyp:hLaw), then
[the joint observation vector has the corresponding product distribution](goal).
-/
theorem iid_map_eq_pi {Ω 𝒳 ι : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype ι] {μ : Measure Ω} {P : Measure 𝒳} {X : ι → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = P) :
    μ.map (fun ω i => X i ω) = Measure.pi (fun _ : ι => P) := by
  rw [hIndep.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)]
  simp_rw [hLaw]

/-- If [each observation is measurable](hyp:hX), [the observations are independent](hyp:hIndep),
[each observation has the same population distribution](hyp:hLaw), and
[a real statistic is measurable on the canonical sample space](hyp:hT), then
[its expectation for the observations equals its expectation under the product law](goal).

This equality uses the total Bochner integral, so it also holds without an integrability assumption.
-/
theorem integral_iid_eq_integral_pi {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype ι] {μ : Measure Ω} {P : Measure 𝒳}
    {X : ι → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = P) {T : (ι → 𝒳) → ℝ} (hT : Measurable T) :
    (∫ ω, T (fun i => X i ω) ∂μ) = ∫ s, T s ∂Measure.pi (fun _ : ι => P) := by
  rw [← iid_map_eq_pi hX hIndep hLaw]
  exact (integral_map_of_stronglyMeasurable (measurable_pi_lambda _ hX)
    hT.stronglyMeasurable).symm

/-- If [each observation is measurable](hyp:hX), [the observations are independent](hyp:hIndep),
[each observation has the same population distribution](hyp:hLaw), and
[an event is measurable on the canonical sample space](hyp:hA), then
[its real-valued measure for the observations equals its real-valued product measure](goal).
-/
theorem measureReal_iid_preimage_eq_pi {Ω 𝒳 ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [Fintype ι] {μ : Measure Ω} {P : Measure 𝒳}
    {X : ι → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = P) {A : Set (ι → 𝒳)} (hA : MeasurableSet A) :
    μ.real ((fun ω i => X i ω) ⁻¹' A) = (Measure.pi (fun _ : ι => P)).real A := by
  rw [measureReal_def, measureReal_def, ← iid_map_eq_pi hX hIndep hLaw,
    Measure.map_apply (measurable_pi_lambda _ hX) hA]

end Toolkit.Foundations.Probability.Independence
