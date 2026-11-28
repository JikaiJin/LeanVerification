module
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Causalean.Mathlib.MeasureTheory.UnitInterval.OpenPos

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
/-- The [unit cube](goal) in [dimension d](hyp:d) consists of vectors whose coordinates lie in the closed unit interval. -/
abbrev Cube (d : ℕ) := Fin d → unitInterval
/-- The [Euclidean space](goal) in [dimension d](hyp:d) is the real coordinate space with its Euclidean norm. -/
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- In [dimension d](hyp:d), the [measurable sets of Euclidean space](goal) are its Borel sets. -/
instance (d : ℕ) : MeasurableSpace (Euclid d) := borel _
/-- For [dimension d](hyp:d) and [a point x in the unit cube](hyp:x), the [Euclidean representation of x](goal) has the same real coordinates. -/
def cubeEuclid (d : ℕ) (x : Cube d) : Euclid d := WithLp.toLp 2 (fun j => (x j : ℝ))
/-- For [a covariate space X](hyp:X), an [observation](goal) consists of a covariate, a binary treatment indicator, and a real outcome. -/
abbrev Observation (X : Type*) := X × Bool × ℝ
/-- For [a covariate space X](hyp:X) and [sample size n](hyp:n), a [sample](goal) is an indexed collection of n observations. -/
abbrev Sample (X : Type*) (n : ℕ) := Fin n → Observation X
/-- Under [a measure μ](hyp:μ), the [real L² space](goal) consists of square-integrable real functions, identified when they agree almost everywhere. -/
abbrev L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ
/-- Under [a measure μ](hyp:μ), the [measurable sets of the real L² space](goal) are its Borel sets for the norm topology. -/
instance {X : Type*} [MeasurableSpace X] (μ : Measure X) : MeasurableSpace (L2 μ) := borel _
/-- [The measurable structure on d-dimensional Euclidean space is its Borel structure](goal). -/
lemma euclid_borel (d : ℕ) : BorelSpace (Euclid d) := by
  exact ⟨rfl⟩
/-- In [dimension d](hyp:d), [Euclidean space has the Borel measurable structure associated with its topology](goal). -/
instance (d : ℕ) : BorelSpace (Euclid d) := euclid_borel d
/-- [The measurable structure on the real L² space under μ is its Borel structure](goal). -/
lemma ell2_borel {X : Type*} [MeasurableSpace X] (μ : Measure X) : BorelSpace (L2 μ) := by
  exact ⟨rfl⟩
/-- Under [a measure μ](hyp:μ), [the real L² space has the Borel measurable structure associated with its norm topology](goal). -/
instance {X : Type*} [MeasurableSpace X] (μ : Measure X) : BorelSpace (L2 μ) := ell2_borel μ
/-- In [dimension d](hyp:d), the [uniform measure on the unit cube](goal) is the product of the uniform laws on the coordinate intervals. -/
def cubeMeasure (d : ℕ) : Measure (Cube d) :=
  Measure.pi (fun _ : Fin d => (volume : Measure unitInterval))
/-- [The uniform measure on the d-dimensional unit cube has total mass one](goal). -/
lemma cubeMeasure_probability (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  unfold cubeMeasure
  infer_instance
/-- In [dimension d](hyp:d), [the uniform cube measure is a probability measure](goal). -/
instance (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := cubeMeasure_probability d
/-- [Every nonempty open subset of the d-dimensional unit cube has positive uniform measure](goal). -/
lemma cubeMeasure_fullSupport (d : ℕ) : (cubeMeasure d).IsOpenPosMeasure := by
  unfold cubeMeasure
  infer_instance
/-- In [dimension d](hyp:d), [the uniform cube measure assigns positive mass to every nonempty open subset](goal). -/
instance (d : ℕ) : (cubeMeasure d).IsOpenPosMeasure := cubeMeasure_fullSupport d
/-- For [a measure μ](hyp:μ), [an exponent r](hyp:r), and [a normed-space-valued function f](hyp:f), the [population norm](goal) is the real conversion of the extended Lʳ seminorm; an infinite seminorm converts to zero. -/
def populationNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (r : ℝ≥0∞) (f : X → E) : ℝ := (eLpNorm f r μ).toReal
/-- Given [a one-observation measure μ](hyp:μ) and [sample size n](hyp:n), the [sample law](goal) is the product measure for n independent draws with common measure μ. -/
def sampleLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :
    Measure (Fin n → X) := Measure.pi (fun _ => μ)
end
end Papers.CateLrNov22.Prior
