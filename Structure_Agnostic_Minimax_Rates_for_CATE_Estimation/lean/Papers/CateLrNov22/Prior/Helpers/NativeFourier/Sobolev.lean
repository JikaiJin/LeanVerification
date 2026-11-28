module
public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
@[expose] public section
namespace Papers.CateLrNov22.Prior.NativeFourier
open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section
/-- For [a complex-valued function f](hyp:f) and [an angular frequency ξ](hyp:ξ),
the [angular-frequency Fourier transform](goal) is the ordinary Fourier transform
of f evaluated at ξ divided by two pi. -/
def angularFourier {d : ℕ} (f : Euclid d → ℂ) (ξ : Euclid d) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • ξ)

/-- For [a real square-integrable function class f](hyp:f), its
[complexification](goal) is the same function class with values embedded in the complex numbers. -/
def complexifyL2 {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Euclid d))) :
    Lp ℂ 2 (volume : Measure (Euclid d)) := Complex.ofRealCLM.compLp f

/-- For [a real order s](hyp:s) and [a real square-integrable function class f](hyp:f),
the [squared Bessel norm](goal) is the possibly infinite integral of the squared
modulus of its complex Fourier transform at angular frequency ξ, weighted by
$(1+\|ξ\|^2)^s$, with respect to Lebesgue measure in ξ. -/
def besselNormSq {d : ℕ} (s : ℝ) (f : Lp ℝ 2 (volume : Measure (Euclid d))) : ℝ≥0∞ :=
  ∫⁻ ξ : Euclid d, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
    ‖(𝓕 (complexifyL2 f)) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2

/-- In [dimension d](hyp:d), the [whole-space Sobolev class](goal) of [order s](hyp:s) consists of real square-integrable function classes with finite squared Bessel norm. -/
def wholeSobolev (d : ℕ) (s : ℝ) : Set (Lp ℝ 2 (volume : Measure (Euclid d))) :=
  {f | besselNormSq s f < ⊤}

/-- For [order s](hyp:s) and [a real square-integrable class f](hyp:f) [belonging to the whole-space Sobolev class of that order](hyp:_hf), its [Sobolev norm](goal) is the square root of its finite squared Bessel norm. -/
def wholeSobolevNorm {d : ℕ} (s : ℝ) (f : Lp ℝ 2 (volume : Measure (Euclid d)))
    (_hf : f ∈ wholeSobolev d s) : ℝ := Real.sqrt (besselNormSq s f).toReal

/-- In [dimension d](hyp:d), for [Sobolev order s](hyp:s)
[greater than half the dimension](hyp:_hs), a [continuous Sobolev representative](goal)
consists of a continuous real function and a square-integrable function class of
order s that agree almost everywhere with respect to Lebesgue measure. -/
structure ContinuousSobolevRepresentative (d : ℕ) (s : ℝ) (_hs : (d : ℝ) / 2 < s) where
  toContinuousMap : C(Euclid d, ℝ)
  lp : Lp ℝ 2 (volume : Measure (Euclid d))
  mem_wholeSobolev : lp ∈ wholeSobolev d s
  ae_eq : (toContinuousMap : Euclid d → ℝ) =ᵐ[volume] (lp : Euclid d → ℝ)

/-- For [a continuous representative F of a whole-space Sobolev class](hyp:F), [its Sobolev norm](goal) is the square root of the squared Bessel norm of its underlying square-integrable class, where [the order exceeds half the dimension](hyp:hs). -/
def ContinuousSobolevRepresentative.norm {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F : ContinuousSobolevRepresentative d s hs) : ℝ :=
  Real.sqrt (besselNormSq s F.lp).toReal

/-- When [the Sobolev order exceeds half the dimension](hyp:hs), every continuous Sobolev representative [is square-integrable with respect to ambient Lebesgue measure](goal). -/
lemma ContinuousSobolevRepresentative.memLp {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F : ContinuousSobolevRepresentative d s hs) :
    MemLp (F.toContinuousMap : Euclid d → ℝ) 2 (volume : Measure (Euclid d)) :=
  (Lp.memLp F.lp).ae_eq F.ae_eq.symm

/-- When [the Sobolev order exceeds half the dimension](hyp:hs), if [two continuous Sobolev representatives have the same square-integrable class](hyp:h), then [their continuous functions agree everywhere](goal). -/
lemma ContinuousSobolevRepresentative.continuousMap_eq_of_lp_eq
    {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F G : ContinuousSobolevRepresentative d s hs) (h : F.lp = G.lp) :
    F.toContinuousMap = G.toContinuousMap := by
  apply DFunLike.coe_injective
  apply Measure.eq_of_ae_eq (μ := (volume : Measure (Euclid d))) _
    F.toContinuousMap.continuous G.toContinuousMap.continuous
  exact F.ae_eq.trans (by simpa only [h] using G.ae_eq.symm)

/-- When [the Sobolev order exceeds half the dimension](hyp:hs), if [two continuous Sobolev representatives agree as continuous functions](hyp:h), then [their underlying square-integrable classes are equal](goal). -/
lemma ContinuousSobolevRepresentative.lp_eq_of_continuousMap_eq
    {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F G : ContinuousSobolevRepresentative d s hs)
    (h : F.toContinuousMap = G.toContinuousMap) : F.lp = G.lp := by
  apply Lp.ext
  exact F.ae_eq.symm.trans (by simpa only [h] using G.ae_eq)

/-- When [the Sobolev order exceeds half the dimension](hyp:hs), if [two continuous Sobolev representatives agree as continuous functions](hyp:h), then [their Sobolev norms are equal](goal). -/
lemma ContinuousSobolevRepresentative.norm_eq_of_continuousMap_eq
    {d : ℕ} {s : ℝ} {hs : (d : ℝ) / 2 < s}
    (F G : ContinuousSobolevRepresentative d s hs)
    (h : F.toContinuousMap = G.toContinuousMap) : F.norm = G.norm := by
  simp only [ContinuousSobolevRepresentative.norm,
    F.lp_eq_of_continuousMap_eq G h]


end
end Papers.CateLrNov22.Prior.NativeFourier
