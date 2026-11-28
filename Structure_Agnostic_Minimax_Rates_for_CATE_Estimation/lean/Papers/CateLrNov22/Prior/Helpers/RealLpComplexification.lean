module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Real-to-complex L2 transport used by the periodic real Fourier basis. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Papers.CateLrNov22.Prior.RealLpComplexification

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- For [the measure μ](hyp:μ), [complexification](goal) is the continuous
real-linear map that regards each real square-integrable function as complex-valued. -/
def complexify : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

/-- For [the measure μ](hyp:μ), [conjugation](goal) is the continuous real-linear
map that takes the complex conjugate of a square-integrable function. -/
def conjugate : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ

/-- [Complexifying a real square-integrable function agrees almost everywhere
with embedding its values in the complex numbers](goal). -/
lemma complexify_ae (f : Lp ℝ 2 μ) :
    (complexify μ f : α → ℂ) =ᵐ[μ] (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLp f

/-- [Conjugating a complex square-integrable function agrees almost everywhere
with conjugating its values pointwise](goal). -/
lemma conjugate_ae (f : Lp ℂ 2 μ) :
    (conjugate μ f : α → ℂ) =ᵐ[μ] (fun x => conj (f x)) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f

/-- [Taking the real part after complexifying a real square-integrable function
recovers the original function](goal). -/
lemma re_complexify (f : Lp ℝ 2 μ) :
    Complex.reCLM.compLp (complexify μ f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (complexify μ f), complexify_ae μ f]
    with x hr hc
  rw [hr, hc]
  rfl

/-- [Two real square-integrable functions with equal complexifications are equal](goal). -/
lemma complexify_injective : Function.Injective (complexify μ) := by
  intro f g h
  have he := congrArg (fun v => Complex.reCLM.compLp v) h
  simpa only [re_complexify] using he

/-- [The complex inner product of two complexified real square-integrable
functions equals their real inner product embedded in the complex numbers](goal). -/
lemma complexify_inner (f g : Lp ℝ 2 μ) :
    ⟪complexify μ f, complexify μ g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [complexify_ae μ f, complexify_ae μ g] with x hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply]

/-- [The complexification of a function's real part is half the sum of the
function and its complex conjugate](goal). -/
lemma complexify_re_eq_half (f : Lp ℂ 2 μ) :
    complexify μ (Complex.reCLM.compLp f) = (1 / 2 : ℂ) • (f + conjugate μ f) := by
  apply Lp.ext
  filter_upwards [complexify_ae μ (Complex.reCLM.compLp f),
    Complex.reCLM.coeFn_compLp f,
    Lp.coeFn_smul (1 / 2 : ℂ) (f + conjugate μ f),
    Lp.coeFn_add f (conjugate μ f), conjugate_ae μ f] with x hc hr hs ha hj
  rw [hc, hr, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha]
  simp only [Pi.add_apply]
  rw [hj]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- [The complexification of a function's imaginary part is −i/2 times the
difference between the function and its complex conjugate](goal). -/
lemma complexify_im_eq_half (f : Lp ℂ 2 μ) :
    complexify μ (Complex.imCLM.compLp f) = (-Complex.I / 2 : ℂ) • (f - conjugate μ f) := by
  apply Lp.ext
  filter_upwards [complexify_ae μ (Complex.imCLM.compLp f),
    Complex.imCLM.coeFn_compLp f,
    Lp.coeFn_smul (-Complex.I / 2 : ℂ) (f - conjugate μ f),
    Lp.coeFn_sub f (conjugate μ f), conjugate_ae μ f] with x hc hi hs ha hj
  rw [hc, hi, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ha]
  simp only [Pi.sub_apply]
  rw [hj]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end Papers.CateLrNov22.Prior.RealLpComplexification
