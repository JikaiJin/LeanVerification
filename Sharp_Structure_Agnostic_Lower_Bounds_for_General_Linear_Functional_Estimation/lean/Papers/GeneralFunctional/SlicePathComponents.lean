module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Affine density presentations and modulation

These identities apply to literal density sections. Connecting the selected
slice-map outputs to the statistical nuisance classes is a separate model
condition; equality of probability laws alone supplies no pointwise identity.
-/

public section
namespace Papers.GeneralFunctional.SlicePathComponents
variable {Z X Y E : Type*}

/-- [The literal modulated affine section equals the original affine section at the rescaled parameter inside any fixed section map](goal). At a fixed slicing point, the new parameter is s times psi at that point. The output map can be arbitrary; this is an equality of its identical raw function inputs. -/
lemma affine_modulation (Γ : Z → (X → ℝ) → E)
    (p g : Z → X → ℝ) (ψ : Z → ℝ) (s : ℝ) (z : Z) :
    Γ z (fun x => p z x + s * (ψ z * g z x)) =
      Γ z (fun x => p z x + (s * ψ z) * g z x) := by
  simp only [mul_assoc]

/-- [Both literal affine section inputs of any fixed coupled map use the same rescaled parameter s times psi](goal). The identity concerns the training and target raw sections at one fixed slicing point and uses only associativity of real multiplication. -/
lemma coupled_affine_modulation (Γ : Z → (X → ℝ) → (Y → ℝ) → E)
    (p g : Z → X → ℝ) (q k : Z → Y → ℝ) (ψ : Z → ℝ) (s : ℝ) (z : Z) :
    Γ z (fun x => p z x + s * (ψ z * g z x))
      (fun y => q z y + s * (ψ z * k z y)) =
      Γ z (fun x => p z x + (s * ψ z) * g z x)
        (fun y => q z y + (s * ψ z) * k z y) := by
  simp only [mul_assoc]

/-- Given [a scalar derivative at zero](hyp:hf), [rescaling the argument by c multiplies that derivative by c at zero](goal). The conclusion includes zero and negative rescaling factors. -/
lemma hasDerivAt_rescaled (f : ℝ → ℝ) (f' c : ℝ)
    (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun s : ℝ => f (s * c)) (c * f') 0 := by
  have hi : HasDerivAt (fun s : ℝ => s * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have ho : HasDerivAt f f' ((0 : ℝ) * c) := by simpa using hf
  simpa only [smul_eq_mul, Function.comp_def] using ho.scomp 0 hi

/-- For [a positive uniform bound C](hyp:hC), [a scalar modulation bounded in absolute value by C](hyp:hc), and [a time bounded by r divided by C](hyp:hs), [the rescaled time has absolute value at most r](goal). This also covers a zero modulation value. -/
lemma rescaled_parameter_bound (s c r C : ℝ) (hC : 0 < C)
    (hc : |c| ≤ C) (hs : |s| ≤ r / C) : |s * c| ≤ r := by
  calc
    |s * c| = |s| * |c| := abs_mul _ _
    _ ≤ |s| * C := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ ≤ r := (le_div_iff₀ hC).mp hs

end Papers.GeneralFunctional.SlicePathComponents
