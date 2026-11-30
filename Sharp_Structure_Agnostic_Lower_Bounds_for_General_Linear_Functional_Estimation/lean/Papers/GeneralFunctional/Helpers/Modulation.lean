module

public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Papers.GeneralFunctional.SlicePathComponents
public import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Modulation of selected raw-density versions

These identities use literal affine presentations at every covariate. The
separate presentation bridge gives statistical class agreement almost
everywhere. No pointwise identification of different law densities is used.
-/

public section

open MeasureTheory

namespace Papers.GeneralFunctional

variable {Z₁ Z₂ W : Type*}

/-- For a [regression slice map](hyp:valueγ), [base](hyp:p) and [direction](hyp:g) raw densities, a [first-coordinate multiplier](hyp:ψ), a [time](hyp:s), and a [covariate pair](hyp:z), [the selected regression on the modulated raw path equals its value on the original raw path at time s × ψ(z₁)](goal). This is an identity of the same literal sections at that covariate, requiring no statistical law or measurability premise. -/
lemma modulated_gamma_path_eq
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (p g : (Z₁ × Z₂) × W → ℝ) (ψ : Z₁ → ℝ) (s : ℝ) (z : Z₁ × Z₂) :
    Definitions.selectedGamma valueγ
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s) z =
    Definitions.selectedGamma valueγ
      (Definitions.affineDensity p g (s * ψ z.1)) z := by
  exact congrArg (fun f : Z₂ → ℝ => f z.2)
    (SlicePathComponents.affine_modulation valueγ
      (fun z₁ zw => p ((z₁, zw.1), zw.2))
      (fun z₁ zw => g ((z₁, zw.1), zw.2)) ψ s z.1)

/-- For an [auxiliary slice map](hyp:valueα), [base training](hyp:p), [training direction](hyp:g), [base target](hyp:q), and [target direction](hyp:k) raw functions, fix a [first-coordinate multiplier](hyp:ψ), a [time](hyp:s), and a [covariate pair](hyp:z). [The selected auxiliary value with both directions modulated equals its original-path value with both times rescaled by s × ψ(z₁)](goal). The formula also includes a zero multiplier or time. -/
lemma modulated_alpha_path_eq
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p g : (Z₁ × Z₂) × W → ℝ) (q k : Z₁ × Z₂ → ℝ)
    (ψ : Z₁ → ℝ) (s : ℝ) (z : Z₁ × Z₂) :
    Definitions.selectedAlpha valueα
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s)
      (Definitions.affineDensity q (fun x => ψ x.1 * k x) s) z =
    Definitions.selectedAlpha valueα
      (Definitions.affineDensity p g (s * ψ z.1))
      (Definitions.affineDensity q k (s * ψ z.1)) z := by
  exact congrArg (fun f : Z₂ → ℝ => f z.2)
    (SlicePathComponents.coupled_affine_modulation valueα
      (fun z₁ zw => p ((z₁, zw.1), zw.2))
      (fun z₁ zw => g ((z₁, zw.1), zw.2))
      (fun z₁ z₂ => q (z₁, z₂)) (fun z₁ z₂ => k (z₁, z₂)) ψ s z.1)

/-- For a [regression slice map](hyp:valueγ), [base](hyp:p) and [direction](hyp:g) raw densities, a [multiplier](hyp:ψ), a [covariate pair](hyp:z), and a [scalar derivative value](hyp:d), assume [the original selected scalar path has derivative d at zero](hyp:hd). [The modulated selected scalar path has derivative ψ(z₁) × d at zero](goal). The derivative concerns those literal raw versions; statistical class agreement is a separate bridge. -/
lemma modulated_gamma_hasDerivAt
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (p g : (Z₁ × Z₂) × W → ℝ) (ψ : Z₁ → ℝ) (z : Z₁ × Z₂) (d : ℝ)
    (hd : HasDerivAt (fun t =>
      Definitions.selectedGamma valueγ (Definitions.affineDensity p g t) z) d 0) :
    HasDerivAt (fun s => Definitions.selectedGamma valueγ
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s) z) (ψ z.1 * d) 0 := by
  have heq : (fun s => Definitions.selectedGamma valueγ
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s) z) =
      (fun s => Definitions.selectedGamma valueγ
        (Definitions.affineDensity p g (s * ψ z.1)) z) :=
    funext fun s => modulated_gamma_path_eq valueγ p g ψ s z
  rw [heq]
  exact SlicePathComponents.hasDerivAt_rescaled _ d (ψ z.1) hd

/-- For an [auxiliary slice map](hyp:valueα), [base training](hyp:p), [training direction](hyp:g), [base target](hyp:q), and [target direction](hyp:k) raw functions, fix a [multiplier](hyp:ψ), a [covariate pair](hyp:z), and a [derivative value](hyp:d). If [the coupled original scalar path has derivative d at zero](hyp:hd), [the jointly modulated scalar path has derivative ψ(z₁) × d at zero](goal). Both raw density coordinates use the same parameter and multiplier. -/
lemma modulated_alpha_hasDerivAt
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (p g : (Z₁ × Z₂) × W → ℝ) (q k : Z₁ × Z₂ → ℝ)
    (ψ : Z₁ → ℝ) (z : Z₁ × Z₂) (d : ℝ)
    (hd : HasDerivAt (fun t => Definitions.selectedAlpha valueα
      (Definitions.affineDensity p g t) (Definitions.affineDensity q k t) z) d 0) :
    HasDerivAt (fun s => Definitions.selectedAlpha valueα
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s)
      (Definitions.affineDensity q (fun x => ψ x.1 * k x) s) z) (ψ z.1 * d) 0 := by
  have heq : (fun s => Definitions.selectedAlpha valueα
      (Definitions.affineDensity p (fun o => ψ o.1.1 * g o) s)
      (Definitions.affineDensity q (fun x => ψ x.1 * k x) s) z) =
      (fun s => Definitions.selectedAlpha valueα
        (Definitions.affineDensity p g (s * ψ z.1))
        (Definitions.affineDensity q k (s * ψ z.1)) z) :=
    funext fun s => modulated_alpha_path_eq valueα p g q k ψ s z
  rw [heq]
  exact SlicePathComponents.hasDerivAt_rescaled _ d (ψ z.1) hd

/-- For any [real two-parameter function](hyp:f) and a [real scale](hyp:c), [the nested scalar derivative at zero after scaling both coordinates by c equals c² times the original nested derivative](goal). This identity uses the total scalar derivative operator and includes c equal to zero. Actual differentiability and feasible-path conditions in applications are separate hypotheses. -/
lemma mixed_deriv_rescaled (f : ℝ → ℝ → ℝ) (c : ℝ) :
    deriv (fun s => deriv (fun t => f (s * c) (t * c)) 0) 0 =
      c ^ 2 * deriv (fun s => deriv (f s) 0) 0 := by
  have inner (s : ℝ) : deriv (fun t => f (s * c) (t * c)) 0 =
      c * deriv (f (s * c)) 0 := by
    simpa only [mul_comm, mul_zero, smul_eq_mul] using
      deriv_comp_mul_left c (f (s * c)) 0
  simp_rw [inner]
  rw [deriv_const_mul_field]
  have outer : deriv (fun s => deriv (f (s * c)) 0) 0 =
      c * deriv (fun s => deriv (f s) 0) 0 := by
    simpa only [mul_comm, mul_zero, smul_eq_mul] using
      deriv_comp_mul_left c (fun s => deriv (f s) 0) 0
  rw [outer]
  simp only [pow_two, mul_assoc]

end Papers.GeneralFunctional
