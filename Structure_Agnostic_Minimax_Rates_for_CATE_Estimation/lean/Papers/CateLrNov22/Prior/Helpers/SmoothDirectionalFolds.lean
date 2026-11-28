module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

/-! Real coordinate Schwartz characterization, adapted from preserved native proofs. -/

@[expose] public section

open scoped ContDiff
noncomputable section
namespace Papers.CateLrNov22.Prior.SmoothDirectionalFolds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For [a direction v](hyp:v) and [a real-valued function f on a real normed
space](hyp:f), the [directional derivative of f along v](goal) evaluates its real
Fréchet derivative at each point in direction v. -/
def directional (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v

/-- For [an ordered list of directions L](hyp:L) and [a real-valued function
f](hyp:f), the [successive directional derivative](goal) applies the directions
from the end of L to its beginning, starting with f. -/
def fold (L : List E) (f : E → ℝ) : E → ℝ := L.foldr directional f

/-- If [f is infinitely differentiable over the reals](hyp:hf), then [its
directional derivative along any fixed direction v is infinitely differentiable](goal). -/
lemma directional_smooth (v : E) (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (directional v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- If [f is infinitely differentiable over the reals](hyp:hf), then [successive
directional differentiation along any finite list L preserves infinite
differentiability](goal). -/
lemma fold_smooth (L : List E) (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fold L f) := by
  induction L with
  | nil => exact hf
  | cons v L ih => exact directional_smooth v _ ih

/-- If [f is infinitely differentiable over the reals](hyp:hf), then [taking
its directional derivative along w and then along v at x equals its second
Fréchet derivative at x applied first to v and then to w](goal). -/
lemma directional_twice (v w : E) (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : E) :
    directional v (directional w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (by simp) : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f)).differentiable (by simp)).differentiableAt
  change fderiv ℝ (fun y => fderiv ℝ f y w) x v = _
  rw [fderiv_clm_apply (u := fun _ : E => w) hD (differentiableAt_const w)]
  simp

/-- If [f is infinitely differentiable over the reals](hyp:hf), then [taking
directional derivatives along v and w gives the same function in either order](goal). -/
lemma directional_commute (v w : E) (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    directional v (directional w f) = directional w (directional v f) := by
  funext x
  rw [directional_twice v w f hf x, directional_twice w v f hf x]
  exact hf.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top) v w

/-- If [f is infinitely differentiable over the reals](hyp:hf) and [L and M
contain the same directions with the same multiplicities](hyp:h), then
[successive directional differentiation along L and along M gives the same function](goal). -/
lemma fold_perm (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {L M : List E} (h : L.Perm M) : fold L f = fold M f := by
  induction h with
  | nil => rfl
  | cons v h ih =>
    change directional v (fold _ f) = directional v (fold _ f)
    rw [ih]
  | swap v w L =>
    exact directional_commute w v _ (fold_smooth L f hf)
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- If [f is infinitely differentiable over the reals](hyp:hf), then [its n-th
Fréchet derivative at x evaluated on the ordered directions v equals successive
directional differentiation along that list, evaluated at x](goal). -/
lemma iterated_apply_fold (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ)
    (v : Fin n → E) (x : E) :
    iteratedFDeriv ℝ n f x v = fold (List.ofFn v) f x := by
  induction n generalizing x with
  | zero => simp [fold]
  | succ n ih =>
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.differentiable_iteratedFDeriv (by
        exact_mod_cast ENat.natCast_lt_top n)).differentiableAt
    rw [hD.iteratedFDeriv_succ_apply_left']
    have he : (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) =
        fold (List.ofFn (Fin.tail v)) f := funext (fun y => ih (Fin.tail v) y)
    rw [he]
    simp only [List.ofFn_succ, fold, List.foldr_cons, directional]
    rfl

end Papers.CateLrNov22.Prior.SmoothDirectionalFolds
