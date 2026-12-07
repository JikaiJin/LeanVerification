module
public import Papers.GeneralFunctional.AteCubeComponents
@[expose] public section
open MeasureTheory
open scoped BigOperators
namespace Papers.GeneralFunctional.LodCubeComponents

/-- [A finite sum of monomials with distinct finite-index degrees has exactly the supplied coefficient at each such degree](goal). -/
lemma monomial_sum_coeff (N : ℕ) (a : Fin N → ℝ) (j : Fin N) :
    (∑ k : Fin N, Polynomial.monomial k.val (a k)).coeff j.val = a j := by
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj]
  simp

/-- With [nonvanishing of `a`](hyp:ha), [A nonzero finite coefficient vector defines a nonzero polynomial through its monomial sum](goal). -/
lemma monomial_sum_ne_zero (N : ℕ) (a : Fin N → ℝ) (ha : a ≠ 0) :
    (∑ k : Fin N, Polynomial.monomial k.val (a k)) ≠ 0 := by
  intro h
  apply ha
  funext j
  have hC := congrArg (fun p : Polynomial ℝ => p.coeff j.val) h
  simpa only [monomial_sum_coeff,Polynomial.coeff_zero,Pi.zero_apply] using hC

/-- Assume [nonvanishing or inequality `p ≠ 0`](hyp:hp). Then [Every nonzero polynomial in one coordinate has a null zero set under the actual cube reference measure](goal).

The conclusion in notation is `(ateCubeReference K) {x | Polynomial.eval (↑x i) p = 0} = 0`. -/
lemma reference_polynomial_zero (K : ℕ) (i : Fin K) (p : Polynomial ℝ) (hp : p ≠ 0) :
    ateCubeReference K {x | p.eval (x.val i)=0}=0 := by
  let := AteCubeComponents.reference_probability K
  let PX : ProbabilityMeasure (AteCube K) := ⟨ateCubeReference K,by infer_instance⟩
  exact AteCubeComponents.polynomial_coordinate_zero K PX rfl i p hp

/-- Assume [the numerical bounds `1 ≤ K`](hyp:hK). Then [For every positive cube dimension and every finite order, bounded coordinate monomials satisfy the original strict null-zero-set nondegeneracy definition](goal).

In notation: `Definitions.Nondegenerate (ateCubeReference K) N`. -/
lemma reference_nondegenerate (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    Definitions.Nondegenerate (ateCubeReference K) N := by
  classical
  let i : Fin K := ⟨0,hK⟩
  let f : Fin N → AteCube K → ℝ := fun j x => (x.val i)^j.val
  refine ⟨f,?_,?_⟩
  · intro j
    refine ⟨((measurable_pi_apply i).comp measurable_subtype_coe).pow_const j.val,1,?_⟩
    intro x
    change |(x.val i)^j.val| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (x.property i).1 _)]
    exact pow_le_one₀ (x.property i).1 (x.property i).2
  · intro a ha
    let p : Polynomial ℝ := ∑ j : Fin N, Polynomial.monomial j.val (a j)
    have hp : p ≠ 0 := monomial_sum_ne_zero N a ha
    have hEval (x : AteCube K) : p.eval (x.val i)=∑ j : Fin N,a j*f j x := by
      simp [p,f,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    have hSet : {x : AteCube K | ∑ j : Fin N,a j*f j x=0}=
        {x : AteCube K | p.eval (x.val i)=0} := by
      ext x
      change (∑ j : Fin N,a j*f j x=0) ↔ p.eval (x.val i)=0
      rw [hEval x]
    rw [hSet]
    exact reference_polynomial_zero K i p hp

/-- Assume [`1` is at most `K`](hyp:hK). Then [The actual cube reference measure satisfies the original fixed-order slicing nondegeneracy whenever the original cube dimension is at least one](goal). -/
lemma reference_cond_space_nontrivial (K : ℕ) (hK : 1 ≤ K) :
    Assumptions.CondSpaceNontrivial (ateCubeReference K) := by
  exact reference_nondegenerate K hK _

end Papers.GeneralFunctional.LodCubeComponents
