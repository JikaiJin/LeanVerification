module
public import Papers.GeneralFunctional.ParametricRateComponents
public import Papers.GeneralFunctional.T19
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Fin.VecNotation
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.Case1RiskComponents
/-- [Scaling the signed direction is equivalent to scaling path time](goal). -/
lemma signed_path_scale {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (G : SignedMeasure X) (c t : ℝ) :
    signedPathLaw P (c • G) t=signedPathLaw P G (t*c) := by
  classical
  let realize : SignedMeasure X → ProbabilityMeasure X := fun S =>
    if h : ∃ R : ProbabilityMeasure X, (R : Measure X).toSignedMeasure=S then Classical.choose h else P
  change realize ((P : Measure X).toSignedMeasure+t • (c • G))=realize ((P : Measure X).toSignedMeasure+(t*c) • G)
  congr 1
  rw [smul_smul]
/-- [Scaling the two signed directions is equivalent to scaling their two path parameters](goal).

In notation: `signedTwoParameterLaw P (c • G) (d • H) s t = signedTwoParameterLaw P G H (s * c) (t * d)`. -/
lemma signed_two_parameter_scale {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (G H : SignedMeasure X) (c d s t : ℝ) :
    signedTwoParameterLaw P (c • G) (d • H) s t=signedTwoParameterLaw P G H (s*c) (t*d) := by
  simp only [signedTwoParameterLaw,signed_path_scale]
/-- [Scaling the two coordinates multiplies the mixed derivative at zero by the product of their scale factors](goal). -/
lemma mixed_deriv_scaled_coordinates (f : ℝ → ℝ → ℝ) (c d : ℝ) :
    deriv (fun s => deriv (fun t => f (s*c) (t*d)) 0) 0=
      c*d*deriv (fun s => deriv (f s) 0) 0 := by
  have hinner (s : ℝ) : deriv (fun t => f (s*c) (t*d)) 0=d*deriv (f (s*c)) 0 := by
    simpa only [mul_comm,mul_zero,smul_eq_mul] using deriv_comp_mul_left d (f (s*c)) 0
  simp_rw [hinner]
  rw [deriv_const_mul_field]
  have houter : deriv (fun s => deriv (f (s*c)) 0) 0=c*deriv (fun s => deriv (f s) 0) 0 := by
    simpa only [mul_comm,mul_zero,smul_eq_mul] using deriv_comp_mul_left c (fun s => deriv (f s) 0) 0
  rw [houter]
  ring
/-- [The exact identity `targetSecondRaw μ₁ μ₂ μW P Q χ (scaleRaw c d) (scaleRaw h e) = c * h * targetSecondRaw μ₁ μ₂ μW P Q χ d e` holds](goal). -/
lemma target_mixed_scale {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (c h : ℝ) :
    targetSecondRaw μ₁ μ₂ μW P Q χ (scaleRaw c d) (scaleRaw h e)=c*h*targetSecondRaw μ₁ μ₂ μW P Q χ d e := by
  unfold targetSecondRaw Definitions.MixedSecondDerivativeNotation
  rw [show ((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw c d).1=c • (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) from
    Case1FeasibilityComponents.density_scale _ _ _,
    show (μ₁.prod μ₂).withDensityᵥ (scaleRaw c d).2=c • ((μ₁.prod μ₂).withDensityᵥ d.2) from
    Case1FeasibilityComponents.density_scale _ _ _,
    show ((μ₁.prod μ₂).prod μW).withDensityᵥ (scaleRaw h e).1=h • (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) from
    Case1FeasibilityComponents.density_scale _ _ _,
    show (μ₁.prod μ₂).withDensityᵥ (scaleRaw h e).2=h • ((μ₁.prod μ₂).withDensityᵥ e.2) from
    Case1FeasibilityComponents.density_scale _ _ _]
  simp_rw [signed_two_parameter_scale]
  let f : ℝ → ℝ → ℝ := fun s t => χ
    (signedTwoParameterLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t)
    (signedTwoParameterLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t)
  change deriv (fun s => deriv (fun t => f (s*c) (t*h)) 0) 0=c*h*deriv (fun s => deriv (f s) 0) 0
  exact mixed_deriv_scaled_coordinates f c h
/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [nonvanishing `targetSecondRaw μ₁ μ₂ μW P Q χ d e ≠ 0`](hyp:hne). Then [Normalizing both raw directions preserves nonvanishing of their target mixed curvature](goal).

In notation: `targetSecondRaw μ₁ μ₂ μW P Q χ (normalizedRawDirection μ₁ μ₂ μW normG normK d) (normalizedRawDirection μ₁ μ₂ μW normG normK e) ≠ 0`. -/
lemma normalized_mixed_nonzero {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (hne : targetSecondRaw μ₁ μ₂ μW P Q χ d e ≠ 0) :
    targetSecondRaw μ₁ μ₂ μW P Q χ (normalizedRawDirection μ₁ μ₂ μW normG normK d)
      (normalizedRawDirection μ₁ μ₂ μW normG normK e) ≠ 0 := by
  unfold normalizedRawDirection
  rw [target_mixed_scale]
  have hd := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK d
  have he := Case1FeasibilityComponents.normalization_factor μ₁ μ₂ μW normG normK e
  exact mul_ne_zero (mul_ne_zero hd.1.ne' he.1.ne') hne
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [nonvanishing or inequality `targetSecondRaw μ₁ μ₂ μW P Q χ d e ≠ 0`](hyp:hne). Then [The oriented direction pair has a strictly positive actual mixed target derivative](goal).

The conclusion in notation is `have dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d e; 0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2`. -/
-- @realizes I_1(the actual positive sign-oriented mixed target curvature)
lemma oriented_mixed_positive {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d e : RawDirection (Z₁ × Z₂) W) (hne : targetSecondRaw μ₁ μ₂ μW P Q χ d e ≠ 0) :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d e
    0 < targetSecondRaw μ₁ μ₂ μW P Q χ dd.1 dd.2 := by
  let nd := normalizedRawDirection μ₁ μ₂ μW normG normK d
  let ne := normalizedRawDirection μ₁ μ₂ μW normG normK e
  let J := targetSecondRaw μ₁ μ₂ μW P Q χ nd ne
  have hJ : J ≠ 0 := normalized_mixed_nonzero μ₁ μ₂ μW normG normK P Q χ d e hne
  change 0 < targetSecondRaw μ₁ μ₂ μW P Q χ nd (scaleRaw (Real.sign J) ne)
  have hscale := target_mixed_scale μ₁ μ₂ μW P Q χ nd ne 1 (Real.sign J)
  have hone : scaleRaw 1 nd=nd := by apply Prod.ext <;> funext x <;> simp [scaleRaw]
  rw [hone,one_mul] at hscale
  rw [hscale]
  rcases lt_or_gt_of_ne hJ with hneg|hpos
  · rw [Real.sign_of_neg hneg]
    nlinarith
  · rw [Real.sign_of_pos hpos]
    simpa only [one_mul] using hpos

/-- With [absolute integrability of `g` under `(μ.prod ν)`](hyp:hg), [The exact identity `∫ (z : X × Y) in Prod.fst ⁻¹' A, g z ∂μ.prod ν = ∫ (x : X) in A, ∫ (y : Y), g (x, y) ∂ν ∂μ` holds](goal). -/
lemma first_preimage_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (g : X × Y → ℝ) (hg : Integrable g (μ.prod ν)) (A : Set X) :
    (∫ z in Prod.fst ⁻¹' A, g z ∂μ.prod ν)=∫ x in A, (∫ y, g (x,y) ∂ν) ∂μ := by
  have hSet : (Prod.fst : X × Y → X) ⁻¹' A=A ×ˢ (Set.univ : Set Y) := by ext z; simp
  have hi : Integrable g ((μ.restrict A).prod ν) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hg.restrict
  rw [hSet,← Measure.restrict_prod_eq_prod_univ]
  exact integral_prod g hi
/-- Assume [`g` is integrable under `((μ₁.prod μ₂).prod μW)`](hyp:hg). Then [The iterated outcome-and-dose integral of the training weight is outer-integrable, has the same total integral as the original weight, and integrates over any outer set to the original weight integral over its pullback](goal). -/
lemma training_weight_properties {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (g : (Z₁ × Z₂) × W → ℝ) (hg : Integrable g ((μ₁.prod μ₂).prod μW)) :
    let w := fun z₁ => ∫ z₂, ∫ y, g ((z₁,z₂),y) ∂μW ∂μ₂
    Integrable w μ₁ ∧ (∫ z₁, w z₁ ∂μ₁)=(∫ o, g o ∂(μ₁.prod μ₂).prod μW) ∧
    ∀ A : Set Z₁, (∫ o in {o | o.1.1 ∈ A}, g o ∂(μ₁.prod μ₂).prod μW)=∫ z₁ in A, w z₁ ∂μ₁ := by
  let h := fun z : Z₁ × Z₂ => ∫ y, g (z,y) ∂μW
  have hi : Integrable h (μ₁.prod μ₂) := hg.integral_prod_left
  have htotal : (∫ o, g o ∂(μ₁.prod μ₂).prod μW)=(∫ z₁, ∫ z₂, h (z₁,z₂) ∂μ₂ ∂μ₁) :=
    (integral_prod g hg).trans (integral_prod h hi)
  refine ⟨hi.integral_prod_left,htotal.symm,?_⟩
  intro A
  exact (first_preimage_integral (μ₁.prod μ₂) μW g hg (Prod.fst ⁻¹' A)).trans (first_preimage_integral μ₁ μ₂ h hi A)
/-- Assume [integrability expressed by `Integrable g (μ₁.prod μ₂)`](hyp:hg). Then [The second-coordinate integral of g is an integrable covariate weight, its total integral equals the product-reference integral of g, and every first-coordinate cylinder integral of g equals the corresponding set integral of that weight](goal).

The conclusion in notation is `have w := fun z₁ => ∫ (z₂ : Z₂), g (z₁, z₂) ∂μ₂; Integrable w μ₁ ∧ ∫ (z₁ : Z₁), w z₁ ∂μ₁ = ∫ (z : Z₁ × Z₂), g z ∂μ₁.prod μ₂ ∧ ∀ (A : Set Z₁), ∫ (z : Z₁ × Z₂) in {z | z.1 ∈ A}, g z ∂μ₁.prod μ₂ = ∫ (z₁ : Z₁) in A, w z₁ ∂μ₁`. -/
lemma covariate_weight_properties {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (g : Z₁ × Z₂ → ℝ) (hg : Integrable g (μ₁.prod μ₂)) :
    let w := fun z₁ => ∫ z₂, g (z₁,z₂) ∂μ₂
    Integrable w μ₁ ∧ (∫ z₁, w z₁ ∂μ₁)=(∫ z, g z ∂μ₁.prod μ₂) ∧
    ∀ A : Set Z₁, (∫ z in {z | z.1 ∈ A}, g z ∂μ₁.prod μ₂)=∫ z₁ in A, w z₁ ∂μ₁ := by
  exact ⟨hg.integral_prod_left,(integral_prod g hg).symm,first_preimage_integral μ₁ μ₂ g hg⟩
/-- Assume [the conditional-space nontriviality condition (`Assumptions.CondSpaceNontrivial μ`)](hyp:hNontrivial); [the fibrewise integrability requirements `∀ (i : Fin 9), Integrable (w i) μ`](hyp:hw). Then [There is a paired partition with twice the dyadic number of cells that divides each of the nine integrable weights into equal cell integrals](goal).

In notation: `∃ B, Definitions.IsPairedPartition B ∧ ∀ (j : Fin (2 ^ k) × Bool) (i : Fin 9), ∫ (z : Z) in B j, w i z ∂μ = (↑(2 * 2 ^ k))⁻¹ * ∫ (z : Z), w i z ∂μ`. -/
lemma dyadic_paired_balance {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (hNontrivial : Assumptions.CondSpaceNontrivial μ)
    (w : Fin 9 → Z → ℝ) (hw : ∀ i, Integrable (w i) μ) (k : ℕ) :
    ∃ B : Fin (2^k) × Bool → Set Z, Definitions.IsPairedPartition B ∧
      ∀ j i, (∫ z in B j, w i z ∂μ)=(((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ z, w i z ∂μ) := by
  classical
  obtain ⟨f,hfBounded,hfNull⟩ := hNontrivial.family
  have hf : Assumptions.HamSandwichFunctionFamily μ 9 f := ⟨hfBounded,hfNull⟩
  obtain ⟨C,hCMeas,hCDis,hCCover,hCWeight⟩ := CorHamSandwichImplication μ 9 f w hf hw (k+1) (Nat.succ_pos k)
  let e : (Fin (2^k) × Bool) ≃ Fin (2^(k+1)) := Fintype.equivFinOfCardEq (by simp [Nat.pow_succ])
  let B := fun j => C (e j)
  have hB : Definitions.IsPairedPartition B := by
    refine ⟨fun j => hCMeas (e j),?_,?_⟩
    · intro i j hij
      exact hCDis (e i) (e j) (fun h => hij (e.injective h))
    · apply Set.eq_univ_of_forall
      intro z
      have hz : z ∈ ⋃ i, C i := by rw [hCCover]; trivial
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      apply Set.mem_iUnion.mpr
      refine ⟨e.symm i,?_⟩
      simpa only [B,Equiv.apply_symm_apply] using hi
  refine ⟨B,hB,?_⟩
  intro j i
  have hcoef : (1/(2^(k+1) : ℕ) : ℝ)=(((2*(2^k) : ℕ) : ℝ))⁻¹ := by
    simp only [Nat.pow_succ,Nat.mul_comm,one_div]
  simpa only [B,hcoef] using hCWeight (e j) i
/-- Assume [the specified measure nondegeneracy structure at the canonical nondegeneracy index (`Assumptions.CondSpaceNontrivial μ₁`)](hyp:hNontrivial), and [integrability expressed by `Integrable p ((μ₁.prod μ₂).prod μW)`](hyp:hp), and [integrability expressed by `Integrable q (μ₁.prod μ₂)`](hyp:hq), and [integrability expressed by `Integrable d.1 ((μ₁.prod μ₂).prod μW)`](hyp:hdG), and [integrability expressed by `Integrable e.1 ((μ₁.prod μ₂).prod μW)`](hyp:heG), and [integrability expressed by `Integrable d.2 (μ₁.prod μ₂)`](hyp:hdK), and [integrability expressed by `Integrable e.2 (μ₁.prod μ₂)`](hyp:heK), and [integrability expressed by `Integrable (sliceTargetFirst Φ p q d) μ₁`](hyp:hvD), and [integrability expressed by `Integrable (sliceTargetFirst Φ p q e) μ₁`](hyp:hvE). Then [There exists a positive paired partition balancing the specified base densities, both directions and both first target-slice derivatives, with all required integrability](goal).

The conclusion in notation is `∃ B, Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d e B`. -/
lemma selected_partition_from_integrable_weights {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (hNontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hp : Integrable p ((μ₁.prod μ₂).prod μW)) (hq : Integrable q (μ₁.prod μ₂))
    (hdG : Integrable d.1 ((μ₁.prod μ₂).prod μW)) (heG : Integrable e.1 ((μ₁.prod μ₂).prod μW))
    (hdK : Integrable d.2 (μ₁.prod μ₂)) (heK : Integrable e.2 (μ₁.prod μ₂))
    (hvD : Integrable (sliceTargetFirst Φ p q d) μ₁) (hvE : Integrable (sliceTargetFirst Φ p q e) μ₁) (k : ℕ) :
    ∃ B : Fin (2^k) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW p q Φ d e B := by
  classical
  let wp := fun z₁ => ∫ z₂, ∫ y, p ((z₁,z₂),y) ∂μW ∂μ₂
  let wdG := fun z₁ => ∫ z₂, ∫ y, d.1 ((z₁,z₂),y) ∂μW ∂μ₂
  let weG := fun z₁ => ∫ z₂, ∫ y, e.1 ((z₁,z₂),y) ∂μW ∂μ₂
  let wq := fun z₁ => ∫ z₂, q (z₁,z₂) ∂μ₂
  let wdK := fun z₁ => ∫ z₂, d.2 (z₁,z₂) ∂μ₂
  let weK := fun z₁ => ∫ z₂, e.2 (z₁,z₂) ∂μ₂
  let w : Fin 9 → Z₁ → ℝ := ![wp,wdG,weG,wq,wdK,weK,sliceTargetFirst Φ p q d,sliceTargetFirst Φ p q e,0]
  have hwp := training_weight_properties μ₁ μ₂ μW p hp
  have hwdG := training_weight_properties μ₁ μ₂ μW d.1 hdG
  have hweG := training_weight_properties μ₁ μ₂ μW e.1 heG
  have hwq := covariate_weight_properties μ₁ μ₂ q hq
  have hwdK := covariate_weight_properties μ₁ μ₂ d.2 hdK
  have hweK := covariate_weight_properties μ₁ μ₂ e.2 heK
  have hInt : ∀ i, Integrable (w i) μ₁ := by
    intro i
    fin_cases i <;> dsimp only [w]
    · exact hwp.1
    · exact hwdG.1
    · exact hweG.1
    · exact hwq.1
    · exact hwdK.1
    · exact hweK.1
    · exact hvD
    · exact hvE
    · exact integrable_zero _ _ _
  obtain ⟨B,hB,hBalance⟩ := dyadic_paired_balance μ₁ hNontrivial w hInt k
  have hBal (j : Fin (2^k) × Bool) (i : Fin 9) := hBalance j i
  have hObsP (j : Fin (2^k) × Bool) : (∫ o in {o | o.1.1 ∈ B j}, p o ∂(μ₁.prod μ₂).prod μW)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ o, p o ∂(μ₁.prod μ₂).prod μW) := by
    rw [hwp.2.2 (B j),← hwp.2.1]
    exact hBal j 0
  have hObsD (j : Fin (2^k) × Bool) : (∫ o in {o | o.1.1 ∈ B j}, d.1 o ∂(μ₁.prod μ₂).prod μW)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ o, d.1 o ∂(μ₁.prod μ₂).prod μW) := by
    rw [hwdG.2.2 (B j),← hwdG.2.1]
    exact hBal j 1
  have hObsE (j : Fin (2^k) × Bool) : (∫ o in {o | o.1.1 ∈ B j}, e.1 o ∂(μ₁.prod μ₂).prod μW)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ o, e.1 o ∂(μ₁.prod μ₂).prod μW) := by
    rw [hweG.2.2 (B j),← hweG.2.1]
    exact hBal j 2
  have hCovQ (j : Fin (2^k) × Bool) : (∫ z in {z | z.1 ∈ B j}, q z ∂μ₁.prod μ₂)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ z, q z ∂μ₁.prod μ₂) := by
    rw [hwq.2.2 (B j),← hwq.2.1]
    exact hBal j 3
  have hCovD (j : Fin (2^k) × Bool) : (∫ z in {z | z.1 ∈ B j}, d.2 z ∂μ₁.prod μ₂)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ z, d.2 z ∂μ₁.prod μ₂) := by
    rw [hwdK.2.2 (B j),← hwdK.2.1]
    exact hBal j 4
  have hCovE (j : Fin (2^k) × Bool) : (∫ z in {z | z.1 ∈ B j}, e.2 z ∂μ₁.prod μ₂)=
      (((2*(2^k) : ℕ) : ℝ))⁻¹*(∫ z, e.2 z ∂μ₁.prod μ₂) := by
    rw [hweK.2.2 (B j),← hweK.2.1]
    exact hBal j 5
  refine ⟨B,by positivity,hB,?_,?_,?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨hp,hObsP⟩
    · exact ⟨hdG,hObsD⟩
    · exact ⟨heG,hObsE⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨hq,hCovQ⟩
    · exact ⟨hdK,hCovD⟩
    · exact ⟨heK,hCovE⟩
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact ⟨hvD,fun j => hBal j 6⟩
    · exact ⟨hvE,fun j => hBal j 7⟩

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ`)](hyp:hDom), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q`)](hyp:hBase), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e`)](hyp:hRect). Then [The first target-slice derivative in the specified direction is integrable under the first-coordinate reference](goal).

The conclusion in notation is `Integrable (sliceTargetFirst Φ p q e) μ₁`. -/
lemma slice_first_integrable_of_dominated {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (r : ℝ) (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
    (hDom : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ) (d e : RawDirection (Z₁ × Z₂) W)
    (hBase : RegularBase μ₁ μ₂ μW M model phat qhat r P Q p q)
    (hd : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q d)
    (he : LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r P Q p q e)
    (hRect : RegularRectangle μ₁ μ₂ μW M model phat qhat r P Q p q d e) :
    Integrable (sliceTargetFirst Φ p q e) μ₁ := by
  obtain ⟨a,b,ha,hb,_hPresented,B₀,B₁,B₂,_hB₀,hB₁,_hB₂,hMeas,hAE⟩ := hDom P Q p q hBase d e hd he hRect
  let F := fun s t z => Φ z
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) z).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) z).2
  have hInt : Integrable (fun z => deriv (fun t => F 0 t z) 0) μ₁ := by
    apply hB₁.mono' (hMeas 0 0 (by simpa using ha.le) (by simpa using hb.le)).2.1
    filter_upwards [hAE] with z hz
    simpa only [Real.norm_eq_abs] using (hz 0 0 (by simpa using ha.le) (by simpa using hb.le)).2.2.2.1
  apply hInt.congr
  apply Filter.Eventually.of_forall
  intro z
  unfold sliceTargetFirst
  dsimp only [F]
  congr 1
  funext t
  have hp : Definitions.twoParameterDensity p d.1 e.1 0 t=Definitions.affineDensity p e.1 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  have hq : Definitions.twoParameterDensity q d.2 e.2 0 t=Definitions.affineDensity q e.2 t := by
    funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
  rw [hp,hq]

/-- Assume [`N` is positive](hyp:hN); [`1/2` is strictly less than `ξ` and `ξ` is strictly less than `1`](hyp:hξ); [`(P,Q)` belongs to `classOfLaws`](hyp:hAnchor); [for every `θ`, `family θ` belongs to `classOfLaws`](hyp:hMember); [for every `θ`, `χ P Q+2*s` is at most `χ (family θ).1 (family θ).2`](hyp:hSep); [`Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) ((π : Measure Θ).bind (fun θ => jointSampleLaw (family θ).1 (family θ).2 N))` is at most `(2*ξ-1)^2/4`](hyp:hH). Then [The full joint-mixture testing conditions yield a covariate-shift minimax quantile risk of at least `ENNReal.ofReal s`](goal). -/
lemma cs_risk_ge_of_full_joint_mixture {Z W Θ : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Θ] [Countable Θ] [MeasurableSingletonClass Θ]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 1/2 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (hAnchor : (P,Q) ∈ classOfLaws)
    (family : Θ → ProbabilityMeasure (Z × W) × ProbabilityMeasure Z) (hMember : ∀ θ, family θ ∈ classOfLaws)
    (π : ProbabilityMeasure Θ) (s : ℝ) (hSep : ∀ θ, χ P Q+2*s ≤ χ (family θ).1 (family θ).2)
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N)
      ((π : Measure Θ).bind (fun θ => jointSampleLaw (family θ).1 (family θ).2 N)) ≤ (2*ξ-1)^2/4) :
    ENNReal.ofReal s ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ classOfLaws := by
  classical
  let : MeasurableSpace classOfLaws := ⊤
  let θ₀ : classOfLaws := ⟨(P,Q),hAnchor⟩
  let A : Θ → classOfLaws := fun θ => ⟨family θ,hMember θ⟩
  have hA : Measurable A := measurable_of_countable _
  let ρ : ProbabilityMeasure classOfLaws := π.map hA.aemeasurable
  let K : Kernel classOfLaws (JointSample Z W N) :=
    ⟨fun θ => jointSampleLaw θ.val.1 θ.val.2 N,by exact fun _ _ => trivial⟩
  let F : classOfLaws → ℝ := fun θ => χ θ.val.1 θ.val.2
  have hK : ∀ θ, IsProbabilityMeasure (K θ) := by
    intro θ
    change IsProbabilityMeasure (jointSampleLaw θ.val.1 θ.val.2 N)
    unfold jointSampleLaw
    infer_instance
  have hG : MeasurableSet {θ | χ P Q+2*s ≤ F θ} := trivial
  have hMass : (ρ : Measure classOfLaws) {θ | χ P Q+2*s ≤ F θ}=1 := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hA hG]
    have hpre : A ⁻¹' {θ | χ P Q+2*s ≤ F θ}=Set.univ := by
      apply Set.eq_univ_of_forall
      intro θ
      exact hSep θ
    rw [hpre,measure_univ]
  have hMix : (ρ : Measure classOfLaws).bind K=(π : Measure Θ).bind (fun θ => jointSampleLaw (family θ).1 (family θ).2 N) := by
    rw [ProbabilityMeasure.toMeasure_map]
    unfold Measure.bind
    rw [Measure.map_map K.measurable hA]
    rfl
  have hBudget : (2*ξ-1)^2/4 < 2 := (RateArithmeticComponents.testing_budget_range ξ hξ).2.trans (by norm_num)
  have hTest := TestingComponents.point_null_minimax_error_ge K hK F (ρ : Measure classOfLaws) θ₀ (χ P Q) s ((2*ξ-1)^2/4)
    le_rfl hG hMass (by rw [hMix]; exact hH) hBudget
  apply csMinimaxRisk_ge_of_testing_bound χ N hN ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ classOfLaws s
    ((1-Real.sqrt (((2*ξ-1)^2/4)*(1-((2*ξ-1)^2/4)/4)))/2)
    (RateArithmeticComponents.testing_slack_strict ξ hξ.1)
  exact hTest

/-- Assume [positivity of `L₁`](hyp:hL₁); [positivity of `L₂`](hyp:hL₂); [positivity of `Lχ₂`](hyp:hLχ₂); [positivity of `I`](hyp:hI); [positivity of `a₀`](hyp:ha₀). Then [One positive constant, chosen before the radius sequences, eventually lower-bounds the product of the Case1 scales by that constant times the product of the nuisance radii whenever the auxiliary radius vanishes and the Case1 order holds](goal).

In notation: `∃ K, 0 < K ∧ ∀ (εγ εα : ℕ → NNReal), Filter.Tendsto (fun N => ↑(εα N)) Filter.atTop (nhds 0) → Assumptions.Case1RadiusOrder εγ εα → ∃ N₀, ∀ N ≥ N₀, have ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀; K * ↑(εγ N) * ↑(εα N) ≤ ab.1 * ab.2`. -/
lemma case1_scale_product_rate (L₁ L₂ Lχ₂ I a₀ : ℝ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hLχ₂ : 0 < Lχ₂) (hI : 0 < I) (ha₀ : 0 < a₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Tendsto (fun N => (εα N : ℝ)) atTop (nhds 0) → Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
        K*(εγ N : ℝ)*(εα N : ℝ) ≤ ab.1*ab.2 := by
  let C := 8*(L₁+L₂+1)
  let η := min 1 (I/(8*(Lχ₂+1)))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hη : 0 < η := lt_min (by norm_num) (div_pos hI (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  refine ⟨η/C^2,div_pos hη (sq_pos_of_pos hC),?_⟩
  intro εγ εα hVanish hOrder
  have hsmall : ∀ᶠ N in atTop, (εα N : ℝ) < a₀*C := hVanish.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hsmall
  refine ⟨N₀,?_⟩
  intro N hNN
  have ha : (εα N : ℝ)/C ≤ a₀ := (div_le_iff₀ hC).mpr (hN₀ N hNN).le
  have horder : (εγ N : ℝ) ≤ (εα N : ℝ) := by exact_mod_cast hOrder N
  have hgamma : 0 ≤ (εγ N : ℝ)/C := div_nonneg (NNReal.coe_nonneg _) hC.le
  have halpha : 0 ≤ (εα N : ℝ)/C := div_nonneg (NNReal.coe_nonneg _) hC.le
  have hlow : η*((εγ N : ℝ)/C) ≤ min ((εγ N : ℝ)/C) (η*((εα N : ℝ)/C)) := by
    refine le_min ?_ ?_
    · nlinarith
    · exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right horder hC.le)) hη.le
  change (η/C^2)*(εγ N : ℝ)*(εα N : ℝ) ≤
    min ((εα N : ℝ)/C) a₀ * min ((εγ N : ℝ)/C) (η*min ((εα N : ℝ)/C) a₀)
  rw [min_eq_left ha]
  have hprod := mul_le_mul_of_nonneg_left hlow halpha
  calc
    _ = ((εα N : ℝ)/C)*(η*((εγ N : ℝ)/C)) := by field_simp
    _ ≤ _ := hprod
/-- Assume [the sample-size-indexed nonnegative nuisance-radius sequences `εγ, εα`](hyp:εγ,εα). Then [The specified radii satisfy the main mixed-bias tolerance floor](goal).

The conclusion in notation is `Assumptions.MainMixedBiasToleranceFloor cmin (fun N => ↑(εγ N)) fun N => ↑(εα N)`. -/
lemma example_floor_for_parametric (cmin : ℝ) (εγ εα : ℕ → ℝ≥0)
    (h : Assumptions.ExampleRadiusRegime cmin εγ εα) :
    Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := by
  obtain ⟨hc,hg,ha,N₀,hN₀⟩ := h
  refine ⟨hc,max N₀ 1,?_⟩
  intro N hNN
  have hN : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_right N₀ 1).trans hNN)
  exact hN₀ N ((le_max_left N₀ 1).trans hNN) hN
/-- Assume [nonnegativity `0 ≤ u`](hyp:hu), and [nonnegativity `0 ≤ v`](hyp:hv). Then [The maximum of A u and B v is at least one half of min(A,B) times (u+v)](goal).

The conclusion in notation is `min A B / 2 * (u + v) ≤ max (A * u) (B * v)`. -/
lemma combine_product_and_rootn (A B u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (min A B/2)*(u+v) ≤ max (A*u) (B*v) := by
  have hminA : min A B ≤ A := min_le_left _ _
  have hminB : min A B ≤ B := min_le_right _ _
  have hleft : A*u ≤ max (A*u) (B*v) := le_max_left _ _
  have hright : B*v ≤ max (A*u) (B*v) := le_max_right _ _
  have h0 := mul_le_mul_of_nonneg_right hminA hu
  have h1 := mul_le_mul_of_nonneg_right hminB hv
  nlinarith

end Papers.GeneralFunctional.Case1RiskComponents
