module

public import Papers.GeneralFunctional.GeneralFeasibleBumpReviewProposal
public import Papers.GeneralFunctional.Helpers.PresentationBridges
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Papers.GeneralFunctional.LawInvariantComponents
public import Papers.GeneralFunctional.Helpers.TargetRegularity
public import Papers.GeneralFunctional.Helpers.Representation
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.Helpers.Alternatives
public import Papers.GeneralFunctional.BumpPresentationComponents
public import Papers.GeneralFunctional.Helpers.Risk
public import Papers.GeneralFunctional.FixedKernelLowerSourceComponents

/-!
# AlignmentV2CommonMainComponents

Existing source interfaces and checked proofs, exported through the module system.
-/

@[expose] public section

section CommonCase1Part0


open scoped BigOperators
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- Use [convexity of the set containing the endpoints](hyp:hM), [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [membership of every plus endpoint in the convex set](hyp:hp), [membership of every minus endpoint in the convex set](hyp:hn), [the coordinatewise time bound a/m](hyp:ht). [The displayed finite combination of plus and minus endpoints belongs to the convex set when each time has absolute value at most a/m; its endpoint coefficients are nonnegative and sum to one](goal). -/
lemma finite_common_convex_combination
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Set E) (hM : Convex ℝ M) (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) (fplus fminus : Fin m → E)
    (hp : ∀ i, fplus i ∈ M) (hn : ∀ i, fminus i ∈ M)
    (t : Fin m → ℝ) (ht : ∀ i, |t i| ≤ a / (m : ℝ)) :
    (∑ j : Fin m × Fin 2,
      ((1 / (2 * (m : ℝ))) +
        (if j.2 = 0 then t j.1 else -t j.1) / (2 * a)) •
        (if j.2 = 0 then fplus j.1 else fminus j.1)) ∈ M := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < 2 * (m : ℝ) * a := by positivity
  have hweight (i : Fin m) (u : ℝ) (hu : |u| ≤ a / (m : ℝ)) :
      0 ≤ 1 / (2 * (m : ℝ)) + u / (2 * a) := by
    have hnum : 0 ≤ a + (m : ℝ) * u := by
      have hneg := (abs_le.mp hu).1
      have hneg' : -(a / (m : ℝ)) * (m : ℝ) ≤ u * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hneg hmR.le
      have hcancel : (a / (m : ℝ)) * (m : ℝ) = a :=
        div_mul_cancel₀ a (ne_of_gt hmR)
      rw [neg_mul,hcancel] at hneg'
      linarith
    have heq : 1 / (2 * (m : ℝ)) + u / (2 * a) =
        (a + (m : ℝ) * u) / (2 * (m : ℝ) * a) := by
      field_simp [ne_of_gt hmR,ne_of_gt ha]
    rw [heq]
    exact div_nonneg hnum hden.le
  apply hM.sum_mem (t := Finset.univ)
  · intro j _
    split_ifs
    · exact hweight j.1 (t j.1) (ht j.1)
    · exact hweight j.1 (-t j.1) (by simpa only [abs_neg] using ht j.1)
  · rw [Fintype.sum_prod_type]
    have hpairs (i : Fin m) :
        (∑ j : Fin 2, (1 / (2 * (m : ℝ)) +
          (if j = 0 then t i else -t i) / (2 * a))) = 1 / (m : ℝ) := by
      rw [Fin.sum_univ_two]
      norm_num
      field_simp [ne_of_gt hmR,ne_of_gt ha]
      ring
    simp_rw [hpairs]
    simp [ne_of_gt hmR]
  · intro j _
    split_ifs
    · exact hp j.1
    · exact hn j.1

end Papers.GeneralFunctional.RawCommonVersionsProposal

open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- Use [the plus and minus endpoint-vector families](hyp:fp,fm). [The common anchor is the average of all plus and minus endpoints, using the coefficient one divided by twice the number of directions](goal). -/
noncomputable def commonAnchor {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (fp fm : Fin m → E) : E :=
  (1 / (2 * (m : ℝ))) • ∑ i, (fp i + fm i)

/-- Use [the plus and minus endpoint-vector families](hyp:fp,fm), [the common endpoint amplitude](hyp:a), [the family index](hyp:i). [The i-th common direction is the difference of its plus and minus endpoints divided by twice the endpoint amplitude](goal). -/
noncomputable def commonDirection {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (fp fm : Fin m → E) (a : ℝ) (i : Fin m) : E :=
  (1 / (2 * a)) • (fp i - fm i)

/-- Use [the plus and minus endpoint-vector families](hyp:fp,fm), [the common endpoint amplitude](hyp:a), [the finite vector of perturbation times](hyp:t). [The common affine family is the common anchor plus the finite sum of each time times its common direction](goal). -/
noncomputable def commonFamily {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (fp fm : Fin m → E) (a : ℝ) (t : Fin m → ℝ) : E :=
  commonAnchor fp fm + ∑ i, t i • commonDirection fp fm a i

/-- [The common affine family equals the finite endpoint sum with coefficients 1/(2m) plus or minus the corresponding time divided by 2a](goal). -/
lemma commonFamily_eq_convex_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (fp fm : Fin m → E) (a : ℝ) (t : Fin m → ℝ) :
    commonFamily fp fm a t =
      ∑ j : Fin m × Fin 2,
        ((1 / (2 * (m : ℝ))) +
          (if j.2 = 0 then t j.1 else -t j.1) / (2 * a)) •
          (if j.2 = 0 then fp j.1 else fm j.1) := by
  classical
  unfold commonFamily commonAnchor commonDirection
  rw [Fintype.sum_prod_type]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  norm_num
  simp only [div_eq_mul_inv]
  module

/-- Use [convexity of the set containing the endpoints](hyp:hM), [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [membership of every plus endpoint in the convex set](hyp:hp), [membership of every minus endpoint in the convex set](hyp:hn), [the coordinatewise time bound a/m](hyp:ht). [Every common affine combination in the a/m time box belongs to the convex set containing all its plus and minus endpoints](goal). -/
lemma commonFamily_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Set E) (hM : Convex ℝ M) (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a) (fp fm : Fin m → E)
    (hp : ∀ i, fp i ∈ M) (hn : ∀ i, fm i ∈ M)
    (t : Fin m → ℝ) (ht : ∀ i, |t i| ≤ a / (m : ℝ)) :
    commonFamily fp fm a t ∈ M := by
  rw [commonFamily_eq_convex_sum]
  exact finite_common_convex_combination M hM m hm a ha fp fm hp hn t ht

/-- Use [measurability of every plus endpoint density](hyp:hp), [measurability of every minus endpoint density](hyp:hn). [The endpoint-average common anchor is measurable](goal). -/
lemma commonAnchor_measurable {X : Type*} [MeasurableSpace X] {m : ℕ}
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Measurable (fp i)) (hn : ∀ i, Measurable (fm i)) :
    Measurable (commonAnchor fp fm) := by
  have h : Measurable (fun x => (1 / (2 * (m : ℝ))) * ∑ i, (fp i x + fm i x)) :=
    measurable_const.mul (Finset.measurable_sum _ (fun i _ => (hp i).add (hn i)))
  have hEq : commonAnchor fp fm =
      (fun x => (1 / (2 * (m : ℝ))) * ∑ i, (fp i x + fm i x)) := by
    funext x
    simp only [commonAnchor,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply]
  rw [hEq]
  exact h

/-- Use [measurability of every plus endpoint density](hyp:hp), [measurability of every minus endpoint density](hyp:hn). [Every selected common direction is measurable](goal). -/
lemma commonDirection_measurable {X : Type*} [MeasurableSpace X] {m : ℕ}
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Measurable (fp i)) (hn : ∀ i, Measurable (fm i))
    (a : ℝ) (i : Fin m) : Measurable (commonDirection fp fm a i) := by
  change Measurable (fun x => (1 / (2 * a)) * (fp i x - fm i x))
  exact measurable_const.mul ((hp i).sub (hn i))

/-- Use [absolute integrability of every plus endpoint density](hyp:hp), [absolute integrability of every minus endpoint density](hyp:hn). [The endpoint-average common anchor is integrable](goal). -/
lemma commonAnchor_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Integrable (fp i) μ) (hn : ∀ i, Integrable (fm i) μ) :
    Integrable (commonAnchor fp fm) μ := by
  have h : Integrable (fun x => (1 / (2 * (m : ℝ))) * ∑ i, (fp i x + fm i x)) μ :=
    (integrable_finsetSum _ (fun i _ => (hp i).add (hn i))).const_mul _
  have hEq : commonAnchor fp fm =
      (fun x => (1 / (2 * (m : ℝ))) * ∑ i, (fp i x + fm i x)) := by
    funext x
    simp only [commonAnchor,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply]
  rw [hEq]
  exact h

/-- Use [absolute integrability of every plus endpoint density](hyp:hp), [absolute integrability of every minus endpoint density](hyp:hn). [Every selected common direction is integrable](goal). -/
lemma commonDirection_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Integrable (fp i) μ) (hn : ∀ i, Integrable (fm i) μ)
    (a : ℝ) (i : Fin m) : Integrable (commonDirection fp fm a i) μ := by
  change Integrable (fun x => (1 / (2 * a)) * (fp i x - fm i x)) μ
  exact ((hp i).sub (hn i)).const_mul _

/-- Use [positivity of the number of directions](hyp:hm), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [The common endpoint-average anchor equals the original anchor density almost everywhere](goal). -/
lemma commonAnchor_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : ℕ) (hm : 0 < m) (p : X → ℝ) (d fp fm : Fin m → X → ℝ) (a : ℝ)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) :
    commonAnchor fp fm =ᵐ[μ] p := by
  classical
  have hpa : ∀ᵐ x ∂μ, ∀ i, fp i x = p x + a * d i x := ae_all_iff.mpr hp
  have hna : ∀ᵐ x ∂μ, ∀ i, fm i x = p x - a * d i x := ae_all_iff.mpr hn
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  filter_upwards [hpa,hna] with x hx hy
  simp only [commonAnchor,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply]
  have heach (i : Fin m) : fp i x + fm i x = 2 * p x := by rw [hx i,hy i]; ring
  simp_rw [heach]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmR]

/-- Use [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [The selected common direction equals the corresponding original direction density almost everywhere](goal). -/
lemma commonDirection_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (p : X → ℝ) (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) (i : Fin m) :
    commonDirection fp fm a i =ᵐ[μ] d i := by
  filter_upwards [hp i,hn i] with x hx hy
  change (1 / (2 * a)) * (fp i x - fm i x) = d i x
  rw [hx,hy]
  field_simp [ha]
  ring

-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonFamily_ae in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [positivity of the number of directions](hyp:hm), [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [The common affine family equals the original anchor plus its finite original-direction affine sum almost everywhere](goal). -/
lemma commonFamily_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (m : ℕ) (hm : 0 < m) (p : X → ℝ) (d fp fm : Fin m → X → ℝ)
    (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) (t : Fin m → ℝ) :
    commonFamily fp fm a t =ᵐ[μ] (fun x => p x + ∑ i, t i * d i x) := by
  have hA := commonAnchor_ae μ m hm p d fp fm a hp hn
  have hD : ∀ᵐ x ∂μ, ∀ i, commonDirection fp fm a i x = d i x :=
    ae_all_iff.mpr (fun i => commonDirection_ae μ p d fp fm a ha hp hn i)
  filter_upwards [hA,hD] with x hx hy
  simp only [commonFamily,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hx]
  simp_rw [hy]


/-- Use [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [Every common direction density induces exactly the original direction’s signed measure](goal). -/
lemma commonDirection_signed_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (p : X → ℝ) (d fp fm : Fin m → X → ℝ)
    (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) (i : Fin m) :
    μ.withDensityᵥ (commonDirection fp fm a i) = μ.withDensityᵥ (d i) :=
  WithDensityᵥEq.congr_ae (commonDirection_ae μ p d fp fm a ha hp hn i)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonDirection_signed_law in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [Replacing the direction density by the common representative leaves its signed probability-law path unchanged at every real time](goal). -/
lemma commonDirection_signed_law {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (P : ProbabilityMeasure X) (p : X → ℝ)
    (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) (i : Fin m) (t : ℝ) :
    signedPathLaw P (μ.withDensityᵥ (commonDirection fp fm a i)) t =
      signedPathLaw P (μ.withDensityᵥ (d i)) t := by
  rw [commonDirection_signed_measure μ p d fp fm a ha hp hn i]


-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonDirection_signed_rectangle_law in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [Replacing either direction density by its common representative leaves the actual two-parameter signed-law rectangle unchanged at every pair of real times](goal). -/
lemma commonDirection_signed_rectangle_law {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m : ℕ} (P : ProbabilityMeasure X) (p : X → ℝ)
    (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x))
    (i j : Fin m) (s t : ℝ) :
    signedTwoParameterLaw P (μ.withDensityᵥ (commonDirection fp fm a i))
      (μ.withDensityᵥ (commonDirection fp fm a j)) s t =
    signedTwoParameterLaw P (μ.withDensityᵥ (d i)) (μ.withDensityᵥ (d j)) s t := by
  rw [commonDirection_signed_measure μ p d fp fm a ha hp hn i,
    commonDirection_signed_measure μ p d fp fm a ha hp hn j]

/-- Use [absolute integrability of every plus endpoint density](hyp:hp), [absolute integrability of every minus endpoint density](hyp:hn). [Every finite affine combination of the integrable positive and negative endpoint densities is integrable](goal). -/
lemma commonFamily_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Integrable (fp i) μ) (hn : ∀ i, Integrable (fm i) μ)
    (a : ℝ) (t : Fin m → ℝ) : Integrable (commonFamily fp fm a t) μ := by
  have h : Integrable (fun x => commonAnchor fp fm x +
      ∑ i, t i * commonDirection fp fm a i x) μ :=
    (commonAnchor_integrable μ fp fm hp hn).add
      (integrable_finsetSum _ (fun i _ => (commonDirection_integrable μ fp fm hp hn a i).const_mul (t i)))
  have hEq : commonFamily fp fm a t =
      (fun x => commonAnchor fp fm x + ∑ i, t i * commonDirection fp fm a i x) := by
    funext x
    simp only [commonFamily,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hEq]
  exact h

/-- Use [the map to the slicing coordinate](hyp:projection), [the plus and minus endpoint function families](hyp:fp,fm), [the common endpoint amplitude](hyp:a), [the slicing multiplier family](hyp:ψ), [the finite vector of perturbation times](hyp:t). [The modulated common density is the common anchor plus the finite sum of time times the projected multiplier times each common direction](goal). -/
noncomputable def commonModulatedFamily {X Z : Type*} {m : ℕ}
    (projection : X → Z) (fp fm : Fin m → X → ℝ) (a : ℝ)
    (ψ : Fin m → Z → ℝ) (t : Fin m → ℝ) : X → ℝ :=
  fun x => commonAnchor fp fm x + ∑ i, (t i * ψ i (projection x)) * commonDirection fp fm a i x

/-- Use [the pullback staying on the stated projection fibre](hyp:hprojection). [Restricting the modulated family to a fibre of the projection gives the ordinary common family with each time multiplied by the multiplier value at that fibre](goal). -/
lemma commonModulatedFamily_restrict {X Y Z : Type*} {m : ℕ}
    (projection : X → Z) (pullback : Y → X) (z : Z)
    (hprojection : ∀ y, projection (pullback y) = z)
    (fp fm : Fin m → X → ℝ) (a : ℝ) (ψ : Fin m → Z → ℝ) (t : Fin m → ℝ) :
    (fun y => commonModulatedFamily projection fp fm a ψ t (pullback y)) =
      commonFamily (fun i y => fp i (pullback y)) (fun i y => fm i (pullback y))
        a (fun i => t i * ψ i z) := by
  funext y
  simp [commonModulatedFamily,commonFamily,commonAnchor,commonDirection,
    Finset.sum_apply,hprojection,smul_eq_mul]

/-- Use [measurability of the projection](hyp:hprojection), [measurability of every plus endpoint density](hyp:hp), [measurability of every minus endpoint density](hyp:hn), [measurability of every slicing multiplier](hyp:hψ). [The modulated common family is measurable](goal). -/
lemma commonModulatedFamily_measurable {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] {m : ℕ}
    (projection : X → Z) (hprojection : Measurable projection)
    (fp fm : Fin m → X → ℝ)
    (hp : ∀ i, Measurable (fp i)) (hn : ∀ i, Measurable (fm i))
    (a : ℝ) (ψ : Fin m → Z → ℝ) (hψ : ∀ i, Measurable (ψ i)) (t : Fin m → ℝ) :
    Measurable (commonModulatedFamily projection fp fm a ψ t) := by
  exact (commonAnchor_measurable fp fm hp hn).add
    (Finset.measurable_sum _ (fun i _ =>
      (measurable_const.mul ((hψ i).comp hprojection)).mul
        (commonDirection_measurable fp fm hp hn a i)))

/-- Use [positivity of the number of directions](hyp:hm), [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [The fixed modulated common family agrees almost everywhere with the original anchor plus the sum of the original direction densities multiplied by their times and projected multipliers](goal). -/
lemma commonModulatedFamily_ae {X Z : Type*} [MeasurableSpace X]
    (μ : Measure X) (projection : X → Z) (m : ℕ) (hm : 0 < m)
    (p : X → ℝ) (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x))
    (ψ : Fin m → Z → ℝ) (t : Fin m → ℝ) :
    commonModulatedFamily projection fp fm a ψ t =ᵐ[μ]
      (fun x => p x + ∑ i, (t i * ψ i (projection x)) * d i x) := by
  have hA := commonAnchor_ae μ m hm p d fp fm a hp hn
  have hD : ∀ᵐ x ∂μ, ∀ i, commonDirection fp fm a i x = d i x :=
    ae_all_iff.mpr (fun i => commonDirection_ae μ p d fp fm a ha hp hn i)
  filter_upwards [hA,hD] with x hx hy
  unfold commonModulatedFamily
  rw [hx]
  simp_rw [hy]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint commonDirection_modulated_measure in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the nonzero endpoint amplitude](hyp:ha), [the plus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hp), [the minus endpoint densities agreeing almost everywhere with the original affine densities](hyp:hn). [Multiplication by any projected scalar multiplier preserves equality of the signed measures induced by the common and original direction densities](goal). -/
lemma commonDirection_modulated_measure {X Z : Type*} [MeasurableSpace X]
    (μ : Measure X) (projection : X → Z) {m : ℕ} (p : X → ℝ)
    (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hp : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hn : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x)) (i : Fin m) (ψ : Z → ℝ) :
    μ.withDensityᵥ (fun x => ψ (projection x) * commonDirection fp fm a i x) =
      μ.withDensityᵥ (fun x => ψ (projection x) * d i x) := by
  apply WithDensityᵥEq.congr_ae
  filter_upwards [commonDirection_ae μ p d fp fm a ha hp hn i] with x hx
  rw [hx]


/-- Use [convexity of the raw slice class](hyp:hM), [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [raw-class membership and integrability of the plus training slices and integrability of their target slices](hyp:hp), [raw-class membership and integrability of the minus training slices and integrability of their target slices](hyp:hn), [the absolute bound one on every slicing multiplier](hyp:hψ), [the coordinatewise time bound a/m](hyp:ht). [For the supplied bounded multipliers and time vector in the a/m box, the common training slice belongs to M and is integrable almost everywhere, and the common target slice is integrable almost everywhere](goal). The proof fixes the good set from the finitely many endpoint slice conditions. -/
lemma commonModulatedFamily_slice_data
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M) (m : ℕ) (hm : 0 < m)
    (a : ℝ) (ha : 0 < a)
    (fp fm : Fin m → (Z₁ × Z₂) × W → ℝ) (qp qm : Fin m → Z₁ × Z₂ → ℝ)
    (hp : ∀ i, ∀ᵐ z ∂μ₁,
      (fun zw : Z₂ × W => fp i ((z,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => fp i ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun v : Z₂ => qp i (z,v)) μ₂)
    (hn : ∀ i, ∀ᵐ z ∂μ₁,
      (fun zw : Z₂ × W => fm i ((z,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => fm i ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun v : Z₂ => qm i (z,v)) μ₂)
    (ψ : Fin m → Z₁ → ℝ) (hψ : ∀ i z, |ψ i z| ≤ 1)
    (t : Fin m → ℝ) (ht : ∀ i, |t i| ≤ a / (m : ℝ)) :
    ∀ᵐ z ∂μ₁,
      let p := commonModulatedFamily (fun x : (Z₁ × Z₂) × W => x.1.1) fp fm a ψ t
      let q := commonModulatedFamily (fun x : Z₁ × Z₂ => x.1) qp qm a ψ t
      (fun zw : Z₂ × W => p ((z,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => p ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun v : Z₂ => q (z,v)) μ₂ := by
  have hpAll := ae_all_iff.mpr hp
  have hnAll := ae_all_iff.mpr hn
  filter_upwards [hpAll,hnAll] with z hz hzn
  dsimp only
  rw [commonModulatedFamily_restrict _ (fun zw : Z₂ × W => ((z,zw.1),zw.2)) z
    (fun _ => rfl) fp fm a ψ t,
    commonModulatedFamily_restrict _ (fun v : Z₂ => (z,v)) z
      (fun _ => rfl) qp qm a ψ t]
  have hu (i : Fin m) : |t i * ψ i z| ≤ a / (m : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hψ i z) (abs_nonneg (t i))).trans
      (by simpa only [mul_one] using ht i)
  exact ⟨commonFamily_mem M hM m hm a ha _ _ (fun i => (hz i).1) (fun i => (hzn i).1) _ hu,
    commonFamily_integrable (μ₂.prod μW) _ _ (fun i => (hz i).2.1) (fun i => (hzn i).2.1) _ _,
    commonFamily_integrable μ₂ _ _ (fun i => (hz i).2.2) (fun i => (hzn i).2.2) _ _⟩

/-- Use [integrability of the density weight](hyp:hf). [Forming a signed density measure commutes with the supplied finite real linear combination of integrable functions](goal). -/
lemma withDensity_finite_linear_combination {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (f : ι → X → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ.withDensityᵥ (fun x => ∑ i ∈ s, c i * f i x) =
      ∑ i ∈ s, c i • μ.withDensityᵥ (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact withDensityᵥ_zero
  | @insert i s hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs (j : ι) (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun x => ∑ j ∈ s, c j * f j x) μ :=
      integrable_finsetSum _ (fun j hj => (hfs j hj).const_mul (c j))
    simp only [Finset.sum_insert hi]
    rw [show (fun x => c i * f i x + ∑ j ∈ s, c j * f j x) =
      (fun x => c i * f i x) + (fun x => ∑ j ∈ s, c j * f j x) by rfl,
      withDensityᵥ_add (hfi.const_mul (c i)) hsum,
      Case1FeasibilityComponents.density_scale, ih hfs]


/-- Use [the base density representing its actual law](hyp:hp), [the endpoint density representing its actual law](hyp:hq), [measurability of each original direction density](hyp:hdm), [integrability of each original direction density](hyp:hdi), [the actual signed-law identity](hyp:hLaw). [The original literal affine density represents the specified endpoint law whenever its signed-law identity holds](goal). -/
lemma finite_affine_density_represents {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P R : ProbabilityMeasure X) (p q : X → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ R q)
    (m : ℕ) (d : Fin m → X → ℝ) (c : Fin m → ℝ)
    (hdm : ∀ i, Measurable (d i)) (hdi : ∀ i, Integrable (d i) μ)
    (hLaw : (R : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure +
      ∑ i, c i • μ.withDensityᵥ (d i)) :
    RepresentsDensity μ R (fun x => p x + ∑ i, c i * d i x) := by
  have hgM : Measurable (fun x => ∑ i, c i * d i x) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (hdm i))
  have hgI : Integrable (fun x => ∑ i, c i * d i x) μ :=
    integrable_finsetSum _ (fun i _ => (hdi i).const_mul (c i))
  have hEq := withDensity_finite_linear_combination μ Finset.univ d c (fun i _ => hdi i)
  have hPath : (R : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure +
      (1 : ℝ) • μ.withDensityᵥ (fun x => ∑ i, c i * d i x) := by
    simpa only [one_smul,hEq] using hLaw
  simpa only [one_mul] using DensityPresentationComponents.affine_density_represents
    μ P R p q _ hp hq hgM hgI 1 hPath

/-- Use [measurability of the projection](hyp:hprojection), [the base density representing its actual law](hyp:hp), [the endpoint density representing its actual law](hyp:hq), [positivity of the number of directions](hyp:hm), [the nonzero endpoint amplitude](hyp:ha), [measurability of each original direction density](hyp:hdm), [integrability of each original direction density](hyp:hdi), [measurability of every plus training endpoint density](hyp:hfp), [measurability of every minus training endpoint density](hyp:hfm), [plus training endpoint agreement almost everywhere with the original affine densities](hyp:hpAE), [minus training endpoint agreement almost everywhere with the original affine densities](hyp:hnAE), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [the actual signed-law identity](hyp:hLaw). [The modulated common density represents the specified actual endpoint law](goal). -/
lemma commonModulatedFamily_represents {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (projection : X → Z) (hprojection : Measurable projection)
    (P R : ProbabilityMeasure X) (p q : X → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ R q)
    (m : ℕ) (hm : 0 < m) (d fp fm : Fin m → X → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hdm : ∀ i, Measurable (d i)) (hdi : ∀ i, Integrable (d i) μ)
    (hfp : ∀ i, Measurable (fp i)) (hfm : ∀ i, Measurable (fm i))
    (hpAE : ∀ i, fp i =ᵐ[μ] (fun x => p x + a * d i x))
    (hnAE : ∀ i, fm i =ᵐ[μ] (fun x => p x - a * d i x))
    (ψ : Fin m → Z → ℝ) (hψm : ∀ i, Measurable (ψ i))
    (hψb : ∀ i z, |ψ i z| ≤ 1) (t : Fin m → ℝ)
    (hLaw : (R : Measure X).toSignedMeasure = (P : Measure X).toSignedMeasure +
      ∑ i, t i • μ.withDensityᵥ (fun x => ψ i (projection x) * d i x)) :
    RepresentsDensity μ R (commonModulatedFamily projection fp fm a ψ t) := by
  have hdModM (i : Fin m) : Measurable (fun x => ψ i (projection x) * d i x) :=
    ((hψm i).comp hprojection).mul (hdm i)
  have hdModI (i : Fin m) : Integrable (fun x => ψ i (projection x) * d i x) μ :=
    bounded_modulation_integrable μ (d i) (fun x => ψ i (projection x)) (hdi i)
      ((hψm i).comp hprojection) 1 (fun x => hψb i (projection x))
  have hOld := finite_affine_density_represents μ P R p q hp hq m _ t hdModM hdModI hLaw
  have hAE := commonModulatedFamily_ae μ projection m hm p d fp fm a ha hpAE hnAE ψ t
  apply ParametricPathComponents.represents_density_congr_ae μ R _ _ hOld
    (commonModulatedFamily_measurable projection hprojection fp fm hfp hfm a ψ hψm t)
  simpa only [mul_assoc] using hAE


/-- Use [convexity of the raw slice class](hyp:hM), [the selected anchor densities forming an admissible presentation](hyp:hAnchor), [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [measurability and integrability of every training and target direction component](hyp:hd), [measurability of every plus training endpoint density](hyp:hfp), [measurability of every minus training endpoint density](hyp:hfm), [measurability of every plus target endpoint density](hyp:hqp), [measurability of every minus target endpoint density](hyp:hqm), [plus training endpoint agreement almost everywhere with the original affine densities](hyp:hpAE), [minus training endpoint agreement almost everywhere with the original affine densities](hyp:hnAE), [plus target endpoint agreement almost everywhere with the original affine densities](hyp:hqpAE), [minus target endpoint agreement almost everywhere with the original affine densities](hyp:hqnAE), [raw-class membership and integrability of all plus training slices together with integrability of the target slices](hyp:hSliceP), [raw-class membership and integrability of all minus training slices together with integrability of the target slices](hyp:hSliceN), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [the coordinatewise time bound a/m](hyp:ht), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the exact training signed affine law identity](hyp:hR), [the exact target signed affine law identity](hyp:hS). [The common training and target families give an admissible presentation of the specified actual model law pair, with the same represented laws and admissible integrable slices](goal). -/
lemma commonModulatedFamily_admissible_of_actual_laws
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q (ps P) (qs Q))
    (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a)
    (d : Fin m → RawDirection (Z₁ × Z₂) W)
    (hd : ∀ i, Measurable (d i).1 ∧ Integrable (d i).1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable (d i).2 ∧ Integrable (d i).2 (μ₁.prod μ₂))
    (fp fm : Fin m → (Z₁ × Z₂) × W → ℝ) (qp qm : Fin m → Z₁ × Z₂ → ℝ)
    (hfp : ∀ i, Measurable (fp i)) (hfm : ∀ i, Measurable (fm i))
    (hqp : ∀ i, Measurable (qp i)) (hqm : ∀ i, Measurable (qm i))
    (hpAE : ∀ i, fp i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => ps P x + a * (d i).1 x))
    (hnAE : ∀ i, fm i =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => ps P x - a * (d i).1 x))
    (hqpAE : ∀ i, qp i =ᵐ[μ₁.prod μ₂] (fun x => qs Q x + a * (d i).2 x))
    (hqnAE : ∀ i, qm i =ᵐ[μ₁.prod μ₂] (fun x => qs Q x - a * (d i).2 x))
    (hSliceP : ∀ i, ∀ᵐ z ∂μ₁,
      (fun zw : Z₂ × W => fp i ((z,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => fp i ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun v : Z₂ => qp i (z,v)) μ₂)
    (hSliceN : ∀ i, ∀ᵐ z ∂μ₁,
      (fun zw : Z₂ × W => fm i ((z,zw.1),zw.2)) ∈ M ∧
      Integrable (fun zw : Z₂ × W => fm i ((z,zw.1),zw.2)) (μ₂.prod μW) ∧
      Integrable (fun v : Z₂ => qm i (z,v)) μ₂)
    (ψ : Fin m → Z₁ → ℝ) (hψm : ∀ i, Measurable (ψ i)) (hψb : ∀ i z, |ψ i z| ≤ 1)
    (t : Fin m → ℝ) (ht : ∀ i, |t i| ≤ a / (m : ℝ))
    (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂))
    (hMember : (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (hR : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ i, t i • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ i x.1.1 * (d i).1 x))
    (hS : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ i, t i • (μ₁.prod μ₂).withDensityᵥ (fun x => ψ i x.1 * (d i).2 x)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling) R S
      (commonModulatedFamily (fun x : (Z₁ × Z₂) × W => x.1.1) fp fm a ψ t)
      (commonModulatedFamily (fun x : Z₁ × Z₂ => x.1) qp qm a ψ t) := by
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M ps qs coupling R S hMember
  refine ⟨hMember,?_,?_,?_⟩
  · exact commonModulatedFamily_represents ((μ₁.prod μ₂).prod μW) _
      (measurable_fst.comp measurable_fst) P R (ps P) (ps R) hAnchor.2.1 hSel.2.1
      m hm (fun i => (d i).1) fp fm a (ne_of_gt ha)
      (fun i => (hd i).1) (fun i => (hd i).2.1) hfp hfm hpAE hnAE ψ hψm hψb t hR
  · exact commonModulatedFamily_represents (μ₁.prod μ₂) _ measurable_fst
      Q S (qs Q) (qs S) hAnchor.2.2.1 hSel.2.2.1
      m hm (fun i => (d i).2) qp qm a (ne_of_gt ha)
      (fun i => (hd i).2.2.1) (fun i => (hd i).2.2.2) hqp hqm hqpAE hqnAE ψ hψm hψb t hS
  · exact commonModulatedFamily_slice_data μ₁ μ₂ μW M hM m hm a ha fp fm qp qm
      hSliceP hSliceN ψ hψb t ht


/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [the statistical training-density selector](hyp:ps), [the statistical target-density selector](hyp:qs), [the training-target law coupling](hyp:coupling), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the finite number of directions](hyp:m), [the finite family of paired training and target direction densities](hyp:d), [the common endpoint amplitude](hyp:a). [One common pair of measurable anchor densities and one finite family of measurable direction versions agree almost everywhere with the originals, present the anchor admissibly, and present every admitted actual modulated law pair admissibly throughout the a/m time box](goal). -/
structure CommonFiniteLawPresentation
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (m : ℕ) (d : Fin m → RawDirection (Z₁ × Z₂) W) (a : ℝ) where
  p0 : (Z₁ × Z₂) × W → ℝ
  q0 : Z₁ × Z₂ → ℝ
  e : Fin m → RawDirection (Z₁ × Z₂) W
  p0_ae : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] ps P
  q0_ae : q0 =ᵐ[μ₁.prod μ₂] qs Q
  e_ae : ∀ i, (e i).1 =ᵐ[((μ₁.prod μ₂).prod μW)] (d i).1 ∧
    (e i).2 =ᵐ[μ₁.prod μ₂] (d i).2
  p0_measurable : Measurable p0
  q0_measurable : Measurable q0
  e_measurable : ∀ i, Measurable (e i).1 ∧ Measurable (e i).2
  anchor_admissible : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
    (feasibleModel μ₁ μ₂ μW M ps qs coupling) P Q p0 q0
  admissible_family : ∀ (ψ : Fin m → Z₁ → ℝ), (∀ i, Measurable (ψ i)) →
    (∀ i z, |ψ i z| ≤ 1) → ∀ (t : Fin m → ℝ), (∀ i, |t i| ≤ a / (m : ℝ)) →
    ∀ (R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (S : ProbabilityMeasure (Z₁ × Z₂)),
    (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling →
    (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ i, t i • ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ i x.1.1 * (d i).1 x) →
    (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ i, t i • (μ₁.prod μ₂).withDensityᵥ (fun x => ψ i x.1 * (d i).2 x) →
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M
      (feasibleModel μ₁ μ₂ μW M ps qs coupling) R S
      (fun x => p0 x + ∑ i, (t i * ψ i x.1.1) * (e i).1 x)
      (fun x => q0 x + ∑ i, (t i * ψ i x.1) * (e i).2 x)


/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the raw training slice class](hyp:M), [convexity of the raw slice class](hyp:hM), [the statistical training-density selector](hyp:ps), [the statistical target-density selector](hyp:qs), [the training-target law coupling](hyp:coupling), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite number of directions](hyp:m), [positivity of the number of directions](hyp:hm), [the common endpoint amplitude](hyp:a), [positivity of the endpoint amplitude](hyp:ha), [the paired raw density direction](hyp:d), [measurability and integrability of every training and target direction component](hyp:hd), [the actual signed model-law paths on the full supplied time interval](hyp:hPaths). [The actual finite law paths determine one common anchor-and-direction presentation before multipliers and times vary; it represents the same signed directions and gives admissible families for every bounded modulation whose times lie in the internal a/m box and whose actual law pair lies in the model](goal). -/
noncomputable def commonFiniteLawPresentation_of_law_paths
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a)
    (d : Fin m → RawDirection (Z₁ × Z₂) W)
    (hd : ∀ i, Measurable (d i).1 ∧ Integrable (d i).1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable (d i).2 ∧ Integrable (d i).2 (μ₁.prod μ₂))
    (hPaths : ∀ i (t : ℝ), |t| ≤ a →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (d i).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ (d i).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling) :
    CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling P Q m d a := by
  classical
  have hAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M ps qs coupling P Q hMember
  have hPlus (i : Fin m) := hPaths i a (by rw [abs_of_pos ha])
  have hMinus (i : Fin m) := hPaths i (-a) (by rw [abs_neg,abs_of_pos ha])
  choose Pplus Qplus hp using hPlus
  choose Pminus Qminus hn using hMinus
  let fp (i : Fin m) := ps (Pplus i)
  let fm (i : Fin m) := ps (Pminus i)
  let qp (i : Fin m) := qs (Qplus i)
  let qm (i : Fin m) := qs (Qminus i)
  have hpAd (i : Fin m) := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M ps qs coupling (Pplus i) (Qplus i) (hp i).2.2
  have hnAd (i : Fin m) := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M ps qs coupling (Pminus i) (Qminus i) (hn i).2.2
  have hpAE (i : Fin m) : fp i =ᵐ[((μ₁.prod μ₂).prod μW)]
      (fun x => ps P x + a * (d i).1 x) :=
    DensityPresentationComponents.density_ae_eq_of_signed_affine _ P (Pplus i) _ _ _
      hAnchor.2.1 (hpAd i).2.1 (hd i).2.1 a (hp i).1
  have hnAE (i : Fin m) : fm i =ᵐ[((μ₁.prod μ₂).prod μW)]
      (fun x => ps P x - a * (d i).1 x) := by
    simpa only [neg_mul,sub_eq_add_neg] using
      DensityPresentationComponents.density_ae_eq_of_signed_affine _ P (Pminus i) _ _ _
        hAnchor.2.1 (hnAd i).2.1 (hd i).2.1 (-a) (hn i).1
  have hqpAE (i : Fin m) : qp i =ᵐ[μ₁.prod μ₂]
      (fun x => qs Q x + a * (d i).2 x) :=
    DensityPresentationComponents.density_ae_eq_of_signed_affine _ Q (Qplus i) _ _ _
      hAnchor.2.2.1 (hpAd i).2.2.1 (hd i).2.2.2 a (hp i).2.1
  have hqnAE (i : Fin m) : qm i =ᵐ[μ₁.prod μ₂]
      (fun x => qs Q x - a * (d i).2 x) := by
    simpa only [neg_mul,sub_eq_add_neg] using
      DensityPresentationComponents.density_ae_eq_of_signed_affine _ Q (Qminus i) _ _ _
        hAnchor.2.2.1 (hnAd i).2.2.1 (hd i).2.2.2 (-a) (hn i).2.1
  have hFP (i : Fin m) : Measurable (fp i) := (hpAd i).2.1.1
  have hFM (i : Fin m) : Measurable (fm i) := (hnAd i).2.1.1
  have hQP (i : Fin m) : Measurable (qp i) := (hpAd i).2.2.1.1
  have hQM (i : Fin m) : Measurable (qm i) := (hnAd i).2.2.1.1
  have hFamily := commonModulatedFamily_admissible_of_actual_laws
    μ₁ μ₂ μW M hM ps qs coupling P Q hAnchor m hm a ha d hd fp fm qp qm
    hFP hFM hQP hQM hpAE hnAE hqpAE hqnAE
    (fun i => (hpAd i).2.2.2) (fun i => (hnAd i).2.2.2)
  have hZero : ∀ i : Fin m, |(0 : ℝ)| ≤ a / (m : ℝ) := by
    intro _
    simp only [abs_zero]
    positivity
  have hBase := hFamily (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ => by norm_num) (fun _ => 0) hZero P Q hMember
    (by simp) (by simp)
  have hZeroP : commonModulatedFamily (fun x : (Z₁ × Z₂) × W => x.1.1)
      fp fm a (fun _ _ => 0) (fun _ => 0) = commonAnchor fp fm := by
    funext x
    simp [commonModulatedFamily]
  have hZeroQ : commonModulatedFamily (fun x : Z₁ × Z₂ => x.1)
      qp qm a (fun _ _ => 0) (fun _ => 0) = commonAnchor qp qm := by
    funext x
    simp [commonModulatedFamily]
  rw [hZeroP,hZeroQ] at hBase
  refine { p0 := commonAnchor fp fm
           q0 := commonAnchor qp qm
           e := fun i => (commonDirection fp fm a i, commonDirection qp qm a i)
           p0_ae := commonAnchor_ae _ m hm (ps P) (fun i => (d i).1) fp fm a hpAE hnAE
           q0_ae := commonAnchor_ae _ m hm (qs Q) (fun i => (d i).2) qp qm a hqpAE hqnAE
           e_ae := fun i => ⟨commonDirection_ae _ (ps P) _ fp fm a (ne_of_gt ha) hpAE hnAE i,
             commonDirection_ae _ (qs Q) _ qp qm a (ne_of_gt ha) hqpAE hqnAE i⟩
           p0_measurable := commonAnchor_measurable fp fm hFP hFM
           q0_measurable := commonAnchor_measurable qp qm hQP hQM
           e_measurable := fun i => ⟨commonDirection_measurable fp fm hFP hFM a i,
             commonDirection_measurable qp qm hQP hQM a i⟩
           anchor_admissible := ?_
           admissible_family := ?_ }
  · exact hBase
  · intro ψ hψm hψb t ht R S hRS hR hS
    exact hFamily ψ hψm hψb t ht R S hRS hR hS

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part0

section CommonCase1Part1


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]


/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the two paired raw density directions](hyp:d,e), [the two rectangle time caps](hyp:a,b). [Every pair of times in the stated rectangle has probability laws in the fixed model with the exact two-direction signed affine identities in both populations](goal). -/
def LawRectangle
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (a b : ℝ) : Prop :=
  ∀ s t : ℝ, |s| ≤ a → |t| ≤ b →
    ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
          s • ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1 +
          t • ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1 ∧
      (S : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
          s • (μ₁.prod μ₂).withDensityᵥ d.2 +
          t • (μ₁.prod μ₂).withDensityᵥ e.2 ∧ (R,S) ∈ model


/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:P), [the target anchor law](hyp:Q), [the four paired source directions](hyp:d₀,d₁,e₀,e₁), [the common time cap](hyp:ct). [Every measurable slicing multiplier bounded by one gives the two prescribed law rectangles on the full time cap whenever the respective modulated direction pair is centered](goal). -/
-- @node: ass:two-step-feasibility
def LawTwoStepFeasibility
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ) : Prop :=
  ∀ ψ : Z₁ → ℝ, Measurable ψ → (∀ z, |ψ z| ≤ 1) →
    (RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) →
      LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ d₀) (modulateRaw ψ d₁) ct ct) ∧
    (RawCentered μ₁ μ₂ μW (modulateRaw ψ e₀) →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ e₁) →
      LawRectangle μ₁ μ₂ μW model P Q (modulateRaw ψ e₀) (modulateRaw ψ e₁) ct ct)


/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:Phat), [the target anchor law](hyp:Qhat), [the statistical training-density selector](hyp:p), [the statistical target-density selector](hyp:q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the two-law target functional](hyp:χ), [the law-indexed regression L2 classes](hyp:γClass), [the law-pair-indexed auxiliary L2 classes](hyp:αClass), [the flags requiring modulation closure and diagonal curvature](hyp:modulated,quadratic). [The proposition requires four finite feasible directions and one nonzero parametric direction, statistical nuisance invariance, law-level two-step rectangles and nonzero mixed curvature; the two flags additionally require modulation closure and nonzero diagonal target curvature](goal). -/
def SourceMainDirectionsWithLaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (modulated quadratic : Bool) : Prop :=
  ∃ (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W) (ct : ℝ),
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀ d₁ e₀ e₁ ct ∧
    LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct ∧
    LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct ∧
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁ ∧
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG normK χ dc ∧
    (modulated = true → Assumptions.MainModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) ∧
    (quadratic = true → Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)

-- keep: Currently unused saved-checkpoint/API compatibility endpoint SourceMainDirectionsExistLaw in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [the slicing reference measure](hyp:μ₁), [the second-coordinate reference measure](hyp:μ₂), [the outcome reference measure](hyp:μW), [the candidate law-pair model](hyp:model), [the training anchor law](hyp:Phat), [the target anchor law](hyp:Qhat), [the statistical training-density selector](hyp:p), [the statistical target-density selector](hyp:q), [the training signed-direction size function](hyp:normG), [the target signed-direction size function](hyp:normK), [the two-law target functional](hyp:χ), [the law-indexed regression L2 classes](hyp:γClass), [the law-pair-indexed auxiliary L2 classes](hyp:αClass). [The source direction-existence condition is the law-level direction package with both optional flags false: finite feasible directions, statistical invariance, law rectangles, mixed curvature and a nonzero parametric direction are required](goal). -/
def SourceMainDirectionsExistLaw
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂)) : Prop :=
  SourceMainDirectionsWithLaw μ₁ μ₂ μW model Phat Qhat p q normG normK χ γClass αClass false false

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part1

section CommonCase1Part2


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- Use [almost-everywhere equality of the training anchor densities](hyp:hp). [The essential-supremum density distance from any test density is unchanged when its anchor density is replaced almost everywhere](goal). -/
lemma densityDistance_anchor_congr {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p p0 : X → ℝ) (hp : p0 =ᵐ[μ] p) (f : X → ℝ) :
    densityDistance μ f p0 = densityDistance μ f p := by
  unfold densityDistance
  apply eLpNorm_congr_ae
  filter_upwards [hp] with x hx
  rw [hx]

section Reference
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
  (phat p0 : (Z₁ × Z₂) × W → ℝ) (qhat q0 : Z₁ × Z₂ → ℝ) (r : ℝ)
  (hp : p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat) (hq : q0 =ᵐ[μ₁.prod μ₂] qhat)

include hp hq

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the regular-base predicate unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma regularBase_anchor_congr :
    RegularBase μ₁ μ₂ μW M model p0 q0 r = RegularBase μ₁ μ₂ μW M model phat qhat r := by
  funext P Q p q
  apply propext
  simp only [RegularBase,densityDistance_anchor_congr _ phat p0 hp,
    densityDistance_anchor_congr _ qhat q0 hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the regular-segment predicate unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma regularSegment_anchor_congr :
    RegularSegment μ₁ μ₂ μW M model p0 q0 r = RegularSegment μ₁ μ₂ μW M model phat qhat r := by
  funext P Q p q d a
  apply propext
  simp only [RegularSegment,regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the regular-rectangle predicate unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma regularRectangle_anchor_congr :
    RegularRectangle μ₁ μ₂ μW M model p0 q0 r = RegularRectangle μ₁ μ₂ μW M model phat qhat r := by
  funext P Q p q d e
  apply propext
  simp only [RegularRectangle,densityDistance_anchor_congr _ phat p0 hp,
    densityDistance_anchor_congr _ qhat q0 hq]

variable (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the local-direction predicate unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma localDirection_anchor_congr :
    LocalDirection μ₁ μ₂ μW M model p0 q0 normG normK r =
      LocalDirection μ₁ μ₂ μW M model phat qhat normG normK r := by
  funext P Q p q d
  apply propext
  simp only [LocalDirection,regularSegment_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the full regularity feasible-path domain unchanged at the same path cap](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma feasiblePathDomain_anchor_congr (ct : ℝ) :
    Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p0 q0 normG normK r ct =
      Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model phat qhat normG normK r ct := by
  funext P Q p q d a t
  apply propext
  simp only [Assumptions.RegularityFeasiblePathDomain,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularSegment_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the target first and mixed second differentiability condition unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma targetTwiceDifferentiable_anchor_congr
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ) :
    Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG normK χ r =
      Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK χ r := by
  apply propext
  simp only [Assumptions.TargetTwiceDifferentiable,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularRectangle_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the target Hessian and Hessian-variation bounds unchanged at the same constants](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma targetHessianBounds_anchor_congr
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (ct L₂ L₃ : ℝ) :
    Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK χ r ct L₂ L₃ =
      Assumptions.TargetHessianBounds μ₁ μ₂ μW M model phat qhat normG normK χ r ct L₂ L₃ := by
  apply propext
  simp only [Assumptions.TargetHessianBounds,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularRectangle_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    feasiblePathDomain_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK ct]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the first and mixed second nuisance differentiability condition unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma nuisanceTwiceDifferentiable_anchor_congr
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) :
    Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG normK r valueγ valueα =
      Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model phat qhat normG normK r valueγ valueα := by
  apply propext
  simp only [Assumptions.NuisanceTwiceDifferentiable,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularRectangle_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the nuisance derivative bounds unchanged under the same training marginal and constants](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma nuisanceDerivativesBounded_anchor_congr
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (L₁ L₂ : ℝ) :
    Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂ =
      Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat phat qhat normG normK r valueγ valueα L₁ L₂ := by
  apply propext
  simp only [Assumptions.NuisanceDerivativesBounded,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularRectangle_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the nuisance Taylor remainder bounds unchanged at the same cap and coefficient](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma nuisanceTaylorRemainders_anchor_congr
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (ct L₂ : ℝ) :
    Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0 normG normK r ct valueγ valueα L₂ =
      Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat phat qhat normG normK r ct valueγ valueα L₂ := by
  apply propext
  simp only [Assumptions.NuisanceTaylorRemainders,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    feasiblePathDomain_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK ct]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the first nuisance-derivative variation bound unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma firstDerivativeChanges_anchor_congr
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) (ct L₁ : ℝ) :
    Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG normK r ct valueγ valueα L₁ =
      Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat phat qhat normG normK r ct valueγ valueα L₁ := by
  apply propext
  simp only [Assumptions.FirstDerivativeChanges,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    feasiblePathDomain_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK ct,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK]

/-- [Replacing both reference anchor densities by almost-everywhere equal versions leaves the dominated differentiation-of-slice-integrals condition unchanged](goal). The replacement anchor densities are assumed equal almost everywhere in the surrounding section. -/
lemma sliceDifferentiationUnderIntegral_anchor_congr
    (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ) :
    Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ =
      Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model phat qhat normG normK r Φ := by
  apply propext
  simp only [Assumptions.SliceDifferentiationUnderIntegral,
    regularBase_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq,
    localDirection_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq normG normK,
    regularRectangle_anchor_congr μ₁ μ₂ μW M model phat p0 qhat q0 r hp hq]
end Reference

end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
/-- Use [the alternate training density representing the same anchor law](hyp:hp0), [the alternate target density representing the same anchor law](hyp:hq0), [almost-everywhere equality of the training anchor densities](hyp:hp), [almost-everywhere equality of the target anchor densities](hyp:hq). [The alternate represented anchor densities satisfy the same positive lower and upper bounds almost everywhere](goal). -/
lemma anchorDensityBounds_of_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (p p0 : Z × W → ℝ) (q q0 : Z → ℝ) (b₀ b₁ : ℝ)
    (h : Assumptions.AnchorDensityBounds μ ν P Q p q b₀ b₁)
    (hp0 : RepresentsDensity μ P p0) (hq0 : RepresentsDensity ν Q q0)
    (hp : p0 =ᵐ[μ] p) (hq : q0 =ᵐ[ν] q) :
    Assumptions.AnchorDensityBounds μ ν P Q p0 q0 b₀ b₁ := by
  refine ⟨hp0,hq0,h.2.2.1,h.2.2.2.1,?_,?_⟩
  · filter_upwards [hp,h.2.2.2.2.1] with x hx hb
    rw [hx]
    exact hb
  · filter_upwards [hq,h.2.2.2.2.2] with x hx hb
    rw [hx]
    exact hb
end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part2

section CommonCase1Part3


open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)

/-- Use [almost-everywhere equality of the training direction densities](hyp:hG), [almost-everywhere equality of the target direction densities](hyp:hK). [Scaling both direction pairs by the same real scalar preserves their componentwise almost-everywhere equality](goal). -/
lemma scaleRaw_congr_ae (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) (c : ℝ) :
    (scaleRaw c e).1 =ᵐ[((μ₁.prod μ₂).prod μW)] (scaleRaw c d).1 ∧
    (scaleRaw c e).2 =ᵐ[μ₁.prod μ₂] (scaleRaw c d).2 := by
  constructor
  · filter_upwards [hG] with x hx
    simp only [scaleRaw,hx]
  · filter_upwards [hK] with x hx
    simp only [scaleRaw,hx]

/-- Use [almost-everywhere equality of the training direction densities](hyp:hG), [almost-everywhere equality of the target direction densities](hyp:hK). [Modulating both direction pairs by the same slicing multiplier preserves their componentwise almost-everywhere equality](goal). -/
lemma modulateRaw_congr_ae (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) (ψ : Z₁ → ℝ) :
    (modulateRaw ψ e).1 =ᵐ[((μ₁.prod μ₂).prod μW)] (modulateRaw ψ d).1 ∧
    (modulateRaw ψ e).2 =ᵐ[μ₁.prod μ₂] (modulateRaw ψ d).2 := by
  constructor
  · filter_upwards [hG] with x hx
    simp only [modulateRaw,hx]
  · filter_upwards [hK] with x hx
    simp only [modulateRaw,hx]

/-- Use [almost-everywhere equality of the training direction densities](hyp:hG), [almost-everywhere equality of the target direction densities](hyp:hK). [The training-plus-target signed-direction size is unchanged by componentwise almost-everywhere replacement](goal). -/
lemma rawDirectionNorm_congr_ae (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) :
    rawDirectionNorm μ₁ μ₂ μW normG normK e = rawDirectionNorm μ₁ μ₂ μW normG normK d := by
  unfold rawDirectionNorm
  rw [WithDensityᵥEq.congr_ae hG,WithDensityᵥEq.congr_ae hK]

/-- Use [almost-everywhere equality of the training direction densities](hyp:hG), [almost-everywhere equality of the target direction densities](hyp:hK). [The normalized direction pairs remain componentwise equal almost everywhere after replacing their raw densities by equal versions](goal). -/
lemma normalizedRawDirection_congr_ae (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2) :
    (normalizedRawDirection μ₁ μ₂ μW normG normK e).1 =ᵐ[((μ₁.prod μ₂).prod μW)]
      (normalizedRawDirection μ₁ μ₂ μW normG normK d).1 ∧
    (normalizedRawDirection μ₁ μ₂ μW normG normK e).2 =ᵐ[μ₁.prod μ₂]
      (normalizedRawDirection μ₁ μ₂ μW normG normK d).2 := by
  unfold normalizedRawDirection
  rw [rawDirectionNorm_congr_ae μ₁ μ₂ μW normG normK d e hG hK]
  exact scaleRaw_congr_ae μ₁ μ₂ μW d e hG hK _

/-- Use [almost-everywhere equality of the first training direction densities](hyp:hG₀), [almost-everywhere equality of the first target direction densities](hyp:hK₀), [almost-everywhere equality of the second training direction densities](hyp:hG₁), [almost-everywhere equality of the second target direction densities](hyp:hK₁). [The mixed second raw target derivative is unchanged when both direction pairs are replaced componentwise almost everywhere](goal). -/
lemma targetSecondRaw_congr_ae
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
    (hG₀ : e₀.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1) (hK₀ : e₀.2 =ᵐ[μ₁.prod μ₂] d₀.2)
    (hG₁ : e₁.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1) (hK₁ : e₁.2 =ᵐ[μ₁.prod μ₂] d₁.2) :
    targetSecondRaw μ₁ μ₂ μW P Q χ e₀ e₁ = targetSecondRaw μ₁ μ₂ μW P Q χ d₀ d₁ := by
  unfold targetSecondRaw
  rw [WithDensityᵥEq.congr_ae hG₀,WithDensityᵥEq.congr_ae hK₀,
    WithDensityᵥEq.congr_ae hG₁,WithDensityᵥEq.congr_ae hK₁]

/-- Use [almost-everywhere equality of the first training direction densities](hyp:hG₀), [almost-everywhere equality of the first target direction densities](hyp:hK₀), [almost-everywhere equality of the second training direction densities](hyp:hG₁), [almost-everywhere equality of the second target direction densities](hyp:hK₁). [Both oriented Case1 direction pairs remain componentwise equal almost everywhere after replacing their inputs by equal versions](goal). -/
lemma orientedCase1Directions_congr_ae
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
    (hG₀ : e₀.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1) (hK₀ : e₀.2 =ᵐ[μ₁.prod μ₂] d₀.2)
    (hG₁ : e₁.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1) (hK₁ : e₁.2 =ᵐ[μ₁.prod μ₂] d₁.2) :
    let old := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ d₀ d₁
    let new := orientedCase1Directions μ₁ μ₂ μW normG normK P Q χ e₀ e₁
    new.1.1 =ᵐ[((μ₁.prod μ₂).prod μW)] old.1.1 ∧
    new.1.2 =ᵐ[μ₁.prod μ₂] old.1.2 ∧
    new.2.1 =ᵐ[((μ₁.prod μ₂).prod μW)] old.2.1 ∧
    new.2.2 =ᵐ[μ₁.prod μ₂] old.2.2 := by
  have hn₀ := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK d₀ e₀ hG₀ hK₀
  have hn₁ := normalizedRawDirection_congr_ae μ₁ μ₂ μW normG normK d₁ e₁ hG₁ hK₁
  have hI := targetSecondRaw_congr_ae μ₁ μ₂ μW P Q χ _ _ _ _ hn₀.1 hn₀.2 hn₁.1 hn₁.2
  dsimp only [orientedCase1Directions]
  rw [hI]
  have hs := scaleRaw_congr_ae μ₁ μ₂ μW _ _ hn₁.1 hn₁.2
    (Real.sign (targetSecondRaw μ₁ μ₂ μW P Q χ
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₀)
      (normalizedRawDirection μ₁ μ₂ μW normG normK d₁)))
  exact ⟨hn₀.1,hn₀.2,hs.1,hs.2⟩

/-- Use [almost-everywhere equality of the first training direction densities](hyp:hG₀), [almost-everywhere equality of the first target direction densities](hyp:hK₀), [almost-everywhere equality of the second training direction densities](hyp:hG₁), [almost-everywhere equality of the second target direction densities](hyp:hK₁). [The actual two-parameter alternative probability-law pair is unchanged by componentwise almost-everywhere replacement of both direction densities](goal). -/
lemma rawAlternativeLaws_congr_ae
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W)
    (hG₀ : e₀.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₀.1) (hK₀ : e₀.2 =ᵐ[μ₁.prod μ₂] d₀.2)
    (hG₁ : e₁.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d₁.1) (hK₁ : e₁.2 =ᵐ[μ₁.prod μ₂] d₁.2)
    (ψ : Z₁ → ℝ) (s t : ℝ) :
    rawAlternativeLaws μ₁ μ₂ μW P Q e₀ e₁ ψ s t =
      rawAlternativeLaws μ₁ μ₂ μW P Q d₀ d₁ ψ s t := by
  have hm₀ := modulateRaw_congr_ae μ₁ μ₂ μW d₀ e₀ hG₀ hK₀ ψ
  have hm₁ := modulateRaw_congr_ae μ₁ μ₂ μW d₁ e₁ hG₁ hK₁ ψ
  unfold rawAlternativeLaws
  rw [WithDensityᵥEq.congr_ae hm₀.1,WithDensityᵥEq.congr_ae hm₀.2,
    WithDensityᵥEq.congr_ae hm₁.1,WithDensityᵥEq.congr_ae hm₁.2]

/-- Use [almost-everywhere equality of the training direction densities](hyp:hG), [almost-everywhere equality of the target direction densities](hyp:hK). [The centered slicing-modulation path condition passes to a componentwise almost-everywhere equal direction pair](goal). -/
lemma Z1ModulationPath_congr_ae
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2)
    (h : Assumptions.Z1ModulationPath μ₁ μ₂ μW model P Q d.1 d.2) :
    Assumptions.Z1ModulationPath μ₁ μ₂ μW model P Q e.1 e.2 := by
  obtain ⟨r,hr,hAll⟩ := h
  refine ⟨r,hr,?_⟩
  intro ψ hψ hb
  have hm := modulateRaw_congr_ae μ₁ μ₂ μW d e hG hK ψ
  have hGm := WithDensityᵥEq.congr_ae hm.1
  have hKm := WithDensityᵥEq.congr_ae hm.2
  simp only [modulateRaw] at hGm hKm
  simp only [hGm,hKm]
  exact hAll ψ hψ hb

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part3

section CommonCase1Part4


open Filter
open scoped Topology NNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- Use [the nonnegative regression and auxiliary error radii](hyp:εγ,εα), [the auxiliary-radius scale lying below the first cap](hyp:ha), [the auxiliary-radius scale lying below the second cap](hyp:hb). [The Case1 scale pair is identical for the two caps when the auxiliary-radius scale lies below both caps](goal). -/
lemma case1Scales_cap_eq_of_small
    (εγ εα : ℝ≥0) (L₁ L₂ Lχ₂ I a b : ℝ)
    (ha : (εα : ℝ) / (8 * (L₁ + L₂ + 1)) ≤ a)
    (hb : (εα : ℝ) / (8 * (L₁ + L₂ + 1)) ≤ b) :
    Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I a =
      Definitions.Case1Scales εγ εα L₁ L₂ Lχ₂ I b := by
  dsimp only [Definitions.Case1Scales]
  rw [min_eq_left ha,min_eq_left hb]

/-- Use [the indexed families of nonnegative nuisance radii](hyp:εγ,εα), [positivity of the first cap](hyp:ha), [positivity of the second cap](hyp:hb), [the auxiliary-radius sequence tending to zero](hyp:hvanish). [For any two positive caps, the Case1 scale pairs eventually agree when the auxiliary-radius sequence tends to zero](goal). -/
lemma case1Scales_eventually_cap_eq
    (εγ εα : ℕ → ℝ≥0) (L₁ L₂ Lχ₂ I a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hvanish : Filter.Tendsto (fun N => (εα N : ℝ)) Filter.atTop (nhds 0)) :
    ∀ᶠ N in Filter.atTop,
      Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a =
        Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I b := by
  let C := 8 * (L₁ + L₂ + 1)
  have hT : Filter.Tendsto (fun N => (εα N : ℝ) / C) Filter.atTop (nhds 0) := by
    simpa only [zero_div] using hvanish.div_const C
  have hSmall : ∀ᶠ N in Filter.atTop, (εα N : ℝ) / C < min a b :=
    hT.eventually (gt_mem_nhds (lt_min ha hb))
  filter_upwards [hSmall] with N hN
  exact case1Scales_cap_eq_of_small (εγ N) (εα N) L₁ L₂ Lχ₂ I a b
    (hN.le.trans (min_le_left _ _)) (hN.le.trans (min_le_right _ _))

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part4

section CommonCase1Part5
/-! Append after CommonDensityFamily with internal scratch imports removed.
No new source assumption: the certificate argument below is an internal helper;
the source-facing wrapper constructs it from actual endpoint law paths. -/
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal

/-- Use [the two direction indices](hyp:i,j), [the two real perturbation times](hyp:s,t), [the coefficient index](hyp:k). [The coefficient vector places time s at index i and time t at index j, adding the two contributions when the indices coincide](goal). -/
def pairCoefficients {m : ℕ} (i j : Fin m) (s t : ℝ) (k : Fin m) : ℝ :=
  (if k = i then s else 0) + (if k = j then t else 0)

/-- [The finite linear combination using the two-index coefficient vector equals s times the i-th vector plus t times the j-th vector](goal). -/
lemma pairCoefficients_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (f : Fin m → E) (i j : Fin m) (s t : ℝ) :
    (∑ k, pairCoefficients i j s t k • f k) = s • f i + t • f j := by
  classical
  simp [pairCoefficients,add_smul,ite_smul,Finset.sum_add_distrib]

/-- Use [distinctness of the two selected direction indices](hyp:hij), [the first time bounded in absolute value by r](hyp:hs), [the second time bounded in absolute value by r](hyp:ht). [Every coefficient has absolute value at most r when the two indices are distinct and both times have absolute value at most r](goal). -/
lemma pairCoefficients_bound {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    (s t r : ℝ) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ∀ k, |pairCoefficients i j s t k| ≤ r := by
  intro k
  by_cases hki : k = i
  · subst k
    simpa [pairCoefficients,hij] using hs
  · by_cases hkj : k = j
    · subst k
      simpa [pairCoefficients,Ne.symm hij] using ht
    · simpa [pairCoefficients,hki,hkj] using (abs_nonneg s).trans hs

/-- [The finite affine density with the two-index coefficient vector equals the literal two-parameter density in directions i and j](goal). -/
lemma pairCoefficients_density {X : Type*} {m : ℕ}
    (p : X → ℝ) (f : Fin m → X → ℝ) (i j : Fin m) (s t : ℝ) :
    (fun x => p x + ∑ k, pairCoefficients i j s t k * f k x) =
      Definitions.twoParameterDensity p (f i) (f j) s t := by
  funext x
  have h := pairCoefficients_sum (fun k => f k x) i j s t
  simpa only [Definitions.twoParameterDensity,smul_eq_mul,add_assoc] using
    congrArg (fun y => p x + y) h

/-- Use [distinctness of the two selected direction indices](hyp:hij), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [the actual signed model-law rectangles on the stated time box](hyp:hLawRect). [The fixed common finite presentation supplies an admissible literal rectangle for the two selected modulated common directions throughout the a/m box, representing the specified actual law rectangle](goal). -/
lemma commonFinite_pair_presented_rectangle
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (m : ℕ) (d : Fin m → RawDirection (Z₁ × Z₂) W) (a : ℝ)
    (C : CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling P Q m d a)
    (i j : Fin m) (hij : i ≠ j) (ψ : Z₁ → ℝ)
    (hψm : Measurable ψ) (hψb : ∀ z, |ψ z| ≤ 1)
    (hLawRect : ∀ s t : ℝ, |s| ≤ a / (m : ℝ) → |t| ≤ a / (m : ℝ) →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
            s • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d i)).1 +
            t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d j)).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
            s • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d i)).2 +
            t • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d j)).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling) :
    PresentedRectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
      P Q C.p0 C.q0 (modulateRaw ψ (C.e i)) (modulateRaw ψ (C.e j))
      (a / (m : ℝ)) (a / (m : ℝ)) := by
  intro s t hs ht
  obtain ⟨R,S,hR,hS,hMember⟩ := hLawRect s t hs ht
  have hRsum : (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
      (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
        ∑ k, pairCoefficients i j s t k • ((μ₁.prod μ₂).prod μW).withDensityᵥ
          (fun x => ψ x.1.1 * (d k).1 x) := by
    rw [pairCoefficients_sum]
    simpa only [modulateRaw,add_assoc] using hR
  have hSsum : (S : Measure (Z₁ × Z₂)).toSignedMeasure =
      (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
        ∑ k, pairCoefficients i j s t k • (μ₁.prod μ₂).withDensityᵥ
          (fun x => ψ x.1 * (d k).2 x) := by
    rw [pairCoefficients_sum]
    simpa only [modulateRaw,add_assoc] using hS
  have hAd := C.admissible_family (fun _ => ψ) (fun _ => hψm) (fun _ => hψb)
    (pairCoefficients i j s t) (pairCoefficients_bound i j hij s t _ hs ht)
    R S hMember hRsum hSsum
  have hG (k : Fin m) : ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (C.e k)).1 =
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d k)).1 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [(C.e_ae k).1] with x hx
    dsimp only [modulateRaw]
    rw [hx]
  have hK (k : Fin m) : (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (C.e k)).2 =
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d k)).2 := by
    apply WithDensityᵥEq.congr_ae
    filter_upwards [(C.e_ae k).2] with x hx
    dsimp only [modulateRaw]
    rw [hx]
  have hpEq : (fun x => C.p0 x + ∑ k, (pairCoefficients i j s t k * ψ x.1.1) * (C.e k).1 x) =
      Definitions.twoParameterDensity C.p0 (modulateRaw ψ (C.e i)).1
        (modulateRaw ψ (C.e j)).1 s t := by
    simpa only [modulateRaw,mul_assoc] using pairCoefficients_density C.p0
      (fun k x => ψ x.1.1 * (C.e k).1 x) i j s t
  have hqEq : (fun x => C.q0 x + ∑ k, (pairCoefficients i j s t k * ψ x.1) * (C.e k).2 x) =
      Definitions.twoParameterDensity C.q0 (modulateRaw ψ (C.e i)).2
        (modulateRaw ψ (C.e j)).2 s t := by
    simpa only [modulateRaw,mul_assoc] using pairCoefficients_density C.q0
      (fun k x => ψ x.1 * (C.e k).2 x) i j s t
  refine ⟨R,S,?_,?_,?_⟩
  · rw [hG i,hG j]
    exact hR
  · rw [hK i,hK j]
    exact hS
  · rw [hpEq,hqEq] at hAd
    exact hAd

end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal

-- keep: Currently unused saved-checkpoint/API compatibility endpoint source_law_paths_common_pair_rectangle in AlignmentV2CommonMainComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [positivity of the number of directions](hyp:hm), [positivity of the endpoint amplitude](hyp:ha), [measurability and integrability of every training and target direction component](hyp:hd), [the actual signed model-law paths on the full supplied time interval](hyp:hPaths), [distinctness of the two selected direction indices](hyp:hij), [measurability of the slicing multipliers](hyp:hψm), [the absolute bound one on the slicing multipliers](hyp:hψb), [the actual signed model-law rectangles on the stated time box](hyp:hLawRect). [The common presentation constructed from the finite law paths supplies the corresponding admissible two-direction modulated rectangle throughout the a/m box](goal). -/
lemma source_law_paths_common_pair_rectangle
    {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (hMember : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a)
    (d : Fin m → RawDirection (Z₁ × Z₂) W)
    (hd : ∀ i, Measurable (d i).1 ∧ Integrable (d i).1 ((μ₁.prod μ₂).prod μW) ∧
      Measurable (d i).2 ∧ Integrable (d i).2 (μ₁.prod μ₂))
    (hPaths : ∀ i (t : ℝ), |t| ≤ a →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (d i).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • (μ₁.prod μ₂).withDensityᵥ (d i).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling)
    (i j : Fin m) (hij : i ≠ j) (ψ : Z₁ → ℝ)
    (hψm : Measurable ψ) (hψb : ∀ z, |ψ z| ≤ 1)
    (hLawRect : ∀ s t : ℝ, |s| ≤ a / (m : ℝ) → |t| ≤ a / (m : ℝ) →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
            s • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d i)).1 +
            t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ (d j)).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Q : Measure (Z₁ × Z₂)).toSignedMeasure +
            s • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d i)).2 +
            t • (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ (d j)).2 ∧
        (R,S) ∈ feasibleModel μ₁ μ₂ μW M ps qs coupling) :
    let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling
      P Q hMember m hm a ha d hd hPaths
    PresentedRectangle μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M ps qs coupling)
      P Q C.p0 C.q0 (modulateRaw ψ (C.e i)) (modulateRaw ψ (C.e j))
      (a / (m : ℝ)) (a / (m : ℝ)) := by
  let C := commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling
    P Q hMember m hm a ha d hd hPaths
  exact commonFinite_pair_presented_rectangle μ₁ μ₂ μW M ps qs coupling P Q m d a C
    i j hij ψ hψm hψb hLawRect

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part5

section CommonCase1Part6
/-! Append after CommonDensityFamily, the law-only predicates, PairRectangleBridge
and DirectionVersionTransport. All source data retain the same model and target.
The four finite directions share one constructed anchor before ψ/time/partition. -/
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

/-- Use [the four paired source directions](hyp:d₀,d₁,e₀,e₁). [The finite four-direction array lists d₀, d₁, e₀ and e₁ in that order](goal). -/
def mainFourDirections (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) :
    Fin 4 → RawDirection (Z₁ × Z₂) W := ![d₀,d₁,e₀,e₁]

omit [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W] in
/-- [Every element of the four-direction array is one of its four supplied directions](goal). -/
lemma mainFourDirections_mem (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (i : Fin 4) :
    mainFourDirections d₀ d₁ e₀ e₁ i ∈ ({d₀,d₁,e₀,e₁} : Set (RawDirection (Z₁ × Z₂) W)) := by
  fin_cases i <;> simp [mainFourDirections]

section Main
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M ps qs coupling

/-- Use [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw). [Every direction in the four-direction array has actual model probability-law paths throughout the original time cap, with the exact training and target signed-law identities](goal). -/
lemma mainFour_law_paths
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    ∀ i (t : ℝ), |t| ≤ ct →
      ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W), ∃ S : ProbabilityMeasure (Z₁ × Z₂),
        (R : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
          (Phat : Measure ((Z₁ × Z₂) × W)).toSignedMeasure +
            t • ((μ₁.prod μ₂).prod μW).withDensityᵥ (mainFourDirections d₀ d₁ e₀ e₁ i).1 ∧
        (S : Measure (Z₁ × Z₂)).toSignedMeasure =
          (Qhat : Measure (Z₁ × Z₂)).toSignedMeasure +
            t • (μ₁.prod μ₂).withDensityᵥ (mainFourDirections d₀ d₁ e₀ e₁ i).2 ∧ (R,S) ∈ model := by
  have hCenter (d : RawDirection (Z₁ × Z₂) W) (hd : d ∈ ({d₀,d₁,e₀,e₁} : Set _)) :
      RawCentered μ₁ μ₂ μW (modulateRaw (fun _ => 1) d) := by
    have h := (hDirs.2 d hd).2.density
    simpa only [RawCentered,modulateRaw,one_mul] using And.intro h.1 h.2.1
  have hOne := hLaw (fun _ => 1) measurable_const (fun _ => by norm_num)
  have hG : LawRectangle μ₁ μ₂ μW model Phat Qhat d₀ d₁ ct ct := by
    simpa only [modulateRaw,one_mul,Prod.eta] using
      hOne.1 (hCenter d₀ (by simp)) (hCenter d₁ (by simp))
  have hE : LawRectangle μ₁ μ₂ μW model Phat Qhat e₀ e₁ ct ct := by
    simpa only [modulateRaw,one_mul,Prod.eta] using
      hOne.2 (hCenter e₀ (by simp)) (hCenter e₁ (by simp))
  have hZero : |(0 : ℝ)| ≤ ct := by simpa only [abs_zero] using hDirs.1.le
  intro i t ht
  fin_cases i
  · simpa [mainFourDirections,zero_smul,add_zero] using hG t 0 ht hZero
  · simpa [mainFourDirections,zero_smul,add_zero] using hG 0 t hZero ht
  · simpa [mainFourDirections,zero_smul,add_zero] using hE t 0 ht hZero
  · simpa [mainFourDirections,zero_smul,add_zero] using hE 0 t hZero ht

variable [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw). [The four original directions admit one common finite law presentation, fixed before multiplier and time selection, with the same anchor laws and signed directions](goal). -/
noncomputable def commonMainLawPresentation
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    CommonFiniteLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat 4
      (mainFourDirections d₀ d₁ e₀ e₁) ct := by
  apply commonFiniteLawPresentation_of_law_paths μ₁ μ₂ μW M hM ps qs coupling
    Phat Qhat hMember 4 (by decide) ct hDirs.1 (mainFourDirections d₀ d₁ e₀ e₁)
  · intro i
    have h := (hDirs.2 _ (mainFourDirections_mem d₀ d₁ e₀ e₁ i)).1
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · exact mainFour_law_paths μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hDirs hLaw

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw). [Every common direction is finite for the original direction-size functions and induces exactly the same training and target signed measures as its corresponding original direction](goal). -/
lemma commonMain_finite_directions
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    ∀ i, FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (C.e i) ∧
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (C.e i).1 =
        ((μ₁.prod μ₂).prod μW).withDensityᵥ (mainFourDirections d₀ d₁ e₀ e₁ i).1 ∧
      (μ₁.prod μ₂).withDensityᵥ (C.e i).2 =
        (μ₁.prod μ₂).withDensityᵥ (mainFourDirections d₀ d₁ e₀ e₁ i).2 := by
  dsimp only
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  intro i
  exact ParametricPathComponents.finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    normG normK _ (C.e i) (hDirs.2 _ (mainFourDirections_mem d₀ d₁ e₀ e₁ i)).1
    (C.e_measurable i).1 (C.e_measurable i).2 (C.e_ae i).1 (C.e_ae i).2

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw). [The four common directions satisfy the original finite feasible-direction conditions on the internal quarter-sized time cap](goal). -/
lemma commonMain_directions
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK
      (C.e 0) (C.e 1) (C.e 2) (C.e 3) (ct/4) := by
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hF := commonMain_finite_directions μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hct : 0 < ct := hDirs.1
  have hEach (i : Fin 4) :
      FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (C.e i) ∧
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) ps qs model Phat Qhat
        (((μ₁.prod μ₂).prod μW).withDensityᵥ (C.e i).1)
        ((μ₁.prod μ₂).withDensityᵥ (C.e i).2) := by
    refine ⟨(hF i).1,?_⟩
    rw [(hF i).2.1,(hF i).2.2]
    exact (hDirs.2 _ (mainFourDirections_mem d₀ d₁ e₀ e₁ i)).2
  refine ⟨by positivity,?_⟩
  intro d hd
  rcases (show d=C.e 0 ∨ d=C.e 1 ∨ d=C.e 2 ∨ d=C.e 3 from by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hd) with h | h | h | h
  · subst d; exact hEach 0
  · subst d; exact hEach 1
  · subst d; exact hEach 2
  · subst d; exact hEach 3
end Main
end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
section MainRectangles
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M ps qs coupling


variable [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw). [The common anchor and directions satisfy the admissible raw two-step rectangle condition on the internal quarter-sized time cap](goal). -/
lemma commonMain_rectangles
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat C.p0 C.q0
      (C.e 0) (C.e 1) (C.e 2) (C.e 3) (ct/4) := by
  dsimp only
  let D := mainFourDirections d₀ d₁ e₀ e₁
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hSmall : ct/4 ≤ ct := by linarith [hDirs.1]
  have hOldCenter (ψ : Z₁ → ℝ) (k : Fin 4)
      (hc : RawCentered μ₁ μ₂ μW (modulateRaw ψ (C.e k))) :
      RawCentered μ₁ μ₂ μW (modulateRaw ψ (D k)) := by
    have hAE := modulateRaw_congr_ae μ₁ μ₂ μW (D k) (C.e k) (C.e_ae k).1 (C.e_ae k).2 ψ
    constructor
    · rw [← WithDensityᵥEq.congr_ae hAE.1]
      exact hc.1
    · rw [← WithDensityᵥEq.congr_ae hAE.2]
      exact hc.2
  intro ψ hψ hb
  constructor
  · intro hc₀ hc₁
    have ho₀ : RawCentered μ₁ μ₂ μW (modulateRaw ψ d₀) := by
      simpa [D,mainFourDirections] using hOldCenter ψ 0 hc₀
    have ho₁ : RawCentered μ₁ μ₂ μW (modulateRaw ψ d₁) := by
      simpa [D,mainFourDirections] using hOldCenter ψ 1 hc₁
    apply commonFinite_pair_presented_rectangle μ₁ μ₂ μW M ps qs coupling Phat Qhat 4 D ct C
      0 1 (by decide) ψ hψ hb
    intro s t hs ht
    simpa [D,mainFourDirections] using (hLaw ψ hψ hb).1 ho₀ ho₁ s t
      (hs.trans hSmall) (ht.trans hSmall)
  · intro hc₀ hc₁
    have ho₀ : RawCentered μ₁ μ₂ μW (modulateRaw ψ e₀) := by
      simpa [D,mainFourDirections] using hOldCenter ψ 2 hc₀
    have ho₁ : RawCentered μ₁ μ₂ μW (modulateRaw ψ e₁) := by
      simpa [D,mainFourDirections] using hOldCenter ψ 3 hc₁
    apply commonFinite_pair_presented_rectangle μ₁ μ₂ μW M ps qs coupling Phat Qhat 4 D ct C
      2 3 (by decide) ψ hψ hb
    intro s t hs ht
    simpa [D,mainFourDirections] using (hLaw ψ hψ hb).2 ho₀ ho₁ s t
      (hs.trans hSmall) (ht.trans hSmall)

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw), [the statistical nuisance-class invariances](hyp:hInv). [On the internal quarter-sized time cap, the first common direction preserves the regression L2 class and the third common direction preserves the auxiliary L2 class](goal). -/
lemma commonMain_law_invariance
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (hInv : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass
      (C.e 0) (C.e 2) (ct/4) := by
  dsimp only
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hSmall : ct/4 ≤ ct := by linarith [hDirs.1]
  have hEqG (k : Fin 4) := WithDensityᵥEq.congr_ae (C.e_ae k).1
  have hEqK (k : Fin 4) := WithDensityᵥEq.congr_ae (C.e_ae k).2
  intro t ht
  rw [hEqG 0,hEqG 2,hEqK 2]
  simpa [mainFourDirections] using hInv t (ht.trans hSmall)

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw), [the global/fibre L2-version and statistical-selector compatibility](hyp:hOwner), [the statistical nuisance-class invariances](hyp:hInv). [On the internal quarter-sized time cap, the common raw regression is invariant almost everywhere along the first common direction and the raw auxiliary along the third common direction](goal). -/
lemma commonMain_raw_invariance
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα ps qs)
    (hInv : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) C.p0 C.q0 valueγ valueα
      (C.e 0) (C.e 2) (ct/4) := by
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hD := commonMain_directions μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hR := commonMain_rectangles μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hI := commonMain_law_invariance μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw γClass αClass hInv
  exact (LawInvariantComponents.law_invariance_iff_raw_ae
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) («model» := model)
    (Phat := Phat) (Qhat := Qhat) (p := ps) (q := qs) (phat := C.p0) (qhat := C.q0)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (ct := ct/4)
    C.anchor_admissible hOwner hD hR).mp hI
end MainRectangles
end Papers.GeneralFunctional.RawCommonVersionsProposal

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
section MainExtras
variable (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  (M : Set (Z₂ × W → ℝ))
  (ps : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (qs : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (d₀ d₁ e₀ e₁ : RawDirection (Z₁ × Z₂) W) (ct : ℝ)
local notation "model" => feasibleModel μ₁ μ₂ μW M ps qs coupling


variable [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw), [both nonzero mixed target curvatures](hyp:hMixed). [The common four-direction presentation preserves both nonzero mixed target curvatures](goal). -/
lemma commonMain_mixed_curvature
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (hMixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ (C.e 0) (C.e 1) (C.e 2) (C.e 3) := by
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  have hG (i : Fin 4) := WithDensityᵥEq.congr_ae (C.e_ae i).1
  have hK (i : Fin 4) := WithDensityᵥEq.congr_ae (C.e_ae i).2
  constructor
  · unfold targetSecondRaw
    rw [hG 0,hK 0,hG 1,hK 1]
    simpa [mainFourDirections,targetSecondRaw] using hMixed.1
  · unfold targetSecondRaw
    rw [hG 2,hK 2,hG 3,hK 3]
    simpa [mainFourDirections,targetSecondRaw] using hMixed.2

/-- Use [convexity of the raw slice class](hyp:hM), [membership of the actual anchor law pair in the feasible model](hyp:hMember), [the finite feasible four-direction conditions at the anchor](hyp:hDirs), [the law-level centered modulated two-step rectangles](hyp:hLaw), [centered-modulation paths for the four directions and the parametric direction](hyp:hMod). [The common four directions and the unchanged parametric direction retain their own positive-radius centered-modulation paths](goal). -/
lemma commonMain_modulation
    (hM : Convex ℝ M) (hMember : (Phat,Qhat) ∈ model)
    (hDirs : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat ps qs normG normK d₀ d₁ e₀ e₁ ct)
    (hLaw : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (dc : RawDirection (Z₁ × Z₂) W)
    (hMod : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc) :
    let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
      d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
    Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat (C.e 0) (C.e 1) (C.e 2) (C.e 3) dc := by
  dsimp only
  let C := commonMainLawPresentation μ₁ μ₂ μW M ps qs coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct hM hMember hDirs hLaw
  let D := mainFourDirections d₀ d₁ e₀ e₁
  have hEach (i : Fin 4) : Assumptions.Z1ModulationPath μ₁ μ₂ μW model Phat Qhat (C.e i).1 (C.e i).2 := by
    have hDmem : D i ∈ ({d₀,d₁,e₀,e₁,dc} : Set _) := by
      fin_cases i <;> simp [D,mainFourDirections]
    exact Z1ModulationPath_congr_ae μ₁ μ₂ μW model Phat Qhat (D i) (C.e i)
      (C.e_ae i).1 (C.e_ae i).2 (hMod (D i) hDmem)
  intro d hd
  rcases (show d=C.e 0 ∨ d=C.e 1 ∨ d=C.e 2 ∨ d=C.e 3 ∨ d=dc from by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hd) with h | h | h | h | h
  · subst d; exact hEach 0
  · subst d; exact hEach 1
  · subst d; exact hEach 2
  · subst d; exact hEach 3
  · subst d; exact hMod dc (by simp)
end MainExtras
end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part6

section CommonCase1Part7


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Papers.GeneralFunctional.Case1FeasibilityComponents
open Papers.GeneralFunctional.Case1GapComponents


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ



set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in

/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [positivity of the supplied Case1 cap](hyp:ha₀), [the cap below one and the quarter density, lower-density and path radii](hyp:hcap), [the indexed families of nonnegative nuisance radii](hyp:εγ,εα), [both nuisance-radius sequences tending to zero](hyp:hvanish), [the regression radius at most the auxiliary radius at every sample index](hyp:horder), [positivity of the number of paired cells](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [the selected Case1 paired-cell density, direction and slice-derivative balances](hyp:hpartition), [the cap bounded by the oriented mixed curvature divided by 16 times one plus the target third-order bound](hyp:hbalance). [Uniformly over every sign vector, all sufficiently large sample counts give target separation at least I a b/4 for the oriented Case1 alternatives with the supplied cap](goal). -/
lemma GenericAnchorCase1FunctionalValueGapAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      χ PQ.1 PQ.2 - χ Phat Qhat ≥ I * ab.1 * ab.2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hI : 0 < I := by
    have hd : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hd).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := raw_centered_scale μ₁ μ₂ μW _ _ (raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hConstRect := oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [modulateRaw_one] at hConstRect
  have hConstDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hConstRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by
    funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by
    funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hConstDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hConstDom
  have hMixedOriginal := target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
    h_representation h_dominated Phat Qhat p0 q0 dd.1 dd.2 hConstDom.1 hConstDom.2.1 hConstDom.2.2.1 hConstDom.2.2.2
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (z : Z₁) : |ψ z| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    change ψ z^2=1 at hh
    nlinarith [sq_abs (ψ z),abs_nonneg (ψ z)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  have hRect := (case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs).2
  have hDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hDom
  have hSwap := presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct hRect
  have hSwapDom := actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₁ u₀ hu₁.1 hu₀.1 hu₁.2.2 hu₀.2.2
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,signedPathLaw_time_zero] at hSwapDom
  have hPart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hv₀ := hPart.2.2.2.2 dd.1 (by simp)
  have hv₁ := hPart.2.2.2.2 dd.2 (by simp)
  have hFirst₀ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₀=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₁ u₀ hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.1 (hm N) (B N) (hB N) signs hv₀.1 hv₀.2
  have hFirst₁ : targetFirstRaw μ₁ μ₂ μW Phat Qhat χ u₁=0 := by
    rw [target_first_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    exact paired_slice_first_integral_zero μ₁ Φ p0 q0 dd.2 (hm N) (B N) (hB N) signs hv₁.1 hv₁.2
  have hMixed : targetSecondRaw μ₁ μ₂ μW Phat Qhat χ u₀ u₁=I := by
    rw [target_second_as_slice_integral μ₁ μ₂ μW M model p0 q0 normG normK r m₁ γ Φ
      h_representation h_dominated Phat Qhat p0 q0 u₀ u₁ hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2]
    change (∫ z, sliceTargetSecond Φ p0 q0 (modulateRaw ψ dd.1) (modulateRaw ψ dd.2) z ∂μ₁)=I
    simp_rw [slice_second_modulation]
    have hsq (z : Z₁) : ψ z^2=1 := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs z
    simp_rw [hsq,one_mul]
    exact hMixedOriginal.symm
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1
  let H := (μ₁.prod μ₂).withDensityᵥ u₀.2
  have hct₀ : 0 ≤ ct := by linarith
  have hAdAxis (t : ℝ) (ht : |t| ≤ a₀) : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) := by
    have htct : |t| ≤ ct := ht.trans (by linarith)
    have hh := rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 u₀ u₁ ct ct t 0 hRect htct (by simpa using hct₀)
    have hp : Definitions.twoParameterDensity p0 u₀.1 u₁.1 t 0=Definitions.affineDensity p0 u₀.1 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    have hq : Definitions.twoParameterDensity q0 u₀.2 u₁.2 t 0=Definitions.affineDensity q0 u₀.2 t := by funext x; simp [Definitions.twoParameterDensity,Definitions.affineDensity]
    rw [hp,hq] at hh
    simpa only [signedTwoParameterLaw,signedPathLaw_time_zero] using hh
  have hPathQ (t : ℝ) (ht : |t| ≤ a₀) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • H := by
    obtain ⟨R,S,_hR,hS,_hAd⟩ := hRect t 0 (ht.trans (by linarith)) (by simpa using hct₀)
    exact ⟨S,by simpa only [zero_smul,add_zero] using hS⟩
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hExtAxis (t : ℝ) (ht : |t| ≤ a₀) : (γ (signedPathLaw Phat G t) ∈ domain) ∧
      ∃ L : StrongDual ℝ (PopulationL2 (signedPathLaw Phat G t)), ∀ h ∈ domain,
        ∃ hh : MemLp h 2 (trainingMarginal (signedPathLaw Phat G t) : Measure _),
          L (hh.toLp h)=∫ z, m₁ z h ∂(signedPathLaw Qhat H t : Measure _) := by
    obtain ⟨_hDomain,hγt,_hLinear,_hMeas,_hPos,_hScore,_hAlpha,_hMem,L,_hRiesz,hExt⟩ :=
      h_riesz (signedPathLaw Phat G t,signedPathLaw Qhat H t) (hAdAxis t ht).1
    exact ⟨hγt,L,hExt⟩
  have hAnchorVersion : Definitions.selectedGamma valueγ p0 =ᵐ[μ₁.prod μ₂] γ Phat :=
    (Papers.GeneralFunctional.Case1FeasibilityComponents.actual_nuisance_versions
      μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      Phat Qhat p0 q0 h_anchor).2.2.2.2.1
  have hInvAxis (t : ℝ) (ht : |t| ≤ a₀) : γ (signedPathLaw Phat G t) =ᵐ[(trainingMarginal (signedPathLaw Phat G t) : Measure _)] γ Phat := by
    apply Papers.GeneralFunctional.FixedKernelLowerRebased.AECase1GapComponents.actual_invariant_gamma_ae_of_raw_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
      (Definitions.affineDensity p0 u₀.1 t) (Definitions.affineDensity q0 u₀.2 t) (γ Phat) (hAdAxis t ht)
    exact (AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      t ct hbψ (ht.trans (by linarith)) (fun v hv => (h_invariant v hv).1)).trans hAnchorVersion
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H (-a₀) : Measure _) :=
    ((h_integrable (signedPathLaw Phat G (-a₀),signedPathLaw Qhat H (-a₀)) (hAdAxis (-a₀) (by rw [abs_neg,abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (signedPathLaw Qhat H a₀ : Measure _) :=
    ((h_integrable (signedPathLaw Phat G a₀,signedPathLaw Qhat H a₀) (hAdAxis a₀ (by rw [abs_of_pos ha₀])).1).1 _ hγAnchor).1
  have hDerivAxis : HasDerivAt (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)) 0 0 := by
    have hh := (h_targetC2 Phat Qhat p0 q0 hDom.1).1 u₀ hDom.2.1
    simpa only [hFirst₀] using hh
  have hAxis := target_constant_of_invariant_gamma Phat Qhat G H m₁ γ domain a₀ ha₀ hγAnchor hPathQ hExtAxis hInvAxis hMinus hPlus hDerivAxis
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  let F := fun s t => χ
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t)
  let J := fun s t => targetSecondRaw μ₁ μ₂ μW
    (signedTwoParameterLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ u₀.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ u₁.1) s t)
    (signedTwoParameterLaw Qhat ((μ₁.prod μ₂).withDensityᵥ u₀.2) ((μ₁.prod μ₂).withDensityᵥ u₁.2) s t) χ u₀ u₁
  have hPartial (s t : ℝ) (hs : s ∈ Set.Icc 0 a) (ht : t ∈ Set.Icc 0 b) := actual_target_partial_derivatives μ₁ μ₂ μW M model Phat Qhat p0 q0
    normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 r ct a₀ s t ha₀
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans haa) (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hbb) hr4 hct4 hRect χ h_targetC2
  have hCurv (s : ℝ) (hs : s ∈ Set.Icc 0 a) (t : ℝ) (ht : t ∈ Set.Icc 0 b) : I-2*Lχ₃*a₀ ≤ J s t := by
    have hh := actual_hessian_variation μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
      hu₀.2.1 hu₁.2.1 r ct a₀ s t ha₀ hs.1 ht.1 (hs.2.trans haa) (ht.2.trans hbb) hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₃.le h_hessian
    rw [hMixed] at hh
    have hLow := (abs_le.mp hh).1
    change -(Lχ₃*(s+t)) ≤ J s t-I at hLow
    nlinarith [mul_nonneg hLχ₃.le (show 0 ≤ 2*a₀-(s+t) by linarith [hs.2,ht.2])]
  have hF00 : F 0 0=χ Phat Qhat := by simp only [F,signedTwoParameterLaw,signedPathLaw_time_zero]
  have hFaxis : F a 0=F 0 0 := by
    rw [hF00]
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using hAxis a (by rw [abs_of_nonneg ha]; exact haa)
  have hError := actual_axis_quadratic_error μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2
    hu₁.2.1 r ct a₀ b ha₀ hb hbb hr4 hct4 hRect χ Lχ₂ Lχ₃ hLχ₂.le h_targetC2 h_hessian hFirst₁
  have hErrLower : -(Lχ₂*b^2) ≤ F 0 b-F 0 0 := by
    simpa only [F,signedTwoParameterLaw,signedPathLaw_time_zero] using (abs_le.mp hError).1
  have hSmall := case1_separation_scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ Lχ₃ I a₀ hL₁ hL₂ hLχ₂ hLχ₃.le hI ha₀ hbalance
  have hSep := separation_of_rectangle F (fun s t => deriv (F s) t) J a b I Lχ₂ Lχ₃ a₀ ha hb hI.le
    (fun s hs t ht => (hPartial s t hs ht).1.differentiableAt.hasDerivAt)
    (fun t ht s hs => (hPartial s t hs ht).2) hCurv hFaxis hErrLower hSmall.2.2.1 hSmall.2.2.2
  rw [hF00] at hSep
  exact hSep

end Papers.GeneralFunctional.RawCommonVersionsProposal


end CommonCase1Part7

section CommonCase1Part8


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RawCommonVersionsProposal


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


open Papers.GeneralFunctional.Case1FeasibilityComponents

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [positivity of the supplied Case1 cap](hyp:ha₀), [the cap below one and the quarter density, lower-density and path radii](hyp:hcap), [the indexed families of nonnegative nuisance radii](hyp:εγ,εα), [both nuisance-radius sequences tending to zero](hyp:hvanish), [the regression radius at most the auxiliary radius at every sample index](hyp:horder), [positivity of the number of paired cells](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [the selected Case1 paired-cell density, direction and slice-derivative balances](hyp:hpartition), [the cap bounded by the oriented mixed curvature divided by 16 times one plus the target third-order bound](hyp:hbalance). [Uniformly over every sign vector, all sufficiently large sample counts give membership of the Case1 alternatives in the original fitted uncertainty class and training and target density distances at most r/2](goal). -/
lemma GenericAnchorCase1BumpPerturbationsFeasibleAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ signs : Fin (m N) → Bool,
      let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      PQ ∈ fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) ∧
        densityDistance ((μ₁.prod μ₂).prod μW)
          (Definitions.Case1Alternatives p0 q0 dd.1 dd.2 ψ ab.1 ab.2).1
          p0 ≤ ENNReal.ofReal (r / 2) ∧
        densityDistance (μ₁.prod μ₂)
          (Definitions.Case1Alternatives p0 q0 dd.1 dd.2 ψ ab.1 ab.2).2
          q0 ≤ ENNReal.ofReal (r / 2) := by
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hr4 : 4*a₀ ≤ r := by linarith [hcaps.2.1]
  have hct4 : 4*a₀ ≤ ct := by linarith [hcaps.2.2.2]
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  refine ⟨0,?_⟩
  intro N _hN signs
  let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let u₀ := modulateRaw ψ dd.1
  let u₁ := modulateRaw ψ dd.2
  let PQ := rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ a b
  have hRect := case1_selected_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hRect.1 ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have hba : b ≤ a := hSc.2.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hba.trans haa
  have hmψ : Measurable ψ := PairedBumpComponents.bump_measurable (hm N) (B N) (hB N) signs
  have hbψ (x : Z₁) : |ψ x| ≤ 1 := by
    have hh := PairedBumpComponents.bump_square_one (hm N) (B N) (hB N) signs x
    change ψ x^2=1 at hh
    nlinarith [sq_abs (ψ x),abs_nonneg (ψ x)]
  have hu₀ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.1 hdd.1 hdd.2.2.1 ψ hmψ hbψ
  have hu₁ := modulated_unit_direction μ₁ μ₂ μW normG normK h_normG h_normK h_normModG h_normModK
    dd.2 hdd.2.1 hdd.2.2.2 ψ hmψ hbψ
  obtain ⟨hBaseA,R,S,_hR,_hS,hBaseM,hDom₀,hDom₁⟩ := two_coordinate_domains μ₁ μ₂ μW normG normK M model Phat Qhat
    p0 q0 u₀ u₁ hu₀.1 hu₁.1 hu₀.2.2 hu₁.2.2 hu₀.2.1 hu₁.2.1 r ct a₀ a b ha₀ ha hb haa hbb hr4 hct4 hRect.2
  have hs : |a| ≤ ct := by rw [abs_of_nonneg ha]; linarith
  have ht : |b| ≤ ct := by rw [abs_of_nonneg hb]; linarith
  let pM := Definitions.affineDensity p0 u₀.1 a
  let qM := Definitions.affineDensity q0 u₀.2 a
  let pF := Definitions.twoParameterDensity p0 u₀.1 u₁.1 a b
  let qF := Definitions.twoParameterDensity q0 u₀.2 u₁.2 a b
  have hFinalAd : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model PQ.1 PQ.2 pF qF :=
    rawAlternativeLaws_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 dd.1 dd.2 ψ ct hRect.2 a b hs ht
  have hOwnA := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    Phat Qhat p0 q0 h_anchor
  have hOwnM := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner R S pM qM hBaseM.1
  have hOwnF := actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner PQ.1 PQ.2 pF qF hFinalAd
  let gA := rawGamma valueγ p0 q0
  let gM := rawGamma valueγ pM qM
  let gF := rawGamma valueγ pF qF
  let aA := rawAlpha valueα p0 q0
  let aM := rawAlpha valueα pM qM
  let aF := rawAlpha valueα pF qF
  have hgA : AEStronglyMeasurable gA (μ₁.prod μ₂) := hOwnA.2.2.1
  have haA : AEStronglyMeasurable aA (μ₁.prod μ₂) := hOwnA.2.2.2.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW Phat p0 h_anchor.2.1
  have hACa : (trainingMarginal Phat : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hgM : AEStronglyMeasurable gM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.1).mono_ac hACa
  have haM : AEStronglyMeasurable aM (trainingMarginal Phat : Measure _) := (hOwnM.2.2.2.1).mono_ac hACa
  have hgF : AEStronglyMeasurable gF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.1).mono_ac hACa
  have haF : AEStronglyMeasurable aF (trainingMarginal Phat : Measure _) := (hOwnF.2.2.2.1).mono_ac hACa
  let Dg₀ := l2First (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 u₀
  let Da₀ := l2First (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 u₀
  let Dg₁ := l2First (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁
  let Da₁ := l2First (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁
  have hDg₀ : AEStronglyMeasurable Dg₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) p0 q0 u₀)).aestronglyMeasurable
  have hDa₀ : AEStronglyMeasurable Da₀ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) p0 q0 u₀)).aestronglyMeasurable
  have hDg₁ : AEStronglyMeasurable Dg₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pM qM u₁)).aestronglyMeasurable
  have hDa₁ : AEStronglyMeasurable Da₁ (trainingMarginal Phat : Measure _) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pM qM u₁)).aestronglyMeasurable
  have hBound₀ := (h_nuisanceBounds Phat Qhat p0 q0 hBaseA).1 u₀ hDom₀.1
  have hBound₁ := (h_nuisanceBounds R S pM qM hBaseM).1 u₁ hDom₁.1
  have hRem₀ := h_remainder Phat Qhat p0 q0 hBaseA u₀ (2*a₀) a hDom₀
  have hRem₁ := h_remainder R S pM qM hBaseM u₁ (2*a₀) b hDom₁
  have hpF : Definitions.affineDensity pM u₁.1 b = pF := by funext x; rfl
  have hqF : Definitions.affineDensity qM u₁.2 b = qF := by funext x; rfl
  rw [hpF,hqF] at hRem₁
  have hStep₀ := paired_unit_step_error (trainingMarginal Phat) gA gM aA aM Dg₀ Da₀
    (hgA.mono_ac hACa) hgM (haA.mono_ac hACa) haM hDg₀ hDa₀
    a L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₀) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₀.2.1⟩ hBound₀ hRem₀
  have hStep₁ := paired_unit_step_error (trainingMarginal Phat) gM gF aM aF Dg₁ Da₁
    hgM hgF haM haF hDg₁ hDa₁
    b L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK u₁) hL₁.le hL₂.le ⟨ENNReal.toReal_nonneg,hu₁.2.1⟩ hBound₁ hRem₁
  have hgInv : gM =ᵐ[μ₁.prod μ₂] gA :=
    AEInvariantComponents.normalized_gamma_invariant_ae μ₁ μ₂ μW normG normK
      p0 q0 valueγ d₀ ψ
      (AEInvariantComponents.paired_bump_range_finite (hm N) (B N) (hB N) signs)
      a ct hbψ hs (fun t ht => (h_invariant t ht).1)
  have hgInvActual : gM =ᵐ[(trainingMarginal Phat : Measure _)] gA := hACa.ae_le hgInv
  let Cg := L₁*b+L₂*b^2
  let Ca := L₁*(a+b)+L₂*(a+b)^2
  have hGamma : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Cg := by
    have hNorm : eLpNorm (fun z => gF z-gA z) 2 (trainingMarginal Phat : Measure _) =
        eLpNorm (fun z => gF z-gM z) 2 (trainingMarginal Phat : Measure _) :=
      eLpNorm_congr_ae (hgInvActual.mono fun z hz => by
        change gF z-gA z = gF z-gM z
        rw [hz])
    rw [hNorm]
    simpa only [abs_of_nonneg hb] using hStep₁.1
  have hAlpha : eLpNorm (fun z => aF z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal Ca := by
    have h0 : eLpNorm (fun z => aM z-aA z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*a+L₂*a^2) := by
      simpa only [abs_of_nonneg ha] using hStep₀.2
    have h1 : eLpNorm (fun z => aF z-aM z) 2 (trainingMarginal Phat : Measure _) ≤ ENNReal.ofReal (L₁*b+L₂*b^2) := by
      simpa only [abs_of_nonneg hb] using hStep₁.2
    have hC0 : 0 ≤ L₁*a+L₂*a^2 := add_nonneg (mul_nonneg hL₁.le ha) (mul_nonneg hL₂.le (sq_nonneg a))
    have hC1 : 0 ≤ L₁*b+L₂*b^2 := add_nonneg (mul_nonneg hL₁.le hb) (mul_nonneg hL₂.le (sq_nonneg b))
    have hTwo := two_step_error (trainingMarginal Phat : Measure _) aA aM aF (haA.mono_ac hACa) haM haF
      (L₁*a+L₂*a^2) (L₁*b+L₂*b^2) hC0 hC1 h0 h1
    apply hTwo.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [Ca]
    nlinarith [mul_nonneg hL₂.le (mul_nonneg ha hb)]
  have hDP := two_parameter_distance ((μ₁.prod μ₂).prod μW) p0 u₀.1 u₁.1 hu₀.1.1 hu₁.1.1 hu₀.2.2.1 hu₁.2.2.1 a b
  have hDQ := two_parameter_distance (μ₁.prod μ₂) q0 u₀.2 u₁.2 hu₀.1.2.2.1 hu₁.1.2.2.1 hu₀.2.2.2 hu₁.2.2.2 a b
  have hDPr : densityDistance ((μ₁.prod μ₂).prod μW) pF p0 ≤ ENNReal.ofReal (r/2) := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hDQr : densityDistance (μ₁.prod μ₂) qF q0 ≤ ENNReal.ofReal (r/2) := by
    apply hDQ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.1]
  have hb₀ : 0 < b₀ := h_density.2.2.1
  have hDPb : densityDistance ((μ₁.prod μ₂).prod μW) pF p0 ≤ ENNReal.ofReal b₀ := by
    apply hDP.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hJoint := measure_le_twice ((μ₁.prod μ₂).prod μW) Phat PQ.1 p0 pF h_density.1 hFinalAd.2.1 b₀ hb₀
    (h_density.2.2.2.2.1.mono fun _ hz => hz.1) hDPb
  have hMarg := training_marginal_domination Phat PQ.1 hJoint
  have hAC : (trainingMarginal PQ.1 : Measure _) ≪ μ₁.prod μ₂ :=
    (Measure.absolutelyContinuous_of_le_smul hMarg).trans hACa
  have hGc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => gF z-gA z) Cg hGamma
  have hAc := l2_transfer_twice (trainingMarginal PQ.1 : Measure _) (trainingMarginal Phat : Measure _) hMarg (fun z => aF z-aA z) Ca hAlpha
  have hCal := error_calibration a b L₁ L₂ ha hb hba (haa.trans hcaps.1) hL₁.le hL₂.le
  have hGbudget : 2*Cg ≤ (εγ N : ℝ) := hCal.1.trans hSc.2.2.2.2.2.1
  have hAbudget : 2*Ca ≤ (εα N : ℝ) := hCal.2.trans hSc.2.2.2.2.1
  have hGe : eLpNorm (fun z => gA z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εγ N : ℝ≥0∞) := by
    have heq : (fun z => gA z-gF z) = -(fun z => gF z-gA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hGc.trans (ENNReal.ofReal_le_ofReal hGbudget)
  have hAe : eLpNorm (fun z => aA z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤ (εα N : ℝ≥0∞) := by
    have heq : (fun z => aA z-aF z) = -(fun z => aF z-aA z) := by funext z; simp only [Pi.neg_apply]; ring
    rw [heq,eLpNorm_neg]
    simpa using hAc.trans (ENNReal.ofReal_le_ofReal hAbudget)
  have hAnchorG : gA =ᵐ[(trainingMarginal PQ.1 : Measure _)] γ Phat :=
    hAC.ae_le hOwnA.2.2.2.2.1
  have hAnchorA : aA =ᵐ[(trainingMarginal PQ.1 : Measure _)] α Phat Qhat :=
    hAC.ae_le hOwnA.2.2.2.2.2
  have hGeStat : eLpNorm (fun z => γ Phat z-gF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εγ N : ℝ≥0∞) := by
    have hEq : (fun z => γ Phat z-gF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => gA z-gF z) := by
      filter_upwards [hAnchorG] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hGe
  have hAeStat : eLpNorm (fun z => α Phat Qhat z-aF z) 2 (trainingMarginal PQ.1 : Measure _) ≤
      (εα N : ℝ≥0∞) := by
    have hEq : (fun z => α Phat Qhat z-aF z) =ᵐ[(trainingMarginal PQ.1 : Measure _)] (fun z => aA z-aF z) := by
      filter_upwards [hAnchorA] with z hz
      rw [hz]
    rw [eLpNorm_congr_ae hEq]
    exact hAe
  have hClass := fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
    PQ.1 PQ.2 pF qF hFinalAd (γ Phat) (α Phat Qhat) hOwnA.1 hOwnA.2.1
    (εγ N) (εα N) hAC hGeStat hAeStat
  exact ⟨hClass,hDPr,hDQr⟩

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part8

section CommonCase1Part9


open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1FeasibilityComponents Case1HellingerComponents


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 6000000 in
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation), [positivity of the supplied Case1 cap](hyp:ha₀), [the cap below one and the quarter density, lower-density and path radii](hyp:hcap), [the indexed families of nonnegative nuisance radii](hyp:εγ,εα), [both nuisance-radius sequences tending to zero](hyp:hvanish), [the regression radius at most the auxiliary radius at every sample index](hyp:horder), [positivity of the number of paired cells](hyp:hm), [the measurable disjoint covering paired-partition conditions](hyp:hB), [the selected Case1 paired-cell density, direction and slice-derivative balances](hyp:hpartition), [the cap bounded by the oriented mixed curvature divided by 16 times one plus the target third-order bound](hyp:hbalance), [the pair count equalling the prescribed testing-parameter count at each positive sample size](hyp:hsize). [For all sufficiently large positive sample counts, the squared Hellinger divergence between the original joint experiment and the uniform-sign mixture of the complete alternative experiments is at most (2ξ−1)²/4](goal). -/
lemma GenericAnchorCase1HellingerBoundEventualAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)
    (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hcap : a₀ ≤ min 1 (min (r / 4) (min (b₀ / 4) (ct / 4))))
    (εγ εα : ℕ → ℝ≥0)
    (hvanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)))
    (horder : Assumptions.Case1RadiusOrder εγ εα)
    (m : ℕ → ℕ) (hm : ∀ N, 0 < m N)
    (B : (N : ℕ) → Fin (m N) × Bool → Set Z₁)
    (hB : ∀ N, Definitions.IsPairedPartition (B N))
    (hpartition : ∀ N, let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N))
    (hbalance : let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
      let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
      a₀ ≤ I / (16 * (Lχ₃ + 1)))
    (hsize : ∀ N, ∀ hN : 0 < N, m N = (Definitions.TestingParameters N hN ξ h_quantile).2.1)
    :
    let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
    let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
      let alternatives := fun signs =>
        let ψ := Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs
        rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2 ψ ab.1 ab.2
      
      let prior := (PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure
      let μ := jointSampleLaw Phat Qhat N
      let mix := Measure.bind prior (fun signs =>
        jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)
      Causalean.Stat.hellingerSqDensity (μ + mix)
        (fun x => (μ.rnDeriv (μ + mix) x).toReal)
        (fun x => (mix.rnDeriv (μ + mix) x).toReal) ≤ (2 * ξ - 1) ^ 2 / 4 := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hcaps : a₀ ≤ 1 ∧ a₀ ≤ r/4 ∧ a₀ ≤ b₀/4 ∧ a₀ ≤ ct/4 := by simpa only [le_min_iff] using hcap
  have hfd₀ := (h_directions.2 d₀ (by simp)).1
  have hfd₁ := (h_directions.2 d₁ (by simp)).1
  have hdd := oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hfd₀ hfd₁
  have hdn₀ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hdn₁ := finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hI : 0 < I := by
    have hden : 0 < 16*(Lχ₃+1) := by positivity
    have hh := (lt_div_iff₀ hden).mp (lt_of_lt_of_le ha₀ hbalance)
    simpa only [zero_mul] using hh
  refine ⟨0,?_⟩
  intro N _ hN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let a := ab.1
  let b := ab.2
  let d : (Z₁ × Z₂) × W → ℝ := fun x => a*dd.1.1 x+b*dd.2.1 x
  let e : Z₁ × Z₂ → ℝ := fun x => a*dd.1.2 x+b*dd.2.2 x
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b
  have hSc := scale_bounds (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  have ha : 0 ≤ a := hSc.1
  have hb : 0 ≤ b := hSc.2.1
  have haa : a ≤ a₀ := hSc.2.2.2.1
  have hbb : b ≤ a₀ := hSc.2.2.1.trans haa
  have hd : Integrable d ((μ₁.prod μ₂).prod μW) := (hdd.1.2.1.const_mul a).add (hdd.2.1.2.1.const_mul b)
  have he : Integrable e (μ₁.prod μ₂) := (hdd.1.2.2.2.1.const_mul a).add (hdd.2.1.2.2.2.1.const_mul b)
  have hdN : eLpNorm d ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance ((μ₁.prod μ₂).prod μW) (fun _ => 0) dd.1.1 dd.2.1 hdd.1.1 hdd.2.1.1 hdn₀.1 hdn₁.1 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.1 dd.2.1 a b x - 0) = d := by funext x; simp [Definitions.twoParameterDensity,d]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have heN : eLpNorm e ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (b₀/2) := by
    have ht := two_parameter_distance (μ₁.prod μ₂) (fun _ => 0) dd.1.2 dd.2.2 hdd.1.2.2.1 hdd.2.1.2.2.1 hdn₀.2 hdn₁.2 a b
    have heq : (fun x => Definitions.twoParameterDensity (fun _ => 0) dd.1.2 dd.2.2 a b x - 0) = e := by funext x; simp [Definitions.twoParameterDensity,e]
    change eLpNorm _ ⊤ _ ≤ _ at ht
    rw [heq] at ht
    apply ht.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith [hcaps.2.2.1]
  have hpart : Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 (B N) := hpartition N
  have hpB := (hpart.2.2.1 p0 (by simp)).2
  have hqB := (hpart.2.2.2.1 q0 (by simp)).2
  have hdB (i : Fin (m N)) : (∫ x in {x | x.1.1 ∈ B N (i,true)}, d x ∂(μ₁.prod μ₂).prod μW) =
      ∫ x in {x | x.1.1 ∈ B N (i,false)}, d x ∂(μ₁.prod μ₂).prod μW := by
    apply balanced_linear_combination _ _ _ dd.1.1 dd.2.1 hdd.1.2.1 hdd.2.1.2.1
    · exact ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.1.1 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,true)).trans ((hpart.2.2.1 dd.2.1 (by simp)).2 (i,false)).symm
  have heB (i : Fin (m N)) : (∫ x in {x | x.1 ∈ B N (i,true)}, e x ∂μ₁.prod μ₂) =
      ∫ x in {x | x.1 ∈ B N (i,false)}, e x ∂μ₁.prod μ₂ := by
    apply balanced_linear_combination _ _ _ dd.1.2 dd.2.2 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1
    · exact ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.1.2 (by simp)).2 (i,false)).symm
    · exact ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,true)).trans ((hpart.2.2.2.1 dd.2.2 (by simp)).2 (i,false)).symm
  have hAd (signs : Fin (m N) → Bool) := case1_scaled_laws_admissible μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ ct Lχ₃ a₀
    hLχ₃ ha₀ hbalance (fun ψ hm hb => (h_rectangle ψ hm hb).1) Φ (hm N) (B N) (hB N) (hpartition N) signs L₁ L₂ Lχ₂ hL₁ hL₂ hLχ₂ (εγ N) (εα N) hcaps.2.2.2
  have hPRep (signs : Fin (m N) → Bool) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (alternatives signs).1
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
    have heq : (Definitions.Case1Alternatives p0 q0 dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).1 =
      (fun x => p0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1.1*d x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,d]
      ring
    exact heq ▸ (hAd signs).2.1
  have hQRep (signs : Fin (m N) → Bool) : RepresentsDensity (μ₁.prod μ₂) (alternatives signs).2
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
    have heq : (Definitions.Case1Alternatives p0 q0 dd.1 dd.2
      (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) a b).2 =
      (fun x => q0 x+Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs x.1*e x) := by
      funext x
      simp only [Definitions.Case1Alternatives,Definitions.twoParameterDensity,modulateRaw,e]
      ring
    exact heq ▸ (hAd signs).2.2.1
  have hsz := testing_size_bounds N hN ξ h_quantile
  rw [← hsize N hN] at hsz
  have hbound := Case1HellingerComponents.heterogeneous_paired_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (fun signs => (alternatives signs).1) (fun signs => (alternatives signs).2)
    p0 d q0 e (fun x => x.1.1) Prod.fst (B N) (hB N) N (hm N) hsz.2.1 hsz.1
    h_density.1 h_density.2.1 (measurable_fst.comp measurable_fst) measurable_fst hd he hpB hqB hdB heB hPRep hQRep
    b₀ h_density.2.2.1 (h_density.2.2.2.2.1.mono fun _ hx => hx.1) (h_density.2.2.2.2.2.mono fun _ hx => hx.1) hdN heN
  have hδ : 0 ≤ (2*ξ-1)^2/4 := by positivity
  have hfinal := hbound.trans (ENNReal.ofReal_le_ofReal hsz.2.2.2)
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  exact hfinal





end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part9

section CommonCase1Part10

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1RiskComponents


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the almost-everywhere raw nuisance invariances for the supplied common presentation](hyp:h_invariant), [admissible centered modulated raw rectangles for the supplied anchor presentation](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation). [One positive constant before the radius sequences bounds the original fitted-class minimax quantile risk below by the product of the two radii for every vanishing, eventually floored radius pair with regression radius at most auxiliary radius at every index and all sufficiently large positive sample counts](goal). The constant is independent of both radius sequences and sample size; the candidate errors use the unchanged fitted centres and actual law-class nuisances. -/
lemma GenericAnchorCase1ProductRiskAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat p0 q0)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat p0 q0 b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model p0 q0
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat p0 q0 normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat p0 q0
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat p0 q0 normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model p0 q0 normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model p0 q0 normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model p0 q0 normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : AEInvariantComponents.AEInvariantDirections (μ₁.prod μ₂) p0 q0 valueγ valueα d₀ e₀ ct)
    (h_rectangle : Assumptions.TwoStepFeasibility μ₁ μ₂ μW M model Phat Qhat p0 q0
      d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ))) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let dd := orientedCase1Directions μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁
  let I := targetSecondRaw μ₁ μ₂ μW Phat Qhat χ dd.1 dd.2
  have hI : 0 < I := oriented_mixed_positive μ₁ μ₂ μW normG normK Phat Qhat χ d₀ d₁ h_mixed.1
  have hr : 0 < r := h_neighborhood.1
  have hct : 0 < ct := h_neighborhood.2.1
  have hL₁ : 0 < L₁ := h_neighborhood.2.2.1
  have hL₂ : 0 < L₂ := h_neighborhood.2.2.2.1
  have hLχ₂ : 0 < Lχ₂ := h_neighborhood.2.2.2.2.1
  have hLχ₃ : 0 < Lχ₃ := h_neighborhood.2.2.2.2.2
  have hb₀ : 0 < b₀ := h_density.2.2.1
  let a₀ := min 1 (min (r/4) (min (b₀/4) (min (ct/4) (I/(16*(Lχ₃+1))))))
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (lt_min (div_pos hr (by norm_num))
    (lt_min (div_pos hb₀ (by norm_num)) (lt_min (div_pos hct (by norm_num)) (div_pos hI (by positivity)))))
  have ha01 : a₀ ≤ 1 := min_le_left _ _
  have ha0r : a₀ ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha0b : a₀ ≤ b₀/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha0ct : a₀ ≤ ct/4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbalance : a₀ ≤ I/(16*(Lχ₃+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : a₀ ≤ min 1 (min (r/4) (min (b₀/4) (ct/4))) := le_min ha01 (le_min ha0r (le_min ha0b ha0ct))
  have hr4 : 4*a₀ ≤ r := by linarith
  have hct4 : 4*a₀ ≤ ct := by linarith
  have hd₀ := h_directions.2 d₀ (by simp)
  have hd₁ := h_directions.2 d₁ (by simp)
  have hdd := Case1FeasibilityComponents.oriented_finite_and_norm μ₁ μ₂ μW normG normK h_normG h_normK Phat Qhat χ d₀ d₁ hd₀.1 hd₁.1
  have hn₀ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.1 hdd.1 hdd.2.2.1
  have hn₁ := Case1FeasibilityComponents.finite_direction_density_bounds μ₁ μ₂ μW normG normK h_normG h_normK dd.2 hdd.2.1 hdd.2.2.2
  have hc₀ : RawCentered μ₁ μ₂ μW d₀ := ⟨hd₀.2.density.1,hd₀.2.density.2.1⟩
  have hc₁ : RawCentered μ₁ μ₂ μW d₁ := ⟨hd₁.2.density.1,hd₁.2.density.2.1⟩
  have hcd₀ : RawCentered μ₁ μ₂ μW dd.1 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₀ _ hc₀
  have hcd₁ : RawCentered μ₁ μ₂ μW dd.2 := Case1GapComponents.raw_centered_scale μ₁ μ₂ μW _ _ (Case1GapComponents.raw_centered_scale μ₁ μ₂ μW d₁ _ hc₁)
  have hRect := Case1FeasibilityComponents.oriented_modulated_rectangle μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK χ d₀ d₁ (fun _ => 1) ct
    (h_rectangle (fun _ => 1) measurable_const (fun _ => by norm_num)).1
    (by simpa only [Case1GapComponents.modulateRaw_one] using And.intro hcd₀ hcd₁) hI
  simp only [Case1GapComponents.modulateRaw_one] at hRect
  have hDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.1 dd.2 hdd.1 hdd.2.1 hn₀ hn₁
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hRect
  have hp00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity p0 d.1 e.1 0 0=p0 := by funext x; simp [Definitions.twoParameterDensity]
  have hq00 (d e : RawDirection (Z₁ × Z₂) W) : Definitions.twoParameterDensity q0 d.2 e.2 0 0=q0 := by funext x; simp [Definitions.twoParameterDensity]
  rw [hp00,hq00] at hDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hDom
  have hSwap := Case1FeasibilityComponents.presented_rectangle_swap μ₁ μ₂ μW M model Phat Qhat p0 q0 dd.1 dd.2 ct hRect
  have hSwapDom := Case1GapComponents.actual_shifted_domains μ₁ μ₂ μW M model Phat Qhat p0 q0 normG normK dd.2 dd.1 hdd.2.1 hdd.1 hn₁ hn₀
    r ct a₀ 0 0 ha₀ (by simpa using ha₀.le) (by simpa using ha₀.le) hr4 hct4 hSwap
  rw [hp00,hq00] at hSwapDom
  simp only [signedTwoParameterLaw,Case1GapComponents.signedPathLaw_time_zero] at hSwapDom
  have hv₀ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 dd.2 dd.1 hSwapDom.1 hSwapDom.2.1 hSwapDom.2.2.1 hSwapDom.2.2.2
  have hv₁ := slice_first_integrable_of_dominated μ₁ μ₂ μW M model p0 q0 normG normK r Φ h_dominated
    Phat Qhat p0 q0 dd.1 dd.2 hDom.1 hDom.2.1 hDom.2.2.1 hDom.2.2.2
  have hpInt := DensityPresentationComponents.represented_density_integrable ((μ₁.prod μ₂).prod μW) Phat p0 h_anchor.2.1
  have hqInt := DensityPresentationComponents.represented_density_integrable (μ₁.prod μ₂) Qhat q0 h_anchor.2.2.1
  let k := fun N : ℕ => ⌈Real.logb 2 (max (2*(N : ℝ)) (2*Real.exp 1*(N : ℝ)^2/((2*ξ-1)^2/4)))⌉₊
  let m := fun N => 2^(k N)
  have hm : ∀ N, 0 < m N := fun N => Nat.pow_pos (by norm_num)
  have hParts : ∀ N, ∃ B : Fin (m N) × Bool → Set Z₁, Assumptions.Case1SelectedPartition μ₁ μ₂ μW p0 q0 Φ dd.1 dd.2 B := fun N =>
    selected_partition_from_integrable_weights μ₁ μ₂ μW h_nontrivial p0 q0 Φ dd.1 dd.2 hpInt hqInt
      hdd.1.2.1 hdd.2.1.2.1 hdd.1.2.2.2.1 hdd.2.1.2.2.2.1 hv₀ hv₁ (k N)
  choose B hPart using hParts
  have hB : ∀ N, Definitions.IsPairedPartition (B N) := fun N => (hPart N).2.1
  have hsize : ∀ N, ∀ hN : 0 < N, m N=(Definitions.TestingParameters N hN ξ h_quantile).2.1 := by intro N hN; rfl
  obtain ⟨K,hK,hScale⟩ := case1_scale_product_rate L₁ L₂ Lχ₂ I a₀ hL₁ hL₂ hLχ₂ hI ha₀
  let Cnp := I*K/8
  have hCnp : 0 < Cnp := div_pos (mul_pos hI hK) (by norm_num)
  refine ⟨Cnp,hCnp,?_⟩
  intro εγ εα hReg hOrder
  have hVanish : Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) := ⟨hReg.2.1,hReg.2.2.1⟩
  obtain ⟨Nprod,hProd⟩ := hScale εγ εα hReg.2.2.1 hOrder
  obtain ⟨Nf,hFeas⟩ := GenericAnchorCase1BumpPerturbationsFeasibleAE
    (p0 := p0) (q0 := q0)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  obtain ⟨Nh,hHell⟩ := GenericAnchorCase1HellingerBoundEventualAE
    (p0 := p0) (q0 := q0)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance) (hsize := hsize)
  obtain ⟨Ng,hGap⟩ := GenericAnchorCase1FunctionalValueGapAE
    (p0 := p0) (q0 := q0)
    (h_anchor := h_anchor)
    (h_normG := h_normG)
    (h_normK := h_normK)
    (h_normModG := h_normModG)
    (h_normModK := h_normModK)
    (h_density := h_density)
    (h_neighborhood := h_neighborhood)
    (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds)
    (h_remainder := h_remainder)
    (h_change := h_change)
    (h_targetC2 := h_targetC2)
    (h_hessian := h_hessian)
    (h_nontrivial := h_nontrivial)
    (h_convex := h_convex)
    (h_slice := h_slice)
    (h_riesz := h_riesz)
    (h_integrable := h_integrable)
    (h_representation := h_representation)
    (h_dominated := h_dominated)
    (h_directions := h_directions)
    (h_invariant := h_invariant)
    (h_rectangle := h_rectangle)
    (h_mixed := h_mixed)
    (h_parametric := h_parametric)
    (h_owner := h_owner)
    (h_quantile := h_quantile)
    (h_floorConstant := h_floorConstant)
    (h_modulation := h_modulation)
    (a₀ := a₀) (ha₀ := ha₀) (hcap := hcap) (εγ := εγ) (εα := εα) (hvanish := hVanish) (horder := hOrder)
    (m := m) (hm := hm) (B := B) (hB := hB) (hpartition := hPart) (hbalance := hbalance)
  let N₀ := max Nf (max Nh (max Ng Nprod))
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hNBounds : Nf ≤ N ∧ Nh ≤ N ∧ Ng ≤ N ∧ Nprod ≤ N := by simpa only [N₀,max_le_iff] using hNN
  let ab := Definitions.Case1Scales (εγ N) (εα N) L₁ L₂ Lχ₂ I a₀
  let alternatives := fun signs => rawAlternativeLaws μ₁ μ₂ μW Phat Qhat dd.1 dd.2
    (Definitions.GeneralPairedBump (m N) (hm N) (B N) (hB N) signs) ab.1 ab.2
  let classN := fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
  have hSelectedAnchor := Case1FeasibilityComponents.feasibleModel_selected_admissible
    μ₁ μ₂ μW M p q coupling Phat Qhat h_anchor.1
  have hMeas := h_owner.selected_measurable Phat Qhat hSelectedAnchor
  have hAnchor : (Phat,Qhat) ∈ classN := by
    refine ⟨h_anchor.1,hMeas.1,hMeas.2,hMeas.1,hMeas.2,?_,?_⟩ <;> simp [l2Error]
  have hAlt : ∀ signs, alternatives signs ∈ classN := fun signs => (hFeas N hNBounds.1 signs).1
  let π : ProbabilityMeasure (Fin (m N) → Bool) := ⟨(PMF.uniformOfFintype (Fin (m N) → Bool)).toMeasure,by infer_instance⟩
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw Phat Qhat N)
      ((π : Measure (Fin (m N) → Bool)).bind (fun signs => jointSampleLaw (alternatives signs).1 (alternatives signs).2 N)) ≤ (2*ξ-1)^2/4 :=
    hHell N hNBounds.2.1 hN
  have hRiskN := cs_risk_ge_of_full_joint_mixture χ N hN ξ h_quantile classN Phat Qhat hAnchor alternatives hAlt π (I*ab.1*ab.2/8)
    (fun signs => by have hg := hGap N hNBounds.2.2.1 signs; linarith) hH
  have hProduct := hProd N hNBounds.2.2.2
  have hReal : Cnp*(εγ N : ℝ)*(εα N : ℝ) ≤ I*ab.1*ab.2/8 := by
    have hmul := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ I/8 by positivity)
    calc
      _ = (I/8)*(K*(εγ N : ℝ)*(εα N : ℝ)) := by dsimp only [Cnp]; ring
      _ ≤ (I/8)*(ab.1*ab.2) := hmul
      _ = _ := by ring
  have hRiskProd := (ENNReal.ofReal_le_ofReal hReal).trans hRiskN
  simpa only [mul_assoc] using hRiskProd

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part10

section CommonCase1Part11

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RawCommonVersionsProposal
open Case1RiskComponents


variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


/-- Use [the represented anchor laws and their admissible raw slices](hyp:h_anchor), [the training direction-size axioms](hyp:h_normG), [the target direction-size axioms](hyp:h_normK), [the integrable training-density bounded-modulation inequality](hyp:h_normModG), [the integrable target-density bounded-modulation inequality](hyp:h_normModK), [the represented anchor densities and their common positive lower and upper bounds](hyp:h_density), [the positive density/path radii and regularity constants](hyp:h_neighborhood), [the first and mixed second nuisance differentiability with linear derivative maps](hyp:h_nuisanceC2), [the uniform first and second nuisance derivative bounds](hyp:h_nuisanceBounds), [the quadratic nuisance Taylor remainder bounds](hyp:h_remainder), [the nuisance first-derivative variation bound](hyp:h_change), [the target first and mixed second path differentiability](hyp:h_targetC2), [the bilinear target Hessian and its variation bound](hyp:h_hessian), [the order-ten nondegeneracy of the slicing reference](hyp:h_nontrivial), [convexity and integrability of the raw slice class](hyp:h_convex), [the global-to-fibre nuisance-class dependence](hyp:h_slice), [the fixed-kernel score derivative, dense moment-domain and population-L2 Riesz identities](hyp:h_riesz), [absolute integrability of the source moments, Riesz products and cross-law score differences](hyp:h_integrable), [the target identity as an integrable slice integral](hyp:h_representation), [the local integrable envelopes justifying first and mixed differentiation of that slice integral](hyp:h_dominated), [the finite feasible source directions at the anchor](hyp:h_directions), [the statistical law-class nuisance invariances](hyp:h_invariant), [law-level centered modulated rectangles in the original model](hyp:h_rectangle), [nonzero mixed target curvatures](hyp:h_mixed), [the finite feasible parametric direction with nonzero first target derivative](hyp:h_parametric), [the fixed global/fibre L2-version agreement and measurable statistical-selector compatibility](hyp:h_owner), [the quantile level strictly between one half and one](hyp:h_quantile), [positivity of the parametric floor coefficient](hyp:h_floorConstant), [positive-radius centered modulation paths for the four directions and the parametric direction](hyp:h_modulation). [One positive constant before the radius sequences bounds the original fitted-class minimax quantile risk below by the product of the two radii plus the inverse-square-root sample term for every vanishing, eventually floored radius pair with regression radius at most auxiliary radius at every index and all sufficiently large positive sample counts](goal). The constant is independent of both radius sequences and sample size; the candidate errors use the unchanged fitted centres and actual law-class nuisances. -/
lemma SourceLawCase1AsymptoticSeparationAE
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Papers.GeneralFunctional.FixedKernelLowerConsumerProposal.SourceLowerRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα →
      Assumptions.Case1RadiusOrder εγ εα →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hInvariantNew := commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  obtain ⟨Cnp,hCnp,hProduct⟩ := GenericAnchorCase1ProductRiskAE
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_riesz h_integrable h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew
  obtain ⟨Cp,hCp,hParam⟩ := ParametricRateComponents.parametric_rootn_convex
    (h_anchor := h_anchor) (h_normG := h_normG) (h_normK := h_normK) (h_convex := h_convex)
    (h_density := ⟨b₀,b₁,h_density⟩) (h_neighborhood := h_neighborhood) (h_nuisanceC2 := h_nuisanceC2)
    (h_nuisanceBounds := h_nuisanceBounds) (h_remainder := h_remainder) (h_change := h_change)
    (h_targetC2 := h_targetC2) (h_hessian := h_hessian) (h_parametric := ⟨dc,h_parametric⟩)
    (h_quantile := h_quantile) (h_floorConstant := h_floorConstant) (h_owner := h_owner)
  let Cfinal := min Cnp Cp/2
  have hCfinal : 0 < Cfinal := div_pos (lt_min hCnp hCp) (by norm_num)
  refine ⟨Cfinal,hCfinal,?_⟩
  intro εγ εα hReg hOrder
  obtain ⟨Nnp,hProductN⟩ := hProduct εγ εα hReg hOrder
  obtain ⟨Np,hParamN⟩ := hParam εγ εα (Case1RiskComponents.example_floor_for_parametric cmin εγ εα hReg)
  refine ⟨max Nnp Np,?_⟩
  intro N hNN hN
  have hRP := hProductN N ((le_max_left _ _).trans hNN) hN
  have hRR := hParamN N ((le_max_right _ _).trans hNN) hN
  let u := (εγ N : ℝ)*(εα N : ℝ)
  let v := (Real.sqrt (N : ℝ))⁻¹
  have hu : 0 ≤ u := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hv : 0 ≤ v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hCombine := Case1RiskComponents.combine_product_and_rootn Cnp Cp u v hu hv
  have hMax : max (ENNReal.ofReal (Cnp*u)) (ENNReal.ofReal (Cp*v)) ≤
      Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩
        (fittedUncertaintyClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) :=
    max_le (by simpa only [u,mul_assoc] using hRP) (by simpa only [v,div_eq_mul_inv] using hRR)
  change ENNReal.ofReal (Cfinal*(u+v)) ≤ _
  apply (ENNReal.ofReal_le_ofReal hCombine).trans
  rw [ENNReal.ofReal_max]
  exact hMax

end Papers.GeneralFunctional.RawCommonVersionsProposal

end CommonCase1Part11

