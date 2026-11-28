module
public import Papers.CateLrNov22.Prior.Helpers.ProcessDefinitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Deterministic star-shaped extension for the local-loss-process proof.
Adapted from the preserved native LocalizedStarExtension proof: the local
square and multiplier deviations are extended with their distinct degrees
of homogeneity. No probability or concentration conclusion is assumed. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior.LocalLossStar

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-- For [a population measure](hyp:P), [a sample](hyp:s), and [a real-valued function](hyp:f),
[the deviation is the population integral minus the sample average](goal). -/
def deviation (P : Measure Z) {n : ℕ} (s : Fin n → Z) (f : Z → ℝ) : ℝ :=
  (∫ z, f z ∂P) - empiricalMean f s

/-- [Multiplying a function by a real scalar multiplies its population-minus-sample
deviation by the same scalar](goal). -/
theorem deviation_smul (P : Measure Z) {n : ℕ} (s : Fin n → Z)
    (f : Z → ℝ) (a : ℝ) :
    deviation P s (fun z => a * f z) = a * deviation P s f := by
  unfold deviation empiricalMean
  rw [integral_const_mul, ← Finset.mul_sum]
  ring

/-- If [the first function is integrable under the population measure](hyp:hf) and
[the second function is integrable under that measure](hyp:hg), [the deviation of
their sum equals the sum of their deviations](goal). -/
theorem deviation_add (P : Measure Z) {n : ℕ} (s : Fin n → Z)
    (f g : Z → ℝ) (hf : Integrable f P) (hg : Integrable g P) :
    deviation P s (fun z => f z + g z) = deviation P s f + deviation P s g := by
  unfold deviation empiricalMean
  rw [integral_add hf hg, Finset.sum_add_distrib]
  ring

/-- [Multiplying a function by a real scalar multiplies the deviation of its square
by the square of that scalar](goal). -/
theorem deviation_square_smul (P : Measure Z) {n : ℕ} (s : Fin n → Z)
    (f : Z → ℝ) (a : ℝ) :
    deviation P s (fun z => (a * f z) ^ 2) = a ^ 2 * deviation P s (fun z => f z ^ 2) := by
  have h : (fun z => (a * f z) ^ 2) = (fun z => a ^ 2 * f z ^ 2) := by
    funext z
    ring
  rw [h, deviation_smul]

/-- [Scaling a function by a real scalar multiplies the deviation of its product
with a fixed multiplier by that same scalar](goal). -/
theorem deviation_multiplier_smul (P : Measure Z) {n : ℕ} (s : Fin n → Z)
    (f ξ : Z → ℝ) (a : ℝ) :
    deviation P s (fun z => ξ z * (a * f z)) =
      a * deviation P s (fun z => ξ z * f z) := by
  have h : (fun z => ξ z * (a * f z)) = (fun z => a * (ξ z * f z)) := by
    funext z
    ring
  rw [h, deviation_smul]

/-- [The real-valued L2 norm of a scalar multiple equals the absolute value of the
scalar times the real-valued L2 norm of the original function](goal). -/
theorem l2_smul (P : Measure Z) (f : Z → ℝ) (a : ℝ) :
    (eLpNorm (fun z => a * f z) 2 P).toReal = |a| * (eLpNorm f 2 P).toReal := by
  change (eLpNorm (a • f) 2 P).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

/-- Suppose [every function in the class is square-integrable](hyp:hmem), [the class
is closed under multiplication by scalars between zero and one](hyp:hstar),
[the localization radius is positive](hyp:hr), and [the function belongs to the
class](hyp:hf). Then [there is a positive scale at most one that keeps the scaled
function in the class, gives it L2 norm at most the radius, and makes the scale
times the larger of the original L2 norm and the radius equal the radius](goal). -/
theorem exists_local_scale (P : Measure Z) (V : Set (Z → ℝ))
    (hmem : ∀ f ∈ V, MemLp f 2 P)
    (hstar : ∀ f ∈ V, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → (fun z => a * f z) ∈ V)
    (r : ℝ) (hr : 0 < r) (f : Z → ℝ) (hf : f ∈ V) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (fun z => a * f z) ∈ V ∧
      eLpNorm (fun z => a * f z) 2 P ≤ ENNReal.ofReal r ∧
      a * max (eLpNorm f 2 P).toReal r = r := by
  let t := (eLpNorm f 2 P).toReal
  by_cases htr : t ≤ r
  · refine ⟨1, zero_lt_one, le_rfl, ?_, ?_, ?_⟩
    · simpa only [one_mul] using hf
    · simpa only [one_mul] using
        (ENNReal.le_ofReal_iff_toReal_le (hmem f hf).eLpNorm_ne_top hr.le).mpr htr
    · rw [max_eq_right htr, one_mul]
  · have hrt : r < t := lt_of_not_ge htr
    have ht : 0 < t := hr.trans hrt
    let a := r / t
    have ha : 0 < a := div_pos hr ht
    have ha1 : a ≤ 1 := (div_le_one ht).mpr hrt.le
    have hat : a * t = r := by dsimp [a]; field_simp
    have hma : MemLp (fun z => a * f z) 2 P := by
      exact (hmem f hf).const_mul a
    refine ⟨a, ha, ha1, hstar f hf a ha.le ha1, ?_, ?_⟩
    · apply (ENNReal.le_ofReal_iff_toReal_le hma.eLpNorm_ne_top hr.le).mpr
      rw [l2_smul, abs_of_pos ha]
      exact hat.le
    · rw [max_eq_left hrt.le]
      exact hat

/-- If [q is at most one eighth of the square of the larger of t and r](hyp:hq)
and [m is at most one eighth of r times that larger value](hyp:hm), then
[q plus twice m is at most one quarter of t squared plus three eighths of r
squared](goal). -/
theorem mixed_radius_arithmetic (t r q m : ℝ)
    (hq : q ≤ (max t r) ^ 2 / 8) (hm : m ≤ r * max t r / 8) :
    q + 2 * m ≤ t ^ 2 / 4 + (3 / 8 : ℝ) * r ^ 2 := by
  have hu : (max t r) ^ 2 ≤ t ^ 2 + r ^ 2 := by
    rcases le_total t r with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg t]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg r]
  nlinarith [sq_nonneg (max t r - r)]

/-- Suppose [every function in the class is square-integrable](hyp:hmem),
[its square is integrable](hyp:hQ), [its product with the multiplier is
integrable](hyp:hM), [the class is closed under scaling by numbers between zero
and one](hyp:hstar), and [the radius r is positive](hyp:hr). If [every class member
with L2 norm at most r has absolute square and multiplier deviations at most
r squared divided by eight](hyp:hlocal), then [every class member has absolute
deviation of its square plus twice its multiplier product at most one quarter
of its L2 norm squared plus three eighths of r squared](goal). -/
theorem loss_extension (P : Measure Z) (V : Set (Z → ℝ)) (ξ : Z → ℝ)
    (hmem : ∀ f ∈ V, MemLp f 2 P)
    (hQ : ∀ f ∈ V, Integrable (fun z => f z ^ 2) P)
    (hM : ∀ f ∈ V, Integrable (fun z => ξ z * f z) P)
    (hstar : ∀ f ∈ V, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → (fun z => a * f z) ∈ V)
    (r : ℝ) (hr : 0 < r) {n : ℕ} (s : Fin n → Z)
    (hlocal : ∀ f ∈ V, eLpNorm f 2 P ≤ ENNReal.ofReal r →
      |deviation P s (fun z => f z ^ 2)| ≤ r ^ 2 / 8 ∧
      |deviation P s (fun z => ξ z * f z)| ≤ r ^ 2 / 8) :
    ∀ f ∈ V, |deviation P s (fun z => f z ^ 2 + 2 * (ξ z * f z))| ≤
      (eLpNorm f 2 P).toReal ^ 2 / 4 + (3/8 : ℝ) * r ^ 2 := by
  intro f hf
  obtain ⟨a, ha, _ha1, haf, hrad, hanorm⟩ := exists_local_scale P V hmem hstar r hr f hf
  let u := max (eLpNorm f 2 P).toReal r
  have hau : a * u = r := hanorm
  have hloc := hlocal (fun z => a * f z) haf hrad
  rw [deviation_square_smul, abs_mul, abs_of_pos (sq_pos_of_pos ha)] at hloc
  rw [deviation_multiplier_smul, abs_mul, abs_of_pos ha] at hloc
  have hq : |deviation P s (fun z => f z ^ 2)| ≤ u ^ 2 / 8 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp
    calc
      a ^ 2 * |deviation P s (fun z => f z ^ 2)| ≤ r ^ 2 / 8 := hloc.1
      _ = a ^ 2 * (u ^ 2 / 8) := by rw [← hau]; ring
  have hm : |deviation P s (fun z => ξ z * f z)| ≤ r*u/8 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * |deviation P s (fun z => ξ z * f z)| ≤ r ^ 2 / 8 := hloc.2
      _ = a * (r*u/8) := by rw [← hau]; ring
  rw [deviation_add P s _ _ (hQ f hf) ((hM f hf).const_mul 2), deviation_smul]
  calc
    _ ≤ |deviation P s (fun z => f z ^ 2)| + |2 * deviation P s (fun z => ξ z * f z)| :=
      abs_add_le _ _
    _ = |deviation P s (fun z => f z ^ 2)| + 2 * |deviation P s (fun z => ξ z * f z)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    _ ≤ _ := mixed_radius_arithmetic _ r _ _ hq hm

end
end Papers.CateLrNov22.Prior.LocalLossStar

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal

/-- If [the function class contains zero, is measurable and star-shaped, and has
a common almost-sure envelope](hyp:hclass), [the noise has its specified almost-sure
bound](hyp:hnoise), [the localization radius is positive](hyp:hrho), and [on the
given sample both the squared-function and noise-times-function deviations are at
most one eighth of the squared radius for every localized class member](hyp:hlocal),
then [every member of the full class has quadratic-plus-twice-noise loss deviation
at most one quarter of its squared population L2 norm plus three eighths of the
squared localization radius](goal). -/
lemma local_loss_process_extension {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    {N : ℕ} (s : Fin N → X × ℝ)
    (hlocal : ∀ f ∈ localizedClass (P.map Prod.fst) V rho,
      |(∫ z, (f z.1) ^ 2 ∂P) - empiricalMean (fun z => (f z.1) ^ 2) s| ≤ rho ^ 2 / 8 ∧
      |(∫ z, z.2 * f z.1 ∂P) - empiricalMean (fun z => z.2 * f z.1) s| ≤ rho ^ 2 / 8) :
    ∀ f ∈ V,
      |(∫ z, (f z.1) ^ 2+2*z.2 * f z.1 ∂P) -
        empiricalMean (fun z => (f z.1) ^ 2+2*z.2 * f z.1) s| ≤
      1/4*populationNorm (P.map Prod.fst) 2 f ^2 + (3/8 : ℝ)*rho ^ 2 := by
  let W : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ V, g = fun z => f z.1}
  have hcommon : ∀ᵐ z ∂P, ∀ f ∈ V, |f z.1| ≤ B :=
    ae_of_ae_map measurable_fst.aemeasurable hclass.2.2.2.2
  have hmeas (f : X → ℝ) (hf : f ∈ V) : Measurable (fun z : X × ℝ => f z.1) := by
    have := hclass.2.2.1 f hf
    fun_prop
  have hmem (g) (hg : g ∈ W) : MemLp g 2 P := by
    obtain ⟨f, hf, rfl⟩ := hg
    apply MemLp.of_bound (hmeas f hf).aestronglyMeasurable B
    filter_upwards [hcommon] with z hz
    exact hz f hf
  have hQ (g) (hg : g ∈ W) : Integrable (fun z => g z ^ 2) P :=
    (memLp_two_iff_integrable_sq (hmem g hg).aestronglyMeasurable).mp (hmem g hg)
  have hM (g) (hg : g ∈ W) : Integrable (fun z => z.2*g z) P := by
    obtain ⟨f, hf, rfl⟩ := hg
    have hm : Measurable (fun z : X × ℝ => z.2 * f z.1) := by
      first | fun_prop | exact measurable_snd.mul (hmeas f hf)
    apply Integrable.of_bound hm.aestronglyMeasurable (A*B)
    filter_upwards [hcommon, hnoise.2] with z hz hn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hn (hz f hf) (abs_nonneg _) hnoise.1
  have hstar (g) (hg : g ∈ W) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
      (fun z => a*g z) ∈ W := by
    obtain ⟨f, hf, rfl⟩ := hg
    exact ⟨fun x => a*f x, hclass.2.2.2.1 f hf a ha ha1, rfl⟩
  have hnorm (f : X → ℝ) (hf : f ∈ V) :
      eLpNorm f 2 (P.map Prod.fst) = eLpNorm (fun z : X × ℝ => f z.1) 2 P :=
    eLpNorm_map_measure (hclass.2.2.1 f hf).aestronglyMeasurable
      measurable_fst.aemeasurable
  have hloc (g) (hg : g ∈ W) (hr : eLpNorm g 2 P ≤ ENNReal.ofReal rho) :
      |LocalLossStar.deviation P s (fun z => g z ^ 2)| ≤ rho ^ 2 / 8 ∧
      |LocalLossStar.deviation P s (fun z => z.2*g z)| ≤ rho ^ 2 / 8 := by
    obtain ⟨f, hf, rfl⟩ := hg
    exact hlocal f ⟨hf, by simpa only [normBound, hnorm f hf] using hr⟩
  intro f hf
  have hext := LocalLossStar.loss_extension P W Prod.snd hmem hQ hM hstar
    rho hrho s hloc (fun z => f z.1) ⟨f, hf, rfl⟩
  have hfun : (fun z : X × ℝ => (f z.1) ^ 2+2*z.2 * f z.1) =
      (fun z : X × ℝ => (f z.1) ^ 2+2*(z.2 * f z.1)) := by
    funext z
    ring
  rw [hfun]
  simpa only [LocalLossStar.deviation, populationNorm, ← hnorm f hf,
    one_div, div_eq_mul_inv, mul_comm, one_mul] using hext

end Papers.CateLrNov22.Prior
