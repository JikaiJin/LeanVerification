module
public import Papers.CateLrNov22.Prior.Helpers.CitedConcentrationGood
public import Papers.CateLrNov22.Prior.Helpers.LocalLossFixedRadius

/-! Source class images, signs and marginal-law transport for fixed-radius concentration. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open Toolkit.Foundations.Probability.Concentration
noncomputable section

/-- If [a change of function-class index is surjective](hyp:he) and [the original
class has measurable canonical empirical, Rademacher, and ghost suprema](hyp:h),
then [the reindexed class has the same canonical measurability property](goal)
for the same population law, sample size, and choice of deviation sign. -/
lemma local_loss_canonical_reindex {Z I J : Type*} [MeasurableSpace Z]
    (Q : Measure Z) (F : J → Z → ℝ) (e : I → J) (he : Function.Surjective e)
    (N : ℕ) (upper : Bool) (h : CanonicalSupremaMeasurable Q F N upper) :
    CanonicalSupremaMeasurable Q (fun i => F (e i)) N upper := by
  have hmask (K : Finset (Fin N)) :
      maskedEmpiricalSupremum Q (fun i => F (e i)) N upper K =
        maskedEmpiricalSupremum Q F N upper K := by
    funext s
    unfold maskedEmpiricalSupremum
    exact he.iSup_comp (fun i : J => if upper then
      (N : ℝ)⁻¹ * ∑ k ∈ K, (F i (s k) - ∫ z, F i z ∂Q)
      else -((N : ℝ)⁻¹ * ∑ k ∈ K, (F i (s k) - ∫ z, F i z ∂Q)))
  have hrad (sigma : Signs N) :
      (fun s => Toolkit.Foundations.Probability.Concentration.rademacherSupremum
        (fun i => F (e i)) N s sigma) =
      (fun s => Toolkit.Foundations.Probability.Concentration.rademacherSupremum
        F N s sigma) := by
    funext s
    unfold Toolkit.Foundations.Probability.Concentration.rademacherSupremum
    exact he.iSup_comp (fun i : J => (N : ℝ)⁻¹ * ∑ k, (sigma k : ℝ) * F i (s k))
  have hghost : Toolkit.Foundations.Probability.Concentration.ghostSupremum
      (fun i => F (e i)) N =
        Toolkit.Foundations.Probability.Concentration.ghostSupremum F N := by
    funext s
    unfold Toolkit.Foundations.Probability.Concentration.ghostSupremum
    exact he.iSup_comp (fun i : J => (N : ℝ)⁻¹ * ∑ k, (F i (s.2 k)-F i (s.1 k)))
  exact ⟨⟨hmask _ ▸ h.1.1, fun i => hmask _ ▸ h.1.2 i⟩,
    fun sigma => hrad sigma ▸ h.2.1 sigma, hghost ▸ h.2.2⟩

/-- Suppose [the function class contains zero, is measurable and star-shaped, and
has a common almost-sure envelope](hyp:hclass), [the noise has its specified
almost-sure bound](hyp:hnoise), and [the localization radius is positive](hyp:hrho).
If [the good set is measurable](hyp:hG), [its complement has probability zero](hyp:hnull),
[the noise and every class member obey their bounds pointwise on it](hyp:hgood),
[the sample size is at least one](hyp:hN), [the localized processes have measurable
canonical suprema](hyp:hcanonical), and [the base class on the good set also has
measurable canonical suprema](hyp:hbase), then [the expected absolute empirical
Rademacher complexity on the good set equals the localized Rademacher average
under the covariate marginal law](goal). -/
lemma local_loss_good_absolute_rademacher {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N)
    (hbase : CanonicalSupremaMeasurable (P.comap (Subtype.val : G → X × ℝ))
      (fun (f : localizedClass (P.map Prod.fst) V rho) (z : G) => f.1 z.1.1) N false) :
    (∫ s, empiricalRademacherComplexity N
      (fun (f : localizedClass (P.map Prod.fst) V rho) (z : G) => f.1 z.1.1) s
      ∂sampleLaw (P.comap (Subtype.val : G → X × ℝ)) N) =
      rademacherAverage (P.map Prod.fst) N (localizedClass (P.map Prod.fst) V rho) := by
  classical
  let Q := P.comap (Subtype.val : G → X × ℝ)
  let I := localizedClass (P.map Prod.fst) V rho
  let F := fun (f : I) (z : G) => f.1 z.1.1
  let f0 : I := ⟨fun _ => 0, hclass.2.1, by simp [normBound]⟩
  let e : (Fin N → Bool) ≃ Signs N := Equiv.piCongrRight (fun _ =>
    { toFun := fun b => ⟨if b then 1 else -1, by cases b <;> simp⟩
      invFun := fun a => decide (a.1 = 1)
      left_inv := by intro b; cases b <;> decide
      right_inv := by
        intro a
        apply Subtype.ext
        have ha := a.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha <;> simp [ha] })
  have hsign (eps : Fin N → Bool) (i : Fin N) : (e eps i : ℝ) = sign (eps i) := by
    change ((if eps i then 1 else -1 : ℤ) : ℝ) = _
    cases eps i <;> norm_num [sign]
  let rad := fun s : Fin N → X => ∑ eps : Fin N → Bool,
    signedSupremum I s eps / (2 : ℝ≥0∞)^N
  have hbase_image (s : Fin N → X × ℝ) (eps : Fin N → Bool) :
      signedSupremum (processClasses (P.map Prod.fst) V rho 0) s eps =
        signedSupremum I (fun i => (s i).1) eps := by
    unfold signedSupremum
    change sSup _ = sSup _
    congr 1
    ext y
    constructor
    · rintro ⟨⟨g, f, hf, rfl⟩, rfl⟩
      exact ⟨⟨f, hf⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨⟨(fun z => f.1 z.1), f.1, f.2, rfl⟩, rfl⟩
  have hmarg (eps : Fin N → Bool) :
      Measurable (fun s : Fin N → X => signedSupremum I s eps) := by
    have h := (hcanonical 0).2.2.1.comp
      (show Measurable (fun s : Fin N → X => ((fun i => (s i, (0 : ℝ))), eps)) by fun_prop)
    simpa only [Function.comp_def, hbase_image] using h
  have hm : Measurable rad := by
    exact Finset.measurable_sum _ (fun eps _ => (hmarg eps).div_const _)
  have hp : MeasurePreserving (fun z : G => z.1.1) Q (P.map Prod.fst) :=
    (show MeasurePreserving Prod.fst P (P.map Prod.fst) from ⟨measurable_fst, rfl⟩).comp
      (local_loss_process_good_law P G hG hnull).2
  have hsample : MeasurePreserving (fun (s : Fin N → G) i => (s i).1.1)
      (sampleLaw Q N) (sampleLaw (P.map Prod.fst) N) :=
    measurePreserving_pi (fun _ => Q) (fun _ => P.map Prod.fst) (fun _ => hp)
  let : IsProbabilityMeasure Q := (local_loss_process_good_law P G hG hnull).1
  have hb (f : I) (z : G) : |F f z| ≤ B := (hgood z.1 z.2).2 f.1 f.2.1
  have hrepr := LocalizedProcessConcentration.expected_absoluteRad_ennreal
    Q F f0 B hclass.1 hb N hbase.2.1
  have hpoint (s : Fin N → G) :
      (Fintype.card (Signs N) : ℝ≥0∞)⁻¹ * ∑ sigma : Signs N,
        ⨆ f : I, ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ i, (sigma i : ℝ)*F f (s i)| =
      rad (fun i => (s i).1.1) := by
    dsimp only [rad, signedSupremum]
    rw [← e.sum_comp]
    simp_rw [hsign]
    rw [Signs.card]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    rfl
  have heq : ENNReal.ofReal (∫ s, empiricalRademacherComplexity N F s ∂sampleLaw Q N) =
      ∫⁻ s, rad s ∂sampleLaw (P.map Prod.fst) N := by
    change ENNReal.ofReal (∫ s, empiricalRademacherComplexity N F s ∂Measure.pi (fun _ : Fin N => Q)) = _
    rw [hrepr]
    simp_rw [hpoint]
    exact hsample.lintegral_comp hm
  have hnonneg : 0 ≤ ∫ s, empiricalRademacherComplexity N F s ∂sampleLaw Q N :=
    integral_nonneg (fun s => (LocalizedProcessConcentration.absoluteRad_bounds F f0 B hclass.1 hb N s).1)
  change (∫ s, empiricalRademacherComplexity N F s ∂sampleLaw Q N) =
    (∫⁻ s, rad s ∂sampleLaw (P.map Prod.fst) N).toReal
  rw [← heq, ENNReal.toReal_ofReal hnonneg]

end
end Papers.CateLrNov22.Prior
