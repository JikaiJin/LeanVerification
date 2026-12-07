module
public import Papers.CateLrNov22.Helpers.Concentration.Definitions
public import Papers.CateLrNov22.Prior.Helpers.LocalLossProcess

/-! Contraction bounds for the two localized classes, using the Prior good-set transport. -/

public section

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open Causalean.Stat.Concentration
open Toolkit.Foundations.Probability.Concentration
open Prior.LocalizedProcessConcentration
open scoped ENNReal BigOperators
noncomputable section

-- @node: boundedClassRademacherContraction
/-- For a joint probability law, if [the function class contains zero, is measurable and star-shaped, and has a common almost-sure envelope](hyp:hclass), [the noise coordinate is almost surely bounded by a nonnegative constant](hyp:hnoise), [the localization radius is positive](hyp:hrho), [the sample size is at least one](hyp:hN), and [the localized process suprema satisfy the measurability requirements](hyp:hc), then [the signed Rademacher averages of the localized squared-function and noise-product classes are nonnegative and bounded by four times the absolute Rademacher average of the localized original class, multiplied respectively by the function envelope and the noise bound](goal). -/
lemma boundedClassRademacherContraction {X : Type} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ))
    (A B rho : ℝ) (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (N : ℕ) (hN : 1 ≤ N)
    (hc : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N) :
    ∀ j : Fin 2,
      let F := processClasses (P.map Prod.fst) V rho j.succ
      0 ≤ signedRademacherAverage P N F ∧
      signedRademacherAverage P N F ≤
        4 * (if j = 0 then B else A) *
          Prior.rademacherAverage (P.map Prod.fst) N (localizedClass (P.map Prod.fst) V rho) := by
  classical
  have hA := hnoise.1
  have hB := hclass.1
  obtain ⟨G, hG, hnull, hgood⟩ := local_loss_process_good_set P V A B hclass hnoise
  let Q := P.comap (Subtype.val : G → X × ℝ)
  letI : IsProbabilityMeasure Q := (local_loss_process_good_law P G hG hnull).1
  let I := localizedClass (P.map Prod.fst) V rho
  let T : Fin 3 → I → (X × ℝ) → ℝ := fun j f =>
    if j = 0 then (fun z => f.1 z.1) else if j = 1 then (fun z => (f.1 z.1)^2)
      else (fun z => z.2*f.1 z.1)
  let e (j : Fin 3) (f : I) : processClasses (P.map Prod.fst) V rho j :=
    ⟨T j f, f.1, f.2, rfl⟩
  have he (j : Fin 3) : Function.Surjective (e j) := by
    rintro ⟨g, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  have hcan (j : Fin 3) (upper : Bool) : CanonicalSupremaMeasurable Q
      (fun (f : I) (z : G) => T j f z.1) N upper :=
    local_loss_canonical_reindex Q
      (fun (g : processClasses (P.map Prod.fst) V rho j) (z : G) => g.1 z.1)
      (e j) (he j) N upper
      (local_loss_process_good_canonical P V A B rho hclass hnoise hrho
        G hG hnull hgood N hN hc j upper)
  let F := fun (f : I) (z : G) => f.1 z.1.1
  let xi := fun z : G => z.1.2
  let f0 : I := ⟨fun _ => 0, hclass.2.1, by simp [normBound]⟩
  have hb (f : I) (z : G) : |F f z| ≤ B := (hgood z.1 z.2).2 f.1 f.2.1
  have hxb (z : G) : |xi z| ≤ A := (hgood z.1 z.2).1
  have hbase : CanonicalSupremaMeasurable Q F N false := hcan 0 false
  have hrad := local_loss_good_absolute_rademacher P V A B rho hclass hnoise hrho
    G hG hnull hgood N hN hc hbase
  have hrepr (j : Fin 3) :
      (∫ s, empiricalRademacherComplexity_without_abs N
        (fun (f : I) (z : G) => T j f z.1) s ∂sampleLaw Q N) =
        signedRademacherAverage P N (processClasses (P.map Prod.fst) V rho j) := by
    rw [← local_loss_process_good_rademacher P V A B rho hclass hnoise hrho
      G hG hnull hgood N hN hc j]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s
    unfold empiricalRademacherComplexity_without_abs
    congr 1
    apply Finset.sum_congr rfl
    intro sigma _
    exact (he j).iSup_comp (fun g => (N : ℝ)⁻¹ * ∑ k, (sigma k : ℝ) * g.1 (s k).1)
  intro j
  let U := fun (f : I) (z : G) => T j.succ f z.1
  let M := if j = 0 then B^2 else A*B
  have hM : 0 ≤ M := by dsimp [M]; split_ifs <;> positivity
  have hu (f : I) (z : G) : |U f z| ≤ M := by
    fin_cases j
    · simpa [U, T, M] using square_le_of_abs_bound (F f z) B (hb f z)
    · simpa [U, T, M, abs_mul] using mul_le_mul (hxb z) (hb f z) (abs_nonneg _) hnoise.1
  have hz (z : G) : U f0 z = 0 := by fin_cases j <;> simp [U, T, f0]
  have hnonneg : 0 ≤ ∫ s, empiricalRademacherComplexity_without_abs N U s ∂sampleLaw Q N :=
    integral_nonneg (fun s => signedRad_nonneg U f0 hz M hM hu N s)
  have hbound (s : Fin N → G) : empiricalRademacherComplexity_without_abs N U s ≤
      4 * (if j = 0 then B else A) * empiricalRademacherComplexity N F s := by
    apply (signedRad_le_absoluteRad U M hM hu N s).trans
    fin_cases j
    · exact transformed_absoluteRad_le F (fun _ => 0) f0 B hclass.1 hb
        (fun _ => by simpa using hclass.1) (by omega) s true
    · have h := CoordinatewiseContraction.sampled_multiplier_contraction
        (by omega : 0 < N) F s xi A B (fun k => hxb (s k)) (fun f k => hb f (s k))
      have hR := (absoluteRad_bounds F f0 B hclass.1 hb N s).1
      exact h.trans (by dsimp; nlinarith [mul_nonneg hnoise.1 hR])
  have hi := signedRad_integrable Q U f0 hz M hM hu N (hcan j.succ false).2.1
  have hr := absoluteRad_integrable Q F f0 B hclass.1 hb N hbase.2.1
  have hle := integral_mono hi (hr.const_mul (4 * (if j = 0 then B else A))) hbound
  change (∫ s, empiricalRademacherComplexity N F s ∂Measure.pi (fun _ : Fin N => Q)) = _ at hrad
  rw [integral_const_mul, hrad] at hle
  change (∫ s, empiricalRademacherComplexity_without_abs N U s ∂sampleLaw Q N) ≤ _ at hle
  exact ⟨by simpa only [U, hrepr] using hnonneg, by simpa only [U, hrepr] using hle⟩

end
end Papers.CateLrNov22
