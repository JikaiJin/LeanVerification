module
public import Papers.CateLrNov22.Prior.Helpers.CitedConcentration
public import Papers.CateLrNov22.Prior.Helpers.LocalLossStar
public import Papers.CateLrNov22.Prior.Helpers.LocalLossGoodEvent

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
-- The fixed-radius concentration event is transferred from the common good subtype,
-- then extended to the source class by its proved star-shaped scaling argument.
/-- For [a nonnegative noise envelope](hyp:hA) and [a nonnegative function
envelope](hyp:hB), [there exist positive constants depending only on these envelopes
such that, for every probability law, positive sample size and localization radius,
and failure probability strictly between zero and one, a measurable star-shaped
class containing zero with common envelope $B$ satisfies a uniform loss-deviation
bound whenever the noise is bounded almost surely by $A$, the canonical suprema
are measurable, the localized Rademacher average is at most $c_{AB}\rho^2$, and
$C_{AB}\log(8/\delta)/N\leq\rho^2$: with probability at least one minus the failure probability,
every function's quadratic-plus-twice-noise loss deviates from its population mean
by at most one quarter of its squared population L2 norm plus the larger constant
times the squared localization radius](goal). -/
lemma local_loss_process_with_zero (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ cAB CAB : ℝ, 0 < cAB ∧ 0 < CAB ∧
    ∀ (X : Type) [MeasurableSpace X] (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
      (V : Set (X → ℝ)) (N : ℕ) (hN : 1 ≤ N) (rho delta : ℝ),
      0 < rho → 0 < delta → delta < 1 →
      localLossClassWithZero (P.map Prod.fst) V B →
      assumption_local_loss_process_3 P A →
      assumption_local_loss_process_5 P (P.map Prod.fst) V rho N →
      assumption_local_loss_process_radii (P.map Prod.fst) V cAB CAB rho delta N →
      ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ V,
        |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) -
          empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤
        1/4*populationNorm (P.map Prod.fst) 2 f ^2 + CAB*rho^2} := by
  classical
  let H := 1+A+B
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hAH : A ≤ H := by dsimp [H]; linarith
  have hBH : B ≤ H := by dsimp [H]; linarith
  have hlarge : (3/8 : ℝ) ≤ 1152*H^2 := by nlinarith [sq_nonneg (H-1)]
  refine ⟨1/(384*H), 1152*H^2, by positivity, by positivity, ?_⟩
  intro X _ P _ V N hN rho delta hrho hd hd1 hclass hnoise hcanonical hradii
  obtain ⟨G, hG, hnull, hgood⟩ := local_loss_process_good_set P V A B hclass hnoise
  let Q := P.comap (Subtype.val : G → X × ℝ)
  obtain ⟨hQ, hp⟩ := local_loss_process_good_law P G hG hnull
  let : IsProbabilityMeasure Q := hQ
  let : IsProbabilityMeasure (sampleLaw Q N) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin N => Q))
  let I := localizedClass (P.map Prod.fst) V rho
  let T : Fin 3 → I → (X × ℝ) → ℝ := fun j f =>
    if j = 0 then (fun z => f.1 z.1) else if j = 1 then (fun z => (f.1 z.1)^2)
      else (fun z => z.2*f.1 z.1)
  let e (j : Fin 3) (f : I) : processClasses (P.map Prod.fst) V rho j :=
    ⟨T j f, f.1, f.2, rfl⟩
  have he (j : Fin 3) : Function.Surjective (e j) := by
    rintro ⟨g, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  have hc (j : Fin 3) (upper : Bool) :
      Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable Q
        (fun (f : I) (z : G) => T j f z.1) N upper :=
    local_loss_canonical_reindex Q
      (fun (g : processClasses (P.map Prod.fst) V rho j) (z : G) => g.1 z.1)
      (e j) (he j) N upper
      (local_loss_process_good_canonical P V A B rho hclass hnoise hrho
        G hG hnull hgood N hN hcanonical j upper)
  let F := fun (f : I) (z : G) => f.1 z.1.1
  let xi := fun z : G => z.1.2
  let f0 : I := ⟨fun _ => 0, hclass.2.1, by simp [normBound]⟩
  have hF (f : I) : Measurable (F f) := by
    have hf := hclass.2.2.1 f.1 f.2.1
    fun_prop
  have hxi : Measurable xi := by fun_prop
  have hb (f : I) (z : G) : |F f z| ≤ H :=
    ((hgood z.1 z.2).2 f.1 f.2.1).trans hBH
  have hxb (z : G) : |xi z| ≤ H := ((hgood z.1 z.2).1).trans hAH
  have hnorm (f : I) : eLpNorm (F f) 2 Q ≤ ENNReal.ofReal rho := by
    have hpres : MeasurePreserving (fun z : G => z.1.1) Q (P.map Prod.fst) :=
      (show MeasurePreserving Prod.fst P (P.map Prod.fst) from ⟨measurable_fst, rfl⟩).comp hp
    rw [show F f = f.1 ∘ (fun z : G => z.1.1) from rfl,
      eLpNorm_comp_measurePreserving (hclass.2.2.1 f.1 f.2.1).aestronglyMeasurable hpres]
    exact f.2.2
  have hbase : Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable Q F N false :=
    hc 0 false
  have htrans (square upper : Bool) :
      Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable Q
        (LocalizedProcessConcentration.transformedClass F xi square) N upper := by
    cases square
    · change Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable Q
        (fun (f : I) (z : G) => z.1.2*f.1 z.1.1) N upper
      exact hc 2 upper
    · change Toolkit.Foundations.Probability.Concentration.CanonicalSupremaMeasurable Q
        (fun (f : I) (z : G) => (f.1 z.1.1)^2) N upper
      exact hc 1 upper
  have hrad : (∫ s, empiricalRademacherComplexity N F s ∂sampleLaw Q N) ≤
      (1/(384*H))*rho^2 := by
    rw [local_loss_good_absolute_rademacher P V A B rho hclass hnoise hrho
      G hG hnull hgood N hN hcanonical hbase]
    exact hradii.1
  obtain ⟨E, hE, hEp, hEb⟩ := LocalizedProcessConcentration.localized_process_good_event
    Q F xi hF hxi f0 (fun _ => rfl) H hH hb hxb rho hrho hnorm
    (by omega : 0 < N) delta hd hd1 hbase htrans hrad hradii.2
  let inc := fun (s : Fin N → G) i => (s i).1
  have hpres : MeasurePreserving inc (sampleLaw Q N) (sampleLaw P N) :=
    measurePreserving_pi (fun _ => Q) (fun _ => P) (fun _ => hp)
  have hmass : ENNReal.ofReal (1-delta) ≤ sampleLaw Q N E := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hEp
  apply hmass.trans
  apply le_trans (measure_mono (show E ⊆ inc ⁻¹' {s | ∀ f ∈ V,
      |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) -
        empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤
      1/4*populationNorm (P.map Prod.fst) 2 f ^2 + (1152*H^2)*rho^2} from ?_))
    (hpres.measure_preimage_le _)
  intro s hs
  have hlocal (f : X → ℝ) (hf : f ∈ I) :
      |(∫ z, (f z.1)^2 ∂P) - empiricalMean (fun z => (f z.1)^2) (inc s)| ≤ rho^2/8 ∧
      |(∫ z, z.2*f z.1 ∂P) - empiricalMean (fun z => z.2*f z.1) (inc s)| ≤ rho^2/8 := by
    have hi (g : (X × ℝ) → ℝ) : (∫ z : G, g z.1 ∂Q) = ∫ z, g z ∂P :=
      hp.integral_comp (MeasurableEmbedding.subtype_coe hG) g
    have h := hEb s hs (⟨f, hf⟩ : I)
    dsimp only [F, xi] at h
    rw [hi (fun z => (f z.1)^2), hi (fun z => z.2*f z.1)] at h
    exact h
  intro f hf
  exact (local_loss_process_extension P V A B rho hclass hnoise hrho (inc s) hlocal f hf).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hlarge (sq_nonneg rho)) _)

/-- For [a nonnegative noise envelope](hyp:hA) and [a nonnegative function
envelope](hyp:hB), [there exist positive constants depending only on these envelopes
such that, for every probability law, positive sample size and localization radius,
and failure probability strictly between zero and one, a measurable star-shaped
class with common envelope $B$, including the empty class, has uniformly bounded
loss deviations whenever the noise is bounded almost surely by $A$, the canonical
suprema are measurable, the localized Rademacher average is at most $c_{AB}\rho^2$,
and $C_{AB}\log(8/\delta)/N\leq\rho^2$: with probability at least one minus the failure probability, the absolute
population-to-sample deviation of each quadratic-plus-twice-noise loss is at most
one quarter of its squared population L2 norm plus the larger constant times the
squared localization radius](goal). -/
lemma local_loss_process (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ cAB CAB : ℝ, 0 < cAB ∧ 0 < CAB ∧
    ∀ (X : Type) [MeasurableSpace X] (P : Measure (X × ℝ)) [IsProbabilityMeasure P]
      (V : Set (X → ℝ)) (N : ℕ) (hN : 1 ≤ N) (rho delta : ℝ),
      0 < rho → 0 < delta → delta < 1 →
      assumption_local_loss_process_2 (P.map Prod.fst) V B →
      assumption_local_loss_process_3 P A →
      assumption_local_loss_process_5 P (P.map Prod.fst) V rho N →
      assumption_local_loss_process_radii (P.map Prod.fst) V cAB CAB rho delta N →
      ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ V,
        |(∫ z, (f z.1)^2+2*z.2*f z.1 ∂P) -
          empiricalMean (fun z => (f z.1)^2+2*z.2*f z.1) s| ≤
        1/4*populationNorm (P.map Prod.fst) 2 f ^2 + CAB*rho^2} := by
  obtain ⟨cAB, CAB, hcAB, hCAB, hbound⟩ := local_loss_process_with_zero A B hA hB
  refine ⟨cAB, CAB, hcAB, hCAB, ?_⟩
  intro X _ P _ V N hN rho delta hrho hd hd1 hclass hnoise hcanonical hradii
  rcases hclass.2 with hV | hV
  · letI : IsProbabilityMeasure (sampleLaw P N) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => P)))
    simpa [hV] using (ENNReal.ofReal_le_one.mpr (show 1-delta ≤ 1 by linarith))
  · exact hbound X P V N hN rho delta hrho hd hd1 hV hnoise hcanonical hradii

end Papers.CateLrNov22.Prior
