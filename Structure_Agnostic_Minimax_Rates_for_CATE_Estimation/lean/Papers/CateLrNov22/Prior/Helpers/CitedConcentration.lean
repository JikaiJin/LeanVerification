module
public import Papers.CateLrNov22.Prior.Helpers.CitedConcentrationGood

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [G is measurable](hyp:hG), [its complement is
null](hyp:hnull), [both bounds hold everywhere on G](hyp:hgood),
[the sample size N is at least one](hyp:hN), [the original full, masked,
signed and ghost suprema satisfy the canonical measurability assumptions](hyp:hcanonical),
and [x is positive](hyp:hx). If [the selected square or noise-product process
on G obeys the one-sided tail bound with probability at least 1 − exp(−x),
using its expected Rademacher supremum, variance bound and interval width](hyp:htail),
[the corresponding process under the original law obeys the same probability
bound: its selected deviation is at most the infimum over positive alpha of
twice (1 + alpha) times the signed Rademacher average, plus the square root
of 2 B² rho² x/N for squares or 2 A² rho² x/N for products, plus
B² (1/3 + 1/alpha) x/N for squares or 2AB (1/3 + 1/alpha) x/N for products](goal). -/
lemma local_loss_process_transfer_tail {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (hnull : P Gᶜ = 0)
    (hgood : ∀ z ∈ G, |z.2| ≤ A ∧ ∀ f ∈ V, |f z.1| ≤ B)
    (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N)
    (j : Fin 2) (upper : Bool) (x : ℝ) (hx : 0 < x)
    (htail :
      let Q := P.comap (Subtype.val : G → X × ℝ)
      let F := fun (f : processClasses (P.map Prod.fst) V rho j.succ) (z : G) => f.1 z.1
      let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
      let a := if j = 0 then 0 else -A*B
      let b := if j = 0 then B^2 else A*B
      1-Real.exp (-x) ≤ (sampleLaw Q N).real {s |
        Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
          Q F N (!upper) s ≤
        ⨅ alpha : {alpha : ℝ // 0 < alpha},
          2*(1+alpha.1)*(∫ t, empiricalRademacherComplexity_without_abs N F t ∂sampleLaw Q N) +
            Real.sqrt (2*variance*x/N) + (b-a)*(1/3+1/alpha.1)*x/N}) :
    let F : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
      g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)}
    let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
    let width := if j = 0 then B^2 else 2*A*B
    ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N {s |
      (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
      sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
        2*(1+alpha)*signedRademacherAverage P N F + Real.sqrt (2*variance*x/N) +
        width*(1/3+1/alpha)*x/N}} := by
  classical
  let Q := P.comap (Subtype.val : G → X × ℝ)
  obtain ⟨hprob, hgoodpres⟩ := local_loss_process_good_law P G hG hnull
  let : IsProbabilityMeasure Q := hprob
  let : IsProbabilityMeasure (sampleLaw Q N) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin N => Q))
  let F := processClasses (P.map Prod.fst) V rho j.succ
  let R := fun (f : F) (z : G) => f.1 z.1
  let inc := fun (s : Fin N → G) i => (s i).1
  have hpres : MeasurePreserving inc (sampleLaw Q N) (sampleLaw P N) :=
    measurePreserving_pi (fun _ => Q) (fun _ => P)
      (fun _ => hgoodpres)
  have hF : F = {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
      g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)} := by
    fin_cases j <;> simp [F, processClasses]
  let signed := {g | ∃ f ∈ F, g = fun z => if upper then f z else -f z}
  have hfull (s : Fin N → G) : processSup P signed (inc s) =
      (Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
        Q R N (!upper) s : EReal) := by
    rw [(local_loss_process_good_suprema P V A B rho hclass hnoise hrho
      G hG hnull hgood N hN j.succ upper).2.1]
    congr 1
    unfold Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
    rw [signed_class_iSup_reindex F upper
      (fun f => if false then Causalean.Stat.Concentration.centeredEmpiricalAverage Q s
        (fun z : G => f z.1) else -Causalean.Stat.Concentration.centeredEmpiricalAverage Q s
        (fun z : G => f z.1))]
    apply iSup_congr
    intro f
    cases upper <;>
      simp [Causalean.Stat.Concentration.centeredEmpiricalAverage, R,
        integral_neg, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  have hrad := local_loss_process_good_rademacher P V A B rho hclass hnoise hrho
    G hG hnull hgood N hN hcanonical j.succ
  have hwidth : (if j = 0 then B^2 else A*B) -
      (if j = 0 then 0 else -A*B) = (if j = 0 then B^2 else 2*A*B) := by
    split_ifs <;> ring
  let bound := fun alpha : {alpha : ℝ // 0 < alpha} =>
    2*(1+alpha.1)*signedRademacherAverage P N F +
      Real.sqrt (2*(if j = 0 then B^2*rho^2 else A^2*rho^2)*x/N) +
      (if j = 0 then B^2 else 2*A*B)*(1/3+1/alpha.1)*x/N
  have hinf : sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
      2*(1+alpha)*signedRademacherAverage P N F +
        Real.sqrt (2*(if j = 0 then B^2*rho^2 else A^2*rho^2)*x/N) +
        (if j = 0 then B^2 else 2*A*B)*(1/3+1/alpha)*x/N} = ⨅ alpha, bound alpha := by
    change sInf _ = sInf _
    congr 1
    ext z
    exact ⟨fun ⟨alpha, ha, hz⟩ => ⟨⟨alpha, ha⟩, hz.symm⟩,
      fun ⟨alpha, hz⟩ => ⟨alpha.1, alpha.2, hz.symm⟩⟩
  let event := {s : Fin N → X × ℝ | processSup P signed s ≤ (⨅ alpha, bound alpha : ℝ)}
  have hevent : MeasurableSet event := by
    exact measurableSet_le ((hcanonical j.succ).1 upper).1 measurable_const
  have htail' : 1-Real.exp (-x) ≤ (sampleLaw Q N).real
      {s | Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
        Q R N (!upper) s ≤ ⨅ alpha, bound alpha} := by
    simpa only [hrad, hwidth] using htail
  have hpre : inc ⁻¹' event =
      {s | Toolkit.Foundations.Probability.Concentration.empiricalProcessSupremum
        Q R N (!upper) s ≤ ⨅ alpha, bound alpha} := by
    ext s
    change processSup P signed (inc s) ≤ _ ↔ _
    rw [hfull, EReal.coe_le_coe_iff]
    rfl
  have hmass : ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N event := by
    rw [← hpres.measure_preimage hevent.nullMeasurableSet, hpre,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal htail'
  have hsigned : signed = if upper then F else {g | ∃ f ∈ F, g = fun z => -f z} := by
    cases upper <;> ext g <;> simp [signed]
  dsimp only
  rw [← hF, hinf]
  convert hmass using 2
  ext s
  dsimp only [event]
  rw [hsigned]
  cases upper <;> rfl


/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [the sample size N is at least one](hyp:hN),
[the original full, masked, signed and ghost suprema satisfy the canonical
measurability assumptions](hyp:hcanonical), [x is positive](hyp:hx), and
[the selected variance bound, B² rho² for squares or A² rho² for noise
products, is nonpositive](hyp:hzero). [With probability at least 1 − exp(−x),
the selected one-sided deviation is at most the infimum over positive alpha
of twice (1 + alpha) times the signed Rademacher average, plus the square
root of twice the selected variance bound times x/N, plus
B² (1/3 + 1/alpha) x/N for squares or 2AB (1/3 + 1/alpha) x/N for products](goal). -/
lemma local_loss_process_zero_variance {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A) (hrho : 0 < rho)
    (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N)
    (j : Fin 2) (upper : Bool) (x : ℝ) (hx : 0 < x)
    (hzero : (if j = 0 then B^2*rho^2 else A^2*rho^2) ≤ 0) :
    let F : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
      g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)}
    let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
    let width := if j = 0 then B^2 else 2*A*B
    ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N {s |
      (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
      sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
        2*(1+alpha)*signedRademacherAverage P N F + Real.sqrt (2*variance*x/N) +
        width*(1/3+1/alpha)*x/N}} := by
  classical
  dsimp only
  let F : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
    g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)}
  have hfactor : (if j = 0 then B else A) = 0 := by
    have hv : (if j = 0 then B else A)^2 * rho^2 = 0 := by
      apply le_antisymm
      · simpa only [ite_pow, ite_mul] using hzero
      · positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_right (ne_of_gt (sq_pos_of_pos hrho)))
  have hvar : (if j = 0 then B^2*rho^2 else A^2*rho^2) = 0 := by
    split_ifs at hfactor ⊢ <;> simp [hfactor]
  have hwidth : (if j = 0 then B^2 else 2*A*B) = 0 := by
    split_ifs at hfactor ⊢ <;> simp [hfactor]
  have hcommon : ∀ᵐ z ∂P, ∀ f ∈ V, |f z.1| ≤ B :=
    ae_of_ae_map measurable_fst.aemeasurable hclass.2.2.2.2
  have hpop : ∀ᵐ z ∂P, ∀ f ∈ F, f z = 0 := by
    filter_upwards [hcommon, hnoise.2] with z hz hnoisez
    rintro g ⟨f, hf, rfl⟩
    by_cases hj : j = 0
    · have hB : B = 0 := by simpa only [hj, ite_true] using hfactor
      have hfz : f z.1 = 0 := abs_eq_zero.mp (le_antisymm ((hz f hf.1).trans_eq hB) (abs_nonneg _))
      simp only [hj, ite_true, hfz, zero_pow (by decide : 2 ≠ 0)]
    · have hA : A = 0 := by simpa only [hj, ite_false] using hfactor
      have hzz : z.2 = 0 := abs_eq_zero.mp (le_antisymm (hnoisez.trans_eq hA) (abs_nonneg _))
      simp only [hj, ite_false, hzz, zero_mul]
  have hsample : ∀ᵐ s ∂sampleLaw P N, ∀ i, ∀ f ∈ F, f (s i) = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => P) (i := i)).eventually hpop
  have hFzero : (fun _ => 0) ∈ F := by
    refine ⟨fun _ => 0, ⟨hclass.2.1, ?_⟩, ?_⟩
    · simp [normBound]
    · split_ifs <;> simp
  letI : Nonempty F := ⟨⟨_, hFzero⟩⟩
  have hrad : signedRademacherAverage P N F = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hsample] with s hs
    have hsup (eps : Fin N → Bool) : signedRademacherSupremum F s eps = 0 := by
      unfold signedRademacherSupremum
      have hv (f : F) (i : Fin N) : f.1 (s i) = 0 := hs i f.1 f.2
      simp only [hv, mul_zero, Finset.sum_const_zero, EReal.coe_zero, ciSup_const]
    simp only [hsup, EReal.toReal_zero, Finset.sum_const_zero, mul_zero, Pi.zero_apply]
  have hcenter (s : Fin N → X × ℝ) (hs : ∀ i, ∀ f ∈ F, f (s i) = 0)
      (positive : Bool) :
      processSup P {g | ∃ f ∈ F, g = fun z => if positive then f z else -f z} s = 0 := by
    unfold processSup
    rw [signed_class_iSup_reindex F positive
      (fun f => (((∫ z, f z ∂P)-empiricalMean f s : ℝ) : EReal))]
    have hint (f : F) : (∫ z, (if positive then f.1 z else -f.1 z) ∂P) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hpop] with z hz
      simp only [hz f.1 f.2, neg_zero, ite_self, Pi.zero_apply]
    simp only [hint, empiricalMean]
    have hval (f : F) (i : Fin N) : (if positive then f.1 (s i) else -f.1 (s i)) = 0 := by
      simp only [hs i f.1 f.2, neg_zero, ite_self]
    simp only [hval, Finset.sum_const_zero, mul_zero, sub_zero, EReal.coe_zero, ciSup_const]
  have hid : {g | ∃ f ∈ F, g = fun z => if true then f z else -f z} = F := by
    ext g
    simp
  have hbound : sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
      2*(1+alpha)*signedRademacherAverage P N F +
        Real.sqrt (2*(if j = 0 then B^2*rho^2 else A^2*rho^2)*x/N) +
        (if j = 0 then B^2 else 2*A*B)*(1/3+1/alpha)*x/N} = 0 := by
    rw [hrad, hvar, hwidth]
    have he : {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
        2*(1+alpha)*0 + Real.sqrt (2*0*x/N) + 0*(1/3+1/alpha)*x/N} = {0} := by
      ext z
      simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, zero_lt_one, h⟩⟩
    rw [he, csInf_singleton]
  have hevent : ∀ᵐ s ∂sampleLaw P N,
      (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
      sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
        2*(1+alpha)*signedRademacherAverage P N F +
          Real.sqrt (2*(if j = 0 then B^2*rho^2 else A^2*rho^2)*x/N) +
          (if j = 0 then B^2 else 2*A*B)*(1/3+1/alpha)*x/N} := by
    filter_upwards [hsample] with s hs
    rw [hbound]
    have hp := hcenter s hs true
    rw [hid] at hp
    have hn := hcenter s hs false
    simp only [Bool.false_eq_true, ite_false] at hn
    cases upper <;> simpa only [Bool.false_eq_true, ite_false, ite_true, hp, hn, EReal.coe_zero] using
      (le_refl (0 : EReal))
  have hprob : IsProbabilityMeasure (sampleLaw P N) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin N => P))
  have hmass : sampleLaw P N {s |
      (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
      sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
        2*(1+alpha)*signedRademacherAverage P N F +
          Real.sqrt (2*(if j = 0 then B^2*rho^2 else A^2*rho^2)*x/N) +
          (if j = 0 then B^2 else 2*A*B)*(1/3+1/alpha)*x/N}} = 1 := by
    calc
      _ = sampleLaw P N Set.univ := measure_congr (hevent.mono fun s hs => propext ⟨fun _ => trivial, fun _ => hs⟩)
      _ = 1 := measure_univ
  change ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N _
  rw [hmass]
  exact ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-x)])


/-- Suppose [the measurable class contains zero, is closed under scaling toward
zero, and has common nonnegative almost-sure envelope B](hyp:hclass),
[the noise has nonnegative almost-sure absolute bound A](hyp:hnoise),
[rho is positive](hyp:hrho), [the sample size N is at least one](hyp:hN),
[the full, masked, signed and ghost suprema satisfy the canonical measurability
assumptions](hyp:hcanonical), and [x is positive](hyp:hx). [For either the
localized square or noise-product class and either deviation direction,
with probability at least 1 − exp(−x), the deviation is at most the infimum
over positive alpha of twice (1 + alpha) times the signed Rademacher average,
plus the square root of 2 B² rho² x/N for squares or 2 A² rho² x/N for
products, plus B² (1/3 + 1/alpha) x/N for squares or
2AB (1/3 + 1/alpha) x/N for products](goal).

Bartlett, Bousquet and Mendelson (2005), Local Rademacher Complexities,
Theorem 2.1, p.1503; handle cite:bartlett2005local, DOI 10.1214/009053605000000282. -/
lemma local_loss_process_concentration_with_zero {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : localLossClassWithZero (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A)
    (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N) (x : ℝ) (hx : 0 < x) :
    ∀ j : Fin 2, ∀ upper : Bool,
      let F : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
        g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)}
      let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
      let width := if j = 0 then B^2 else 2*A*B
      ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N {s |
        (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
        sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
          2*(1+alpha)*signedRademacherAverage P N F + Real.sqrt (2*variance*x/N) +
          width*(1/3+1/alpha)*x/N}} := by
  intro j upper
  by_cases hv : 0 < (if j = 0 then B^2*rho^2 else A^2*rho^2)
  · obtain ⟨G, hG, hnull, hgood⟩ := local_loss_process_good_set P V A B hclass hnoise
    let Q := P.comap (Subtype.val : G → X × ℝ)
    let : IsProbabilityMeasure Q := (local_loss_process_good_law P G hG hnull).1
    obtain ⟨hab, hF, hbound⟩ :=
      local_loss_process_good_bounds P V A B rho hclass hnoise G hgood j
    have hvar := local_loss_process_good_moments P V A B rho hclass hnoise hrho
      G hG hnull hgood j true
    have hmeas := local_loss_process_good_canonical P V A B rho hclass hnoise hrho
      G hG hnull hgood N hN hcanonical j.succ (!upper)
    have htail :=
      Toolkit.Foundations.Probability.Concentration.sup_deviation_le_rademacher_variance_tail
        Q (fun (f : processClasses (P.map Prod.fst) V rho j.succ) (z : G) => f.1 z.1)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) hab hF hbound hv
        (fun f => (hvar f).2.2.2) (!upper) hmeas hx
    exact local_loss_process_transfer_tail P V A B rho hclass hnoise hrho
      G hG hnull hgood N hN hcanonical j upper x hx htail
  · exact local_loss_process_zero_variance P V A B rho hclass hnoise hrho
      N hN hcanonical j upper x hx (le_of_not_gt hv)
/-- Suppose [the class is measurable, closed under scaling toward zero, and
has a common nonnegative almost-sure envelope B, with the empty class
allowed](hyp:hclass), [the noise has nonnegative almost-sure absolute bound
A](hyp:hnoise), [rho is positive](hyp:hrho), [the sample size N is at least
one](hyp:hN), [the full, masked, signed and ghost suprema satisfy the canonical
measurability assumptions](hyp:hcanonical), and [x is positive](hyp:hx).
[For either the localized square or noise-product class and either deviation
direction, with probability at least 1 − exp(−x), the deviation is at most
the infimum over positive alpha of twice (1 + alpha) times the signed
Rademacher average, plus the square root of 2 B² rho² x/N for squares or
2 A² rho² x/N for products, plus B² (1/3 + 1/alpha) x/N for squares or
2AB (1/3 + 1/alpha) x/N for products](goal). -/
lemma local_loss_process_concentration {X : Type*} [MeasurableSpace X]
    (P : Measure (X × ℝ)) [IsProbabilityMeasure P] (V : Set (X → ℝ)) (A B rho : ℝ)
    (hclass : assumption_local_loss_process_2 (P.map Prod.fst) V B)
    (hnoise : assumption_local_loss_process_3 P A)
    (hrho : 0 < rho) (N : ℕ) (hN : 1 ≤ N)
    (hcanonical : assumption_local_loss_process_5 P (P.map Prod.fst) V rho N) (x : ℝ) (hx : 0 < x) :
    ∀ j : Fin 2, ∀ upper : Bool,
      let F : Set ((X × ℝ) → ℝ) := {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
        g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)}
      let variance := if j = 0 then B^2*rho^2 else A^2*rho^2
      let width := if j = 0 then B^2 else 2*A*B
      ENNReal.ofReal (1-Real.exp (-x)) ≤ sampleLaw P N {s |
        (if upper then processSup P F s else processSup P {g | ∃ f ∈ F, g = fun z => -f z} s) ≤
        sInf {z : ℝ | ∃ alpha : ℝ, 0 < alpha ∧ z =
          2*(1+alpha)*signedRademacherAverage P N F + Real.sqrt (2*variance*x/N) +
          width*(1/3+1/alpha)*x/N}} := by
  rcases hclass.2 with hV | hV
  · subst V
    intro j upper
    letI : IsProbabilityMeasure (sampleLaw P N) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => P)))
    simpa [localizedClass, processSup] using
      (ENNReal.ofReal_le_one.mpr (show 1-Real.exp (-x) ≤ 1 by
        linarith [Real.exp_pos (-x)]))
  · exact local_loss_process_concentration_with_zero P V A B rho hV hnoise
      hrho N hN hcanonical x hx

end
end Papers.CateLrNov22.Prior
