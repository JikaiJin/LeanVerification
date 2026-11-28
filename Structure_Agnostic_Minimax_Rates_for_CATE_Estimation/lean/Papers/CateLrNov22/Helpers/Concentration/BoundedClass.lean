module
public import Papers.CateLrNov22.Basic
public import Papers.CateLrNov22.Helpers.Concentration.TailArithmetic

/-! Current paper statements over the preserved Prior development. -/

public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

set_option linter.unusedSectionVars false
set_option linter.style.whitespace false

namespace Papers.CateLrNov22
open MeasureTheory ProbabilityTheory Prior
open scoped ENNReal BigOperators Topology
noncomputable section

-- PRIOR: Papers.CateLrNov22.Prior.local_loss_process_concentration
-- @node: lem:bounded-class-concentration
/-- [There is a universal positive constant such that, for any positive independent sample size, positive localization radius, failure probability strictly between zero and one, bounded noise, measurable star-shaped function class with a common almost-sure envelope, and the local-loss sampling and process-measurability assumptions, with probability at least one minus the failure probability the absolute population-to-sample deviations of both squared functions and noise products are simultaneously bounded over the population L2 localized class: their bounds are the constant times, respectively, the function envelope or noise bound times the localized Rademacher average plus the localization radius times that same bound times the square root of log of eight divided by the failure probability over sample size, plus the squared function envelope or the product of the noise and function bounds times that log divided by sample size](goal).

Peter L. Bartlett, Olivier Bousquet and Shahar Mendelson (2005), Local Rademacher complexities, Theorem 2.1; cite:bartlett2005local. Contraction and the simultaneous four-event union bound are additional obligations of this lemma. Source: https://www.stat.berkeley.edu/~bartlett/papers/bbm-lrc-05.pdf -/
lemma Results.boundedClassConcentration : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (P : Measure (X × ℝ)) -- @realizes P(joint probability law of covariates and the scalar noise coordinate) ; @realizes \xi_i(real second coordinate of each independent observation pair)
      (V : Set (X → ℝ)) (A B rho delta : ℝ) (N : ℕ), -- @realizes N(positive iid sample count in the empirical process) ; @realizes A(nonnegative bound on the scalar observation coordinate) ; @realizes B(common nonnegative envelope of the general function class)
      ∀ hN : 1 ≤ N, Assumptions.localLossSample P N hN (sampleLaw P N) id (fun s => Prior.empiricalMeasure hN s) → 0 < rho → 0 < delta → delta < 1 → -- @realizes \rho(strictly positive population L2 localization radius) ; @realizes \delta(failure parameter strictly between zero and one)
      Assumptions.localLossNoise P A → ∀ hclass : Assumptions.localLossClass (P.map Prod.fst) V B,
      Assumptions.localLossMeasurability P V rho N →
      Assumptions.bkOwner4 P V rho N →
      let x := Real.log (8/delta)
      let rad := rademacherAverage (P.map Prod.fst) N (Prior.localizedClass (P.map Prod.fst) V rho)
        (localizedClass_memLp (P.map Prod.fst) V rho hclass.2.1)
          (fun f hf => hclass.2.1 f hf.1)
      ENNReal.ofReal (1-delta) ≤ sampleLaw P N {s | ∀ f ∈ Prior.localizedClass (P.map Prod.fst) V rho,
        ENNReal.ofReal (|(∫ z, (f z.1)^2 ∂P) - Prior.empiricalMean (fun z => (f z.1)^2) s|) ≤
          ENNReal.ofReal C * (ENNReal.ofReal B * rad +
            ENNReal.ofReal (B*rho*Real.sqrt (x/N)+B^2*x/N)) ∧
        ENNReal.ofReal (|(∫ z, z.2*f z.1 ∂P) - Prior.empiricalMean (fun z => z.2*f z.1) s|) ≤
          ENNReal.ofReal C * (ENNReal.ofReal A * rad +
            ENNReal.ofReal (A*rho*Real.sqrt (x/N)+A*B*x/N))} := by
  classical
  refine ⟨32, by norm_num, ?_⟩
  intro X _ P V A B rho delta N hN hsample hrho hd hd1 hnoise hclass hmeas hc
  let : IsProbabilityMeasure P := hsample.1
  let : IsProbabilityMeasure (sampleLaw P N) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => P)))
  have hclass' : assumption_local_loss_process_2 (P.map Prod.fst) V B :=
    (local_loss_class_iff_scaling _ _ _).mpr hclass
  rcases hclass'.2 with hempty | hv
  · subst V
    simpa [localizedClass] using
      (ENNReal.ofReal_le_one.mpr (show 1-delta ≤ 1 by linarith))
  let x := Real.log (8/delta)
  let R := Prior.rademacherAverage (P.map Prod.fst) N
    (localizedClass (P.map Prod.fst) V rho)
  let F := fun j : Fin 2 => processClasses (P.map Prod.fst) V rho j.succ
  let k := fun j : Fin 2 => if j = 0 then B else A
  let w := fun j : Fin 2 => if j = 0 then B^2 else A*B
  let width := fun j : Fin 2 => if j = 0 then B^2 else 2*A*B
  let t := fun j : Fin 2 => 32*(k j*R + (k j*rho*Real.sqrt (x/N)+w j*x/N))
  let signed := fun (j : Fin 2) (upper : Bool) =>
    {g | ∃ f ∈ F j, g = fun z => if upper then f z else -f z}
  let Q := sampleLaw P N
  let good : Fin 2 × Bool → Set (Fin N → X × ℝ) := fun b => {s | processSup P (signed b.1 b.2) s ≤ (t b.1 : EReal)}
  have hA := hnoise.1
  have hB := hclass.1
  have hk (j : Fin 2) : 0 ≤ k j := by dsimp [k]; split_ifs <;> assumption
  have hw (j : Fin 2) : 0 ≤ w j := by dsimp [w]; split_ifs <;> positivity
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < x := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have hexp : Real.exp (-x) = delta/8 := by
    rw [Real.exp_neg, Real.exp_log (show 0 < 8/delta by positivity)]
    simp only [inv_div]
  have hF (j : Fin 2) : F j = {g | ∃ f ∈ localizedClass (P.map Prod.fst) V rho,
      g = if j = 0 then (fun z => (f z.1)^2) else (fun z => z.2*f z.1)} := by
    fin_cases j <;> simp [F, processClasses]
  have hvariance (j : Fin 2) : (if j = 0 then B^2*rho^2 else A^2*rho^2) =
      (k j)^2*rho^2 := by
    dsimp [k]
    split_ifs <;> rfl
  have hsign (j : Fin 2) (upper : Bool) : signed j upper =
      if upper then F j else {g | ∃ f ∈ F j, g = fun z => -f z} := by
    cases upper <;> ext g <;> simp [signed]
  have hmeas (b : Fin 2 × Bool) : MeasurableSet (good b) :=
    measurableSet_le ((hc b.1.succ).1 b.2).1 measurable_const
  have hprob (b : Fin 2 × Bool) : 1-delta/8 ≤ Q.real (good b) := by
    have htail := local_loss_process_concentration P V A B rho hclass' hnoise hrho N hN hc x hx b.1 b.2
    simp only [← hF, hvariance] at htail
    have hcontract := boundedClassRademacherContraction P V A B rho hv hnoise hrho N hN hc b.1
    have hw0 : 0 ≤ width b.1 := by dsimp [width]; split_ifs <;> positivity
    have hww : width b.1 ≤ 2*w b.1 := by
      dsimp [width, w]; split_ifs <;> nlinarith [sq_nonneg B]
    have harith := boundedClassTailArithmetic (k b.1) (w b.1) rho x N R
      (signedRademacherAverage P N (F b.1)) (width b.1)
      (hk _) (hw _) hrho.le hx.le hn ENNReal.toReal_nonneg hcontract.1 hcontract.2 hw0 hww
    have htail' : ENNReal.ofReal (1-delta/8) ≤ Q (good b) := by
      rw [hexp] at htail
      apply htail.trans
      apply measure_mono
      intro s hs
      change processSup P (signed b.1 b.2) s ≤ (t b.1 : EReal)
      rw [hsign]
      have hs' := hs.trans (EReal.coe_le_coe_iff.mpr harith)
      cases hb : b.2 <;> simpa only [hb, Bool.false_eq_true, if_false, if_true] using hs'
    rw [← ofReal_measureReal] at htail'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Q.real (good b))).mp htail'
  let E := ⋂ b : Fin 2 × Bool, good b
  have hE : MeasurableSet E := MeasurableSet.iInter hmeas
  have hbad (b : Fin 2 × Bool) : Q.real (good b)ᶜ ≤ delta/8 := by
    rw [measureReal_compl (hmeas b), probReal_univ]
    linarith [hprob b]
  have hbadUnion : Q.real Eᶜ ≤ delta/2 := by
    rw [show Eᶜ = ⋃ b : Fin 2 × Bool, (good b)ᶜ by simp only [E, Set.compl_iInter]]
    calc
      _ ≤ ∑ b : Fin 2 × Bool, Q.real (good b)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _b : Fin 2 × Bool, delta/8 := Finset.sum_le_sum (fun b _ => hbad b)
      _ = delta/2 := by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hmass : 1-delta ≤ Q.real E := by
    have hsum := measureReal_add_measureReal_compl (μ := Q) hE
    rw [probReal_univ] at hsum
    linarith
  have hmass' : ENNReal.ofReal (1-delta) ≤ Q E := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hmass
  apply hmass'.trans (measure_mono ?_)
  intro s hs f hf
  have hdev (j : Fin 2) :
      |(∫ z, (if j = 0 then (f z.1)^2 else z.2*f z.1) ∂P) -
        empiricalMean (fun z => if j = 0 then (f z.1)^2 else z.2*f z.1) s| ≤ t j := by
    let g := fun z : X × ℝ => if j = 0 then (f z.1)^2 else z.2*f z.1
    have hg : g ∈ F j := by
      rw [hF]
      refine ⟨f, hf, ?_⟩
      funext z
      dsimp [g]
      split_ifs <;> rfl
    have hpos : g ∈ signed j true := ⟨g, hg, rfl⟩
    have hneg : (fun z => -g z) ∈ signed j false := ⟨g, hg, rfl⟩
    have hp : (((∫ z, g z ∂P)-empiricalMean g s : ℝ) : EReal) ≤ t j :=
      (le_iSup (fun u : signed j true => (((∫ z, u.1 z ∂P)-empiricalMean u.1 s : ℝ) : EReal)) ⟨g, hpos⟩).trans
        (Set.mem_iInter.mp hs (j, true))
    have hm : (((∫ z, -g z ∂P)-empiricalMean (fun z => -g z) s : ℝ) : EReal) ≤ t j :=
      (le_iSup (fun u : signed j false => (((∫ z, u.1 z ∂P)-empiricalMean u.1 s : ℝ) : EReal)) ⟨_, hneg⟩).trans
        (Set.mem_iInter.mp hs (j, false))
    have hp' := EReal.coe_le_coe_iff.mp hp
    have hm' := EReal.coe_le_coe_iff.mp hm
    rw [integral_neg] at hm'
    simp only [empiricalMean, Finset.sum_neg_distrib, mul_neg] at hm'
    exact abs_le.mpr ⟨by dsimp [g, empiricalMean] at *; linarith, hp'⟩
  have hconvert (j : Fin 2) : ENNReal.ofReal (t j) ≤
      ENNReal.ofReal 32 * (ENNReal.ofReal (k j) *
        rademacherAverage (P.map Prod.fst) N (localizedClass (P.map Prod.fst) V rho)
          (localizedClass_memLp (P.map Prod.fst) V rho hclass.2.1)
          (fun f hf => hclass.2.1 f hf.1) +
        ENNReal.ofReal (k j*rho*Real.sqrt (x/N)+w j*x/N)) := by
    have hkj := hk j
    have hwj := hw j
    have hR : 0 ≤ R := ENNReal.toReal_nonneg
    change ENNReal.ofReal (32*(k j*R + (k j*rho*Real.sqrt (x/N)+w j*x/N))) ≤ _
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (hk j)]
    gcongr
    exact ENNReal.ofReal_toReal_le
  constructor
  · exact (ENNReal.ofReal_le_ofReal (hdev 0)).trans (hconvert 0)
  · exact (ENNReal.ofReal_le_ofReal (hdev 1)).trans (hconvert 1)

end
end Papers.CateLrNov22
