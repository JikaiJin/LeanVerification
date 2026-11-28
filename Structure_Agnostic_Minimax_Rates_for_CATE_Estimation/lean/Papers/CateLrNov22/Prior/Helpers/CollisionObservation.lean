module
public import Papers.CateLrNov22.Prior.Helpers.SharedSignCollision
public import Papers.CateLrNov22.Prior.T13

/-! Exact transport between Boolean experiments and the paper's observed laws. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

/-- For [a covariate, Boolean treatment and Boolean outcome triple](hyp:z),
the [encoded observation](goal) retains the covariate and treatment and converts
the outcome to the real number one when true and zero when false. -/
def binaryObservationEncode {X : Type*} (z : X × (Bool × Bool)) : Observation X :=
  (z.1, z.2.1, if z.2.2 then 1 else 0)

/-- [Converting a Boolean outcome to its real zero-or-one value while retaining
the covariate and treatment is a measurable map](goal). -/
@[fun_prop] lemma binaryObservationEncode_measurable {X : Type*} [MeasurableSpace X] :
    Measurable (binaryObservationEncode (X := X)) := by
  unfold binaryObservationEncode
  exact measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk
    ((measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (measurable_snd.comp measurable_snd)))

/-- If [the candidate propensity and both outcome regressions are measurable](hyp:hz),
[the observation law equals the joint covariate and Boolean experiment law
after encoding the outcome as a real zero-or-one value](goal). -/
lemma observationLaw_eq_binary_map {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (z : Candidate X) (hz : measurablePair z) :
    observationLaw PX z = (PX ⊗ₘ binaryKernel z hz).map binaryObservationEncode := by
  classical
  letI : IsMarkovKernel (binaryKernel z hz) := binaryKernel_markov z hz
  ext A hA
  have hm (a y : Bool) : Measurable (fun x : X => (x,a,if y then (1 : ℝ) else 0)) := by
    fun_prop
  have hterm (a y : Bool) :
      Measurable (fun x : X => ENNReal.ofReal (binaryMass z x a y) *
        A.indicator (1 : Observation X → ℝ≥0∞) (x,a,if y then (1 : ℝ) else 0)) := by
    fun_prop
  rw [Measure.map_apply binaryObservationEncode_measurable hA,
    Measure.compProd_apply (hA.preimage binaryObservationEncode_measurable)]
  simp only [observationLaw, Measure.finsetSum_apply,
    Measure.map_apply (hm _ _) hA, withDensity_apply _ (hA.preimage (hm _ _))]
  have hs (a y : Bool) :
      (∫⁻ x in (fun x : X => (x,a,if y then (1 : ℝ) else 0)) ⁻¹' A,
        ENNReal.ofReal (binaryMass z x a y) ∂PX) =
      ∫⁻ x, ENNReal.ofReal (binaryMass z x a y) *
        A.indicator (1 : Observation X → ℝ≥0∞) (x,a,if y then (1 : ℝ) else 0) ∂PX := by
    rw [← lintegral_indicator (hA.preimage (hm a y))]
    apply lintegral_congr
    intro x
    by_cases hx : (x,a,if y then (1 : ℝ) else 0) ∈ A <;> simp [hx, Set.indicator]
  simp_rw [hs]
  have hinner (a : Bool) :
      (∑ y : Bool, ∫⁻ x, ENNReal.ofReal (binaryMass z x a y) *
        A.indicator (1 : Observation X → ℝ≥0∞) (x,a,if y then (1 : ℝ) else 0) ∂PX) =
      ∫⁻ x, ∑ y : Bool, ENNReal.ofReal (binaryMass z x a y) *
        A.indicator (1 : Observation X → ℝ≥0∞) (x,a,if y then (1 : ℝ) else 0) ∂PX :=
    (lintegral_finsetSum Finset.univ (fun y _ => hterm a y)).symm
  simp_rw [hinner]
  rw [← lintegral_finsetSum Finset.univ (fun a _ =>
    Finset.measurable_fun_sum _ (fun y _ => hterm a y))]
  apply lintegral_congr
  intro x
  change _ = binaryMeasure z x (Prod.mk x ⁻¹' binaryObservationEncode ⁻¹' A)
  simp only [binaryMeasure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ ((hA.preimage binaryObservationEncode_measurable).preimage
      measurable_prodMk_left), smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- If [the same transformation is measurable](hyp:hf), [applying it to two
probability laws cannot increase their total variation distance](goal). -/
lemma tvDist_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → Y) (hf : Measurable f) :
    Causalean.Stat.tvDist (P.map f) (Q.map f) ≤ Causalean.Stat.tvDist P Q := by
  letI : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  unfold Causalean.Stat.tvDist
  apply ciSup_le
  intro A
  rw [map_measureReal_apply hf A.2, map_measureReal_apply hf A.2]
  exact Causalean.Stat.abs_measureReal_sub_le_tvDist (A.2.preimage hf)

/-- If [the candidate propensity and both outcome regressions are measurable](hyp:hz),
[the independent observation sample law equals the independent Boolean
experiment sample law after encoding every sampled outcome as a real
zero-or-one value](goal). -/
lemma sampleLaw_binary_map {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (z : Candidate X)
    (hz : measurablePair z) (n : ℕ) :
    sampleLaw (observationLaw PX z) n =
      (sampleLaw (PX ⊗ₘ binaryKernel z hz) n).map
        (fun s i => binaryObservationEncode (s i)) := by
  letI : IsMarkovKernel (binaryKernel z hz) := binaryKernel_markov z hz
  rw [observationLaw_eq_binary_map PX z hz]
  exact (Measure.pi_map_pi (fun _ => binaryObservationEncode_measurable.aemeasurable)).symm

/-- [At every covariate value, setting the propensity and both outcome
regressions to one half gives the uniform law on the four Boolean treatment
and outcome pairs](goal). -/
lemma binaryMeasure_constant {X : Type*} (x : X) :
    binaryMeasure (constantPair X) x = (PMF.uniformOfFintype (Bool × Bool)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨a,y⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases a <;> cases y <;>
    norm_num [binaryMeasure, binaryMass, constantPair, bitMass, clipProbability,
      Fintype.sum_bool, PMF.uniformOfFintype_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)] <;>
    rw [ENNReal.ofReal_div_of_pos (by norm_num)] <;> norm_num

/-- If [the observation transformation is measurable](hyp:hf), [transforming
the mixture of observation measures under the uniform Boolean sign prior
equals mixing the individually transformed measures under that prior](goal). -/
lemma signPrior_bind_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : ℕ) (Q : (Fin M → Bool) → Measure X) (f : X → Y) (hf : Measurable f) :
    ((SharedSignCollision.signPrior M).bind Q).map f =
      (SharedSignCollision.signPrior M).bind (fun s => (Q s).map f) := by
  ext A hA
  rw [Measure.map_apply hf hA, Measure.bind_apply (hA.preimage hf)
    (measurable_of_finite _).aemeasurable,
    Measure.bind_apply hA (measurable_of_finite _).aemeasurable]
  simp only [Measure.map_apply hf hA]

end
end Papers.CateLrNov22.Prior
