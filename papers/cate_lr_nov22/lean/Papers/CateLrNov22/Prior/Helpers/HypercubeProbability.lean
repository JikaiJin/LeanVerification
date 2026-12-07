module
public import Papers.CateLrNov22.Prior.Helpers.TestingDefinitions
public import Causalean.Mathlib.MeasureTheory.FiniteMaximizer
public import Causalean.Stat.Minimax.Assouad
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Paper-owned scaffold for projected CATE under population Lr nuisance control. -/

@[expose] public section

set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option linter.unusedVariables false

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal BigOperators
/-- If [an estimator taking values in the target metric space is
measurable](hyp:hT), [there exists a measurable decoder into the Boolean
hypercube whose selected target is at least as close to the estimate as every
other vertex's target, at every observation](goal). -/
lemma nearestVertex_exists {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [MetricSpace T] [BorelSpace T] {J : ℕ}
    (target : (Fin J → Bool) → T) (T_hat : Z → T) (hT : Measurable T_hat) :
    ∃ decode : Z → (Fin J → Bool), Measurable decode ∧
      ∀ z omega, dist (T_hat z) (target (decode z)) ≤ dist (T_hat z) (target omega) := by
  classical
  let score : (Fin J → Bool) → Z → ℝ := fun omega z => -dist (T_hat z) (target omega)
  have hscore (omega : Fin J → Bool) : Measurable (score omega) := by
    fun_prop
  refine ⟨Causalean.Mathlib.MeasureTheory.finiteClassMaximizer _ score, ?_, ?_⟩
  · exact (Causalean.Mathlib.MeasureTheory.measurable_finiteClassMaximizer hscore).mono
      le_rfl le_top
  · intro z omega
    exact neg_le_neg_iff.mp
      (Causalean.Mathlib.MeasureTheory.finiteClassMaximizer_spec score z omega)
/-- For [a decoder from observations to Boolean vertices](hyp:decode),
[a true vertex omega](hyp:omega), and [an observation z](hyp:z), [the decoded
Hamming error](goal) is the number of coordinates on which the decoded vertex
differs from omega, regarded as a real number. -/
def decodedHammingError {Z : Type*} {J : ℕ} (decode : Z → (Fin J → Bool))
    (omega : Fin J → Bool) (z : Z) : ℝ :=
  hamming (decode z) omega
/-- [The decoded Hamming error at any observation and true vertex lies between
zero and the number J of coordinates, inclusive](goal). -/
lemma decodedHammingError_bounds {Z : Type*} {J : ℕ}
    (decode : Z → (Fin J → Bool)) (omega : Fin J → Bool) (z : Z) :
    0 ≤ decodedHammingError decode omega z ∧ decodedHammingError decode omega z ≤ J := by
  constructor
  · exact Nat.cast_nonneg _
  · unfold decodedHammingError hamming
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin J))
      (fun j => decode z j ≠ omega j)).trans_eq (Finset.card_fin J)
/-- [The Hamming distance between two Boolean vertices, regarded as a real
number, equals the sum of the indicators that their coordinates differ](goal). -/
lemma hamming_cast_sum {J : ℕ} (omega omega' : Fin J → Bool) :
    (hamming omega omega' : ℝ) = ∑ j, if omega j ≠ omega' j then (1 : ℝ) else 0 := by
  classical
  unfold hamming
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> norm_num

/-- [Flipping a single coordinate of a Boolean vertex produces a vertex at
Hamming distance one](goal). -/
lemma hamming_flipBit {J : ℕ} (omega : Fin J → Bool) (j : Fin J) :
    hamming omega (Causalean.Stat.flipBit j omega) = 1 := by
  classical
  have h : (hamming omega (Causalean.Stat.flipBit j omega) : ℝ) = 1 := by
    rw [hamming_cast_sum, Finset.sum_eq_single j]
    · cases h : omega j <;> simp [Causalean.Stat.flipBit_self, h]
    · intro k _ hkj
      simp [Causalean.Stat.flipBit, Function.update_of_ne hkj]
    · simp
  exact_mod_cast h

/-- If [a Boolean-vertex decoder is measurable](hyp:hd), [for every coordinate
and Boolean value, the event that the decoded coordinate equals that value
is measurable](goal). -/
lemma decoded_coordinate_events {Z : Type*} [MeasurableSpace Z] {J : ℕ}
    (decode : Z → Fin J → Bool) (hd : Measurable decode) :
    ∀ j (b : Bool), MeasurableSet {z | decode z j = b} := by
  intro j b
  first
  | fun_prop
  | exact measurableSet_eq_fun ((measurable_pi_apply j).comp hd) measurable_const

/-- If [a Boolean-vertex decoder is measurable](hyp:hd), [its decoded Hamming
error relative to any fixed true vertex is a measurable real-valued function
of the observation](goal). -/
@[fun_prop] lemma measurable_decodedHammingError {Z : Type*} [MeasurableSpace Z] {J : ℕ}
    (decode : Z → Fin J → Bool) (hd : Measurable decode) (omega : Fin J → Bool) :
    Measurable (decodedHammingError decode omega) := by
  first
  | fun_prop
  |
    classical
    change Measurable (fun z => (hamming (decode z) omega : ℝ))
    simp only [hamming_cast_sum]
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite
      (Causalean.Stat.measurableSet_decode_ne decode (decoded_coordinate_events decode hd) j (omega j))
      measurable_const measurable_const

/-- If [a Boolean-vertex decoder is measurable](hyp:hd), [the expected decoded
Hamming error under the probability law at any true vertex equals the Hamming
risk, the sum of the coordinate error probabilities](goal). -/
lemma integral_decodedHammingError {Z : Type*} [MeasurableSpace Z] {J : ℕ}
    (P : (Fin J → Bool) → Measure Z) [∀ omega, IsProbabilityMeasure (P omega)]
    (decode : Z → Fin J → Bool) (hd : Measurable decode) (omega : Fin J → Bool) :
    (∫ z, decodedHammingError decode omega z ∂P omega) =
      Causalean.Stat.hammingRisk P decode omega := by
  classical
  have hi (j : Fin J) : Integrable (fun z => if decode z j ≠ omega j then (1 : ℝ) else 0)
      (P omega) := by
    have he := Causalean.Stat.measurableSet_decode_ne decode
      (decoded_coordinate_events decode hd) j (omega j)
    refine ((integrable_const (μ := P omega) (1 : ℝ)).indicator he).congr ?_
    filter_upwards [] with z
    simp [Set.indicator]
  simp only [decodedHammingError, hamming_cast_sum, Causalean.Stat.hammingRisk]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  have he := Causalean.Stat.measurableSet_decode_ne decode
    (decoded_coordinate_events decode hd) j (omega j)
  simpa only [Set.indicator, Set.mem_ofPred_eq, smul_eq_mul, mul_one] using
    (integral_indicator_const (μ := P omega) (1 : ℝ) he)

/-- If [a Boolean-vertex decoder is measurable](hyp:hd), [under any probability
law its expected Hamming error relative to a fixed vertex is at most a times
J plus (1-a) times J times the probability that the error is at least a times
J, for every real a](goal). -/
lemma integral_decodedHammingError_le_tail {Z : Type*} [MeasurableSpace Z] {J : ℕ}
    (μ : Measure Z) [IsProbabilityMeasure μ] (decode : Z → Fin J → Bool)
    (hd : Measurable decode) (omega : Fin J → Bool) (a : ℝ) :
    (∫ z, decodedHammingError decode omega z ∂μ) ≤ a * J + (1-a)*J*
      μ.real {z | a*J ≤ decodedHammingError decode omega z} := by
  classical
  let A : Set Z := {z | a*J ≤ decodedHammingError decode omega z}
  have hA : MeasurableSet A := by
    first
    | fun_prop
    | exact measurableSet_le measurable_const (measurable_decodedHammingError decode hd omega)
  have hi := (integrable_const (μ := μ) ((1-a)*(J : ℝ))).indicator hA
  have hcount : Integrable (decodedHammingError decode omega) μ := by
    apply Integrable.mono' (integrable_const (J : ℝ))
      (measurable_decodedHammingError decode hd omega).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (decodedHammingError_bounds decode omega z).1]
    exact (decodedHammingError_bounds decode omega z).2
  have hp (z : Z) : decodedHammingError decode omega z ≤ a*J +
      A.indicator (fun _ => (1-a)*(J : ℝ)) z := by
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      nlinarith [(decodedHammingError_bounds decode omega z).2]
    · rw [Set.indicator_of_notMem hz]
      have hz' : decodedHammingError decode omega z < a*J := lt_of_not_ge hz
      linarith
  have h := integral_mono hcount ((integrable_const (a*(J : ℝ))).add hi) hp
  rw [integral_add' (integrable_const _) hi, integral_const,
    integral_indicator_const _ hA] at h
  simpa only [probReal_univ, smul_eq_mul, one_mul, mul_one, mul_comm, A] using h

/-- If [the decoder always selects a target closest to the estimate](hyp:hnear)
and [b is positive and target distances are at least b times the square root
of their vertices' Hamming distance](hyp:hsep), [the event that the decoded
Hamming error is at least a times J is contained in the event that the
estimate's distance from the true target is at least b/2 times the square
root of a times J](goal). -/
lemma decodedHamming_tail_subset {Z T : Type*} [MetricSpace T] {J : ℕ}
    (target : (Fin J → Bool) → T) (T_hat : Z → T) (decode : Z → Fin J → Bool)
    (hnear : ∀ z omega, dist (T_hat z) (target (decode z)) ≤ dist (T_hat z) (target omega))
    (b a : ℝ) (hsep : assumption_hypercube_prob_separation target b) (omega : Fin J → Bool) :
    {z | a*J ≤ decodedHammingError decode omega z} ⊆
      {z | b/2*Real.sqrt (a*J) ≤ dist (T_hat z) (target omega)} := by
  intro z hz
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) hsep.1.le
  have ht : dist (target (decode z)) (target omega) ≤
      dist (T_hat z) (target (decode z)) + dist (T_hat z) (target omega) := by
    simpa only [dist_comm (target (decode z)) (T_hat z)] using
      dist_triangle (target (decode z)) (T_hat z) (target omega)
  have hsep' := hsep.2 (decode z) omega
  have hn := hnear z omega
  change b/2*Real.sqrt (a*J) ≤ dist (T_hat z) (target omega)
  change a*J ≤ (hamming (decode z) omega : ℝ) at hz
  change b*Real.sqrt (a*J) ≤ b*Real.sqrt (hamming (decode z) omega) at hs
  nlinarith

/-- If [b is positive and target distances are at least b times the square
root of their vertices' Hamming distance](hyp:hsep), [J is at least one,
gamma lies strictly between zero and one half, and neighboring laws have total
variation at most (1-2 gamma)/4](hyp:hneighbor), and [every pair of vertex
laws consists of probability measures](hyp:hlaws), [setting epsilon to
(1-2 gamma)/4, a to (1-2 gamma)/8, and p to ((1-epsilon)/2-a)/(1-a) gives p
strictly greater than gamma, and every measurable estimator has supremum over
vertices of its probability of metric error at least b/2 times the square
root of a times J bounded below by p](goal). -/
lemma hypercube_prob {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T]
    [MetricSpace T] [BorelSpace T] {J : ℕ} (P : (Fin J → Bool) → Measure Z)
    (target : (Fin J → Bool) → T) (b gamma : ℝ)
    (hsep : assumption_hypercube_prob_separation target b)
    (hneighbor : assumption_hypercube_prob_neighbors P gamma)
    (hlaws : ∀ omega omega', assumption_pin_21 (P omega) (P omega')) :
    let epsilonGamma := (1-2*gamma)/4
    let aGamma := (1-2*gamma)/8
    let pGamma := ((1-epsilonGamma)/2-aGamma)/(1-aGamma)
    gamma < pGamma ∧ ∀ T_hat : Z → T, Measurable T_hat →
      ENNReal.ofReal pGamma ≤ ⨆ omega, P omega {s |
        b/2*Real.sqrt (aGamma*J) ≤ dist (T_hat s) (target omega)} := by
  classical
  dsimp only
  obtain ⟨hJ, hg, hgHalf, hneighbor⟩ := hneighbor
  letI (omega : Fin J → Bool) : IsProbabilityMeasure (P omega) := (hlaws omega omega).1
  have ha : 0 < (1-2*gamma)/8 ∧ (1-2*gamma)/8 < 1 := by
    constructor <;> linarith
  have hden : 0 < 1-(1-2*gamma)/8 := by linarith [ha.2]
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (show 0 < 1-2*gamma by linarith)
      (show 0 < 2+gamma by linarith)]
  · intro T_hat hT
    obtain ⟨decode, hd, hn⟩ := nearestVertex_exists target T_hat hT
    obtain ⟨omega, hrisk⟩ := Causalean.Stat.assouad_exists P decode
      (decoded_coordinate_events decode hd)
      (fun j omega => hneighbor omega (Causalean.Stat.flipBit j omega) (hamming_flipBit omega j))
    have htail := integral_decodedHammingError_le_tail (P omega) decode hd omega ((1-2*gamma)/8)
    rw [integral_decodedHammingError P decode hd omega] at htail
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    have hprob : ((1-(1-2*gamma)/4)/2-(1-2*gamma)/8)/(1-(1-2*gamma)/8) ≤
        (P omega).real {z | (1-2*gamma)/8*J ≤ decodedHammingError decode omega z} := by
      rw [div_le_iff₀ hden]
      have hprod : (J : ℝ)*(((1-(1-2*gamma)/4)/2-(1-2*gamma)/8)-
          (P omega).real {z | (1-2*gamma)/8*J ≤ decodedHammingError decode omega z}*
            (1-(1-2*gamma)/8)) ≤ 0 := by nlinarith [hrisk, htail]
      nlinarith
    have hmetric := hprob.trans (measureReal_mono
      (decodedHamming_tail_subset target T_hat decode hn b ((1-2*gamma)/8) hsep omega))
    apply le_trans _ (le_iSup (fun omega => P omega {z |
      b/2*Real.sqrt ((1-2*gamma)/8*J) ≤ dist (T_hat z) (target omega)}) omega)
    exact (ENNReal.ofReal_le_ofReal hmetric).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top (P omega) _))
end Papers.CateLrNov22.Prior
