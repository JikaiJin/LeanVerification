module

public import Papers.GeneralFunctional.Helpers.ATEAlgebra
public import Papers.GeneralFunctional.Helpers.ATEReadings
public import Papers.GeneralFunctional.T16
public import Papers.GeneralFunctional.AteHellingerFoundations

/-!
# Full-sample ATE mixture Hellinger bound
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

open AteHellingerFoundations


-- @node: lem:hellinger-bound-ate
/-- Assume [positivity of `n`](hyp:hn); [positivity of `r`](hyp:hr); [the equality `↑PX = ateCubeReference K`](hyp:hU); [measurability (`Measurable mhat`)](hyp:hm); [the quantified measurability requirements `∀ (d : Bool), Measurable (ghat d)`](hyp:hg); [the nonnegative real parameter `εm`](hyp:εm,εg); [a common positive overlap margin below one half for the fitted propensity and both fitted arm regressions (`Assumptions.EstimatorMargin mhat ghat c`)](hyp:hb); [both nuisance radii being at most the overlap constant (`Assumptions.Pin7 εm εg c`)](hyp:hs); [measurable, pairwise disjoint paired cells covering the covariate space (`Definitions.IsPairedPartition B`)](hyp:hB); [the balanced selected ATE partition (`Assumptions.AteSelectedPartition (↑PX) mhat r B`)](hyp:hpartition); [the ATE partition size needed for the Hellinger bound (`Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ`)](hyp:hsize). Then [The squared Hellinger distance between the full anchor IID density and the uniform shared-sign ATE alternative mixture is at most δ](goal).

One common sign vector is drawn before all n observations. Law validity
is proved from the small-radius premise, never assumed as a testing bound.

In notation: `have μ := ((↑PX).prod Measure.count).prod Measure.count; have p := fun sample => ∏ i, ateBinaryDensity mhat ghat (sample i); have q := fun sample => ∫ (signs : Fin (2 ^ (r - 1)) → Bool), ∏ i, ateBinaryDensity (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).1 (Definitions.AteAlternatives mhat ghat εm εg (Definitions.AtePairedBump r hr B hB signs)).2 (sample i) ∂Definitions.AteMixingMeasure r hr; Causalean.Stat.hellingerSqDensity (Measure.pi fun x => μ) p q ≤ δ`. -/
lemma HellingerBoundAte (K n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d))
    (c δ : ℝ) (εm εg : ℝ≥0)
    (hb : Assumptions.EstimatorMargin mhat ghat c)
    (hs : Assumptions.Pin7 εm εg c)
    (B : Fin (2 ^ (r - 1)) × Bool → Set (AteCube K))
    (hB : Definitions.IsPairedPartition B)
    (hpartition : Assumptions.AteSelectedPartition (PX : Measure _) mhat r B)
    (hsize : Assumptions.AteHellingerPartitionSize (2 ^ r) n c δ) :
    let μ := (((PX : Measure _).prod (Measure.count : Measure Bool)).prod
      (Measure.count : Measure Bool))
    let p := fun sample : Fin n → ((AteCube K × Bool) × Bool) =>
      ∏ i, ateBinaryDensity mhat ghat (sample i)
    let q := fun sample : Fin n → ((AteCube K × Bool) × Bool) =>
      ∫ signs, (∏ i, ateBinaryDensity
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).1
        (Definitions.AteAlternatives mhat ghat εm εg
          (Definitions.AtePairedBump r hr B hB signs)).2 (sample i))
        ∂Definitions.AteMixingMeasure r hr
    Causalean.Stat.hellingerSqDensity (Measure.pi (fun _ : Fin n => μ)) p q ≤ δ := by
  classical
  have _ := hn
  have _ := hU
  let k := 2 ^ (r - 1)
  have hk : 0 < k := by positivity
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Ω := (AteCube K × Bool) × Bool
  let μ : Measure Ω := ((PX : Measure (AteCube K)).prod (Measure.count : Measure Bool)).prod
    (Measure.count : Measure Bool)
  let p₁ : Ω → ℝ := ateBinaryDensity mhat ghat
  let alt := fun a : Fin k → Bool => Definitions.AteAlternatives mhat ghat εm εg
    (Definitions.AtePairedBump r hr B hB a)
  let q₁ : (Fin k → Bool) → Ω → ℝ := fun a => ateBinaryDensity (alt a).1 (alt a).2
  have hbase : IsAteNuisancePair mhat ghat := nuisance_pair_of_margin mhat ghat hm hg c hb
  have hvalid (a : Fin k → Bool) : IsAteNuisancePair (alt a).1 (alt a).2 :=
    (AteFeasibilityComponents.ate_alternatives_feasible PX mhat ghat hm hg c hb εm εg hs r hr B hB a).1
  let P : ProbabilityMeasure Ω := ateBinaryLaw PX mhat ghat hbase
  let Q : (Fin k → Bool) → ProbabilityMeasure Ω := fun a => ateBinaryLaw PX (alt a).1 (alt a).2 (hvalid a)
  let π : Fin k → ProbabilityMeasure Bool := fun _ => ⟨(PMF.uniformOfFintype Bool).toMeasure, by infer_instance⟩
  let ρ : ProbabilityMeasure (Fin k → Bool) := ⟨Definitions.AteMixingMeasure r hr, by
    unfold Definitions.AteMixingMeasure
    infer_instance⟩
  have hρ : (ρ : Measure (Fin k → Bool)) = Measure.pi (fun j => (π j : Measure Bool)) := by
    exact (uniform_bool_product k).symm
  have hp : DensityRepresentative μ P p₁ := binary_law_density PX mhat ghat hbase
  have hq (a : Fin k → Bool) : DensityRepresentative μ (Q a) (q₁ a) :=
    binary_law_density PX (alt a).1 (alt a).2 (hvalid a)
  have hjoint : Measurable (Function.uncurry q₁) :=
    alternatives_joint_measurable mhat ghat εm εg r hr B hB hvalid
  let μN : Measure (Fin n → Ω) := Measure.pi (fun _ : Fin n => μ)
  let PN : ProbabilityMeasure (Fin n → Ω) := ⟨Measure.pi (fun _ : Fin n => (P : Measure Ω)), by infer_instance⟩
  let QN := fun a : Fin k → Bool => Measure.pi (fun _ : Fin n => (Q a : Measure Ω))
  have hQN : Measurable QN := measurable_of_countable _
  have hprob : IsProbabilityMeasure ((ρ : Measure (Fin k → Bool)).bind QN) :=
    isProbabilityMeasure_bind hQN.aemeasurable (Filter.Eventually.of_forall fun a => by
      dsimp only [QN]
      infer_instance)
  let QM : ProbabilityMeasure (Fin n → Ω) := ⟨(ρ : Measure (Fin k → Bool)).bind QN, hprob⟩
  let pN : (Fin n → Ω) → ℝ := fun x => ∏ i, p₁ (x i)
  let qN : (Fin n → Ω) → ℝ := fun x => ∫ a, ∏ i, q₁ a (x i) ∂(ρ : Measure (Fin k → Bool))
  have hpN : DensityRepresentative μN PN pN := iid_density μ P p₁ hp n
  have hmix := finite_prior_iid_mixture_density ρ μ Q q₁ hq hjoint n
  have hqN : DensityRepresentative μN QM qN := ⟨hmix.1, hmix.2.1, hmix.2.2.symm⟩
  have hpos (x : Fin n → Ω) : 0 < pN x :=
    Finset.prod_pos fun i _ => (binary_density_positive mhat ghat c hb (x i)).2
  have hHdens := hellinger_eq_positive_reference_density μN PN QM pN qN hpN hqN hpos
  change Causalean.Stat.hellingerSqDensity μN pN qN ≤ δ
  by_cases hδ : 2 ≤ δ
  · rw [← hHdens]
    exact (Causalean.Stat.Minimax.hellingerSqMeasure_bounds (PN : Measure (Fin n → Ω)) (QM : Measure (Fin n → Ω))).2.trans hδ
  · have hδsmall : δ < 2 := lt_of_not_ge hδ
    have hpow : 2 * k = 2 ^ r := by
      dsimp only [k]
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)]
    have hbig := small_tolerance_partition_gt_two (2 ^ r) n c δ hb.2.1 hδsmall hsize
    have hkbig : 1 < k := by
      have hh : 2 < 2 * k := by exact_mod_cast (by simpa only [hpow] using hbig : (2 : ℝ) < (2 * k : ℕ))
      omega
    let U : Fin k → Set (AteCube K) := fun j => B (j, false) ∪ B (j, true)
    let C : Fin k → Set Ω := fun j => {o | o.1.1 ∈ U j}
    have hUmeas (j : Fin k) : MeasurableSet (U j) := (hB.1 (j, false)).union (hB.1 (j, true))
    have hC := grouped_partition B hB
    have hpart : Assumptions.HypercubePartition (S := 1) (fun _ => C) := fun _ => hC
    have hmass (j : Fin k) : (P : Measure Ω).real (C j) = (k : ℝ)⁻¹ := by
      rw [measureReal_def, binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)]
      change (PX : Measure (AteCube K)).real (U j) = (k : ℝ)⁻¹
      exact paired_cell_real_mass PX k hk B hB
        (selected_partition_cell_mass PX mhat r B hpartition) j
    have hcell : Assumptions.HypercubeCellProbabilities (S := 1) (fun _ => P) (fun a _ => Q a) (fun _ => C) := by
      intro s j
      refine ⟨?_, ?_, ?_⟩
      · rw [hmass]
        exact inv_pos.mpr (Nat.cast_pos.mpr hk)
      · rw [hmass]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hkbig)
      · intro a
        exact (binary_law_cell_measure PX (alt a).1 (alt a).2 (hvalid a) (U j) (hUmeas j)).trans
          (binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)).symm
    have hlocal : Assumptions.HypercubeCoordinateLocality (S := 1) (fun a _ => q₁ a) (fun _ => C) := by
      intro s j a b hab o ho
      exact alternatives_local_on_pair mhat ghat εm εg r hr B hB a b j hab o ho
    have hcenter : Assumptions.HypercubeCentering (S := 1) (fun _ => μ) (fun _ => p₁) (fun a _ => q₁ a) π := by
      intro s
      refine Filter.Eventually.of_forall fun o => ?_
      exact alternatives_centered mhat ghat εm εg r hr B hB o
    have hj : Assumptions.Bk6 (S := 1) (fun a _ => q₁ a) := fun _ => hjoint
    let sizes := Definitions.HypercubeSizeParameters (S := 1) (fun _ => μ) (fun _ => P)
      (fun a _ => Q a) (fun _ => p₁) (fun a _ => q₁ a) (fun _ => C) (fun _ => n)
      (Nat.zero_lt_succ 0) hk
    have hbnd : sizes.1 ≤ ENNReal.ofReal (4 * c⁻¹ ^ 2) := by
      change (⨆ _s : Fin 1, ⨆ j : Fin k, ⨆ a : Fin k → Bool,
        ENNReal.ofReal ((P : Measure Ω).real (C j))⁻¹ *
          (∫⁻ o in C j, extendedChiSquareIntegrand (p₁ o) (q₁ a o) ∂μ)) ≤ _
      refine iSup_le fun _s => iSup_le fun j => iSup_le fun a => ?_
      have hbcell := divergence_cell_budget PX mhat ghat hm hg c hb (q₁ a)
        (fun o => binary_density_range (alt a).1 (alt a).2 (hvalid a).2.2.1 (hvalid a).2.2.2 o) (U j)
      have hmassof : ENNReal.ofReal ((P : Measure Ω).real (C j)) = (PX : Measure (AteCube K)) (U j) := by
        rw [measureReal_def, binary_law_cell_measure PX mhat ghat hbase (U j) (hUmeas j)]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      rw [← hmassof] at hbcell
      have hz : ENNReal.ofReal ((P : Measure Ω).real (C j)) ≠ 0 := by
        rw [hmass]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hk)))
      rw [ENNReal.ofReal_inv_of_pos (by rw [hmass]; positivity)]
      calc
        _ ≤ (ENNReal.ofReal ((P : Measure Ω).real (C j)))⁻¹ *
            (ENNReal.ofReal ((P : Measure Ω).real (C j)) * ENNReal.ofReal (4 * c⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hbcell (show 0 ≤ (ENNReal.ofReal ((P : Measure Ω).real (C j)))⁻¹ from bot_le)
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top, one_mul]
    have hbfinite : sizes.1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbnd
    have hbReal : sizes.1.toReal ≤ 4 * c⁻¹ ^ 2 := by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * c⁻¹ ^ 2)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd
    have hpmax : sizes.2.1 = (k : ℝ)⁻¹ := by
      change (⨆ _s : Fin 1, ⨆ j : Fin k, (P : Measure Ω).real (C j)) = _
      simp only [hmass, ciSup_const]
    have hH := single_sample_finite_bound μ P Q π p₁ q₁ C n hk hp hq hpart hcell hlocal hcenter hj hbfinite
    rw [← hρ] at hH
    change Causalean.Stat.Minimax.hellingerSqMeasure (PN : Measure (Fin n → Ω)) (QM : Measure (Fin n → Ω)) ≤
      (n : ℝ) ^ 2 * sizes.2.1 * sizes.1.toReal ^ 2 / 2 at hH
    rw [hHdens, hpmax] at hH
    have hsq : sizes.1.toReal ^ 2 ≤ (4 * c⁻¹ ^ 2) ^ 2 :=
      (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hbReal
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n : ℝ) ^ 2 * (k : ℝ)⁻¹ by positivity)
    have hcoarse : (n : ℝ) ^ 2 * (k : ℝ)⁻¹ * sizes.1.toReal ^ 2 / 2 ≤
        (n : ℝ) ^ 2 * (k : ℝ)⁻¹ * (4 * c⁻¹ ^ 2) ^ 2 / 2 := by linarith
    exact hH.trans (hcoarse.trans (paired_coarse_bound_le_delta k n hk c δ hb.2.1
      (by simpa only [hpow] using hsize)))


end Papers.GeneralFunctional
