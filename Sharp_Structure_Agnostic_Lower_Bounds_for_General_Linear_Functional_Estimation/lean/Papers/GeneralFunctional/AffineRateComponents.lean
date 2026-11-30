module
public import Papers.GeneralFunctional.MainRateComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AffineRateComponents
/-- [One globally strict second-case regime retains coefficient cmin/2 and eventually has radii g_N and min(a_N,g_N/2)](goal). Use [the floor coefficient](hyp:cmin), [the original nonnegative sequences](hyp:g,a), [their vanishing limits](hyp:hV), and [their common eventual parametric floor](hyp:hF). One threshold applies to the complete pair of sequences. -/
lemma strict_case2_product_regime (cmin : ℝ) (g a : ℕ → ℝ≥0)
    (hV : Assumptions.TolerancesVanish (fun N => (g N : ℝ)) (fun N => (a N : ℝ)))
    (hF : Assumptions.MainToleranceFloor cmin (fun N => (g N : ℝ)) (fun N => (a N : ℝ))) :
    ∃ cut : ℕ, ∃ g₂ a₂ : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime (cmin/2) g₂ a₂ ∧
      Assumptions.Case2RadiusOrder g₂ a₂ ∧
      ∀ N ≥ cut, g₂ N=g N ∧ a₂ N=min (a N) (g N/2) := by
  classical
  obtain ⟨hc,N₀,hN₀⟩ := hF
  let cut := max N₀ 1
  let g₂ := fun N => if cut ≤ N then g N else 1
  let a₂ := fun N => if cut ≤ N then min (a N) (g N/2) else 0
  have hge : (fun N => (g N : ℝ)) =ᶠ[atTop] (fun N => (g₂ N : ℝ)) := by
    filter_upwards [eventually_ge_atTop cut] with N hNN
    simp only [g₂,if_pos hNN]
  have hae : (fun N => min (a N : ℝ) ((g N : ℝ)/2)) =ᶠ[atTop] (fun N => (a₂ N : ℝ)) := by
    filter_upwards [eventually_ge_atTop cut] with N hNN
    simp only [a₂,if_pos hNN,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat]
  have hgV : Tendsto (fun N => (g₂ N : ℝ)) atTop (𝓝 0) := Filter.Tendsto.congr' hge hV.1
  have hhalf : Tendsto (fun N => (g N : ℝ)/2) atTop (𝓝 0) := by
    simpa only [zero_div] using hV.1.div_const 2
  have haV : Tendsto (fun N => (a₂ N : ℝ)) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' hae
    simpa only [min_self] using hV.2.min hhalf
  have hGN (N : ℕ) (hNN : cut ≤ N) : 0 < g N := by
    have hN : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_right N₀ 1).trans hNN)
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hh := (div_pos hc hs).trans_le (hN₀ N ((le_max_left N₀ 1).trans hNN)).1
    exact_mod_cast hh
  refine ⟨cut,g₂,a₂,⟨half_pos hc,hgV,haV,cut,?_⟩,?_,?_⟩
  · intro N hNN _hN
    have hf := hN₀ N ((le_max_left N₀ 1).trans hNN)
    have hzero : 0 ≤ cmin/Real.sqrt (N : ℝ) := div_nonneg hc.le (Real.sqrt_nonneg _)
    have heq : (cmin/2)/Real.sqrt (N : ℝ)=(cmin/Real.sqrt (N : ℝ))/2 := by ring
    simp only [g₂,a₂,if_pos hNN,NNReal.coe_min,NNReal.coe_div,NNReal.coe_ofNat]
    rw [heq]
    exact ⟨by linarith [hf.1],le_min (by linarith [hf.2]) (by linarith [hf.1])⟩
  · intro N
    by_cases hNN : cut ≤ N
    · change (if cut ≤ N then min (a N) (g N/2) else 0) < (if cut ≤ N then g N else 1)
      rw [if_pos hNN,if_pos hNN]
      exact (min_le_right _ _).trans_lt (div_lt_self (hGN N hNN) (by norm_num))
    · change (if cut ≤ N then min (a N) (g N/2) else 0) < (if cut ≤ N then g N else 1)
      rw [if_neg hNN,if_neg hNN]
      norm_num
  · intro N hNN
    constructor
    · simp only [g₂,if_pos hNN]
    · simp only [a₂,if_pos hNN]


/-- [The product rate g*a+w, multiplied by min(A,B)/4, is bounded by the larger of the two displayed clipped product rates](goal). Use [nonnegative rate constants](hyp:A,B,hA,hB), [nonnegative nuisance radii](hyp:g,a,hg,ha), and [a nonnegative sampling term](hyp:w,hw). -/
lemma merge_affine_product_rates (A B g a w : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    (min A B/4)*(g*a+w) ≤ max (A*(min g a*a+w)) (B*(g*min a (g/2)+w)) := by
  have hu : 0 ≤ min g a*a := mul_nonneg (le_min hg ha) ha
  have hv : 0 ≤ g*min a (g/2) := mul_nonneg hg (le_min ha (div_nonneg hg (by norm_num)))
  have hProd : g*a ≤ min g a*a+2*g*min a (g/2) := by
    by_cases hga : g ≤ a
    · rw [min_eq_left hga]
      nlinarith
    · have hag : a ≤ g := le_of_lt (lt_of_not_ge hga)
      rw [min_eq_right hag]
      by_cases hah : a ≤ g/2
      · rw [min_eq_left hah]
        nlinarith [mul_nonneg hg ha,sq_nonneg a]
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hah))]
        have hp := mul_le_mul_of_nonneg_left hag hg
        nlinarith [sq_nonneg a]
  have hNum : g*a+w ≤ 2*((min g a*a+w)+(g*min a (g/2)+w)) := by nlinarith
  have hc : 0 ≤ min A B/4 := div_nonneg (le_min hA hB) (by norm_num)
  calc
    _ ≤ (min A B/4)*(2*((min g a*a+w)+(g*min a (g/2)+w))) := mul_le_mul_of_nonneg_left hNum hc
    _ = (min A B/2)*((min g a*a+w)+(g*min a (g/2)+w)) := by ring
    _ ≤ _ := Case1RiskComponents.combine_product_and_rootn A B _ _ (add_nonneg hu hw) (add_nonneg hv hw)
end Papers.GeneralFunctional.AffineRateComponents
