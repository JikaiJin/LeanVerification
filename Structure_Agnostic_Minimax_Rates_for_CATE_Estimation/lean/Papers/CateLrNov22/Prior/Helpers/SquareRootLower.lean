module
public import Papers.CateLrNov22.Prior.Helpers.SquareRootFactors
public import Papers.CateLrNov22.Prior.Helpers.ProductLower

/-! Square-root packet separation through the actual RKHS-ball projection and minimax bound. -/

public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (Cube d) ℝ]

/-- Under [the RKHS setup assumption with diagonal bound kappa](hyp:hk), for
[an RKHS direction h](hyp:h) [with strictly positive population L2 norm](hyp:h2)
and [a norm exponent q](hyp:q) [different from zero](hyp:hq),
[the population L-q norm of h is strictly positive](goal). -/
lemma kernelNorm_pos_of_L2_pos (kappa : ℝ) (hk : assumption_rkhs_setup H kappa)
    (h : H) (h2 : 0 < kernelNorm (cubeMeasure d) 2 h)
    (q : ℝ≥0∞) (hq : q ≠ 0) : 0 < kernelNorm (cubeMeasure d) q h := by
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk h q
  apply ENNReal.toReal_pos _ hfinite.ne
  intro hz
  have hae := (eLpNorm_eq_zero_iff hmeas.aestronglyMeasurable hq).mp hz
  have hzero : eLpNorm (fun x => h x) 2 (cubeMeasure d) = 0 := by
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]
  simpa [kernelNorm, populationNorm, hzero] using h2

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the norm exponent r](hyp:r)
[is at least two](hyp:hr), [the Hilbert radius R is positive](hyp:hR),
[the margin c is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[the confidence parameter gamma is positive](hyp:hg) and [less than one half](hyp:hg1),
[the outcome regression radius is nonnegative](hyp:heg), [the propensity radius is
nonnegative](hyp:hem), and [the RKHS setup assumption holds with diagonal bound kappa](hyp:hk).
For [an RKHS direction h](hyp:h), assume [its population L-r/2 seminorm is strictly
positive](hyp:hnonzero), [half the propensity radius times the square root of the
ratio of its essential supremum norm to its L-r/2 norm is at most c/4](hyp:hcapM),
[the analogous quantity for the outcome regression radius is at most c/8](hyp:hcapG),
and [the product of the two radii times its RKHS norm divided by twice its L-r/2
norm is at most R](hyp:hbudget). For [sample size n at least one](hyp:hn),
[the local minimax risk around the constant nuisance pair for projection onto the
radius-R RKHS ball is at least the product of the two error radii times h's L2
norm divided by eight times its L-r/2 norm](goal). -/
lemma sqrt_factorization_minimax_lower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa eg em : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (heg : 0 ≤ eg) (hem : 0 ≤ em)
    (hk : assumption_rkhs_setup H kappa) (h : H)
    (hnonzero : 0 < eLpNorm (fun x => h x) (r/2) (cubeMeasure d))
    (hcapM : (em/2)*Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
      kernelNorm (cubeMeasure d) (r/2) h) ≤ c/4)
    (hcapG : (eg/2)*Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h /
      kernelNorm (cubeMeasure d) (r/2) h) ≤ c/8)
    (hbudget : eg*em/(2*kernelNorm (cubeMeasure d) (r/2) h)*‖h‖ ≤ R)
    (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal (eg*em*kernelNorm (cubeMeasure d) 2 h /
      (8*kernelNorm (cubeMeasure d) (r/2) h)) ≤
      local_minimax_risk n gamma r c eg em (constantPair (Cube d))
        (ballProjection H kappa R hk hR) := by
  obtain ⟨hmeas, hfinite⟩ := kernel_measurable_memLp H kappa hk h ⊤
  let factors := sqrt_factorization r eg em (cubeMeasure d) (fun x => h x)
    hr hmeas hfinite hnonzero
  let a := eg*em/(2*kernelNorm (cubeMeasure d) (r/2) h)
  have ha : 0 ≤ a := by
    dsimp [a, kernelNorm, populationNorm]
    positivity
  have hfactors : assumption_lr_lower_constraints r c eg em factors.1 factors.2 :=
    sqrt_factorization_feasible (fun x => h x) hmeas hfinite r hr hnonzero
      c eg em heg hem hcapM hcapG
  have htarget : candidateTarget (fun _ => 1/2,
      fun b x => if b then 2*factors.1 x*factors.2 x else 0) =
      kernelL2 (cubeMeasure d) (a • h) := by
    have heq : (fun x => 2*factors.1 x*factors.2 x) = (fun x => (a • h) x) := by
      funext x
      rw [(sqrt_factorization_identities (cubeMeasure d) (fun x => h x)
        hmeas hfinite r hr hnonzero eg em).2 x]
      simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, a, kernelNorm]
    have heq' : (fun x => (if true then 2*factors.1 x*factors.2 x else 0) -
        (if false then 2*factors.1 x*factors.2 x else 0)) = (fun x => (a • h) x) := by
      simpa only [Bool.false_eq_true, ite_false, ite_true, sub_zero] using heq
    unfold candidateTarget candidateTargetGeneral
    rw [heq']
    rfl
  have hball : ‖a • h‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact hbudget
  have hnorm : ‖kernelL2 (cubeMeasure d) (a • h)‖ =
      a*kernelNorm (cubeMeasure d) 2 h := by
    have hm : MemLp (fun x => h x) 2 (cubeMeasure d) :=
      ⟨hmeas.aestronglyMeasurable, (kernel_measurable_memLp H kappa hk h 2).2⟩
    have hasm : MemLp (fun x => (a • h) x) 2 (cubeMeasure d) := by
      simpa only [RKHS.coe_smul] using hm.const_smul a
    rw [kernelL2, dif_pos hasm, Lp.norm_toLp]
    unfold kernelNorm populationNorm
    rw [RKHS.coe_smul, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg ha]
  have hwitness : ENNReal.ofReal (eg*em*kernelNorm (cubeMeasure d) 2 h /
      (8*kernelNorm (cubeMeasure d) (r/2) h)) ≤
      generic_product_lower r c eg em (ballProjection H kappa R hk hR) := by
    have heq : eg*em*kernelNorm (cubeMeasure d) 2 h /
        (8*kernelNorm (cubeMeasure d) (r/2) h) =
        (1/4 : ℝ)*(a*kernelNorm (cubeMeasure d) 2 h) := by dsimp [a]; ring
    rw [heq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
    norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    change (1/4 : ℝ≥0∞)*ENNReal.ofReal (a*kernelNorm (cubeMeasure d) 2 h) ≤ _
    unfold generic_product_lower
    refine mul_le_mul' le_rfl ?_
    calc
      _ = ENNReal.ofReal ‖ballProjection H kappa R hk hR
          (candidateTarget (fun _ => 1/2,
            fun b x => if b then 2*factors.1 x*factors.2 x else 0))‖ := by
        rw [htarget, ballProjection_kernelL2 kappa R hk hR (a • h) hball, hnorm]
      _ ≤ _ := by
        apply le_iSup_of_le factors.1
        apply le_iSup_of_le factors.2
        exact le_iSup_of_le hfactors le_rfl
  exact hwitness.trans (generic_product_lower_bound_rkhs hd r hr R c gamma kappa eg em
    hR hc hc1 hg hg1 heg hem hk n hn)

/-- Suppose [the covariate dimension is at least one](hyp:hd), [the norm exponent r](hyp:r)
[is at least two](hyp:hr), [the Hilbert radius R is positive](hyp:hR),
[the margin c is positive](hyp:hc) and [less than one quarter](hyp:hc1),
[the confidence parameter gamma is positive](hyp:hg) and [less than one half](hyp:hg1),
and [the RKHS setup assumption holds with diagonal bound kappa](hyp:hk).
For [an RKHS direction h](hyp:h) with [strictly positive population L2 norm](hyp:h2)
and [strictly positive population L-r/2 norm](hyp:ht), [there exist a positive
constant and a positive radius threshold such that, for every sample size at least
one and both error radii between zero and that threshold, the local minimax risk
around the constant nuisance pair for projection onto the radius-R RKHS ball is
at least that constant times the product of the error radii](goal). -/
lemma fixed_direction_product_minimax_lower (hd : 1 ≤ d) (r : ℝ≥0∞) (hr : 2 ≤ r)
    (R c gamma kappa : ℝ) (hR : 0 < R) (hc : 0 < c) (hc1 : c < 1/4)
    (hg : 0 < gamma) (hg1 : gamma < 1/2) (hk : assumption_rkhs_setup H kappa)
    (h : H) (h2 : 0 < kernelNorm (cubeMeasure d) 2 h)
    (ht : 0 < kernelNorm (cubeMeasure d) (r/2) h) :
    ∃ cr eps0 : ℝ, 0 < cr ∧ 0 < eps0 ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ eg em : ℝ, 0 ≤ eg → eg ≤ eps0 → 0 ≤ em → em ≤ eps0 →
        ENNReal.ofReal (cr*(eg*em)) ≤
          local_minimax_risk n gamma r c eg em (constantPair (Cube d))
            (ballProjection H kappa R hk hR) := by
  let D := kernelNorm (cubeMeasure d) (r/2) h
  let B := Real.sqrt (kernelNorm (cubeMeasure d) ⊤ h / D)
  let E := min 1 (min (c/(4*(B+1))) (2*D*R/(‖h‖+1)))
  have hD : 0 < D := ht
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨kernelNorm (cubeMeasure d) 2 h/(8*D), E, div_pos h2 (by positivity), hE, ?_⟩
  intro n hn eg em heg hegE hem hemE
  have hE1 : E ≤ 1 := min_le_left _ _
  have hEc : E ≤ c/(4*(B+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hER : E ≤ 2*D*R/(‖h‖+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hcap (e : ℝ) (he : 0 ≤ e) (heE : e ≤ E) : (e/2)*B ≤ c/8 := by
    have hbound : e*(4*(B+1)) ≤ c :=
      (le_div_iff₀ (by positivity : 0 < 4*(B+1))).mp (heE.trans hEc)
    nlinarith
  have hbudget : eg*em/(2*D)*‖h‖ ≤ R := by
    have hprod : eg*em ≤ E :=
      (mul_le_mul_of_nonneg_right (hegE.trans hE1) hem).trans (by simpa using hemE)
    have hbudgetE : E*(‖h‖+1) ≤ 2*D*R :=
      (le_div_iff₀ (by positivity : 0 < ‖h‖+1)).mp hER
    have hmul : eg*em*‖h‖ ≤ 2*D*R := by
      have hh := mul_le_mul_of_nonneg_right hprod (norm_nonneg h)
      nlinarith
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 2*D)).mpr (by nlinarith)
  have hnz : 0 < eLpNorm (fun x => h x) (r/2) (cubeMeasure d) :=
    (ENNReal.toReal_pos_iff.mp ht).1
  have hsmall := sqrt_factorization_minimax_lower hd r hr R c gamma kappa eg em
    hR hc hc1 hg hg1 heg hem hk h hnz
    ((hcap em hem hemE).trans (by linarith)) (hcap eg heg hegE) hbudget n hn
  convert hsmall using 2 <;> dsimp [D] <;> ring

end
end Papers.CateLrNov22.Prior
