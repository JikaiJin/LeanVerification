module
public import Papers.GeneralFunctional.HypercubeJointL2Components

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HypercubeGramAverageComponents
variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- Assume [finite Lp membership `MemLp f 2 ν`](hyp:hf), and [finite Lp membership `MemLp g 2 ν`](hyp:hg), and [nonnegativity `0 ≤ b`](hyp:hb), and [the quantitative bound `(∫ x, f x ^ 2 ∂ν) ≤ b`](hyp:hfB), and [the quantitative bound `(∫ x, g x ^ 2 ∂ν) ≤ b`](hyp:hgB). Then [The integral of the norm of the product is at most b](goal).

The conclusion in notation is `∫ (x : Ω), ‖f x * g x‖ ∂ν ≤ b`. -/
lemma integral_norm_product_le (ν : Measure Ω) (f g : Ω → ℝ)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (b : ℝ) (hb : 0 ≤ b)
    (hfB : (∫ x, f x ^ 2 ∂ν) ≤ b) (hgB : (∫ x, g x ^ 2 ∂ν) ≤ b) :
    (∫ x, ‖f x * g x‖ ∂ν) ≤ b := by
  have h := CellGramComponents.abs_integral_mul_le_of_square_bounds
    (fun x => ‖f x‖) (fun x => ‖g x‖) hf.norm hg.norm b hb
    (by simpa only [Real.norm_eq_abs, sq_abs] using hfB)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hgB)
  simp only [← norm_mul] at h
  rw [abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)] at h
  exact h

/-- With [measurability of `δ`](hyp:hδ); [for every `(a : Θ)`, square integrability of `(fun x => δ (a, x))` under `ν`](hyp:hmem); [nonnegativity of `b`](hyp:hb); [for every `(a : Θ)`, the bound `∫ (x : Ω), δ (a, x) ^ 2 ∂ν ≤ b`](hyp:hB), [The function and measure in `Integrable (fun ax => δ (ax.1.1, ax.2) * δ (ax.1.2, ax.2)) (((↑ρ).prod ↑ρ).prod ν)` satisfy absolute integrability](goal). -/
lemma joint_gram_integrable (ρ : ProbabilityMeasure Θ) (ν : Measure Ω) [SFinite ν]
    (δ : Θ × Ω → ℝ) (hδ : Measurable δ)
    (hmem : ∀ a, MemLp (fun x => δ (a, x)) 2 ν)
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ a, (∫ x, δ (a, x) ^ 2 ∂ν) ≤ b) :
    Integrable (fun ax : (Θ × Θ) × Ω => δ (ax.1.1, ax.2) * δ (ax.1.2, ax.2))
      (((ρ : Measure Θ).prod (ρ : Measure Θ)).prod ν) := by
  have hF : Measurable (fun ax : (Θ × Θ) × Ω => δ (ax.1.1, ax.2) * δ (ax.1.2, ax.2)) :=
    (hδ.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hδ.comp (measurable_fst.snd.prodMk measurable_snd))
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun ab => (hmem ab.1).integrable_mul (hmem ab.2)
  · have hm := hF.norm.stronglyMeasurable.integral_prod_right' (ν := ν)
    apply (integrable_const b).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ab => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      exact integral_norm_product_le ν _ _ (hmem ab.1) (hmem ab.2) b hb (hB ab.1) (hB ab.2)

/-- Assume [measurability (`Measurable δ`)](hyp:hδ); [L2 membership under every indicated law (`∀ (a : Θ), MemLp (fun x => δ (a, x)) 2 ν`)](hyp:hmem); [nonnegativity of `b`](hyp:hb); [the quantified bounds `∀ (a : Θ), ∫ (x : Ω), δ (a, x) ^ 2 ∂ν ≤ b`](hyp:hB); [the almost-everywhere identities `∀ᵐ (x : Ω) ∂ν, ∫ (a : Θ), δ (a, x) ∂↑ρ = 0`](hyp:hcenter). Then [The Gram integral of the centered family has zero mean under two independent draws from the prior](goal).

In notation: `∫ (ab : Θ × Θ), ∫ (x : Ω), δ (ab.1, x) * δ (ab.2, x) ∂ν ∂(↑ρ).prod ↑ρ = 0`. -/
lemma prior_gram_integral_zero (ρ : ProbabilityMeasure Θ) (ν : Measure Ω) [SFinite ν]
    (δ : Θ × Ω → ℝ) (hδ : Measurable δ)
    (hmem : ∀ a, MemLp (fun x => δ (a, x)) 2 ν)
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ a, (∫ x, δ (a, x) ^ 2 ∂ν) ≤ b)
    (hcenter : ∀ᵐ x ∂ν, (∫ a, δ (a, x) ∂(ρ : Measure Θ)) = 0) :
    (∫ ab : Θ × Θ, (∫ x, δ (ab.1, x) * δ (ab.2, x) ∂ν)
      ∂(ρ : Measure Θ).prod (ρ : Measure Θ)) = 0 := by
  have hG := joint_gram_integrable ρ ν δ hδ hmem b hb hB
  rw [integral_integral_swap hG]
  have hz : (fun x => ∫ ab : Θ × Θ, δ (ab.1, x) * δ (ab.2, x)
      ∂(ρ : Measure Θ).prod (ρ : Measure Θ)) =ᵐ[ν] 0 := by
    filter_upwards [hcenter] with x hx
    change (∫ ab : Θ × Θ, δ (ab.1, x) * δ (ab.2, x)
      ∂(ρ : Measure Θ).prod (ρ : Measure Θ)) = (0 : ℝ)
    simpa only [hx, zero_mul] using
      integral_prod_mul (μ := (ρ : Measure Θ)) (ν := (ρ : Measure Θ))
        (fun a => δ (a, x)) (fun a => δ (a, x))
  rw [integral_congr_ae hz]
  simp only [Pi.zero_apply, integral_zero]

variable {S m : ℕ} {Ωs : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ωs s)] [∀ j, MeasurableSpace (Λ j)]
  (μ : ∀ s, Measure (Ωs s)) (P : ∀ s, ProbabilityMeasure (Ωs s))
  (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ωs s))
  (p : ∀ s, Ωs s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ωs s → ℝ)
  (B : ∀ s, Fin m → Set (Ωs s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)

/-- Assume [the single joint probability law `ρ` on the complete coordinate parameter vector](hyp:ρ); [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [joint measurability of the parameter-indexed density separately for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [the pointwise identities or nonvanishing requirements `∀ (s : Fin S), ∀ᵐ (x : Ωs s) ∂μ s, p s x = ∫ (a : (j : Fin m) → Λ j), q a s x ∂↑ρ`](hyp:hcenter); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb). Then [The actual cell Gram integral has mean zero under two independent draws from the supplied joint prior ρ on the complete parameter vector](goal).

In notation: `∫ (ab : ((j : Fin m) → Λ j) × ((j : Fin m) → Λ j)), ∫ (x : Ωs s) in B s j, (q ab.1 s x / p s x - 1) * (q ab.2 s x / p s x - 1) ∂↑(P s) ∂(↑ρ).prod ↑ρ = 0`. -/
lemma actual_cell_gram_prior_mean_zero
    (ρ : ProbabilityMeasure (∀ j, Λ j))
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hjoint : Assumptions.Bk6 q)
    (hcenter : ∀ s, ∀ᵐ x ∂μ s, p s x = ∫ a, q a s x ∂(ρ : Measure _))
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (s : Fin S) (j : Fin m) :
    (∫ ab : (∀ j, Λ j) × (∀ j, Λ j),
      (∫ x in B s j, (q ab.1 s x / p s x - 1) * (q ab.2 s x / p s x - 1)
        ∂(P s : Measure (Ωs s))) ∂(ρ : Measure _).prod (ρ : Measure _)) = 0 := by
  apply prior_gram_integral_zero ρ ((P s : Measure (Ωs s)).restrict (B s j))
    (fun ax => q ax.1 s ax.2 / p s ax.2 - 1)
    (((hjoint s).div ((hP s).1.comp measurable_snd)).sub measurable_const)
    (fun a => HypercubeCellComponents.centered_likelihood_memLp
      μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j)
    ((P s : Measure (Ωs s)).real (B s j) *
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal)
    (mul_nonneg (hcell s j).1.le ENNReal.toReal_nonneg)
    (fun a => HypercubeCellComponents.squared_error_budget
      μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j)
  exact ae_restrict_of_ae (HypercubePriorComponents.prior_centered_likelihood_mean_zero
    (μ s) (P s) ρ (p s) (fun a => q a s) (hP s) (hcenter s))

/-- Assume [the probability law `ρ`](hyp:ρ); [for every `s`, `(p s)` is a density representative of `(P s)` relative to `(μ s)`](hyp:hP); [for every `a s`, `(q a s)` is a density representative of `(Q a s)` relative to `(μ s)`](hyp:hQ); [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [the alternative density is jointly measurable in the full parameter vector and observation for each population (`Assumptions.Bk6 q`)](hyp:hjoint); [for every `s`, for almost every `x ∂μ s`, `p s x` equals `∫ a, q a s x ∂(ρ : Measure _)`](hyp:hcenter); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb). Then [The cell-probability-normalized actual cell Gram integral has mean zero under two independent draws from the supplied joint prior ρ on the complete parameter vector](goal). -/
lemma normalized_actual_cell_gram_prior_mean_zero
    (ρ : ProbabilityMeasure (∀ j, Λ j))
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hjoint : Assumptions.Bk6 q)
    (hcenter : ∀ s, ∀ᵐ x ∂μ s, p s x = ∫ a, q a s x ∂(ρ : Measure _))
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (s : Fin S) (j : Fin m) :
    (∫ ab : (∀ j, Λ j) × (∀ j, Λ j),
      (∫ x in B s j, (q ab.1 s x / p s x - 1) * (q ab.2 s x / p s x - 1)
        ∂(P s : Measure (Ωs s))) / (P s : Measure (Ωs s)).real (B s j)
      ∂(ρ : Measure _).prod (ρ : Measure _)) = 0 := by
  rw [integral_div, actual_cell_gram_prior_mean_zero
    μ P Q p q B n hS hm ρ hP hQ hpartition hcell hjoint hcenter hb s j, zero_div]

end Papers.GeneralFunctional.HypercubeGramAverageComponents
