module
public import Papers.GeneralFunctional.HypercubeDivergenceComponents
public import Papers.GeneralFunctional.CellGramComponents

public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.HypercubeCellComponents
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assume [`p` is a density representative of `P` relative to `μ`](hyp:hp); [`q` is a density representative of `Q` relative to `μ`](hyp:hq); [`B` is measurable](hyp:hB); [for almost every `x ∂μ.restrict B`, `p x` equals `0` implies `q x` equals `0`](hyp:hzero). Then [The baseline-law cell integral of the squared likelihood-ratio error equals the reference cell integral of the extended chi-square integrand](goal). -/
lemma cell_chi_square_likelihood_identity
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (B : Set Ω) (hB : MeasurableSet B)
    (hzero : ∀ᵐ x ∂μ.restrict B, p x = 0 → q x = 0) :
    (∫⁻ x in B, ENNReal.ofReal ((q x / p x - 1) ^ 2) ∂(P : Measure Ω)) =
      ∫⁻ x in B, extendedChiSquareIntegrand (p x) (q x) ∂μ := by
  have hr : Measurable (fun x => ENNReal.ofReal ((q x / p x - 1) ^ 2)) :=
    (((hq.1.div hp.1).sub measurable_const).pow_const 2).ennreal_ofReal
  rw [← hp.2.2, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul (μ.restrict B) hp.1.ennreal_ofReal hr]
  apply lintegral_congr_ae
  filter_upwards [hzero] with x hx
  dsimp only [Pi.mul_apply]
  by_cases hz : p x = 0
  · simp [extendedChiSquareIntegrand, hz, hx hz]
  · rw [extendedChiSquareIntegrand, if_neg hz, ← ENNReal.ofReal_mul (hp.2.1 x)]
    congr 1
    field_simp

/-- With [measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `μ P p`](hyp:hp); [measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `μ Q q`](hyp:hq); [measurability of the set `B`](hyp:hB); [finiteness of `∫⁻ (x : Ω) in B, extendedChiSquareIntegrand (p x) (q x) ∂μ`](hyp:hf), [The function and measure in `Integrable (fun x => (q x / p x - 1) ^ 2) ((↑P).restrict B)` satisfy absolute integrability](goal). -/
lemma cell_centered_square_integrable
    (μ : Measure Ω) (P Q : ProbabilityMeasure Ω) (p q : Ω → ℝ)
    (hp : DensityRepresentative μ P p) (hq : DensityRepresentative μ Q q)
    (B : Set Ω) (hB : MeasurableSet B)
    (hf : (∫⁻ x in B, extendedChiSquareIntegrand (p x) (q x) ∂μ) ≠ ∞) :
    Integrable (fun x => (q x / p x - 1) ^ 2) ((P : Measure Ω).restrict B) := by
  have hz := DensityLikelihoodComponents.finite_chi_square_zero_support
    (μ.restrict B) p q hp.1 hq.1 hf
  have hi := cell_chi_square_likelihood_identity μ P Q p q hp hq B hB hz
  refine ⟨(((hq.1.div hp.1).sub measurable_const).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)).mpr ?_⟩
  rw [hi]
  exact lt_top_iff_ne_top.mpr hf

variable {S m : ℕ} {Ωs : Fin S → Type*} {Λ : Fin m → Type*}
  [∀ s, MeasurableSpace (Ωs s)] [∀ j, MeasurableSpace (Λ j)]
  (μ : ∀ s, Measure (Ωs s)) (P : ∀ s, ProbabilityMeasure (Ωs s))
  (Q : (∀ j, Λ j) → ∀ s, ProbabilityMeasure (Ωs s))
  (p : ∀ s, Ωs s → ℝ) (q : (∀ j, Λ j) → ∀ s, Ωs s → ℝ)
  (B : ∀ s, Fin m → Set (Ωs s)) (n : Fin S → ℕ) (hS : 0 < S) (hm : 0 < m)

/-- Assume [for every `s`, `(p s)` is a density representative of `(P s)` relative to `(μ s)`](hyp:hP); [for every `a s`, `(q a s)` is a density representative of `(Q a s)` relative to `(μ s)`](hyp:hQ); [each population has measurable pairwise disjoint cells whose union is the whole sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition); [each baseline cell probability lies strictly between zero and one and every alternative has exactly that same cell probability (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [`(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1` differs from `∞`](hyp:hb); [a vector of coordinate parameters](hyp:a). Then [The baseline-law cell integral of the squared likelihood-ratio error is at most the cell probability times the real hypercube divergence-size parameter](goal). -/
lemma squared_error_budget
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    (∫ x in B s j, (q a s x / p s x - 1) ^ 2 ∂(P s : Measure (Ωs s))) ≤
      (P s : Measure (Ωs s)).real (B s j) *
        (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
  have hf := HypercubeDivergenceComponents.cell_divergence_ne_top
    μ P Q p q B n hS hm hcell hb a s j
  have hz := DensityLikelihoodComponents.finite_chi_square_zero_support
    ((μ s).restrict (B s j)) (p s) (q a s) (hP s).1 (hQ a s).1 hf
  have hi := cell_chi_square_likelihood_identity (μ s) (P s) (Q a s)
    (p s) (q a s) (hP s) (hQ a s) (B s j) ((hpartition s).1 j) hz
  have hn : 0 ≤ᵐ[(P s : Measure (Ωs s)).restrict (B s j)]
      (fun x => (q a s x / p s x - 1) ^ 2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun x => (q a s x / p s x - 1) ^ 2)
      ((P s : Measure (Ωs s)).restrict (B s j)) :=
    ((((hQ a s).1.div (hP s).1).sub measurable_const).pow_const 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hn hmeas, hi]
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb)
    (HypercubeDivergenceComponents.cell_divergence_le μ P Q p q B n hS hm hcell a s j)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hcell s j).1.le] using hle

/-- Assume [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb), and [the indexed family `a : ∀ j, Λ j`](hyp:a). Then [The centered likelihood ratio is square integrable on the specified partition cell](goal).

The conclusion in notation is `MemLp (fun x => q a s x / p s x - 1) 2 ((↑(P s)).restrict (B s j))`. -/
lemma centered_likelihood_memLp
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    MemLp (fun x => q a s x / p s x - 1) 2 ((P s : Measure (Ωs s)).restrict (B s j)) := by
  apply (memLp_two_iff_integrable_sq
    (((hQ a s).1.div (hP s).1).sub measurable_const).aestronglyMeasurable).mpr
  exact cell_centered_square_integrable (μ s) (P s) (Q a s) (p s) (q a s)
    (hP s) (hQ a s) (B s j) ((hpartition s).1 j)
    (HypercubeDivergenceComponents.cell_divergence_ne_top μ P Q p q B n hS hm hcell hb a s j)

/-- With [for every `(s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (P s) (p s)`](hyp:hP); [for every `(a : (j : Fin m) → Λ j) (s : Fin S)`, measurability, pointwise nonnegativity and equality of the law with the reference weighted by that density for `(μ s) (Q a s) (q a s)`](hyp:hQ); [measurable, pairwise disjoint cells covering each population observation space for `B`](hyp:hpartition); [baseline cell probabilities strictly between zero and one and equality of each alternative cell mass with its baseline mass for `P Q B`](hyp:hcell); [finiteness of `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1`](hyp:hb); [the function `a, a'` with input and output type `(j : Fin m) → Λ j`](hyp:a,a'), [The bound `|(∫ (x : Ωs s) in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1) ∂↑(P s)) / (↑(P s)).real (B s j)| ≤ (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal` holds](goal). -/
lemma normalized_actual_cell_gram_bound
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a a' : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    |(∫ x in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1)
      ∂(P s : Measure (Ωs s))) / (P s : Measure (Ωs s)).real (B s j)| ≤
      (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1.toReal := by
  exact CellGramComponents.normalized_cell_gram_bound _ _
    (centered_likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j)
    (centered_likelihood_memLp μ P Q p q B n hS hm hP hQ hpartition hcell hb a' s j)
    _ _ (hcell s j).1 ENNReal.toReal_nonneg
    (by simpa only [mul_comm] using
      squared_error_budget μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j)
    (by simpa only [mul_comm] using
      squared_error_budget μ P Q p q B n hS hm hP hQ hpartition hcell hb a' s j)

/-- Assume [law-by-law density representation (`∀ (s : Fin S), DensityRepresentative (μ s) (P s) (p s)`)](hyp:hP); [law-by-law density representation (`∀ (a : (j : Fin m) → Λ j) (s : Fin S), DensityRepresentative (μ s) (Q a s) (q a s)`)](hyp:hQ); [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [parameter-independent baseline and alternative cell probabilities (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell); [nonvanishing `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ⊤`](hyp:hb); [the function `a` with domain and codomain `(j : Fin m) → Λ j`](hyp:a). Then [The integral of the actual likelihood over a cell equals the baseline cell probability](goal).

In notation: `∫ (x : Ωs s) in B s j, q a s x / p s x ∂↑(P s) = (↑(P s)).real (B s j)`. -/
lemma cell_likelihood_integral
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    (∫ x in B s j, q a s x / p s x ∂(P s : Measure (Ωs s))) =
      (P s : Measure (Ωs s)).real (B s j) := by
  have hd := HypercubeDivergenceComponents.likelihood_density
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
  have hm : (∫⁻ x in B s j, ENNReal.ofReal (q a s x / p s x) ∂(P s : Measure (Ωs s))) =
      (P s : Measure (Ωs s)) (B s j) := by
    rw [← withDensity_apply _ ((hpartition s).1 j), ← hd.2.2.2.2]
    exact (hcell s j).2.2 a
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hd.2.1) hd.1.aestronglyMeasurable, hm]
  rfl

-- keep: Currently unused saved-checkpoint/API compatibility endpoint cell_centered_likelihood_integral in HypercubeCellComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the family of probability density representations `∀ s, DensityRepresentative (μ s) (P s) (p s)`](hyp:hP), and [the family of probability density representations `∀ a s, DensityRepresentative (μ s) (Q a s) (q a s)`](hyp:hQ), and [measurable pairwise disjoint cells covering every sample space (`Assumptions.HypercubePartition B`)](hyp:hpartition), and [each base cell probability strictly between zero and one, and every alternative having exactly the same cell mass (`Assumptions.HypercubeCellProbabilities P Q B`)](hyp:hcell), and [nonvanishing or inequality `(Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞`](hyp:hb), and [the indexed family `a : ∀ j, Λ j`](hyp:a). Then [The centered likelihood ratio integrates to zero on the specified partition cell](goal).

The conclusion in notation is `∫ (x : Ωs s) in B s j, q a s x / p s x - 1 ∂↑(P s) = 0`. -/
lemma cell_centered_likelihood_integral
    (hP : ∀ s, DensityRepresentative (μ s) (P s) (p s))
    (hQ : ∀ a s, DensityRepresentative (μ s) (Q a s) (q a s))
    (hpartition : Assumptions.HypercubePartition B)
    (hcell : Assumptions.HypercubeCellProbabilities P Q B)
    (hb : (Definitions.HypercubeSizeParameters μ P Q p q B n hS hm).1 ≠ ∞)
    (a : ∀ j, Λ j) (s : Fin S) (j : Fin m) :
    (∫ x in B s j, (q a s x / p s x - 1) ∂(P s : Measure (Ωs s))) = 0 := by
  have hd := HypercubeDivergenceComponents.likelihood_density
    μ P Q p q B n hS hm hP hQ hpartition hcell hb a s
  rw [integral_sub hd.2.2.1.integrableOn (integrable_const (1 : ℝ)),
    cell_likelihood_integral μ P Q p q B n hS hm hP hQ hpartition hcell hb a s j]
  simp [integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint actual_cell_gram_locality in HypercubeCellComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
omit [∀ j, MeasurableSpace (Λ j)] in
/-- Assume [a measurable disjoint cell partition for each population (`Assumptions.HypercubePartition B`)](hyp:hpartition); [dependence of each cell density only on its corresponding parameter coordinate (`Assumptions.HypercubeCoordinateLocality q B`)](hyp:hlocal); [the function `a` with domain and codomain `(j : Fin m) → Λ j`](hyp:a,a',c,c'); [the equality `a j = c j`](hyp:hac); [the equality `a' j = c' j`](hyp:hac'). Then [The actual cell Gram integral is unchanged when both parameter vectors are replaced by vectors with the same corresponding cell coordinates](goal).

In notation: `∫ (x : Ωs s) in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1) ∂↑(P s) = ∫ (x : Ωs s) in B s j, (q c s x / p s x - 1) * (q c' s x / p s x - 1) ∂↑(P s)`. -/
lemma actual_cell_gram_locality
    (hpartition : Assumptions.HypercubePartition B)
    (hlocal : Assumptions.HypercubeCoordinateLocality q B)
    (a a' c c' : ∀ j, Λ j) (s : Fin S) (j : Fin m)
    (hac : a j = c j) (hac' : a' j = c' j) :
    (∫ x in B s j, (q a s x / p s x - 1) * (q a' s x / p s x - 1)
      ∂(P s : Measure (Ωs s))) =
    (∫ x in B s j, (q c s x / p s x - 1) * (q c' s x / p s x - 1)
      ∂(P s : Measure (Ωs s))) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((hpartition s).1 j)] with x hx
  rw [hlocal s j a c hac x hx, hlocal s j a' c' hac' x hx]

end Papers.GeneralFunctional.HypercubeCellComponents
