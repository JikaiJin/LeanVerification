module
public import Papers.GeneralFunctional.HypercubeGramAverageComponents
public import Papers.GeneralFunctional.PairPriorComponents

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.CoordinateGramComponents

/-- [The raw cell correlation integrates the product of the two raw ratios, each reduced by one, and divides by the real measure of the cell](goal). Use [the parameter and observation types](hyp:Θ,Ω), [a baseline probability law](hyp:P), [a raw baseline function](hyp:p), [a parameter-indexed raw function family](hyp:q), [the cell](hyp:B), and [the two parameter values](hyp:ab). Real integration and division use their total values, including zero cell measure. -/
noncomputable def normalizedCellGram {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (q : Θ → Ω → ℝ)
    (B : Set Ω) (ab : Θ × Θ) : ℝ :=
  (∫ x in B, (q ab.1 x / p x - 1) * (q ab.2 x / p x - 1) ∂(P : Measure Ω)) /
    (P : Measure Ω).real B

/-- [The normalized raw cell correlation is measurable in the two parameter values](goal). For [the parameter and observation spaces](hyp:Θ,Ω), use [a baseline law](hyp:P), [the raw functions and cell](hyp:p,q,B), [measurability of the baseline function](hyp:hp), and [joint measurability of the parameterized family](hyp:hq). -/
lemma measurable_normalizedCellGram {Θ Ω : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (q : Θ → Ω → ℝ) (B : Set Ω)
    (hp : Measurable p) (hq : Measurable (fun ax : Θ × Ω => q ax.1 ax.2)) :
    Measurable (normalizedCellGram P p q B) := by
  have hδ : Measurable (fun ax : Θ × Ω => q ax.1 ax.2 / p ax.2 - 1) :=
    (hq.div (hp.comp measurable_snd)).sub measurable_const
  have hF : Measurable (fun ax : (Θ × Θ) × Ω =>
      (q ax.1.1 ax.2 / p ax.2 - 1) * (q ax.1.2 ax.2 / p ax.2 - 1)) :=
    (hδ.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hδ.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (P : Measure Ω).restrict B)).measurable.div_const _

/-- [Integrating a real function after a measure-preserving map gives its integral under the destination measure](goal). Use [the two measurable spaces](hyp:A,C), [their measures](hyp:μ,ν), [the map and its measure-preservation certificate](hyp:f,hf), and [the measurable real function](hyp:g,hg). -/
lemma integral_comp_of_measurePreserving {A C : Type*}
    [MeasurableSpace A] [MeasurableSpace C] {μ : Measure A} {ν : Measure C}
    {f : A → C} (hf : MeasurePreserving f μ ν) (g : C → ℝ) (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hm : AEStronglyMeasurable g (μ.map f) := by
    rw [hf.map_eq]
    exact hg.aestronglyMeasurable
  simpa only [hf.map_eq] using (integral_map hf.measurable.aemeasurable hm).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, MeasurableSpace (E i)]

omit [Fintype ι] [∀ i, MeasurableSpace (E i)] in
/-- [The normalized cell correlation depends only on the selected coordinate of both parameter vectors](goal). For the fixed coordinate family, use [the observation space](hyp:Ω), [the baseline law and raw functions](hyp:P,p,q), [a measurable cell](hyp:B,hB), [the selected coordinate](hyp:i), [locality of the family on that cell](hyp:hlocal), and [a reference vector with two comparison vectors](hyp:a₀,a,b). All other coordinates can be replaced by those of the reference vector. -/
lemma normalizedCellGram_coordinate {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (q : (∀ i, E i) → Ω → ℝ)
    (B : Set Ω) (hB : MeasurableSet B) (i : ι)
    (hlocal : ∀ a b, a i = b i → ∀ x ∈ B, q a x = q b x)
    (a₀ a b : ∀ i, E i) :
    normalizedCellGram P p q B (a,b) = normalizedCellGram P p q B
      (Function.update a₀ i (a i), Function.update a₀ i (b i)) := by
  apply congrArg (fun r => r / (P : Measure Ω).real B)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with x hx
  rw [hlocal a (Function.update a₀ i (a i)) (by simp) x hx,
    hlocal b (Function.update a₀ i (b i)) (by simp) x hx]

omit [Fintype ι] in
/-- [The cell correlation remains measurable when only one coordinate of each parameter vector varies](goal). For the fixed coordinate family, use [the observation space](hyp:Ω), [the baseline law, raw functions and cell](hyp:P,p,q,B), [baseline and joint-family measurability](hyp:hp,hq), [a fixed reference vector](hyp:a₀), and [the selected coordinate](hyp:i). -/
lemma measurable_coordinate_gram {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (p : Ω → ℝ) (q : (∀ i, E i) → Ω → ℝ)
    (B : Set Ω) (hp : Measurable p)
    (hq : Measurable (fun ax : (∀ i, E i) × Ω => q ax.1 ax.2))
    (a₀ : ∀ i, E i) (i : ι) :
    Measurable (fun u : E i × E i => normalizedCellGram P p q B
      (Function.update a₀ i u.1, Function.update a₀ i u.2)) := by
  exact (measurable_normalizedCellGram P p q B hp hq).comp
    (((measurable_update a₀ (a := i)).comp measurable_fst).prodMk
      ((measurable_update a₀ (a := i)).comp measurable_snd))

/-- [The one-coordinate pair-prior integral equals the full independent parameter-pair integral](goal). For the fixed finite coordinate family, use [the coordinate probability priors](hyp:π), [a measurable function of the two full parameter vectors](hyp:F,hF), [a fixed reference vector and selected coordinate](hyp:a₀,i), and [dependence only on that coordinate pair](hyp:hlocal). -/
lemma coordinate_integral_transport
    (π : ∀ i, ProbabilityMeasure (E i)) (F : (∀ i, E i) × (∀ i, E i) → ℝ)
    (hF : Measurable F) (a₀ : ∀ i, E i) (i : ι)
    (hlocal : ∀ a b, F (a,b) = F
      (Function.update a₀ i (a i), Function.update a₀ i (b i))) :
    (∫ u : E i × E i, F (Function.update a₀ i u.1, Function.update a₀ i u.2)
      ∂(π i : Measure (E i)).prod (π i : Measure (E i))) =
    ∫ ab, F ab ∂(Measure.pi (fun j => (π j : Measure (E j)))).prod
      (Measure.pi (fun j => (π j : Measure (E j)))) := by
  let g : E i × E i → ℝ := fun u => F (Function.update a₀ i u.1, Function.update a₀ i u.2)
  have hg : Measurable g := hF.comp
    (((measurable_update a₀ (a := i)).comp measurable_fst).prodMk
      ((measurable_update a₀ (a := i)).comp measurable_snd))
  have he := measurePreserving_eval (μ := fun j =>
    (π j : Measure (E j)).prod (π j : Measure (E j))) i
  calc
    _ = ∫ x : ∀ j, E j × E j, g (x i)
        ∂Measure.pi (fun j => (π j : Measure (E j)).prod (π j : Measure (E j))) :=
      (integral_comp_of_measurePreserving he g hg).symm
    _ = ∫ x : ∀ j, E j × E j, F ((fun j => (x j).1), (fun j => (x j).2))
        ∂Measure.pi (fun j => (π j : Measure (E j)).prod (π j : Measure (E j))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simpa only [g] using (hlocal (fun j => (x j).1) (fun j => (x j).2)).symm
    _ = _ := integral_comp_of_measurePreserving
      (PairPriorComponents.coordinate_pair_prior_transport π π) F hF

end Papers.GeneralFunctional.CoordinateGramComponents
