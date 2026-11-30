module
public import Papers.GeneralFunctional.Case1HellingerComponents
public import Papers.GeneralFunctional.Case1GapComponents
public import Papers.GeneralFunctional.AteParametricComponents
public import Papers.GeneralFunctional.TestingComponents
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ParametricPathComponents
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp); [positivity of `b₀`](hyp:hb₀); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, b₀ ≤ p x`](hyp:hlower). Then [A probability density bounded below by a positive constant forces its reference measure to be finite](goal).

In notation: `IsFiniteMeasure μ`. -/
lemma reference_finite_of_positive_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ) (hp : RepresentsDensity μ P p)
    (b₀ : ℝ) (hb₀ : 0 < b₀) (hlower : ∀ᵐ x ∂μ, b₀ ≤ p x) : IsFiniteMeasure μ := by
  have hi := DensityPresentationComponents.represented_density_integrable μ P p hp
  have hc : Integrable (fun _ : X => b₀) μ := hi.mono' measurable_const.aestronglyMeasurable
    (hlower.mono fun x hx => by simpa only [Real.norm_eq_abs,abs_of_pos hb₀] using hx)
  exact (integrable_const_iff_isFiniteMeasure hb₀.ne').mp hc
/-- Assume [`g` is measurable](hyp:hg); [`eLpNorm g ⊤ μ` is strictly less than `⊤`](hyp:hbound). Then [The square of the bounded direction density is integrable](goal). -/
lemma bounded_direction_square_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ) (hg : Measurable g) (hbound : eLpNorm g ⊤ μ < ⊤) :
    Integrable (fun x => g x^2) μ := by
  have hTop : MemLp g ⊤ μ := ⟨hg.aestronglyMeasurable,hbound⟩
  have h₂ : MemLp g 2 μ := hTop.mono_exponent le_top
  have hmul := h₂.integrable_mul h₂
  convert hmul using 1
  funext x
  exact pow_two (g x)
/-- With [strict positivity of `b₀`](hyp:hb₀); [the bound `b₀ ≤ p`](hyp:hp); [nonnegativity of `p + t * g`](hyp:hplus); [nonnegativity of `p - t * g`](hyp:hminus), [The bound `(√(p + t * g) - √(p - t * g)) ^ 2 ≤ 4 / b₀ * t ^ 2 * g ^ 2` holds](goal). -/
lemma two_sided_sqrt_bound (p g t b₀ : ℝ) (hb₀ : 0 < b₀) (hp : b₀ ≤ p)
    (hplus : 0 ≤ p+t*g) (hminus : 0 ≤ p-t*g) :
    (Real.sqrt (p+t*g)-Real.sqrt (p-t*g))^2 ≤ (4/b₀)*t^2*g^2 := by
  let u := Real.sqrt (p+t*g)
  let v := Real.sqrt (p-t*g)
  have hu : u^2=p+t*g := Real.sq_sqrt hplus
  have hv : v^2=p-t*g := Real.sq_sqrt hminus
  have huv : 0 ≤ u*v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum : b₀ ≤ (u+v)^2 := by nlinarith
  have hid : (u-v)^2*(u+v)^2=4*t^2*g^2 := by
    calc
      _ = (u^2-v^2)^2 := by ring
      _ = _ := by rw [hu,hv]; ring
  have hprod := mul_le_mul_of_nonneg_left hsum (sq_nonneg (u-v))
  rw [hid] at hprod
  have hh : (u-v)^2 ≤ (4*t^2*g^2)/b₀ := (le_div_iff₀ hb₀).mpr hprod
  convert hh using 1
  ring
/-- Assume [positivity `0 < b₀`](hyp:hb₀), and [the almost-everywhere bounds `∀ᵐ x ∂μ, b₀ ≤ p x`](hyp:hlower), and [the density representation `RepresentsDensity μ Pplus (fun x => p x+t*g x)`](hyp:hplus), and [the density representation `RepresentsDensity μ Pminus (fun x => p x-t*g x)`](hyp:hminus), and [the almost-everywhere bounds `∀ᵐ x ∂μ, 0 < p x+t*g x`](hyp:hpositive), and [integrability expressed by `Integrable (fun x => g x^2) μ`](hyp:hg). Then [The Hellinger square between the two opposite perturbations is bounded by (4/b₀)t² times the squared direction integral](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure ↑Pplus ↑Pminus ≤ 4 / b₀ * t ^ 2 * ∫ (x : X), g x ^ 2 ∂μ`. -/
lemma two_sided_hellinger_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Pplus Pminus : ProbabilityMeasure X) (p g : X → ℝ) (t b₀ : ℝ)
    (hb₀ : 0 < b₀) (hlower : ∀ᵐ x ∂μ, b₀ ≤ p x)
    (hplus : RepresentsDensity μ Pplus (fun x => p x+t*g x))
    (hminus : RepresentsDensity μ Pminus (fun x => p x-t*g x))
    (hpositive : ∀ᵐ x ∂μ, 0 < p x+t*g x)
    (hg : Integrable (fun x => g x^2) μ) :
    Causalean.Stat.Minimax.hellingerSqMeasure (Pplus : Measure X) (Pminus : Measure X) ≤
      (4/b₀)*t^2*(∫ x, g x^2 ∂μ) := by
  let ps := fun x => max 0 (p x+t*g x)
  let qs := fun x => max 0 (p x-t*g x)
  have hps := Case1HellingerComponents.nonnegative_density_rep μ Pplus _ hplus
  have hqs := Case1HellingerComponents.nonnegative_density_rep μ Pminus _ hminus
  have hzero : ∀ᵐ x ∂μ, ps x=0 → qs x=0 := by
    filter_upwards [hpositive] with x hx
    intro hz
    have hpsx : ps x=p x+t*g x := max_eq_right hx.le
    rw [hpsx] at hz
    exact False.elim (hx.ne' hz)
  have hH := AteParametricComponents.hellinger_eq_reference_density μ Pplus Pminus ps qs hps hqs hzero
  rw [hH]
  have hpI := DensityPresentationComponents.represented_density_integrable μ Pplus ps
    ⟨hps.1,Filter.Eventually.of_forall hps.2.1,hps.2.2⟩
  have hqI := DensityPresentationComponents.represented_density_integrable μ Pminus qs
    ⟨hqs.1,Filter.Eventually.of_forall hqs.2.1,hqs.2.2⟩
  have hInt := (Causalean.Stat.Minimax.integrable_sqrt_sum_sub_sq μ ps qs hpI hqI hps.2.1 hqs.2.1).2
  have hBound : (∫ x, (Real.sqrt (ps x)-Real.sqrt (qs x))^2 ∂μ) ≤
      ∫ x, ((4/b₀)*t^2)*(g x^2) ∂μ := by
    apply integral_mono_ae hInt (hg.const_mul _)
    filter_upwards [hplus.2.1,hminus.2.1,hlower] with x hp hq hbase
    change (Real.sqrt (max 0 (p x+t*g x))-Real.sqrt (max 0 (p x-t*g x)))^2 ≤ _
    rw [max_eq_right hp,max_eq_right hq]
    exact two_sided_sqrt_bound (p x) (g x) t b₀ hb₀ hbase hp hq
  simpa only [Causalean.Stat.hellingerSqDensity,integral_const_mul] using hBound
/-- With [the function `P, Q` with input and output type `(i : I) → ProbabilityMeasure (E i)`](hyp:P,Q); [the function `r` with input and output type `(i : I) → E i → ℝ`](hyp:r); [for every `(i : I)`, measurability of `(r i)`](hyp:hr); [for every `(i : I) (x : E i)`, nonnegativity of `r i x`](hyp:hr₀); [for every `(i : I)`, the equality `↑(Q i) = (↑(P i)).withDensity fun x => ENNReal.ofReal (r i x)`](hyp:hQ), [The bound `Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun i => ↑(P i)) (Measure.pi fun i => ↑(Q i)) ≤ ∑ i, Causalean.Stat.Minimax.hellingerSqMeasure ↑(P i) ↑(Q i)` holds](goal). -/
lemma hellinger_product_le_sum_likelihood {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (P Q : ∀ i, ProbabilityMeasure (E i))
    (r : ∀ i, E i → ℝ) (hr : ∀ i, Measurable (r i)) (hr₀ : ∀ i x, 0 ≤ r i x)
    (hQ : ∀ i, (Q i : Measure (E i))=(P i : Measure (E i)).withDensity (fun x => ENNReal.ofReal (r i x))) :
    Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi (fun i => (P i : Measure (E i))))
      (Measure.pi (fun i => (Q i : Measure (E i)))) ≤
      ∑ i, Causalean.Stat.Minimax.hellingerSqMeasure (P i : Measure (E i)) (Q i : Measure (E i)) := by
  classical
  let PP : ProbabilityMeasure (∀ i, E i) := ⟨Measure.pi (fun i => (P i : Measure (E i))),by infer_instance⟩
  let QQ : ProbabilityMeasure (∀ i, E i) := ⟨Measure.pi (fun i => (Q i : Measure (E i))),by infer_instance⟩
  let R := fun x : ∀ i, E i => ∏ i, r i (x i)
  have hR : Measurable R := Finset.measurable_prod _ (fun i _ => (hr i).comp (measurable_pi_apply i))
  have hR₀ : ∀ x, 0 ≤ R x := fun x => Finset.prod_nonneg (fun i _ => hr₀ i (x i))
  have hRep : (QQ : Measure (∀ i, E i))=(PP : Measure (∀ i, E i)).withDensity (fun x => ENNReal.ofReal (R x)) :=
    ProductLikelihoodComponents.product_likelihood_density P Q r hr hr₀ hQ
  have hH := HellingerDensityBridge.hellinger_measure_eq_likelihood_density PP QQ R hR hR₀ hRep
  have hSingle (i : I) := HellingerDensityBridge.hellinger_measure_eq_likelihood_density (P i) (Q i) (r i) (hr i) (hr₀ i) (hQ i)
  have hNorm (i : I) := DensityLikelihoodComponents.likelihood_integrable_normalized (P i) (Q i) (r i) (hr i) (hr₀ i) (hQ i)
  have hTensor := Causalean.Stat.hellingerSqDensity_pi_le_sum (fun i => (P i : Measure (E i)))
    (fun _ _ => 1) r (fun _ => integrable_const _) (fun i => (hNorm i).1)
    (fun _ _ => by norm_num) hr₀ (fun _ => by simp) (fun i => (hNorm i).2)
  change Causalean.Stat.Minimax.hellingerSqMeasure (PP : Measure (∀ i, E i)) (QQ : Measure (∀ i, E i)) ≤ _
  rw [hH]
  simp_rw [hSingle]
  simpa only [Finset.prod_const_one,PP,ProbabilityMeasure.coe_mk,R] using hTensor
/-- Assume [the indexed family `μ : ∀ i, Measure (E i)`](hyp:μ), and [the indexed family `P, Q : ∀ i, ProbabilityMeasure (E i)`](hyp:P,Q), and [the indexed family `p, q : ∀ i, E i → ℝ`](hyp:p,q), and [the family of probability density representations `∀ i, DensityRepresentative (μ i) (P i) (p i)`](hyp:hp), and [the family of probability density representations `∀ i, DensityRepresentative (μ i) (Q i) (q i)`](hyp:hq), and [the quantified identities and implications `∀ i, ∀ᵐ x ∂μ i, p i x=0 → q i x=0`](hyp:hzero). Then [The Hellinger square between product laws is at most the sum of the coordinate Hellinger squares](goal).

The conclusion in notation is `Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi fun i => ↑(P i)) (Measure.pi fun i => ↑(Q i)) ≤ ∑ i, Causalean.Stat.Minimax.hellingerSqMeasure ↑(P i) ↑(Q i)`. -/
lemma hellinger_product_le_sum_density {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    (P Q : ∀ i, ProbabilityMeasure (E i)) (p q : ∀ i, E i → ℝ)
    (hp : ∀ i, DensityRepresentative (μ i) (P i) (p i))
    (hq : ∀ i, DensityRepresentative (μ i) (Q i) (q i))
    (hzero : ∀ i, ∀ᵐ x ∂μ i, p i x=0 → q i x=0) :
    Causalean.Stat.Minimax.hellingerSqMeasure (Measure.pi (fun i => (P i : Measure (E i))))
      (Measure.pi (fun i => (Q i : Measure (E i)))) ≤
      ∑ i, Causalean.Stat.Minimax.hellingerSqMeasure (P i : Measure (E i)) (Q i : Measure (E i)) := by
  exact hellinger_product_le_sum_likelihood P Q (fun i x => q i x/p i x)
    (fun i => (hq i).1.div (hp i).1) (fun i x => div_nonneg ((hq i).2.1 x) ((hp i).2.1 x))
    (fun i => DensityLikelihoodComponents.density_ratio_represents_law (μ i) (P i) (Q i) (p i) (q i) (hp i) (hq i) (hzero i))
universe u v
/-- Assume [`r` is measurable](hyp:hr); [`k` is measurable](hyp:hk); [for every `x`, `r x` is nonnegative](hyp:hr₀); [for every `y`, `k y` is nonnegative](hyp:hk₀); [the first probability measure is the density-weighted version of the second (`(Pminus : Measure X)=(Pplus : Measure X).withDensity (fun x => ENNReal.ofReal (r x))`)](hyp:hP); [the first probability measure is the density-weighted version of the second (`(Qminus : Measure Y)=(Qplus : Measure Y).withDensity (fun y => ENNReal.ofReal (k y))`)](hyp:hQ). Then [The squared Hellinger distance between the two joint sample laws is at most the sample count times the sum of the two one-observation squared Hellinger distances](goal). -/
lemma hellinger_two_sample_le {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (Pplus Pminus : ProbabilityMeasure X) (Qplus Qminus : ProbabilityMeasure Y)
    (r : X → ℝ) (k : Y → ℝ) (hr : Measurable r) (hk : Measurable k)
    (hr₀ : ∀ x, 0 ≤ r x) (hk₀ : ∀ y, 0 ≤ k y)
    (hP : (Pminus : Measure X)=(Pplus : Measure X).withDensity (fun x => ENNReal.ofReal (r x)))
    (hQ : (Qminus : Measure Y)=(Qplus : Measure Y).withDensity (fun y => ENNReal.ofReal (k y))) (N : ℕ) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      ((Measure.pi (fun _ : Fin N => (Pplus : Measure X))).prod (Measure.pi (fun _ : Fin N => (Qplus : Measure Y))))
      ((Measure.pi (fun _ : Fin N => (Pminus : Measure X))).prod (Measure.pi (fun _ : Fin N => (Qminus : Measure Y)))) ≤
    (N : ℝ)*(Causalean.Stat.Minimax.hellingerSqMeasure (Pplus : Measure X) (Pminus : Measure X)+
      Causalean.Stat.Minimax.hellingerSqMeasure (Qplus : Measure Y) (Qminus : Measure Y)) := by
  classical
  let ex : X ≃ᵐ ULift.{v} X := MeasurableEquiv.ulift.symm
  let ey : Y ≃ᵐ ULift.{u} Y := MeasurableEquiv.ulift.symm
  let Ps := Case1HellingerComponents.populationLaws Pplus Qplus
  let Qs := Case1HellingerComponents.populationLaws Pminus Qminus
  let rs : ∀ s, Case1HellingerComponents.PopulationCarrier X Y s → ℝ :=
    Fin.cases (fun x : ULift.{v} X => r x.down) (fun _ => fun y : ULift.{u} Y => k y.down)
  have hStat : ∀ s, DensityRepresentative (Ps s : Measure (Case1HellingerComponents.PopulationCarrier X Y s)) (Qs s) (rs s) := by
    intro s; fin_cases s
    · exact Case1HellingerComponents.density_rep_map_equiv (Pplus : Measure X) Pminus r ⟨hr,hr₀,hP.symm⟩ ex
    · exact Case1HellingerComponents.density_rep_map_equiv (Qplus : Measure Y) Qminus k ⟨hk,hk₀,hQ.symm⟩ ey
  let PP : ∀ s, ProbabilityMeasure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s) :=
    fun s => ⟨Measure.pi (fun _ : Fin N => (Ps s : Measure (Case1HellingerComponents.PopulationCarrier X Y s))),by infer_instance⟩
  let QQ : ∀ s, ProbabilityMeasure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s) :=
    fun s => ⟨Measure.pi (fun _ : Fin N => (Qs s : Measure (Case1HellingerComponents.PopulationCarrier X Y s))),by infer_instance⟩
  let RR := fun s (x : Fin N → Case1HellingerComponents.PopulationCarrier X Y s) => ∏ i, rs s (x i)
  have hRR : ∀ s, Measurable (RR s) := fun s => Finset.measurable_prod _ (fun i _ => (hStat s).1.comp (measurable_pi_apply i))
  have hRR₀ : ∀ s x, 0 ≤ RR s x := fun s x => Finset.prod_nonneg (fun i _ => (hStat s).2.1 (x i))
  have hRRRep (s : Fin 2) : (QQ s : Measure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s))=
      (PP s : Measure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s)).withDensity (fun x => ENNReal.ofReal (RR s x)) :=
    ProductLikelihoodComponents.product_likelihood_density (fun _ : Fin N => Ps s) (fun _ : Fin N => Qs s)
      (fun _ => rs s) (fun _ => (hStat s).1) (fun _ => (hStat s).2.1) (fun _ => (hStat s).2.2.symm)
  have hTensor := hellinger_product_le_sum_likelihood PP QQ RR hRR hRR₀ hRRRep
  have hIID (s : Fin 2) : Causalean.Stat.Minimax.hellingerSqMeasure
      (PP s : Measure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s))
      (QQ s : Measure (Fin N → Case1HellingerComponents.PopulationCarrier X Y s)) ≤
      (N : ℝ)*Causalean.Stat.Minimax.hellingerSqMeasure (Ps s : Measure (Case1HellingerComponents.PopulationCarrier X Y s))
        (Qs s : Measure (Case1HellingerComponents.PopulationCarrier X Y s)) := by
    have h := hellinger_product_le_sum_likelihood (fun _ : Fin N => Ps s) (fun _ : Fin N => Qs s)
      (fun _ => rs s) (fun _ => (hStat s).1) (fun _ => (hStat s).2.1) (fun _ => (hStat s).2.2.symm)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,PP,QQ,ProbabilityMeasure.coe_mk] using h
  have hTotal := hTensor.trans (Finset.sum_le_sum (fun s _ => hIID s))
  have hLiftX : Causalean.Stat.Minimax.hellingerSqMeasure
      (Ps 0 : Measure (Case1HellingerComponents.PopulationCarrier X Y 0))
      (Qs 0 : Measure (Case1HellingerComponents.PopulationCarrier X Y 0))=
      Causalean.Stat.Minimax.hellingerSqMeasure (Pplus : Measure X) (Pminus : Measure X) :=
    Case1HellingerComponents.hellinger_map_embedding (Pplus : Measure X) (Pminus : Measure X) ex ex.measurableEmbedding
  have hLiftY : Causalean.Stat.Minimax.hellingerSqMeasure
      (Ps 1 : Measure (Case1HellingerComponents.PopulationCarrier X Y 1))
      (Qs 1 : Measure (Case1HellingerComponents.PopulationCarrier X Y 1))=
      Causalean.Stat.Minimax.hellingerSqMeasure (Qplus : Measure Y) (Qminus : Measure Y) :=
    Case1HellingerComponents.hellinger_map_embedding (Qplus : Measure Y) (Qminus : Measure Y) ey ey.measurableEmbedding
  simp only [Fin.sum_univ_two,hLiftX,hLiftY] at hTotal
  let PB : ProbabilityMeasure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s) :=
    ⟨independentSamples (fun _ => N) (fun s => (Ps s : Measure (Case1HellingerComponents.PopulationCarrier X Y s))),
      FullSampleGramComponents.independent_samples_isProbability Ps (fun _ => N)⟩
  let QB : ProbabilityMeasure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s) :=
    ⟨independentSamples (fun _ => N) (fun s => (Qs s : Measure (Case1HellingerComponents.PopulationCarrier X Y s))),
      FullSampleGramComponents.independent_samples_isProbability Qs (fun _ => N)⟩
  let e := Case1HellingerComponents.sampleUnliftEquiv X Y N
  have hMapP := (Case1HellingerComponents.population_sample_preserving Pplus Qplus N).map_eq
  have hMapQ := (Case1HellingerComponents.population_sample_preserving Pminus Qminus N).map_eq
  have hTransport := Case1HellingerComponents.hellinger_map_embedding
    (PB : Measure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s))
    (QB : Measure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s)) e e.measurableEmbedding
  change Causalean.Stat.Minimax.hellingerSqMeasure
    ((independentSamples (fun _ => N) (fun s => (Ps s : Measure (Case1HellingerComponents.PopulationCarrier X Y s)))).map e)
    ((independentSamples (fun _ => N) (fun s => (Qs s : Measure (Case1HellingerComponents.PopulationCarrier X Y s)))).map e)=_ at hTransport
  rw [hMapP,hMapQ] at hTransport
  rw [hTransport]
  change Causalean.Stat.Minimax.hellingerSqMeasure (PB : Measure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s))
      (QB : Measure (∀ s, Fin N → Case1HellingerComponents.PopulationCarrier X Y s)) ≤ _
  exact hTotal.trans_eq (by ring)
/-- Assume [positivity of `b₀`](hyp:hb₀); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, b₀ ≤ p x`](hyp:hpLower); [the almost-everywhere bounds `∀ᵐ (y : Y) ∂ν, b₀ ≤ q y`](hyp:hqLower); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ Pplus fun x => p x + t * g x`)](hyp:hPplus); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ Pminus fun x => p x - t * g x`)](hyp:hPminus); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ν Qplus fun y => q y + t * k y`)](hyp:hQplus); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ν Qminus fun y => q y - t * k y`)](hyp:hQminus); [the almost-everywhere bounds `∀ᵐ (x : X) ∂μ, 0 < p x + t * g x`](hyp:hpPositive); [the almost-everywhere bounds `∀ᵐ (y : Y) ∂ν, 0 < q y + t * k y`](hyp:hqPositive); [absolute integrability (`Integrable (fun x => g x ^ 2) μ`)](hyp:hg); [absolute integrability (`Integrable (fun y => k y ^ 2) ν`)](hyp:hk). Then [The squared Hellinger distance between the full two-sample positive and negative paths is bounded by the sum of the two direction square integrals times the explicit sample-size and time-square factor](goal).

In notation: `Causalean.Stat.Minimax.hellingerSqMeasure ((Measure.pi fun x => ↑Pplus).prod (Measure.pi fun x => ↑Qplus)) ((Measure.pi fun x => ↑Pminus).prod (Measure.pi fun x => ↑Qminus)) ≤ 4 / b₀ * (∫ (x : X), g x ^ 2 ∂μ + ∫ (y : Y), k y ^ 2 ∂ν) * ↑N * t ^ 2`. -/
lemma two_sided_full_sample_hellinger_bound {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (Pplus Pminus : ProbabilityMeasure X) (Qplus Qminus : ProbabilityMeasure Y)
    (p g : X → ℝ) (q k : Y → ℝ) (t b₀ : ℝ) (hb₀ : 0 < b₀)
    (hpLower : ∀ᵐ x ∂μ, b₀ ≤ p x) (hqLower : ∀ᵐ y ∂ν, b₀ ≤ q y)
    (hPplus : RepresentsDensity μ Pplus (fun x => p x+t*g x))
    (hPminus : RepresentsDensity μ Pminus (fun x => p x-t*g x))
    (hQplus : RepresentsDensity ν Qplus (fun y => q y+t*k y))
    (hQminus : RepresentsDensity ν Qminus (fun y => q y-t*k y))
    (hpPositive : ∀ᵐ x ∂μ, 0 < p x+t*g x) (hqPositive : ∀ᵐ y ∂ν, 0 < q y+t*k y)
    (hg : Integrable (fun x => g x^2) μ) (hk : Integrable (fun y => k y^2) ν) (N : ℕ) :
    Causalean.Stat.Minimax.hellingerSqMeasure
      ((Measure.pi (fun _ : Fin N => (Pplus : Measure X))).prod (Measure.pi (fun _ : Fin N => (Qplus : Measure Y))))
      ((Measure.pi (fun _ : Fin N => (Pminus : Measure X))).prod (Measure.pi (fun _ : Fin N => (Qminus : Measure Y)))) ≤
      ((4/b₀)*((∫ x, g x^2 ∂μ)+(∫ y, k y^2 ∂ν)))*(N : ℝ)*t^2 := by
  have hps := Case1HellingerComponents.nonnegative_density_rep μ Pplus _ hPplus
  have hpms := Case1HellingerComponents.nonnegative_density_rep μ Pminus _ hPminus
  have hqs := Case1HellingerComponents.nonnegative_density_rep ν Qplus _ hQplus
  have hqms := Case1HellingerComponents.nonnegative_density_rep ν Qminus _ hQminus
  have hzeroP : ∀ᵐ x ∂μ, max 0 (p x+t*g x)=0 → max 0 (p x-t*g x)=0 := by
    filter_upwards [hpPositive] with x hx
    intro hz
    rw [max_eq_right hx.le] at hz
    exact False.elim (hx.ne' hz)
  have hzeroQ : ∀ᵐ y ∂ν, max 0 (q y+t*k y)=0 → max 0 (q y-t*k y)=0 := by
    filter_upwards [hqPositive] with y hy
    intro hz
    rw [max_eq_right hy.le] at hz
    exact False.elim (hy.ne' hz)
  have hRepP := DensityLikelihoodComponents.density_ratio_represents_law μ Pplus Pminus _ _ hps hpms hzeroP
  have hRepQ := DensityLikelihoodComponents.density_ratio_represents_law ν Qplus Qminus _ _ hqs hqms hzeroQ
  have hTensor := hellinger_two_sample_le Pplus Pminus Qplus Qminus _ _
    (hpms.1.div hps.1) (hqms.1.div hqs.1)
    (fun x => div_nonneg (hpms.2.1 x) (hps.2.1 x)) (fun y => div_nonneg (hqms.2.1 y) (hqs.2.1 y)) hRepP hRepQ N
  have hPsingle := ParametricPathComponents.two_sided_hellinger_bound μ Pplus Pminus p g t b₀ hb₀ hpLower hPplus hPminus hpPositive hg
  have hQsingle := ParametricPathComponents.two_sided_hellinger_bound ν Qplus Qminus q k t b₀ hb₀ hqLower hQplus hQminus hqPositive hk
  apply hTensor.trans
  calc
    _ ≤ (N : ℝ)*((4/b₀)*t^2*(∫ x, g x^2 ∂μ)+(4/b₀)*t^2*(∫ y, k y^2 ∂ν)) :=
      mul_le_mul_of_nonneg_left (add_le_add hPsingle hQsingle) (Nat.cast_nonneg N)
    _ = _ := by ring
/-- With [nonnegativity of `C`](hyp:hC); [strict positivity of `δ`](hyp:hδ); [strict positivity of `cap`](hyp:hcap), [The conclusion gives existence of `c` such that strict positivity of `c` and the bound `c ≤ cap` and the bound `c ≤ 1` and the bound `C * c ^ 2 ≤ δ`](goal). -/
lemma positive_confidence_amplitude (C δ cap : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (hcap : 0 < cap) :
    ∃ c : ℝ, 0 < c ∧ c ≤ cap ∧ c ≤ 1 ∧ C*c^2 ≤ δ := by
  let c := min cap (min 1 (δ/(C+1)))
  have hd : 0 < C+1 := by linarith
  have hc : 0 < c := lt_min hcap (lt_min (by norm_num) (div_pos hδ hd))
  have hccap : c ≤ cap := min_le_left _ _
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcδ : c ≤ δ/(C+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hprod := (le_div_iff₀ hd).mp hcδ
  have hsq : c^2 ≤ c := by nlinarith
  refine ⟨c,hc,hccap,hc1,?_⟩
  have hbound := mul_le_mul_of_nonneg_left hsq hC
  nlinarith
/-- With [strict positivity of `N`](hyp:hN); [strict positivity of `c`](hyp:hc); [the bound `c ≤ cap`](hyp:hcap); [the bound `C * c ^ 2 ≤ δ`](hyp:hbudget), [The bound `0 < c / √↑N ∧ c / √↑N ≤ cap ∧ C * ↑N * (c / √↑N) ^ 2 ≤ δ` holds](goal). -/
lemma rootn_confidence_budget (N : ℕ) (hN : 0 < N) (C c δ cap : ℝ)
    (hc : 0 < c) (hcap : c ≤ cap) (hbudget : C*c^2 ≤ δ) :
    0 < c/Real.sqrt (N : ℝ) ∧ c/Real.sqrt (N : ℝ) ≤ cap ∧
      C*(N : ℝ)*(c/Real.sqrt (N : ℝ))^2 ≤ δ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := by nlinarith [Real.sq_sqrt hNr.le,Real.sqrt_nonneg (N : ℝ)]
  refine ⟨div_pos hc hs,(div_le_self hc.le hs1).trans hcap,?_⟩
  have hid : C*(N : ℝ)*(c/Real.sqrt (N : ℝ))^2=C*c^2 := by
    rw [div_pow,Real.sq_sqrt hNr.le]
    field_simp
  rw [hid]
  exact hbudget

/-- Assume [convexity of the indicated set (`Convex ℝ M`)](hyp:hM); [membership `fplus ∈ M`](hyp:hp); [membership `fminus ∈ M`](hyp:hm); [positivity of `a`](hyp:ha); [the numerical bounds `|t| ≤ a`](hyp:ht). Then [The affine chord between the two endpoint densities remains in the convex density class](goal).

In notation: `Definitions.affineDensity (fun x => (fplus x + fminus x) / 2) (fun x => (fplus x - fminus x) / (2 * a)) t ∈ M`. -/
lemma convex_raw_chord {X : Type*} (M : Set (X → ℝ)) (hM : Convex ℝ M)
    (fplus fminus : X → ℝ) (hp : fplus ∈ M) (hm : fminus ∈ M)
    (a t : ℝ) (ha : 0 < a) (ht : |t| ≤ a) :
    Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t ∈ M := by
  let cplus := (a+t)/(2*a)
  let cminus := (a-t)/(2*a)
  have ht' := abs_le.mp ht
  have hcplus : 0 ≤ cplus := div_nonneg (by linarith) (by positivity)
  have hcminus : 0 ≤ cminus := div_nonneg (by linarith) (by positivity)
  have hsum : cplus+cminus=1 := by dsimp only [cplus,cminus]; field_simp; ring
  have hmem := hM hp hm hcplus hcminus hsum
  have heq : Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t=
      cplus • fplus+cminus • fminus := by
    funext x
    dsimp only [Definitions.affineDensity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cplus,cminus]
    field_simp
    ring
  rw [heq]
  exact hmem
/-- Assume [positivity `0 < a`](hyp:ha), and [almost-everywhere equality `fplus =ᵐ[μ] (fun x => p x+a*g x)`](hyp:hp), and [almost-everywhere equality `fminus =ᵐ[μ] (fun x => p x-a*g x)`](hyp:hm). Then [The endpoint-defined affine chord equals the original affine density path almost everywhere](goal).

The conclusion in notation is `Definitions.affineDensity (fun x => (fplus x + fminus x) / 2) (fun x => (fplus x - fminus x) / (2 * a)) t =ᵐ[μ] Definitions.affineDensity p g t`. -/
lemma convex_raw_chord_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p g fplus fminus : X → ℝ) (a t : ℝ) (ha : 0 < a)
    (hp : fplus =ᵐ[μ] (fun x => p x+a*g x))
    (hm : fminus =ᵐ[μ] (fun x => p x-a*g x)) :
    Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t =ᵐ[μ]
      Definitions.affineDensity p g t := by
  filter_upwards [hp,hm] with x hp hm
  simp only [Definitions.affineDensity,hp,hm]
  field_simp
  ring
/-- Assume [absolute integrability (`Integrable fplus μ`)](hyp:hp); [absolute integrability (`Integrable fminus μ`)](hyp:hm). Then [The affine chord between the two endpoint densities is integrable](goal).

In notation: `Integrable (Definitions.affineDensity (fun x => (fplus x + fminus x) / 2) (fun x => (fplus x - fminus x) / (2 * a)) t) μ`. -/
lemma chord_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (fplus fminus : X → ℝ) (hp : Integrable fplus μ) (hm : Integrable fminus μ) (a t : ℝ) :
    Integrable (Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t) μ := by
  have heq : Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t=
      (fun x => (fplus x+fminus x)/2)+(fun x => t*((fplus x-fminus x)/(2*a))) := by
    funext x
    rfl
  rw [heq]
  exact ((hp.add hm).div_const 2).add (((hp.sub hm).div_const (2*a)).const_mul t)
/-- Assume [the density representation `RepresentsDensity μ P p`](hyp:hp), and [measurability of `q`](hyp:hq), and [almost-everywhere equality `q =ᵐ[μ] p`](hyp:heq). Then [An almost-everywhere equal density represents the same probability measure](goal).

The conclusion in notation is `RepresentsDensity μ P q`. -/
lemma represents_density_congr_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p q : X → ℝ)
    (hp : RepresentsDensity μ P p) (hq : Measurable q) (heq : q =ᵐ[μ] p) : RepresentsDensity μ P q := by
  refine ⟨hq,?_,?_⟩
  · filter_upwards [heq,hp.2.1] with x hx h0
    rw [hx]
    exact h0
  · exact (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).trans hp.2.2
/-- Assume [`a` is positive](hyp:ha); [`|t|` is at most `a`](hyp:ht); [`M` is convex over `ℝ`](hyp:hM); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus pplus qplus`)](hyp:hplus); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus pminus qminus`)](hyp:hminus); [`(P,Q)` belongs to `model`](hyp:hmem); [`(Definitions.affineDensity (fun x => (pplus x+pminus x)/2) (fun x => (pplus x-pminus x)/(2*a)) t)` represents the density of `P` relative to `((μ₁.prod μ₂).prod μW)`](hyp:hP); [`(Definitions.affineDensity (fun x => (qplus x+qminus x)/2) (fun x => (qplus x-qminus x)/(2*a)) t)` represents the density of `Q` relative to `(μ₁.prod μ₂)`](hyp:hQ). Then [The literal affine interpolation through the midpoint and half-difference densities is an admissible presentation](goal). -/
lemma convex_chord_admissible {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P Pplus Pminus : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q Qplus Qminus : ProbabilityMeasure (Z₁ × Z₂))
    (pplus pminus : (Z₁ × Z₂) × W → ℝ) (qplus qminus : Z₁ × Z₂ → ℝ)
    (a t : ℝ) (ha : 0 < a) (ht : |t| ≤ a) (hM : Convex ℝ M)
    (hplus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus pplus qplus)
    (hminus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus pminus qminus)
    (hmem : (P,Q) ∈ model)
    (hP : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.affineDensity (fun x => (pplus x+pminus x)/2) (fun x => (pplus x-pminus x)/(2*a)) t))
    (hQ : RepresentsDensity (μ₁.prod μ₂) Q
      (Definitions.affineDensity (fun x => (qplus x+qminus x)/2) (fun x => (qplus x-qminus x)/(2*a)) t)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.affineDensity (fun x => (pplus x+pminus x)/2) (fun x => (pplus x-pminus x)/(2*a)) t)
      (Definitions.affineDensity (fun x => (qplus x+qminus x)/2) (fun x => (qplus x-qminus x)/(2*a)) t) := by
  refine ⟨hmem,hP,hQ,?_⟩
  filter_upwards [hplus.2.2.2,hminus.2.2.2] with z hp hm
  refine ⟨convex_raw_chord M hM (fun zw => pplus ((z,zw.1),zw.2)) (fun zw => pminus ((z,zw.1),zw.2)) hp.1 hm.1 a t ha ht,?_,?_⟩
  · exact chord_integrable (μ₂.prod μW) _ _ hp.2.1 hm.2.1 a t
  · exact chord_integrable μ₂ _ _ hp.2.2 hm.2.2 a t
/-- Assume [measurability of `fplus`](hyp:hp), and [measurability of `fminus`](hyp:hm). Then [The displayed affine chord density is measurable](goal).

The conclusion in notation is `Measurable (Definitions.affineDensity (fun x => (fplus x + fminus x) / 2) (fun x => (fplus x - fminus x) / (2 * a)) t)`. -/
lemma chord_measurable {X : Type*} [MeasurableSpace X] (fplus fminus : X → ℝ)
    (hp : Measurable fplus) (hm : Measurable fminus) (a t : ℝ) :
    Measurable (Definitions.affineDensity (fun x => (fplus x+fminus x)/2) (fun x => (fplus x-fminus x)/(2*a)) t) := by
  change Measurable (fun x => (fplus x+fminus x)/2+t*((fplus x-fminus x)/(2*a)))
  exact ((hp.add hm).div_const 2).add (measurable_const.mul ((hp.sub hm).div_const (2*a)))
/-- With [strict positivity of `a`](hyp:ha); [almost-everywhere equality of `fplus` and `fun x => p x + a * g x` under `μ`](hyp:hp); [almost-everywhere equality of `fminus` and `fun x => p x - a * g x` under `μ`](hyp:hm), [The conclusion gives almost-everywhere equality of `(fun x => (fplus x + fminus x) / 2)` and `p` under `μ` and almost-everywhere equality of `(fun x => (fplus x - fminus x) / (2 * a))` and `g` under `μ`](goal). -/
lemma chord_midpoint_direction_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p g fplus fminus : X → ℝ) (a : ℝ) (ha : 0 < a)
    (hp : fplus =ᵐ[μ] (fun x => p x+a*g x)) (hm : fminus =ᵐ[μ] (fun x => p x-a*g x)) :
    (fun x => (fplus x+fminus x)/2) =ᵐ[μ] p ∧ (fun x => (fplus x-fminus x)/(2*a)) =ᵐ[μ] g := by
  constructor
  · filter_upwards [hp,hm] with x hp hm
    rw [hp,hm]
    ring
  · filter_upwards [hp,hm] with x hp hm
    rw [hp,hm]
    field_simp
    ring
/-- [A common positive window realizes both signed affine paths as actual model probability laws](goal).

In notation: `∃ a, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → (↑(signedPathLaw P G t)).toSignedMeasure = (↑P).toSignedMeasure + t • G ∧ (↑(signedPathLaw Q H t)).toSignedMeasure = (↑Q).toSignedMeasure + t • H ∧ (signedPathLaw P G t, signedPathLaw Q H t) ∈ model`. -/
lemma joint_path_actual_members {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z)
    (p : ProbabilityMeasure (Z × W) → Z × W → ℝ) (q : ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (G : SignedMeasure (Z × W)) (H : SignedMeasure Z)
    (h : Definitions.JointPerturbation μ ν p q model P Q G H) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a →
      (signedPathLaw P G t : Measure (Z × W)).toSignedMeasure=(P : Measure (Z × W)).toSignedMeasure+t • G ∧
      (signedPathLaw Q H t : Measure Z).toSignedMeasure=(Q : Measure Z).toSignedMeasure+t • H ∧
      (signedPathLaw P G t,signedPathLaw Q H t) ∈ model := by
  obtain ⟨a,ha,hpath⟩ := h.path
  refine ⟨a,ha,?_⟩
  intro t ht
  obtain ⟨R,S,hR,hS,hMember,_hDP,_hDQ⟩ := hpath t ht
  have hp := signedPathLaw_realizes P G t ⟨R,hR⟩
  have hq := signedPathLaw_realizes Q H t ⟨S,hS⟩
  refine ⟨hp,hq,?_⟩
  have heqP : signedPathLaw P G t=R := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hp.trans hR.symm)
  have heqQ : signedPathLaw Q H t=S := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hq.trans hS.symm)
  rw [heqP,heqQ]
  exact hMember
/-- Assume [convexity of the indicated set (`Convex ℝ M`)](hyp:hM); [measurability (`Measurable g`)](hyp:hg); [measurability (`Measurable k`)](hyp:hk); [absolute integrability (`Integrable g ((μ₁.prod μ₂).prod μW)`)](hyp:hgi); [absolute integrability (`Integrable k (μ₁.prod μ₂)`)](hyp:hki); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q)`)](hyp:hAnchor); [actual law-valued realizations of the joint and target signed perturbations (`Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ g) ((μ₁.prod μ₂).withDensityᵥ k)`)](hyp:hJoint). Then [One positive time window admits compatible chord density versions equal almost everywhere to the original anchor and direction, and every affine chord endpoint is an admissible presentation of the original actual path laws](goal). -/
lemma actual_convex_chord_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (g : (Z₁ × Z₂) × W → ℝ) (k : Z₁ × Z₂ → ℝ)
    (hg : Measurable g) (hk : Measurable k) (hgi : Integrable g ((μ₁.prod μ₂).prod μW)) (hki : Integrable k (μ₁.prod μ₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ g) ((μ₁.prod μ₂).withDensityᵥ k)) :
    ∃ a : ℝ, 0 < a ∧
      let fp := p (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) a)
      let fm := p (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) (-a))
      let rp := q (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) a)
      let rm := q (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) (-a))
      let pmid := fun x => (fp x+fm x)/2
      let qmid := fun x => (rp x+rm x)/2
      let gc := fun x => (fp x-fm x)/(2*a)
      let kc := fun x => (rp x-rm x)/(2*a)
      pmid =ᵐ[((μ₁.prod μ₂).prod μW)] p P ∧ qmid =ᵐ[μ₁.prod μ₂] q Q ∧
      gc =ᵐ[((μ₁.prod μ₂).prod μW)] g ∧ kc =ᵐ[μ₁.prod μ₂] k ∧
      ∀ t : ℝ, |t| ≤ a → Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) t)
        (Definitions.affineDensity pmid gc t) (Definitions.affineDensity qmid kc t) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ g
  let H := (μ₁.prod μ₂).withDensityᵥ k
  obtain ⟨a,ha,hData⟩ := joint_path_actual_members ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q G H hJoint
  have hSel (t : ℝ) (ht : |t| ≤ a) := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
    (signedPathLaw P G t) (signedPathLaw Q H t) (hData t ht).2.2
  have haa : |a| ≤ a := by rw [abs_of_pos ha]
  have hma : |-a| ≤ a := by rw [abs_neg,abs_of_pos ha]
  let Pp := signedPathLaw P G a
  let Pm := signedPathLaw P G (-a)
  let Qp := signedPathLaw Q H a
  let Qm := signedPathLaw Q H (-a)
  let fp := p Pp
  let fm := p Pm
  let rp := q Qp
  let rm := q Qm
  have hfp : fp =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p P x+a*g x) :=
    DensityPresentationComponents.density_ae_eq_of_signed_affine ((μ₁.prod μ₂).prod μW) P Pp (p P) fp g hAnchor.2.1 (hSel a haa).2.1 hgi a (hData a haa).1
  have hfm : fm =ᵐ[((μ₁.prod μ₂).prod μW)] (fun x => p P x-a*g x) := by
    simpa only [neg_mul,sub_eq_add_neg] using
      DensityPresentationComponents.density_ae_eq_of_signed_affine ((μ₁.prod μ₂).prod μW) P Pm (p P) fm g hAnchor.2.1 (hSel (-a) hma).2.1 hgi (-a) (hData (-a) hma).1
  have hrp : rp =ᵐ[μ₁.prod μ₂] (fun x => q Q x+a*k x) :=
    DensityPresentationComponents.density_ae_eq_of_signed_affine (μ₁.prod μ₂) Q Qp (q Q) rp k hAnchor.2.2.1 (hSel a haa).2.2.1 hki a (hData a haa).2.1
  have hrm : rm =ᵐ[μ₁.prod μ₂] (fun x => q Q x-a*k x) := by
    simpa only [neg_mul,sub_eq_add_neg] using
      DensityPresentationComponents.density_ae_eq_of_signed_affine (μ₁.prod μ₂) Q Qm (q Q) rm k hAnchor.2.2.1 (hSel (-a) hma).2.2.1 hki (-a) (hData (-a) hma).2.1
  have hpMid := chord_midpoint_direction_ae ((μ₁.prod μ₂).prod μW) (p P) g fp fm a ha hfp hfm
  have hqMid := chord_midpoint_direction_ae (μ₁.prod μ₂) (q Q) k rp rm a ha hrp hrm
  refine ⟨a,ha,hpMid.1,hqMid.1,hpMid.2,hqMid.2,?_⟩
  intro t ht
  have hOrigP := DensityPresentationComponents.affine_density_represents ((μ₁.prod μ₂).prod μW) P (signedPathLaw P G t)
    (p P) (p (signedPathLaw P G t)) g hAnchor.2.1 (hSel t ht).2.1 hg hgi t (hData t ht).1
  have hOrigQ := DensityPresentationComponents.affine_density_represents (μ₁.prod μ₂) Q (signedPathLaw Q H t)
    (q Q) (q (signedPathLaw Q H t)) k hAnchor.2.2.1 (hSel t ht).2.2.1 hk hki t (hData t ht).2.1
  have hChordP := represents_density_congr_ae ((μ₁.prod μ₂).prod μW) (signedPathLaw P G t) _ _ hOrigP
    (chord_measurable fp fm (hSel a haa).2.1.1 (hSel (-a) hma).2.1.1 a t)
    (convex_raw_chord_ae ((μ₁.prod μ₂).prod μW) (p P) g fp fm a t ha hfp hfm)
  have hChordQ := represents_density_congr_ae (μ₁.prod μ₂) (signedPathLaw Q H t) _ _ hOrigQ
    (chord_measurable rp rm (hSel a haa).2.2.1.1 (hSel (-a) hma).2.2.1.1 a t)
    (convex_raw_chord_ae (μ₁.prod μ₂) (q Q) k rp rm a t ha hrp hrm)
  exact convex_chord_admissible μ₁ μ₂ μW M model (signedPathLaw P G t) Pp Pm (signedPathLaw Q H t) Qp Qm
    fp fm rp rm a t ha ht hM (hSel a haa) (hSel (-a) hma) (hData t ht).2.2 hChordP hChordQ
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection μ ν normG normK d`)](hyp:hd), and [measurability of `e.1`](hyp:heG), and [measurability of `e.2`](hyp:heK), and [almost-everywhere equality `e.1 =ᵐ[μ] d.1`](hyp:hG), and [almost-everywhere equality `e.2 =ᵐ[ν] d.2`](hyp:hK). Then [Replacing both density components almost everywhere preserves finite-direction membership and both represented signed measures](goal).

The conclusion in notation is `FiniteRawDirection μ ν normG normK e ∧ μ.withDensityᵥ e.1 = μ.withDensityᵥ d.1 ∧ ν.withDensityᵥ e.2 = ν.withDensityᵥ d.2`. -/
lemma finite_direction_congr_ae {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z) (normG : SignedMeasure (Z × W) → ℝ≥0∞) (normK : SignedMeasure Z → ℝ≥0∞)
    (d e : RawDirection Z W) (hd : FiniteRawDirection μ ν normG normK d)
    (heG : Measurable e.1) (heK : Measurable e.2) (hG : e.1 =ᵐ[μ] d.1) (hK : e.2 =ᵐ[ν] d.2) :
    FiniteRawDirection μ ν normG normK e ∧ μ.withDensityᵥ e.1=μ.withDensityᵥ d.1 ∧ ν.withDensityᵥ e.2=ν.withDensityᵥ d.2 := by
  have hEqG := WithDensityᵥEq.congr_ae hG
  have hEqK := WithDensityᵥEq.congr_ae hK
  refine ⟨⟨heG,hd.2.1.congr hG.symm,heK,hd.2.2.2.1.congr hK.symm,?_⟩,hEqG,hEqK⟩
  rw [hEqG,hEqK]
  exact hd.2.2.2.2
/-- Assume [almost-everywhere equality `p =ᵐ[μ] q`](hyp:hpq). Then [Almost-everywhere equal densities have zero density distance](goal).

In notation: `densityDistance μ p q = 0`. -/
lemma density_distance_zero_of_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → ℝ) (hpq : p =ᵐ[μ] q) : densityDistance μ p q=0 := by
  unfold densityDistance
  have hd : (fun x => p x-q x) =ᵐ[μ] (fun _ => (0 : ℝ)) := hpq.mono (fun x hx => by change p x-q x=0; rw [hx]; exact sub_self _)
  rw [eLpNorm_congr_ae hd]
  exact eLpNorm_zero
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pRaw qRaw`)](hyp:hRaw), and [almost-everywhere equality `pRaw =ᵐ[((μ₁.prod μ₂).prod μW)] p`](hyp:hp), and [almost-everywhere equality `qRaw =ᵐ[μ₁.prod μ₂] q`](hyp:hq). Then [An almost-everywhere equivalent presentation remains a regular base](goal).

The conclusion in notation is `RegularBase μ₁ μ₂ μW M model p q r P Q pRaw qRaw`. -/
lemma regular_base_of_ae_presentation {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p pRaw : (Z₁ × Z₂) × W → ℝ) (q qRaw : Z₁ × Z₂ → ℝ) (r : ℝ)
    (hRaw : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q pRaw qRaw)
    (hp : pRaw =ᵐ[((μ₁.prod μ₂).prod μW)] p) (hq : qRaw =ᵐ[μ₁.prod μ₂] q) :
    RegularBase μ₁ μ₂ μW M model p q r P Q pRaw qRaw := by
  refine ⟨hRaw,?_,?_⟩
  · rw [density_distance_zero_of_ae _ pRaw p hp]
    exact bot_le
  · rw [density_distance_zero_of_ae _ qRaw q hq]
    exact bot_le
/-- With [almost-everywhere equality of `pRaw` and `p` under `μ`](hyp:hp); [the bound `eLpNorm g ⊤ μ ≤ ENNReal.ofReal B`](hyp:hg), [The bound `densityDistance μ (Definitions.affineDensity pRaw g t) p ≤ ENNReal.ofReal (|t| * B)` holds](goal). -/
lemma affine_distance_of_midpoint_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (pRaw p g : X → ℝ) (t B : ℝ) (hp : pRaw =ᵐ[μ] p)
    (hg : eLpNorm g ⊤ μ ≤ ENNReal.ofReal B) :
    densityDistance μ (Definitions.affineDensity pRaw g t) p ≤ ENNReal.ofReal (|t| *B) := by
  unfold densityDistance
  have hdiff : (fun x => Definitions.affineDensity pRaw g t x-p x) =ᵐ[μ] (t • g) := by
    filter_upwards [hp] with x hx
    change pRaw x+t*g x-p x=t*g x
    rw [hx]
    ring
  rw [eLpNorm_congr_ae hdiff,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
  calc
    _ ≤ ENNReal.ofReal |t| *ENNReal.ofReal B := by gcongr
    _ = _ := (ENNReal.ofReal_mul (abs_nonneg t)).symm
/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P p`)](hyp:hp); [absolute integrability (`Integrable g μ`)](hyp:hg); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ R (Definitions.affineDensity p g t)`)](hyp:hR). Then [An affine density representation yields the corresponding exact identity of signed measures](goal).

In notation: `(↑R).toSignedMeasure = (↑P).toSignedMeasure + t • μ.withDensityᵥ g`. -/
lemma represented_affine_signed {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P R : ProbabilityMeasure X) (p g : X → ℝ)
    (hp : RepresentsDensity μ P p) (hg : Integrable g μ) (t : ℝ)
    (hR : RepresentsDensity μ R (Definitions.affineDensity p g t)) :
    (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+t • μ.withDensityᵥ g := by
  have hpI := DensityPresentationComponents.represented_density_integrable μ P p hp
  calc
    _ = μ.withDensityᵥ (Definitions.affineDensity p g t) := (DensityPresentationComponents.represented_density_signed μ R _ hR).symm
    _ = μ.withDensityᵥ p+μ.withDensityᵥ (fun x => t*g x) := withDensityᵥ_add hpI (hg.const_mul t)
    _ = _ := by rw [DensityPresentationComponents.represented_density_signed μ P p hp]; congr 1; exact withDensityᵥ_smul' g t
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm μ normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ν normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection μ ν normG normK d`)](hyp:hd). Then [One plus the real value of the summed direction gauges is positive and bounds both raw direction density essential norms after embedding into the extended nonnegative reals](goal).

The conclusion in notation is `have B := (normG (μ.withDensityᵥ d.1) + normK (ν.withDensityᵥ d.2)).toReal + 1; 0 < B ∧ eLpNorm d.1 ⊤ μ ≤ ENNReal.ofReal B ∧ eLpNorm d.2 ⊤ ν ≤ ENNReal.ofReal B`. -/
lemma finite_norm_density_bound {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure (Z × W)) (ν : Measure Z) (normG : SignedMeasure (Z × W) → ℝ≥0∞) (normK : SignedMeasure Z → ℝ≥0∞)
    (hG : IsDirectionNorm μ normG) (hK : IsDirectionNorm ν normK) (d : RawDirection Z W)
    (hd : FiniteRawDirection μ ν normG normK d) :
    let B := (normG (μ.withDensityᵥ d.1)+normK (ν.withDensityᵥ d.2)).toReal+1
    0 < B ∧ eLpNorm d.1 ⊤ μ ≤ ENNReal.ofReal B ∧ eLpNorm d.2 ⊤ ν ≤ ENNReal.ofReal B := by
  let S := normG (μ.withDensityᵥ d.1)+normK (ν.withDensityᵥ d.2)
  have hS : S ≠ ⊤ := hd.2.2.2.2.ne
  have hBound : S ≤ ENNReal.ofReal (S.toReal+1) := by
    calc
      _ = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨by positivity,?_,?_⟩
  · exact (hG.2.2.2.2 d.1 hd.2.1).trans ((le_add_right le_rfl).trans hBound)
  · exact (hK.2.2.2.2 d.2 hd.2.2.2.1).trans ((le_add_left le_rfl).trans hBound)
/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd); [strict positivity of `a`](hyp:ha); [strict positivity of `r`](hyp:hr); [strict positivity of `ct`](hyp:hct); [nonnegativity of `B`](hyp:hB); [almost-everywhere equality of `pRaw` and `p` under `(μ₁.prod μ₂).prod μW`](hyp:hp); [almost-everywhere equality of `qRaw` and `q` under `μ₁.prod μ₂`](hyp:hq); [the bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B`](hyp:hg); [the bound `eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B`](hyp:hk); [the bound `rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ B`](hyp:hNorm); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a`, membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μ₁ μ₂ μW M model (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t)`](hyp:hpath), [The conclusion gives existence of `b` such that strict positivity of `b` and the bound `b ≤ a` and admissibility and both anchor-density distances bounded by the neighborhood radius for `μ₁ μ₂ μW M model p q r P Q pRaw qRaw ∧ ∀ (t : ℝ), |t| ≤ b → Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct P Q pRaw qRaw d b t`](goal). -/
lemma regular_domain_of_affine_admissible_path {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p pRaw : (Z₁ × Z₂) × W → ℝ) (q qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (d : RawDirection (Z₁ × Z₂) W) (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (a r ct B : ℝ) (ha : 0 < a) (hr : 0 < r) (hct : 0 < ct) (hB : 0 ≤ B)
    (hp : pRaw =ᵐ[((μ₁.prod μ₂).prod μW)] p) (hq : qRaw =ᵐ[μ₁.prod μ₂] q)
    (hg : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B) (hk : eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B)
    (hNorm : rawDirectionNorm μ₁ μ₂ μW normG normK d ≤ B)
    (hpath : ∀ t : ℝ, |t| ≤ a → Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ RegularBase μ₁ μ₂ μW M model p q r P Q pRaw qRaw ∧
      ∀ t : ℝ, |t| ≤ b → Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M model p q normG normK r ct
        P Q pRaw qRaw d b t := by
  let cap := min r ct
  let b := min a (cap/(B+1))
  have hcap : 0 < cap := lt_min hr hct
  have hden : 0 < B+1 := by linarith
  have hb : 0 < b := lt_min ha (div_pos hcap hden)
  have hba : b ≤ a := min_le_left _ _
  have hbdiv : b ≤ cap/(B+1) := min_le_right _ _
  have hprod := (le_div_iff₀ hden).mp hbdiv
  have hBudget (t : ℝ) (ht : |t| ≤ b) : |t| *B ≤ cap := by
    have hmul := mul_le_mul_of_nonneg_right ht hB
    nlinarith
  have hAd₀ := hpath 0 (by simpa using ha.le)
  have hp₀ : Definitions.affineDensity pRaw d.1 0=pRaw := by funext x; simp [Definitions.affineDensity]
  have hq₀ : Definitions.affineDensity qRaw d.2 0=qRaw := by funext x; simp [Definitions.affineDensity]
  rw [hp₀,hq₀] at hAd₀
  simp only [Case1GapComponents.signedPathLaw_time_zero] at hAd₀
  have hBase := regular_base_of_ae_presentation μ₁ μ₂ μW M model P Q p pRaw q qRaw r hAd₀ hp hq
  have hSeg : RegularSegment μ₁ μ₂ μW M model p q r P Q pRaw qRaw d b := by
    intro t ht
    let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
    let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
    have hAd := hpath t (ht.trans hba)
    have hR := represented_affine_signed ((μ₁.prod μ₂).prod μW) P R pRaw d.1 hAd₀.2.1 hd.2.1 t hAd.2.1
    have hS := represented_affine_signed (μ₁.prod μ₂) Q S qRaw d.2 hAd₀.2.2.1 hd.2.2.2.1 t hAd.2.2.1
    have hLimit := (hBudget t ht).trans (min_le_left r ct)
    exact ⟨R,S,hR,hS,hAd,
      (affine_distance_of_midpoint_ae ((μ₁.prod μ₂).prod μW) pRaw p d.1 t B hp hg).trans (ENNReal.ofReal_le_ofReal hLimit),
      (affine_distance_of_midpoint_ae (μ₁.prod μ₂) qRaw q d.2 t B hq hk).trans (ENNReal.ofReal_le_ofReal hLimit)⟩
  refine ⟨b,hb,hba,hBase,?_⟩
  intro t ht
  refine ⟨⟨hd,b,hb,hSeg⟩,hSeg,ht,?_⟩
  exact (mul_le_mul_of_nonneg_left hNorm (abs_nonneg t)).trans ((hBudget t ht).trans (min_le_right r ct))

/-- With [`f` having derivative `d` at `0`](hyp:hf); [nonvanishing of `d`](hyp:hd), [There is a strictly positive δ such that every real t with |t|<δ satisfies |d|·|t|≤|f(t)−f(−t)|](goal). -/
lemma symmetric_first_order_separation (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0) (hd : d ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → |d| *|t| ≤ |f t-f (-t)| := by
  have hf₀ : HasDerivAt f d ((0 : ℝ)-0) := by simpa only [sub_self] using hf
  have hNeg : HasDerivAt (fun t => f (-t)) (-d) 0 := by
    simpa only [zero_sub] using hf₀.comp_const_sub 0 0
  have hSym : HasDerivAt (fun t => f t-f (-t)) (2*d) 0 := by
    rw [show 2*d=d-(-d) by ring]
    exact hf.sub hNeg
  have hRem := hSym.isLittleO.bound (abs_pos.mpr hd)
  simp only [neg_zero,sub_self,sub_zero,smul_eq_mul,Real.norm_eq_abs] at hRem
  have hSep : ∀ᶠ t in 𝓝 (0 : ℝ), |d| *|t| ≤ |f t-f (-t)| := by
    filter_upwards [hRem] with t ht
    have hTriangle := abs_add_le (f t-f (-t)) (-(f t-f (-t)-t*(2*d)))
    have hsum : (f t-f (-t))+(-(f t-f (-t)-t*(2*d)))=t*(2*d) := by ring
    rw [hsum,abs_neg] at hTriangle
    have hLinear : |t*(2*d)|=2*|d| *|t| := by rw [abs_mul,abs_mul]; norm_num; ring
    rw [hLinear] at hTriangle
    linarith
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hSep
  refine ⟨δ,hδ,?_⟩
  intro t ht
  apply hBall
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
/-- Assume [`deriv f 0` differs from `0`](hyp:hd). Then [A nonzero derivative at zero gives a positive neighborhood where the symmetric difference is at least `|deriv f 0| * |t|`](goal). -/
lemma symmetric_separation_of_deriv_ne_zero (f : ℝ → ℝ) (hd : deriv f 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → |deriv f 0| *|t| ≤ |f t-f (-t)| :=
  symmetric_first_order_separation f (deriv f 0) (differentiableAt_of_deriv_ne_zero hd).hasDerivAt hd
/-- Assume [`c` is positive](hyp:hc); [`δ` is positive](hyp:hδ). Then [For all sufficiently large positive `N`, `c / sqrt N < δ`](goal). -/
lemma rootn_eventually_small (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → c/Real.sqrt (N : ℝ) < δ := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((c/δ)^2)
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNr
  have hq : 0 < c/δ := div_pos hc hδ
  have hqs : c/δ < Real.sqrt (N : ℝ) := by nlinarith [Real.sq_sqrt hNr.le]
  have hmul := (div_lt_iff₀ hδ).mp hqs
  exact (div_lt_iff₀ hs).mpr (by nlinarith)
/-- Assume [nonvanishing or inequality `deriv f 0 ≠ 0`](hyp:hd), and [positivity `0 < c`](hyp:hc). Then [For all sufficiently large positive N, the two-sided target gap at c/√N is at least |f′(0)|c/√N](goal).

The conclusion in notation is `∃ N₀, ∀ N ≥ N₀, 0 < N → |deriv f 0| * c / √↑N ≤ |f (c / √↑N) - f (-c / √↑N)|`. -/
lemma rootn_target_separation (f : ℝ → ℝ) (hd : deriv f 0 ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      |deriv f 0| *c/Real.sqrt (N : ℝ) ≤ |f (c/Real.sqrt (N : ℝ))-f (-c/Real.sqrt (N : ℝ))| := by
  obtain ⟨δ,hδ,hSep⟩ := symmetric_separation_of_deriv_ne_zero f hd
  obtain ⟨N₀,hSmall⟩ := rootn_eventually_small c δ hc hδ
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have ht : 0 < c/Real.sqrt (N : ℝ) := div_pos hc hs
  have hh := hSep (c/Real.sqrt (N : ℝ)) (by rw [abs_of_pos ht]; exact hSmall N hNN hN)
  simpa only [abs_of_pos ht,mul_div_assoc,neg_div] using hh

/-- Assume [strong measurability expressed by `AEStronglyMeasurable g₀ (P : Measure X)`](hyp:hg₀), and [strong measurability expressed by `AEStronglyMeasurable g₁ (P : Measure X)`](hyp:hg₁), and [strong measurability expressed by `AEStronglyMeasurable a₀ (P : Measure X)`](hyp:ha₀), and [strong measurability expressed by `AEStronglyMeasurable a₁ (P : Measure X)`](hyp:ha₁), and [strong measurability expressed by `AEStronglyMeasurable Dg (P : Measure X)`](hyp:hDg), and [strong measurability expressed by `AEStronglyMeasurable Da (P : Measure X)`](hyp:hDa), and [nonnegativity `0 ≤ L₁`](hyp:hL₁), and [nonnegativity `0 ≤ L₂`](hyp:hL₂), and [nonnegativity `0 ≤ n`](hyp:hn), and [the quantitative bound `eLpNorm Dg ⊤ (P : Measure X)+eLpNorm Da ⊤ (P : Measure X) ≤ ENNReal.ofReal (L₁*n)`](hyp:hD), and [the quantitative bound `eLpNorm (fun x => g₁ x-g₀ x-t*Dg x) 2 (P : Measure X)+ eLpNorm (fun x => a₁ x-a₀ x-t*Da x) 2 (P : Measure X) ≤ ENNReal.ofReal (L₂*t^2*n^2)`](hyp:hRem). Then [Each of the two finite nuisance step errors is at most the displayed common first-order-plus-quadratic bound](goal).

The conclusion in notation is `eLpNorm (fun x => g₁ x - g₀ x) 2 ↑P ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2) ∧ eLpNorm (fun x => a₁ x - a₀ x) 2 ↑P ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2)`. -/
lemma paired_finite_step_error {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure X) (g₀ g₁ a₀ a₁ Dg Da : X → ℝ)
    (hg₀ : AEStronglyMeasurable g₀ (P : Measure X)) (hg₁ : AEStronglyMeasurable g₁ (P : Measure X))
    (ha₀ : AEStronglyMeasurable a₀ (P : Measure X)) (ha₁ : AEStronglyMeasurable a₁ (P : Measure X))
    (hDg : AEStronglyMeasurable Dg (P : Measure X)) (hDa : AEStronglyMeasurable Da (P : Measure X))
    (t L₁ L₂ n : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hn : 0 ≤ n)
    (hD : eLpNorm Dg ⊤ (P : Measure X)+eLpNorm Da ⊤ (P : Measure X) ≤ ENNReal.ofReal (L₁*n))
    (hRem : eLpNorm (fun x => g₁ x-g₀ x-t*Dg x) 2 (P : Measure X)+
      eLpNorm (fun x => a₁ x-a₀ x-t*Da x) 2 (P : Measure X) ≤ ENNReal.ofReal (L₂*t^2*n^2)) :
    eLpNorm (fun x => g₁ x-g₀ x) 2 (P : Measure X) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) ∧
    eLpNorm (fun x => a₁ x-a₀ x) 2 (P : Measure X) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) := by
  have hDG := (le_add_right le_rfl).trans hD
  have hDA := (le_add_left le_rfl).trans hD
  have hRG := (le_add_right le_rfl).trans hRem
  have hRA := (le_add_left le_rfl).trans hRem
  constructor
  · simpa only [add_comm,mul_comm,mul_left_comm,mul_assoc] using Case1FeasibilityComponents.one_step_error P g₀ g₁ Dg
      hg₀ hg₁ hDg t (L₁*n) (L₂*t^2*n^2) (mul_nonneg hL₁ hn) (by positivity) hDG hRG
  · simpa only [add_comm,mul_comm,mul_left_comm,mul_assoc] using Case1FeasibilityComponents.one_step_error P a₀ a₁ Da
      ha₀ ha₁ hDa t (L₁*n) (L₂*t^2*n^2) (mul_nonneg hL₁ hn) (by positivity) hDA hRA
/-- Assume [`|t|` is at most `1`](hyp:ht); [`L₂` is nonnegative](hyp:hL₂). Then [The quadratic step bound is dominated by `(L₁ * n + L₂ * n ^ 2) * |t|`](goal). -/
lemma finite_step_linear_bound (t L₁ L₂ n : ℝ) (ht : |t| ≤ 1) (hL₂ : 0 ≤ L₂) :
    L₁*n*|t|+L₂*t^2*n^2 ≤ (L₁*n+L₂*n^2)*|t| := by
  have hsq : t^2 ≤ |t| := by nlinarith [sq_abs t,abs_nonneg t]
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hL₂ (sq_nonneg n))
  nlinarith
/-- Assume [the literal signed affine path remains a regular base throughout the stated time interval (`RegularSegment μ₁ μ₂ μW M model p q r P Q pRaw qRaw d b`)](hyp:hSeg); [`|t|` is at most `b`](hyp:ht). Then [The signed-path laws with their literal affine densities form a regular base at the specified time](goal). -/
lemma regular_segment_actual_base {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p pRaw : (Z₁ × Z₂) × W → ℝ) (q qRaw : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (r b t : ℝ)
    (hSeg : RegularSegment μ₁ μ₂ μW M model p q r P Q pRaw qRaw d b) (ht : |t| ≤ b) :
    RegularBase μ₁ μ₂ μW M model p q r
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) := by
  obtain ⟨R,S,hR,hS,hBase⟩ := hSeg t ht
  have hP := signedPathLaw_realizes P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t ⟨R,hR⟩
  have hQ := signedPathLaw_realizes Q ((μ₁.prod μ₂).withDensityᵥ d.2) t ⟨S,hS⟩
  have heqP : signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t=R :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hP.trans hR.symm)
  have heqQ : signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t=S :=
    Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQ.trans hS.symm)
  rw [heqP,heqQ]
  exact hBase
/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [nonnegativity `0 ≤ L₁`](hyp:hL₁), and [nonnegativity `0 ≤ L₂`](hyp:hL₂), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner), and [admissibility and both essential density distances lying within the anchor cap (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase), and [a finite locally feasible direction, a regular segment containing the given time, and the path-size cap on absolute time times direction size (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor). Then [Each actual regression and auxiliary L2 step error under the base training marginal is at most L₁ n|t|+L₂t²n², where n is the raw direction norm](goal).

The conclusion in notation is `have n := rawDirectionNorm μ₁ μ₂ μW normG normK d; eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z - rawGamma valueγ pRaw qRaw z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2) ∧ eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z - rawAlpha valueα pRaw qRaw z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2)`. -/
lemma actual_nuisance_step_error {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂) :
    let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
    eLpNorm (fun z => rawGamma valueγ (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawGamma valueγ pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) ∧
    eLpNorm (fun z => rawAlpha valueα (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) z-
      rawAlpha valueα pRaw qRaw z) 2 (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal (L₁*n*|t|+L₂*t^2*n^2) := by
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hOwn₀ := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner P Q pRaw qRaw hBase.1
  have hOwn₁ := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t) (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
    (Definitions.affineDensity pRaw d.1 t) (Definitions.affineDensity qRaw d.2 t) hAt.1
  have hRepMarg := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P pRaw hBase.1.2.1
  have hACBase : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    rw [← hRepMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hDg : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) pRaw qRaw d)).aestronglyMeasurable
  have hDa : AEStronglyMeasurable (l2First (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d) (trainingMarginal P : Measure (Z₁ × Z₂)) :=
    (Lp.stronglyMeasurable (nuisanceFirst (μ₁.prod μ₂) (rawAlpha valueα) pRaw qRaw d)).aestronglyMeasurable
  exact paired_finite_step_error (trainingMarginal P) _ _ _ _ _ _
    (hOwn₀.2.2.1.mono_ac hACBase) (hOwn₁.2.2.1.mono_ac hACBase)
    (hOwn₀.2.2.2.1.mono_ac hACBase) (hOwn₁.2.2.2.1.mono_ac hACBase) hDg hDa
    t L₁ L₂ (rawDirectionNorm μ₁ μ₂ μW normG normK d) hL₁ hL₂ ENNReal.toReal_nonneg
    ((hBounds P Q pRaw qRaw hBase).1 d hDom.1) (hTaylor P Q pRaw qRaw hBase d b t hDom)
/-- Assume [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pBase qBase`)](hyp:hBase); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) R S pCand qCand`)](hyp:hCand); [the numerical bounds `↑R ≤ 2 • ↑P`](hyp:hTrain); [the nonnegative real parameter `εγ`](hyp:εγ,εα); [the numerical bounds `eLpNorm (fun z => rawGamma valueγ pCand qCand z - rawGamma valueγ pBase qBase z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal Cg`](hyp:hγ); [the numerical bounds `eLpNorm (fun z => rawAlpha valueα pCand qCand z - rawAlpha valueα pBase qBase z) 2 ↑(trainingMarginal P) ≤ ENNReal.ofReal Ca`](hyp:hα); [the numerical bounds `2 * Cg ≤ ↑εγ`](hyp:hBudgetγ); [the numerical bounds `2 * Ca ≤ ↑εα`](hyp:hBudgetα). Then [The actual endpoint pair belongs to the fitted uncertainty class at the two given radii after transferring its stepwise nuisance error bounds](goal).

In notation: `(R, S) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling) (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V)) (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα`. -/
lemma fitted_member_of_transferred_step_errors {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P R : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q S : ProbabilityMeasure (Z₁ × Z₂))
    (pBase pCand : (Z₁ × Z₂) × W → ℝ) (qBase qCand : Z₁ × Z₂ → ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q pBase qBase)
    (hCand : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) R S pCand qCand)
    (hTrain : (R : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (P : Measure ((Z₁ × Z₂) × W)))
    (Cg Ca : ℝ) (εγ εα : ℝ≥0)
    (hγ : eLpNorm (fun z => rawGamma valueγ pCand qCand z-rawGamma valueγ pBase qBase z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal Cg)
    (hα : eLpNorm (fun z => rawAlpha valueα pCand qCand z-rawAlpha valueα pBase qBase z) 2
      (trainingMarginal P : Measure (Z₁ × Z₂)) ≤ ENNReal.ofReal Ca)
    (hBudgetγ : 2*Cg ≤ (εγ : ℝ)) (hBudgetα : 2*Ca ≤ (εα : ℝ)) :
    (R,S) ∈ fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
      (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
      (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  have hOwn₀ := Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner P Q pBase qBase hBase
  have hMarg := Case1FeasibilityComponents.training_marginal_domination P R hTrain
  have hRep := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW R pCand hCand.2.1
  have hAC : (trainingMarginal R : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    rw [← hRep.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hGe := Case1FeasibilityComponents.l2_transfer_twice _ _ hMarg _ Cg hγ
  have hAe := Case1FeasibilityComponents.l2_transfer_twice _ _ hMarg _ Ca hα
  have hEqG : (fun z => Definitions.selectedGamma valueγ (p P) z-rawGamma valueγ pCand qCand z) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
      -(fun z => rawGamma valueγ pCand qCand z-rawGamma valueγ pBase qBase z) := by
    filter_upwards [hOwn₀.2.2.2.2.1.filter_mono hAC.ae_le] with z hz
    change Definitions.selectedGamma valueγ (p P) z-Definitions.selectedGamma valueγ pCand z=
      -(Definitions.selectedGamma valueγ pCand z-Definitions.selectedGamma valueγ pBase z)
    rw [← hz]
    ring
  have hEqA : (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-rawAlpha valueα pCand qCand z) =ᵐ[(trainingMarginal R : Measure (Z₁ × Z₂))]
      -(fun z => rawAlpha valueα pCand qCand z-rawAlpha valueα pBase qBase z) := by
    filter_upwards [hOwn₀.2.2.2.2.2.filter_mono hAC.ae_le] with z hz
    change Definitions.selectedAlpha valueα (p P) (q Q) z-Definitions.selectedAlpha valueα pCand qCand z=
      -(Definitions.selectedAlpha valueα pCand qCand z-Definitions.selectedAlpha valueα pBase qBase z)
    rw [← hz]
    ring
  have hGfinal : eLpNorm (fun z => Definitions.selectedGamma valueγ (p P) z-Definitions.selectedGamma valueγ pCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞) := by
    change eLpNorm (fun z => Definitions.selectedGamma valueγ (p P) z-rawGamma valueγ pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εγ : ℝ≥0∞)
    rw [eLpNorm_congr_ae hEqG,eLpNorm_neg]
    exact hGe.trans (by simpa using ENNReal.ofReal_le_ofReal hBudgetγ)
  have hAfinal : eLpNorm (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-Definitions.selectedAlpha valueα pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞) := by
    change eLpNorm (fun z => Definitions.selectedAlpha valueα (p P) (q Q) z-rawAlpha valueα pCand qCand z) 2
      (trainingMarginal R : Measure (Z₁ × Z₂)) ≤ (εα : ℝ≥0∞)
    rw [eLpNorm_congr_ae hEqA,eLpNorm_neg]
    exact hAe.trans (by simpa using ENNReal.ofReal_le_ofReal hBudgetα)
  exact Case1FeasibilityComponents.fitted_membership_of_raw_errors μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα hOwner
    R S pCand qCand hCand _ _ hOwn₀.1 hOwn₀.2.1 εγ εα hAC hGfinal hAfinal
/-- Assume [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`L₁` is nonnegative](hyp:hL₁); [`L₂` is nonnegative](hyp:hL₂); [`b₀` is positive](hyp:hb₀); [every admissible presentation gives selected global and slice L2 versions of the fixed classes, and statistically selected admissible nuisance functions are measurable (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:hOwner); [the base presentation is admissible and both density distances obey the stated neighborhood cap (`RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw`)](hyp:hBase); [the direction is local, the stated segment is regular, absolute time lies within its segment cap, and absolute time times raw direction size is within the common path cap (`Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r ct P Q pRaw qRaw d b t`)](hyp:hDom); [the sums of nuisance first- and second-derivative essential suprema under the anchor marginal are bounded by the stated constants times the corresponding direction sizes (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r valueγ valueα L₁ L₂`)](hyp:hBounds); [the sum of the two nuisance L2 Taylor remainders under the anchor marginal is bounded by the stated second-order constant times squared time and squared direction size on feasible paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q) normG normK r ct valueγ valueα L₂`)](hyp:hTaylor); [for almost every `x ∂(μ₁.prod μ₂).prod μW`, `b₀` is at most `pRaw x`](hyp:hpLower); [`eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW)` is at most `ENNReal.ofReal B`](hyp:hgBound); [`|t| * B` is at most `b₀`](hyp:hSmall); [the nonnegative radiuss `εγ εα`](hyp:εγ,εα); [`2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)` is at most `(εγ : ℝ)`](hyp:hBudgetγ); [`2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2)` is at most `(εα : ℝ)`](hyp:hBudgetα). Then [At the stated sufficiently small feasible step, the actual signed-path law pair belongs to the fitted uncertainty class](goal). -/
lemma actual_candidate_fitted_of_small_step {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (pRaw : (Z₁ × Z₂) × W → ℝ) (qRaw : Z₁ × Z₂ → ℝ)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (r ct L₁ L₂ b t b₀ B : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hb₀ : 0 < b₀) (d : RawDirection (Z₁ × Z₂) W)
    (hOwner : Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q)
    (hBase : RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q pRaw qRaw)
    (hDom : Assumptions.RegularityFeasiblePathDomain μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r ct P Q pRaw qRaw d b t)
    (hBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r valueγ valueα L₁ L₂)
    (hTaylor : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P (p P) (q Q)
      normG normK r ct valueγ valueα L₂)
    (hpLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ pRaw x)
    (hgBound : eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B) (hSmall : |t| * B ≤ b₀)
    (εγ εα : ℝ≥0)
    (hBudgetγ : 2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εγ : ℝ))
    (hBudgetα : 2*(L₁*(rawDirectionNorm μ₁ μ₂ μW normG normK d)*|t|+L₂*t^2*(rawDirectionNorm μ₁ μ₂ μW normG normK d)^2) ≤ (εα : ℝ)) :
    (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t,signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t) ∈
      fittedUncertaintyClass (feasibleModel μ₁ μ₂ μW M p q coupling)
        (fun U => Definitions.selectedGamma valueγ (p U)) (fun U V => Definitions.selectedAlpha valueα (p U) (q V))
        (Definitions.selectedGamma valueγ (p P)) (Definitions.selectedAlpha valueα (p P) (q Q)) εγ εα := by
  let R := signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t
  let S := signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t
  let pCand := Definitions.affineDensity pRaw d.1 t
  let qCand := Definitions.affineDensity qRaw d.2 t
  have hAt := regular_segment_actual_base μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
    (p P) pRaw (q Q) qRaw d r b t hDom.2.1 hDom.2.2.1
  have hError := actual_nuisance_step_error μ₁ μ₂ μW M p q coupling P Q pRaw qRaw normG normK γClass αClass Γγ Γα valueγ valueα
    r ct L₁ L₂ b t hL₁ hL₂ d hOwner hBase hDom hBounds hTaylor
  have hDiff : densityDistance ((μ₁.prod μ₂).prod μW) pCand pRaw ≤ ENNReal.ofReal b₀ :=
    (ParametricPathComponents.affine_distance_of_midpoint_ae ((μ₁.prod μ₂).prod μW) pRaw pRaw d.1 t B Filter.EventuallyEq.rfl hgBound).trans
      (ENNReal.ofReal_le_ofReal hSmall)
  have hTrain := Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) P R pRaw pCand hBase.1.2.1 hAt.1.2.1 b₀ hb₀ hpLower hDiff
  exact fitted_member_of_transferred_step_errors μ₁ μ₂ μW M p q coupling P R Q S pRaw pCand qRaw qCand γClass αClass Γγ Γα valueγ valueα hOwner
    hBase.1 hAt.1 hTrain _ _ εγ εα hError.1 hError.2 hBudgetγ hBudgetα
/-- Assume [positivity of `N`](hyp:hN); [nonnegativity of `L₁`](hyp:hL₁); [nonnegativity of `L₂`](hyp:hL₂); [nonnegativity of `n`](hyp:hn); [positivity of `c`](hyp:hc); [the numerical bounds `c ≤ 1`](hyp:hc1); [the numerical bounds `c ≤ cmin / (4 * (L₁ * n + L₂ * n ^ 2 + 1))`](hyp:hcap); [the equality `|t| = c / √↑N`](hyp:ht). Then [The calibrated parametric step fits within the common root-sample-size nuisance accuracy budget](goal).

In notation: `2 * (L₁ * n * |t| + L₂ * t ^ 2 * n ^ 2) ≤ cmin / √↑N`. -/
lemma rootn_numeric_accuracy_budget (N : ℕ) (hN : 0 < N) (L₁ L₂ n c cmin t : ℝ)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hn : 0 ≤ n) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcap : c ≤ cmin/(4*(L₁*n+L₂*n^2+1))) (ht : |t|=c/Real.sqrt (N : ℝ)) :
    2*(L₁*n*|t|+L₂*t^2*n^2) ≤ cmin/Real.sqrt (N : ℝ) := by
  let A := L₁*n+L₂*n^2
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hL₁ hn) (mul_nonneg hL₂ (sq_nonneg n))
  have hden : 0 < 4*(A+1) := by positivity
  have hprod := (le_div_iff₀ hden).mp hcap
  have hcoef : 2*A*c ≤ cmin := by nlinarith [mul_nonneg hA hc.le]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := by nlinarith [Real.sq_sqrt hNr.le,Real.sqrt_nonneg (N : ℝ)]
  have ht1 : |t| ≤ 1 := by rw [ht]; exact (div_le_self hc.le hs1).trans hc1
  have hStep := finite_step_linear_bound t L₁ L₂ n ht1 hL₂
  calc
    _ ≤ 2*(A*|t|) := mul_le_mul_of_nonneg_left hStep (by norm_num)
    _ = (2*A*c)/Real.sqrt (N : ℝ) := by rw [ht]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hcoef hs.le
/-- Assume [`B` is nonnegative](hyp:hB); [for almost every `x ∂μ`, `b₀` is at most `p x`](hyp:hp); [`eLpNorm g ⊤ μ` is at most `ENNReal.ofReal B`](hyp:hg); [`|t| * B` is at most `b₀/2`](hyp:hSmall). Then [Both signed shifts have density at least `b₀ / 2` almost everywhere](goal). -/
lemma positive_two_sided_shift {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p g : X → ℝ) (b₀ B t : ℝ) (hB : 0 ≤ B)
    (hp : ∀ᵐ x ∂μ, b₀ ≤ p x) (hg : eLpNorm g ⊤ μ ≤ ENNReal.ofReal B) (hSmall : |t| * B ≤ b₀/2) :
    ∀ᵐ x ∂μ, b₀/2 ≤ p x+t*g x ∧ b₀/2 ≤ p x-t*g x := by
  have hAbs := Case1FeasibilityComponents.ae_abs_of_top_bound μ g B hB hg
  filter_upwards [hp,hAbs] with x hp hg
  have htg : |t*g x| ≤ b₀/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hg (abs_nonneg t)).trans hSmall
  constructor <;> linarith [le_abs_self (t*g x),neg_abs_le (t*g x)]

/-- With [strict positivity of `N`](hyp:hN); [the strict bound `1 / 2 < ξ` and the strict bound `ξ < 1`](hyp:hξ); [membership of `(P, Q)` in `classOfLaws`](hyp:hPQ); [membership of `(R, S)` in `classOfLaws`](hyp:hRS); [the bound `χ P Q + 2 * s ≤ χ R S`](hyp:hSep); [the bound `Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) (jointSampleLaw R S N) ≤ (2 * ξ - 1) ^ 2 / 4`](hyp:hH), [The bound `ENNReal.ofReal s ≤ Definitions.CsMinimaxRisk χ N hN ξ ⋯ classOfLaws` holds](goal). -/
lemma cs_risk_ge_of_ordered_pair {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 1/2 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P R : ProbabilityMeasure (Z × W)) (Q S : ProbabilityMeasure Z)
    (hPQ : (P,Q) ∈ classOfLaws) (hRS : (R,S) ∈ classOfLaws) (s : ℝ)
    (hSep : χ P Q+2*s ≤ χ R S)
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) (jointSampleLaw R S N) ≤ (2*ξ-1)^2/4) :
    ENNReal.ofReal s ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ classOfLaws := by
  classical
  let : MeasurableSpace classOfLaws := ⊤
  let θ₀ : classOfLaws := ⟨(P,Q),hPQ⟩
  let θ₁ : classOfLaws := ⟨(R,S),hRS⟩
  let K : Kernel classOfLaws (JointSample Z W N) :=
    ⟨fun θ => jointSampleLaw θ.val.1 θ.val.2 N,by exact fun _ _ => trivial⟩
  let F : classOfLaws → ℝ := fun θ => χ θ.val.1 θ.val.2
  let π : Measure classOfLaws := Measure.dirac θ₁
  have : IsProbabilityMeasure π := by dsimp only [π]; infer_instance
  have hK : ∀ θ, IsProbabilityMeasure (K θ) := by
    intro θ
    change IsProbabilityMeasure (jointSampleLaw θ.val.1 θ.val.2 N)
    unfold jointSampleLaw
    infer_instance
  have hG : MeasurableSet {θ | χ P Q+2*s ≤ F θ} := trivial
  have hMass : π {θ | χ P Q+2*s ≤ F θ}=1 := by
    apply Measure.dirac_apply_of_mem
    exact hSep
  have hMix : π.bind K=jointSampleLaw R S N := by
    exact Measure.dirac_bind K.measurable θ₁
  have hBudget : (2*ξ-1)^2/4 < 2 := (RateArithmeticComponents.testing_budget_range ξ hξ).2.trans (by norm_num)
  have hTest := TestingComponents.point_null_minimax_error_ge K hK F π θ₀ (χ P Q) s ((2*ξ-1)^2/4)
    le_rfl hG hMass (by rw [hMix]; exact hH) hBudget
  apply csMinimaxRisk_ge_of_testing_bound χ N hN ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ classOfLaws s
    ((1-Real.sqrt (((2*ξ-1)^2/4)*(1-((2*ξ-1)^2/4)/4)))/2)
    (RateArithmeticComponents.testing_slack_strict ξ hξ.1)
  exact hTest
/-- Assume [`N` is positive](hyp:hN); [`1/2` is strictly less than `ξ` and `ξ` is strictly less than `1`](hyp:hξ); [`(P,Q)` belongs to `classOfLaws`](hyp:hPQ); [`(R,S)` belongs to `classOfLaws`](hyp:hRS); [`2*s` is at most `|χ R S-χ P Q|`](hyp:hSep); [`Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) (jointSampleLaw R S N)` is at most `(2*ξ-1)^2/4`](hyp:hH). Then [The two-point testing conditions give minimax quantile risk at least `ENNReal.ofReal s`](goal). -/
lemma cs_risk_ge_of_two_points {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 1/2 < ξ ∧ ξ < 1)
    (classOfLaws : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P R : ProbabilityMeasure (Z × W)) (Q S : ProbabilityMeasure Z)
    (hPQ : (P,Q) ∈ classOfLaws) (hRS : (R,S) ∈ classOfLaws) (s : ℝ)
    (hSep : 2*s ≤ |χ R S-χ P Q|)
    (hH : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) (jointSampleLaw R S N) ≤ (2*ξ-1)^2/4) :
    ENNReal.ofReal s ≤ Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ classOfLaws := by
  rcases le_total (χ P Q) (χ R S) with horder|horder
  · rw [abs_of_nonneg (sub_nonneg.mpr horder)] at hSep
    exact cs_risk_ge_of_ordered_pair χ N hN ξ hξ classOfLaws P R Q S hPQ hRS s (by linarith) hH
  · rw [abs_of_nonpos (sub_nonpos.mpr horder)] at hSep
    have hSym : Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw R S N) (jointSampleLaw P Q N)=
        Causalean.Stat.Minimax.hellingerSqMeasure (jointSampleLaw P Q N) (jointSampleLaw R S N) := by
      unfold Causalean.Stat.Minimax.hellingerSqMeasure Causalean.Stat.hellingerSqDensity
      rw [add_comm (jointSampleLaw R S N) (jointSampleLaw P Q N)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun _ => by ring)
    exact cs_risk_ge_of_ordered_pair χ N hN ξ hξ classOfLaws R P S Q hRS hPQ s (by linarith) (by rw [hSym]; exact hH)

end Papers.GeneralFunctional.ParametricPathComponents
