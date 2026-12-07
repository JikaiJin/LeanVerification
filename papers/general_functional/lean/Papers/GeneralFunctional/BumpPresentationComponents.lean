module
public import Papers.GeneralFunctional.BumpPathComponents
public import Papers.GeneralFunctional.ParametricPathComponents

/-! Compatible density presentations for original and modulated law paths. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpPresentationComponents.Chord

/-- Assume [positivity `0 < a`](hyp:ha), and [the quantified bounds and implications `∀ z, |s * ψ z| ≤ a`](hyp:ht), and [convexity expressed by `Convex ℝ M`](hyp:hM), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus pplus qplus`)](hyp:hplus), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus pminus qminus`)](hyp:hminus), and [membership or inclusion `(P,Q) ∈ model`](hyp:hmem), and [the density representation `RepresentsDensity ((μ₁.prod μ₂).prod μW) P (Definitions.affineDensity (fun x => (pplus x+pminus x)/2) (fun x => ψ x.1.1 * ((pplus x-pminus x)/(2*a))) s)`](hyp:hP), and [the density representation `RepresentsDensity (μ₁.prod μ₂) Q (Definitions.affineDensity (fun x => (qplus x+qminus x)/2) (fun x => ψ x.1 * ((qplus x-qminus x)/(2*a))) s)`](hyp:hQ). Then [A coordinate-dependent time stays within the same convex chord on the common endpoint full-measure set](goal).

The conclusion in notation is `Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (Definitions.affineDensity (fun x => (pplus x + pminus x) / 2) (fun x => ψ x.1.1 * ((pplus x - pminus x) / (2 * a))) s) (Definitions.affineDensity (fun x => (qplus x + qminus x) / 2) (fun x => ψ x.1 * ((qplus x - qminus x) / (2 * a))) s)`. -/
lemma modulated_chord_admissible {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P Pplus Pminus : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q Qplus Qminus : ProbabilityMeasure (Z₁ × Z₂))
    (pplus pminus : (Z₁ × Z₂) × W → ℝ) (qplus qminus : Z₁ × Z₂ → ℝ)
    (ψ : Z₁ → ℝ) (a s : ℝ) (ha : 0 < a) (ht : ∀ z, |s * ψ z| ≤ a)
    (hM : Convex ℝ M)
    (hplus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus pplus qplus)
    (hminus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus pminus qminus)
    (hmem : (P,Q) ∈ model)
    (hP : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.affineDensity (fun x => (pplus x+pminus x)/2)
        (fun x => ψ x.1.1 * ((pplus x-pminus x)/(2*a))) s))
    (hQ : RepresentsDensity (μ₁.prod μ₂) Q
      (Definitions.affineDensity (fun x => (qplus x+qminus x)/2)
        (fun x => ψ x.1 * ((qplus x-qminus x)/(2*a))) s)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.affineDensity (fun x => (pplus x+pminus x)/2)
        (fun x => ψ x.1.1 * ((pplus x-pminus x)/(2*a))) s)
      (Definitions.affineDensity (fun x => (qplus x+qminus x)/2)
        (fun x => ψ x.1 * ((qplus x-qminus x)/(2*a))) s) := by
  refine ⟨hmem,hP,hQ,?_⟩
  filter_upwards [hplus.2.2.2,hminus.2.2.2] with z hp hm
  have eqP : (fun zw : Z₂ × W => Definitions.affineDensity
      (fun x => (pplus x+pminus x)/2)
      (fun x => ψ x.1.1 * ((pplus x-pminus x)/(2*a))) s ((z,zw.1),zw.2)) =
      Definitions.affineDensity
        (fun zw : Z₂ × W => (pplus ((z,zw.1),zw.2)+pminus ((z,zw.1),zw.2))/2)
        (fun zw : Z₂ × W => (pplus ((z,zw.1),zw.2)-pminus ((z,zw.1),zw.2))/(2*a)) (s*ψ z) := by
    funext zw
    dsimp only [Definitions.affineDensity]
    ring
  have eqQ : (fun v : Z₂ => Definitions.affineDensity
      (fun x => (qplus x+qminus x)/2)
      (fun x => ψ x.1 * ((qplus x-qminus x)/(2*a))) s (z,v)) =
      Definitions.affineDensity
        (fun v : Z₂ => (qplus (z,v)+qminus (z,v))/2)
        (fun v : Z₂ => (qplus (z,v)-qminus (z,v))/(2*a)) (s*ψ z) := by
    funext v
    dsimp only [Definitions.affineDensity]
    ring
  dsimp only [Definitions.ConditionalDensitySlices]
  rw [eqP,eqQ]
  exact ⟨ParametricPathComponents.convex_raw_chord M hM
    (fun zw => pplus ((z,zw.1),zw.2)) (fun zw => pminus ((z,zw.1),zw.2)) hp.1 hm.1 a (s*ψ z) ha (ht z),
    ParametricPathComponents.chord_integrable (μ₂.prod μW) _ _ hp.2.1 hm.2.1 a (s*ψ z),
    ParametricPathComponents.chord_integrable μ₂ _ _ hp.2.2 hm.2.2 a (s*ψ z)⟩

/-- Assume [for every `z`, `|ψ z|` is at most `C`](hyp:hBound); [`|s| * C` is at most `a`](hyp:hs). Then [The original uniform multiplier budget supplies the variable-time chord bound, including zero multipliers and negative times](goal). -/
lemma variable_time_bound {Z₁ : Type*} (ψ : Z₁ → ℝ) (C a s : ℝ)
    (hBound : ∀ z, |ψ z| ≤ C) (hs : |s| * C ≤ a) :
    ∀ z, |s * ψ z| ≤ a := by
  intro z
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hBound z) (abs_nonneg s)).trans hs

/-- With [almost-everywhere equality of `p'` and `p` under `μ`](hyp:hp); [almost-everywhere equality of `g'` and `g` under `μ`](hyp:hg), [One fixed common full-measure set transfers every modulated affine density to its compatible version](goal). -/
lemma affine_modulated_congr_ae {X Z : Type*} [MeasurableSpace X]
    (μ : Measure X) (projection : X → Z) (ψ : Z → ℝ) (p p' g g' : X → ℝ)
    (hp : p' =ᵐ[μ] p) (hg : g' =ᵐ[μ] g) (s : ℝ) :
    Definitions.affineDensity p' (fun x => ψ (projection x) * g' x) s =ᵐ[μ]
      Definitions.affineDensity p (fun x => ψ (projection x) * g x) s := by
  filter_upwards [hp,hg] with x hx hy
  simp only [Definitions.affineDensity,hx,hy]

/-- Assume [`projection` is measurable](hyp:hProjection); [`ψ` is measurable](hyp:hψ); [`p` is measurable](hyp:hp); [`g` is measurable](hyp:hg). Then [The raw affine density with a pulled-back covariate modulation is measurable](goal). -/
lemma affine_modulated_measurable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (projection : X → Z) (hProjection : Measurable projection) (ψ : Z → ℝ)
    (hψ : Measurable ψ) (p g : X → ℝ) (hp : Measurable p) (hg : Measurable g) (s : ℝ) :
    Measurable (Definitions.affineDensity p (fun x => ψ (projection x) * g x) s) := by
  exact hp.add (measurable_const.mul ((hψ.comp hProjection).mul hg))

/-- Assume [measurability (`Measurable projection`)](hyp:hProjection); [measurability (`Measurable ψ`)](hyp:hψ); [measurability (`Measurable p'`)](hyp:hp'); [measurability (`Measurable g'`)](hyp:hg'); [almost-everywhere equality `p' =ᵐ[μ] p`](hyp:hp); [almost-everywhere equality `g' =ᵐ[μ] g`](hyp:hg); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ P (Definitions.affineDensity p (fun x => ψ (projection x) * g x) s)`)](hyp:hRep). Then [A density certificate for the actual modulated law transfers to the same-law compatible affine presentation](goal).

In notation: `RepresentsDensity μ P (Definitions.affineDensity p' (fun x => ψ (projection x) * g' x) s)`. -/
lemma affine_modulated_represents {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (P : ProbabilityMeasure X) (projection : X → Z)
    (hProjection : Measurable projection) (ψ : Z → ℝ) (hψ : Measurable ψ)
    (p p' g g' : X → ℝ) (hp' : Measurable p') (hg' : Measurable g')
    (hp : p' =ᵐ[μ] p) (hg : g' =ᵐ[μ] g) (s : ℝ)
    (hRep : RepresentsDensity μ P (Definitions.affineDensity p (fun x => ψ (projection x) * g x) s)) :
    RepresentsDensity μ P (Definitions.affineDensity p' (fun x => ψ (projection x) * g' x) s) := by
  exact ParametricPathComponents.represents_density_congr_ae μ P _ _ hRep
    (affine_modulated_measurable projection hProjection ψ hψ p' g' hp' hg' s)
    (affine_modulated_congr_ae μ projection ψ p p' g g' hp hg s)

/-- With [measurability of `ψ`](hyp:hψ); [strict positivity of `a`](hyp:ha); [for every `(z : Z₁)`, the bound `|s * ψ z| ≤ a`](hyp:ht); [convexity of `M` over `ℝ`](hyp:hM); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μ₁ μ₂ μW M model Pplus Qplus pplus qplus`](hyp:hplus); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μ₁ μ₂ μW M model Pminus Qminus pminus qminus`](hyp:hminus); [membership of `(P, Q)` in `model`](hyp:hmem); [almost-everywhere equality of `(fun x => (pplus x + pminus x) / 2)` and `p` under `(μ₁.prod μ₂).prod μW`](hyp:hp); [almost-everywhere equality of `(fun x => (qplus x + qminus x) / 2)` and `q` under `μ₁.prod μ₂`](hyp:hq); [almost-everywhere equality of `(fun x => (pplus x - pminus x) / (2 * a))` and `g` under `(μ₁.prod μ₂).prod μW`](hyp:hg); [almost-everywhere equality of `(fun x => (qplus x - qminus x) / (2 * a))` and `k` under `μ₁.prod μ₂`](hyp:hk); [`(Definitions.affineDensity p (fun x => ψ x.1.1 * g x) s)` representing the density of `P` relative to `((μ₁.prod μ₂).prod μW)`](hyp:hP); [`(Definitions.affineDensity q (fun x => ψ x.1 * k x) s)` representing the density of `Q` relative to `(μ₁.prod μ₂)`](hyp:hQ), [The original same-law density certificates imply admitted modulated chords; raw slice membership is proved from the two endpoint witnesses](goal). -/
lemma modulated_chord_of_original_certificates {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P Pplus Pminus : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q Qplus Qminus : ProbabilityMeasure (Z₁ × Z₂))
    (pplus pminus p g : (Z₁ × Z₂) × W → ℝ) (qplus qminus q k : Z₁ × Z₂ → ℝ)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (a s : ℝ) (ha : 0 < a)
    (ht : ∀ z, |s * ψ z| ≤ a) (hM : Convex ℝ M)
    (hplus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pplus Qplus pplus qplus)
    (hminus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Pminus Qminus pminus qminus)
    (hmem : (P,Q) ∈ model)
    (hp : (fun x => (pplus x+pminus x)/2) =ᵐ[((μ₁.prod μ₂).prod μW)] p)
    (hq : (fun x => (qplus x+qminus x)/2) =ᵐ[μ₁.prod μ₂] q)
    (hg : (fun x => (pplus x-pminus x)/(2*a)) =ᵐ[((μ₁.prod μ₂).prod μW)] g)
    (hk : (fun x => (qplus x-qminus x)/(2*a)) =ᵐ[μ₁.prod μ₂] k)
    (hP : RepresentsDensity ((μ₁.prod μ₂).prod μW) P
      (Definitions.affineDensity p (fun x => ψ x.1.1 * g x) s))
    (hQ : RepresentsDensity (μ₁.prod μ₂) Q
      (Definitions.affineDensity q (fun x => ψ x.1 * k x) s)) :
    Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q
      (Definitions.affineDensity (fun x => (pplus x+pminus x)/2)
        (fun x => ψ x.1.1 * ((pplus x-pminus x)/(2*a))) s)
      (Definitions.affineDensity (fun x => (qplus x+qminus x)/2)
        (fun x => ψ x.1 * ((qplus x-qminus x)/(2*a))) s) := by
  have hPM := affine_modulated_represents ((μ₁.prod μ₂).prod μW) P
    (fun x : (Z₁ × Z₂) × W => x.1.1) (measurable_fst.comp measurable_fst) ψ hψ
    p _ g _ ((hplus.2.1.1.add hminus.2.1.1).div_const 2)
    ((hplus.2.1.1.sub hminus.2.1.1).div_const (2*a)) hp hg s hP
  have hQM := affine_modulated_represents (μ₁.prod μ₂) Q
    (fun x : Z₁ × Z₂ => x.1) measurable_fst ψ hψ
    q _ k _ ((hplus.2.2.1.1.add hminus.2.2.1.1).div_const 2)
    ((hplus.2.2.1.1.sub hminus.2.2.1.1).div_const (2*a)) hq hk s hQ
  exact modulated_chord_admissible μ₁ μ₂ μW M model P Pplus Pminus Q Qplus Qminus
    pplus pminus qplus qminus ψ a s ha ht hM hplus hminus hmem hPM hQM

end Papers.GeneralFunctional.BumpPresentationComponents.Chord

namespace Papers.GeneralFunctional.BumpPresentationComponents.Family

/-- For [the observation reference measure `μ`](hyp:μ), [the measurable observation-to-covariate map `projection`](hyp:projection), [the signed-measure size function `norm`](hyp:norm), define [the inequality bounding the norm of each measurable covariate-modulated integrable signed density by ENNReal.ofReal C times its original norm whenever the multiplier is bounded in absolute value by C](goal).

The manuscript's standing norm-modulation inequality, kept separate from the norm's lower density bound. -/
def NormModulation {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (projection : Ω → X) (norm : SignedMeasure Ω → ℝ≥0∞) : Prop :=
  ∀ (ψ : X → ℝ) (C : ℝ), Measurable ψ → (∀ x, |ψ x| ≤ C) →
    ∀ g : Ω → ℝ, Integrable g μ →
      norm (μ.withDensityᵥ (fun o => ψ (projection o) * g o)) ≤
        ENNReal.ofReal C * norm (μ.withDensityᵥ g)

/-- With [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [multiplying an integrable signed density by any measurable projected multiplier bounded by C increasing its direction size by at most the nonnegative real embedding of C](hyp:hModG); [multiplying an integrable signed density by any measurable projected multiplier bounded by C increasing its direction size by at most the nonnegative real embedding of C](hyp:hModK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK`](hyp:hd); [`ψ` is measurable](hyp:hψ); [`C` is nonnegative](hyp:hC); [for every `z`, `|ψ z|` is at most `C`](hyp:hBound), [The modulated pair remains a finite raw direction, and its combined direction size is at most C times the original combined size](goal).

The standing norm-modulation bounds make every bounded modulation finite and give its original linear norm budget. -/
lemma finite_modulation_norm_data {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hModG : NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (ψ : Z₁ → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ z, |ψ z| ≤ C) :
    FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (modulateRaw ψ d) ∧
      rawDirectionNorm μ₁ μ₂ μW normG normK (modulateRaw ψ d) ≤
        C * rawDirectionNorm μ₁ μ₂ μW normG normK d := by
  have hG := hModG ψ C hψ hBound d.1 hd.2.1
  have hK := hModK ψ C hψ hBound d.2 hd.2.2.2.1
  have hSum : normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) +
      normK ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ≤
      ENNReal.ofReal C * (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) +
        normK ((μ₁.prod μ₂).withDensityᵥ d.2)) := by
    simpa only [modulateRaw,mul_add] using add_le_add hG hK
  have hFinite : ENNReal.ofReal C * (normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) +
      normK ((μ₁.prod μ₂).withDensityᵥ d.2)) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2.2.2.2
  refine ⟨⟨(hψ.comp (measurable_fst.comp measurable_fst)).mul hd.1,
    bounded_modulation_integrable _ d.1 (fun o => ψ o.1.1) hd.2.1
      (hψ.comp (measurable_fst.comp measurable_fst)) C (fun o => hBound o.1.1),
    (hψ.comp measurable_fst).mul hd.2.2.1,
    bounded_modulation_integrable _ d.2 (fun z => ψ z.1) hd.2.2.2.1
      (hψ.comp measurable_fst) C (fun z => hBound z.1),hSum.trans_lt hFinite⟩,?_⟩
  have hReal := ENNReal.toReal_mono hFinite.ne hSum
  simpa only [rawDirectionNorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] using hReal

/-- Assume [almost-everywhere equality `e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1`](hyp:hG), and [almost-everywhere equality `e.2 =ᵐ[μ₁.prod μ₂] d.2`](hyp:hK). Then [Almost-everywhere equivalent directions preserve modulation feasibility at the specified radius](goal).

The conclusion in notation is `ModulationAtRadius μ₁ μ₂ μW model P Q e r`. -/
lemma modulationAtRadius_congr_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2)
    (h : ModulationAtRadius μ₁ μ₂ μW model P Q d r) :
    ModulationAtRadius μ₁ μ₂ μW model P Q e r := by
  have hEqG (ψ : Z₁ → ℝ) :
      ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ e).1 =
        ((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1 :=
    WithDensityᵥEq.congr_ae (hG.mono fun o ho => by change ψ o.1.1*e.1 o=ψ o.1.1*d.1 o; rw [ho])
  have hEqK (ψ : Z₁ → ℝ) :
      (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ e).2 =
        (μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2 :=
    WithDensityᵥEq.congr_ae (hK.mono fun z hz => by change ψ z.1*e.2 z=ψ z.1*d.2 z; rw [hz])
  refine ⟨h.1,?_⟩
  intro ψ hm hb hc t ht
  have hcD : RawCentered μ₁ μ₂ μW (modulateRaw ψ d) := by
    constructor
    · rw [← hEqG ψ]
      exact hc.1
    · rw [← hEqK ψ]
      exact hc.2
  obtain ⟨R,S,hR,hS,hmem⟩ := h.2 ψ hm hb hcD t ht
  exact ⟨R,S,by simpa only [hEqG ψ] using hR,by simpa only [hEqK ψ] using hS,hmem⟩

/-- Assume [almost-everywhere equality `e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1`](hyp:hG), and [almost-everywhere equality `e.2 =ᵐ[μ₁.prod μ₂] d.2`](hyp:hK). Then [Almost-everywhere equivalent directions preserve bump-modulation closure](goal).

The conclusion in notation is `Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q e r`. -/
lemma bumpClosure_congr_ae {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d e : RawDirection (Z₁ × Z₂) W) (r : ℝ)
    (hG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1) (hK : e.2 =ᵐ[μ₁.prod μ₂] d.2)
    (h : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q d r) :
    Assumptions.BumpModulationClosure μ₁ μ₂ μW p q model P Q e r := by
  constructor
  · rw [WithDensityᵥEq.congr_ae hG,WithDensityᵥEq.congr_ae hK]
    exact h.1
  · exact ⟨modulationAtRadius_congr_ae μ₁ μ₂ μW model P Q d e r hG hK h.2.1,
      h.2.2.1.congr hG.symm, h.2.2.2.congr hK.symm⟩

/-- Assume [the signed-measure norm functional `normG` of type `SignedMeasure ((Z₁ × Z₂) × W) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (Z₁ × Z₂) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:hNormG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:hNormK); [positivity of `a`](hyp:ha); [positivity of `r`](hyp:hr); [positivity of `ct`](hyp:hct); [positivity of `C`](hyp:hC); [the quantified bounds `∀ (z : Z₁), |ψ z| ≤ C`](hyp:hBound); [convexity of the indicated set (`Convex ℝ M`)](hyp:hM); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Pplus Qplus pplus qplus`)](hyp:hplus); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Pminus Qminus pminus qminus`)](hyp:hminus); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity ((μ₁.prod μ₂).prod μW) P fun x => (pplus x + pminus x) / 2`)](hyp:hp); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (μ₁.prod μ₂) Q fun x => (qplus x + qminus x) / 2`)](hyp:hq); [almost-everywhere equality `(fun x => (pplus x + pminus x) / 2) =ᵐ[(μ₁.prod μ₂).prod μW] p P`](hyp:hpAE); [almost-everywhere equality `(fun x => (qplus x + qminus x) / 2) =ᵐ[μ₁.prod μ₂] q Q`](hyp:hqAE); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK (modulateRaw ψ (fun x => (pplus x - pminus x) / (2 * a), fun x => (qplus x - qminus x) / (2 * a)))`)](hyp:hFinite); [actual law-valued realizations of the joint and target signed perturbations (`Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (((μ₁.prod μ₂).prod μW).withDensityᵥ fun x => ψ x.1.1 * ((pplus x - pminus x) / (2 * a))) ((μ₁.prod μ₂).withDensityᵥ fun x => ψ x.1 * ((qplus x - qminus x) / (2 * a)))`)](hyp:hJoint). Then [Actual modulated laws and one common compatible chord supply a genuine local admitted direction for every bounded multiplier](goal).

In notation: `LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r P Q (fun x => (pplus x + pminus x) / 2) (fun x => (qplus x + qminus x) / 2) (modulateRaw ψ (fun x => (pplus x - pminus x) / (2 * a), fun x => (qplus x - qminus x) / (2 * a)))`. -/
lemma modulated_chord_local_direction {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (P Pplus Pminus : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (Q Qplus Qminus : ProbabilityMeasure (Z₁ × Z₂))
    (pplus pminus : (Z₁ × Z₂) × W → ℝ) (qplus qminus : Z₁ × Z₂ → ℝ)
    (a r ct : ℝ) (ha : 0 < a) (hr : 0 < r) (hct : 0 < ct)
    (ψ : Z₁ → ℝ) (C : ℝ) (hC : 0 < C) (hBound : ∀ z, |ψ z| ≤ C)
    (hM : Convex ℝ M)
    (hplus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      Pplus Qplus pplus qplus)
    (hminus : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling)
      Pminus Qminus pminus qminus)
    (hp : RepresentsDensity ((μ₁.prod μ₂).prod μW) P (fun x => (pplus x+pminus x)/2))
    (hq : RepresentsDensity (μ₁.prod μ₂) Q (fun x => (qplus x+qminus x)/2))
    (hpAE : (fun x => (pplus x+pminus x)/2) =ᵐ[((μ₁.prod μ₂).prod μW)] p P)
    (hqAE : (fun x => (qplus x+qminus x)/2) =ᵐ[μ₁.prod μ₂] q Q)
    (hFinite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK
      (modulateRaw ψ ((fun x => (pplus x-pminus x)/(2*a)),(fun x => (qplus x-qminus x)/(2*a)))))
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun x => ψ x.1.1*((pplus x-pminus x)/(2*a))))
      ((μ₁.prod μ₂).withDensityᵥ (fun x => ψ x.1*((qplus x-qminus x)/(2*a))))) :
    LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
      normG normK r P Q (fun x => (pplus x+pminus x)/2) (fun x => (qplus x+qminus x)/2)
      (modulateRaw ψ ((fun x => (pplus x-pminus x)/(2*a)),(fun x => (qplus x-qminus x)/(2*a)))) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  let p0 := fun x => (pplus x+pminus x)/2
  let q0 := fun x => (qplus x+qminus x)/2
  let d : RawDirection (Z₁ × Z₂) W :=
    ((fun x => (pplus x-pminus x)/(2*a)),(fun x => (qplus x-qminus x)/(2*a)))
  let e := modulateRaw ψ d
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ e.1
  let K := (μ₁.prod μ₂).withDensityᵥ e.2
  change LocalDirection μ₁ μ₂ μW M model (p P) (q Q) normG normK r P Q p0 q0 e
  obtain ⟨b,hb,hLaws⟩ := ParametricPathComponents.joint_path_actual_members
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model P Q G K hJoint
  let width := min b (a/C)
  have hWidth : 0 < width := lt_min hb (div_pos ha hC)
  have hAdmitted (t : ℝ) (ht : |t| ≤ width) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P G t) (signedPathLaw Q K t)
        (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t) := by
    have hLaw := hLaws t (ht.trans (min_le_left b (a/C)))
    have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling
      (signedPathLaw P G t) (signedPathLaw Q K t) hLaw.2.2
    have hP := DensityPresentationComponents.affine_density_represents ((μ₁.prod μ₂).prod μW) P
      (signedPathLaw P G t) p0 (p (signedPathLaw P G t)) e.1 hp hSel.2.1 hFinite.1 hFinite.2.1 t hLaw.1
    have hQ := DensityPresentationComponents.affine_density_represents (μ₁.prod μ₂) Q
      (signedPathLaw Q K t) q0 (q (signedPathLaw Q K t)) e.2 hq hSel.2.2.1 hFinite.2.2.1 hFinite.2.2.2.1 t hLaw.2.1
    have hTime : ∀ z, |t * ψ z| ≤ a := BumpPresentationComponents.Chord.variable_time_bound ψ C a t hBound
      ((le_div_iff₀ hC).mp (ht.trans (min_le_right b (a/C))))
    exact BumpPresentationComponents.Chord.modulated_chord_admissible μ₁ μ₂ μW M model
      (signedPathLaw P G t) Pplus Pminus (signedPathLaw Q K t) Qplus Qminus
      pplus pminus qplus qminus ψ a t ha hTime hM hplus hminus hLaw.2.2 hP hQ
  let B := rawDirectionNorm μ₁ μ₂ μW normG normK e + 1
  have hBudget := ParametricPathComponents.finite_norm_density_bound
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK hNormG hNormK e hFinite
  have hNormB : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ B := le_add_of_nonneg_right (by norm_num)
  obtain ⟨c,hc,_hcWidth,_hBase,hDomain⟩ := ParametricPathComponents.regular_domain_of_affine_admissible_path
    μ₁ μ₂ μW M model P Q (p P) p0 (q Q) q0 normG normK e hFinite
    width r ct B hWidth hr hct hBudget.1.le hpAE hqAE hBudget.2.1 hBudget.2.2 hNormB hAdmitted
  exact (hDomain 0 (by simpa using hc.le)).1

/-- Assume [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:hNormG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:hNormK), and [the direction gauge bound under bounded measurable modulation by the coordinate projection (`NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG`)](hyp:hModG), and [the direction gauge bound under bounded measurable modulation by the coordinate projection (`NormModulation (μ₁.prod μ₂) Prod.fst normK`)](hyp:hModK), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q)`)](hyp:hAnchor), and [convexity expressed by `Convex ℝ M`](hyp:hConvex), and [positivity `0 < r`](hyp:hr), and [positivity `0 < ct`](hyp:hct), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`)](hyp:hd), and [the original joint-perturbation property and feasibility under every measurable unit-bounded centered modulation on the full chosen closed radius (`Assumptions.BumpModulationClosure μ₁ μ₂ μW p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod`)](hyp:hMod). Then [There is one pair of anchor density versions and one finite direction version agreeing almost everywhere with the originals, forming a regular base and local direction, such that every bounded measurable centered covariate modulation of that same version remains a local direction at that same base](goal).

One compatible base, derived from the original feasible direction, supports all centered bounded modulations in the original regularity domain.

The conclusion in notation is `∃ p0 q0 e, p0 =ᵐ[(μ₁.prod μ₂).prod μW] p P ∧ q0 =ᵐ[μ₁.prod μ₂] q Q ∧ e.1 =ᵐ[(μ₁.prod μ₂).prod μW] d.1 ∧ e.2 =ᵐ[μ₁.prod μ₂] d.2 ∧ FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e ∧ RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q p0 q0 ∧ LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r P Q p0 q0 e ∧ ∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C → RawCentered μ₁ μ₂ μW (modulateRaw ψ e) → LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r P Q p0 q0 (modulateRaw ψ e)`. -/
lemma common_admitted_modulation_family {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ))
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hNormG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (hNormK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (hModG : NormModulation ((μ₁.prod μ₂).prod μW) (fun o => o.1.1) normG)
    (hModK : NormModulation (μ₁.prod μ₂) Prod.fst normK)
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (hConvex : Convex ℝ M) (r ct : ℝ) (hr : 0 < r) (hct : 0 < ct)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d)
    (rmod : ℝ)
    (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod) :
    ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
      p0 =ᵐ[((μ₁.prod μ₂).prod μW)] p P ∧ q0 =ᵐ[μ₁.prod μ₂] q Q ∧
      e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ e.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
      FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK e ∧
      RegularBase μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) r P Q p0 q0 ∧
      LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q) normG normK r P Q p0 q0 e ∧
      ∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
        RawCentered μ₁ μ₂ μW (modulateRaw ψ e) →
        LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p P) (q Q)
          normG normK r P Q p0 q0 (modulateRaw ψ e) := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  obtain ⟨a,ha,hpAE,hqAE,hgAE,hkAE,hPath⟩ := ParametricPathComponents.actual_convex_chord_path
    μ₁ μ₂ μW M hConvex p q coupling P Q d.1 d.2 hd.1 hd.2.2.1 hd.2.1 hd.2.2.2.1 hAnchor hMod.1
  let Pplus := signedPathLaw P G a
  let Pminus := signedPathLaw P G (-a)
  let Qplus := signedPathLaw Q K a
  let Qminus := signedPathLaw Q K (-a)
  let pp := p Pplus
  let pm := p Pminus
  let qp := q Qplus
  let qm := q Qminus
  let p0 := fun x => (pp x+pm x)/2
  let q0 := fun x => (qp x+qm x)/2
  let e : RawDirection (Z₁ × Z₂) W := ((fun x => (pp x-pm x)/(2*a)),(fun x => (qp x-qm x)/(2*a)))
  have hPlus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pplus Qplus
    (hPath a (by rw [abs_of_pos ha])).1
  have hMinus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pminus Qminus
    (hPath (-a) (by rw [abs_neg,abs_of_pos ha])).1
  have hMid : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p0 q0 := by
    have h0 := hPath 0 (by simpa using ha.le)
    change Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P G 0) (signedPathLaw Q K 0)
      (Definitions.affineDensity p0 e.1 0) (Definitions.affineDensity q0 e.2 0) at h0
    have hp0 : Definitions.affineDensity p0 e.1 0 = p0 := by funext x; simp [Definitions.affineDensity]
    have hq0 : Definitions.affineDensity q0 e.2 0 = q0 := by funext x; simp [Definitions.affineDensity]
    rw [hp0,hq0] at h0
    simpa only [Case1GapComponents.signedPathLaw_time_zero] using h0
  have hEData := ParametricPathComponents.finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    normG normK d e hd ((hPlus.2.1.1.sub hMinus.2.1.1).div_const (2*a))
    ((hPlus.2.2.1.1.sub hMinus.2.2.1.1).div_const (2*a)) hgAE hkAE
  have hCleanMod := bumpClosure_congr_ae μ₁ μ₂ μW p q model P Q d e rmod hgAE hkAE hMod
  have hCleanPath (t : ℝ) (ht : |t| ≤ a) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) t)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ e.2) t)
        (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t) := by
    rw [hEData.2.1,hEData.2.2]
    exact hPath t ht
  let B := rawDirectionNorm μ₁ μ₂ μW normG normK e+1
  have hBudget := ParametricPathComponents.finite_norm_density_bound
    ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK hNormG hNormK e hEData.1
  have hNormB : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ B := le_add_of_nonneg_right (by norm_num)
  obtain ⟨b,hb,_hba,hBase,hDomain⟩ := ParametricPathComponents.regular_domain_of_affine_admissible_path
    μ₁ μ₂ μW M model P Q (p P) p0 (q Q) q0 normG normK e hEData.1
    a r ct B ha hr hct hBudget.1.le hpAE hqAE hBudget.2.1 hBudget.2.2 hNormB hCleanPath
  refine ⟨p0,q0,e,hpAE,hqAE,hgAE,hkAE,hEData.1,hBase,(hDomain 0 (by simpa using hb.le)).1,?_⟩
  intro ψ C hψ hCenter
  have hFinite := (finite_modulation_norm_data μ₁ μ₂ μW normG normK hModG hModK e hEData.1
    ψ hψ.1 C hψ.2.1.le hψ.2.2).1
  have hJoint := (BumpPathComponents.original_path_prerequisites μ₁ μ₂ μW M p q coupling P Q
    normG normK hNormG hNormK hAnchor e rmod hEData.1 hCleanMod ψ C hψ hCenter).1
  exact modulated_chord_local_direction μ₁ μ₂ μW M p q coupling normG normK hNormG hNormK
    P Pplus Pminus Q Qplus Qminus pp pm qp qm a r ct ha hr hct ψ C hψ.2.1 hψ.2.2
    hConvex hPlus hMinus hMid.2.1 hMid.2.2.1 hpAE hqAE hFinite hJoint

end Papers.GeneralFunctional.BumpPresentationComponents.Family
namespace Papers.GeneralFunctional.BumpPresentationComponents.Full
open ParametricPathComponents

/-- Assume [the indexed family `hPath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure Ω, ∃ S : ProbabilityMeasure Δ, (R : Measure Ω).toSignedMeasure=(P : Measure Ω).toSignedMeasure+t • G ∧ (S : Measure Δ).toSignedMeasure=(Q : Measure Δ).toSignedMeasure+t • K ∧ (R,S) ∈ model`](hyp:hPath). Then [Actual signed-path realizations at a prescribed radius identify the canonical law path at that same radius](goal).

The conclusion in notation is `(↑(signedPathLaw P G t)).toSignedMeasure = (↑P).toSignedMeasure + t • G ∧ (↑(signedPathLaw Q K t)).toSignedMeasure = (↑Q).toSignedMeasure + t • K ∧ (signedPathLaw P G t, signedPathLaw Q K t) ∈ model`. -/
lemma actual_members_at_radius {Ω Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    (model : Set (ProbabilityMeasure Ω × ProbabilityMeasure Δ))
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Δ)
    (G : SignedMeasure Ω) (K : SignedMeasure Δ) (a : ℝ)
    (hPath : ∀ t : ℝ, |t| ≤ a → ∃ R : ProbabilityMeasure Ω, ∃ S : ProbabilityMeasure Δ,
      (R : Measure Ω).toSignedMeasure=(P : Measure Ω).toSignedMeasure+t • G ∧
      (S : Measure Δ).toSignedMeasure=(Q : Measure Δ).toSignedMeasure+t • K ∧ (R,S) ∈ model) :
    ∀ t : ℝ, |t| ≤ a →
      (signedPathLaw P G t : Measure Ω).toSignedMeasure=(P : Measure Ω).toSignedMeasure+t • G ∧
      (signedPathLaw Q K t : Measure Δ).toSignedMeasure=(Q : Measure Δ).toSignedMeasure+t • K ∧
      (signedPathLaw P G t,signedPathLaw Q K t) ∈ model := by
  intro t ht
  obtain ⟨R,S,hR,hS,hMember⟩ := hPath t ht
  have hP := signedPathLaw_realizes P G t ⟨R,hR⟩
  have hQ := signedPathLaw_realizes Q K t ⟨S,hS⟩
  refine ⟨hP,hQ,?_⟩
  have hEqP := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hP.trans hR.symm)
  have hEqQ := Case1FeasibilityComponents.probability_eq_of_signed _ _ (hQ.trans hS.symm)
  rw [hEqP,hEqQ]
  exact hMember

/-- Assume [`M` is convex over `ℝ`](hyp:hM); [`g` is measurable](hyp:hg); [`k` is measurable](hyp:hk); [`g` is integrable under `((μ₁.prod μ₂).prod μW)`](hyp:hgi); [`k` is integrable under `(μ₁.prod μ₂)`](hyp:hki); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q)`)](hyp:hAnchor); [`a` is positive](hyp:ha); [for every `t : ℝ`, `|t|` is at most `a` implies `(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t : Measure ((Z₁ × Z₂) × W)).toSignedMeasure` equals `(P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • (((μ₁.prod μ₂).prod μW).withDensityᵥ g)` and `(signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) t : Measure (Z₁ × Z₂)).toSignedMeasure` equals `(Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • ((μ₁.prod μ₂).withDensityᵥ k)` and `(signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t, signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) t)` belongs to `feasibleModel μ₁ μ₂ μW M p q coupling`](hyp:hData). Then [The compatible convex chord covers the prescribed full radius rather than an unspecified smaller path](goal). -/
lemma convex_chord_at_radius {Z₁ Z₂ W : Type*}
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
    (a : ℝ) (ha : 0 < a)
    (hData : ∀ t : ℝ, |t| ≤ a →
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t : Measure ((Z₁ × Z₂) × W)).toSignedMeasure =
        (P : Measure ((Z₁ × Z₂) × W)).toSignedMeasure + t • (((μ₁.prod μ₂).prod μW).withDensityᵥ g) ∧
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) t : Measure (Z₁ × Z₂)).toSignedMeasure =
        (Q : Measure (Z₁ × Z₂)).toSignedMeasure + t • ((μ₁.prod μ₂).withDensityᵥ k) ∧
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ g) t,
        signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ k) t) ∈ feasibleModel μ₁ μ₂ μW M p q coupling) :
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
  refine ⟨hpMid.1,hqMid.1,hpMid.2,hqMid.2,?_⟩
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

/-- For [the first-coordinate reference measure `μ₁`](hyp:μ₁), [the second-coordinate reference measure `μ₂`](hyp:μ₂), [the outcome reference measure `μW`](hyp:μW), [the raw conditional density slice class `M`](hyp:M), [the set of training-and-target law pairs `model`](hyp:model), [the training law `P`](hyp:P), [the target law `Q`](hyp:Q), [the raw anchor density `phat`](hyp:phat), [the raw anchor target density `qhat`](hyp:qhat), [the training-and-target raw direction pair `d`](hyp:d), [the modulation path radius `rmod`](hyp:rmod), [the compatible training base version `p0`](hyp:p0), [the compatible target base version `q0`](hyp:q0), [the compatible raw direction version `e`](hyp:e), define [compatible anchor and direction versions equal almost everywhere to the originals, realizing every original law path throughout the full radius and every centered bounded modulation throughout its inverse-bound-scaled radius](goal).

Explicit anchor and direction versions present every original law path on its full stated modulation interval. -/
def IsCompatibleBumpPresentation {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ) (e : RawDirection (Z₁ × Z₂) W) : Prop :=
    p0 =ᵐ[((μ₁.prod μ₂).prod μW)] phat ∧ q0 =ᵐ[μ₁.prod μ₂] qhat ∧
    e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] d.1 ∧ e.2 =ᵐ[μ₁.prod μ₂] d.2 ∧
    (∀ t : ℝ, |t| ≤ rmod → Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
      (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
      (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t)
      (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
    ∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s)
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s)
        (Definitions.affineDensity p0 (modulateRaw ψ e).1 s)
        (Definitions.affineDensity q0 (modulateRaw ψ e).2 s)


/-- For [the reference measure `μ₁`](hyp:μ₁), and [the reference measure `μ₂`](hyp:μ₂), and [the reference measure `μW`](hyp:μW), and [the set `M`](hyp:M), and [the set `model`](hyp:model), and [the probability law `P`](hyp:P), and [the probability law `Q`](hyp:Q), and [the function `phat` with type `(Z₁ × Z₂) × W → ℝ`](hyp:phat), and [the function `qhat` with type `Z₁ × Z₂ → ℝ`](hyp:qhat), and [the pair of raw training and target direction densities `d`](hyp:d), and [the scalar `rmod`](hyp:rmod), [Require one pair of anchor density versions and one direction version agreeing almost everywhere with the specified originals, whose literal affine densities are admissible presentations of every original signed path for |t|≤rmod and every centered modulation bounded by C for |s|≤rmod/C](goal).

One pair of anchor versions and direction versions presents every original law path on its full stated modulation interval. -/
def CompatibleBumpPresentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    IsCompatibleBumpPresentation μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e

/-- Assume [convexity of the indicated set (`Convex ℝ M`)](hyp:hM); [measurability (`Measurable d.1`)](hyp:hg); [measurability (`Measurable d.2`)](hyp:hk); [absolute integrability (`Integrable d.1 ((μ₁.prod μ₂).prod μW)`)](hyp:hgi); [absolute integrability (`Integrable d.2 (μ₁.prod μ₂)`)](hyp:hki); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q)`)](hyp:hAnchor); [feasibility of every centered bounded covariate modulation throughout its inverse-bound-scaled time window (`Assumptions.BumpModulationClosure μ₁ μ₂ μW p q (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod`)](hyp:hMod). Then [The original modulation closure and convex slice class supply compatible versions on the complete original radius](goal).

In notation: `BumpPresentationComponents.Full.CompatibleBumpPresentations μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q) d rmod`. -/
lemma full_compatible_presentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (M : Set (Z₂ × W → ℝ)) (hM : Convex ℝ M)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (d : RawDirection (Z₁ × Z₂) W)
    (hg : Measurable d.1) (hk : Measurable d.2)
    (hgi : Integrable d.1 ((μ₁.prod μ₂).prod μW)) (hki : Integrable d.2 (μ₁.prod μ₂))
    (hAnchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q))
    (rmod : ℝ) (hMod : Assumptions.BumpModulationClosure μ₁ μ₂ μW p q
      (feasibleModel μ₁ μ₂ μW M p q coupling) P Q d rmod) :
    CompatibleBumpPresentations μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) P Q (p P) (q Q) d rmod := by
  let model := feasibleModel μ₁ μ₂ μW M p q coupling
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  have hOne : modulateRaw (fun _ : Z₁ => (1 : ℝ)) d = d := by
    apply Prod.ext <;> funext x <;> simp [modulateRaw]
  have hBOne : Assumptions.BumpFunctionBounded (fun _ : Z₁ => (1 : ℝ)) 1 :=
    ⟨measurable_const,by norm_num,fun _ => by simp⟩
  have hCentOne : RawCentered μ₁ μ₂ μW (modulateRaw (fun _ : Z₁ => (1 : ℝ)) d) := by
    rw [hOne]
    exact ⟨hMod.1.density.1,hMod.1.density.2.1⟩
  have hLaws (ψ : Z₁ → ℝ) (C : ℝ) (hψ : Assumptions.BumpFunctionBounded ψ C)
      (hc : RawCentered μ₁ μ₂ μW (modulateRaw ψ d)) :
      ∀ t : ℝ, |t| ≤ C⁻¹*rmod →
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t : Measure _).toSignedMeasure =
          (P : Measure _).toSignedMeasure+t • (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) ∧
        (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t : Measure _).toSignedMeasure =
          (Q : Measure _).toSignedMeasure+t • ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) ∧
        (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) t,
          signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) t) ∈ model :=
    actual_members_at_radius model P Q _ _ (C⁻¹*rmod)
      (BumpPathComponents.modulated_endpoint_laws μ₁ μ₂ μW model P Q d rmod hMod.2.1 ψ C hψ hc)
  have hData (t : ℝ) (ht : |t| ≤ rmod) :
      (signedPathLaw P G t : Measure _).toSignedMeasure=(P : Measure _).toSignedMeasure+t • G ∧
      (signedPathLaw Q K t : Measure _).toSignedMeasure=(Q : Measure _).toSignedMeasure+t • K ∧
      (signedPathLaw P G t,signedPathLaw Q K t) ∈ model := by
    simpa only [hOne,inv_one,one_mul] using hLaws (fun _ => 1) 1 hBOne hCentOne t (by simpa using ht)
  obtain ⟨hpAE,hqAE,hgAE,hkAE,hPath⟩ := convex_chord_at_radius μ₁ μ₂ μW M hM p q coupling P Q
    d.1 d.2 hg hk hgi hki hAnchor rmod hMod.2.1.1 hData
  let Pplus := signedPathLaw P G rmod
  let Pminus := signedPathLaw P G (-rmod)
  let Qplus := signedPathLaw Q K rmod
  let Qminus := signedPathLaw Q K (-rmod)
  let pp := p Pplus
  let pm := p Pminus
  let qp := q Qplus
  let qm := q Qminus
  let p0 := fun x => (pp x+pm x)/2
  let q0 := fun x => (qp x+qm x)/2
  let e : RawDirection (Z₁ × Z₂) W :=
    ((fun x => (pp x-pm x)/(2*rmod)),(fun x => (qp x-qm x)/(2*rmod)))
  have hPlus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pplus Qplus
    (hData rmod (by rw [abs_of_pos hMod.2.1.1])).2.2
  have hMinus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pminus Qminus
    (hData (-rmod) (by rw [abs_neg,abs_of_pos hMod.2.1.1])).2.2
  refine ⟨p0,q0,e,hpAE,hqAE,hgAE,hkAE,hPath,?_⟩
  intro ψ C hψ hc s hs
  have hLaw := hLaws ψ C hψ hc s hs
  have hSel := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling _ _ hLaw.2.2
  have hGInt := bounded_modulation_integrable ((μ₁.prod μ₂).prod μW) d.1 (fun o => ψ o.1.1) hgi
    (hψ.1.comp (measurable_fst.comp measurable_fst)) C (fun o => hψ.2.2 o.1.1)
  have hKInt := bounded_modulation_integrable (μ₁.prod μ₂) d.2 (fun z => ψ z.1) hki
    (hψ.1.comp measurable_fst) C (fun z => hψ.2.2 z.1)
  have hPRep := DensityPresentationComponents.affine_density_represents ((μ₁.prod μ₂).prod μW) P _
    (p P) _ (modulateRaw ψ d).1 hAnchor.2.1 hSel.2.1
    ((hψ.1.comp (measurable_fst.comp measurable_fst)).mul hg) hGInt s hLaw.1
  have hQRep := DensityPresentationComponents.affine_density_represents (μ₁.prod μ₂) Q _
    (q Q) _ (modulateRaw ψ d).2 hAnchor.2.2.1 hSel.2.2.1
    ((hψ.1.comp measurable_fst).mul hk) hKInt s hLaw.2.1
  have hTime := BumpPresentationComponents.Chord.variable_time_bound ψ C rmod s hψ.2.2
    ((le_div_iff₀ hψ.2.1).mp (by simpa only [div_eq_mul_inv,mul_comm] using hs))
  exact BumpPresentationComponents.Chord.modulated_chord_of_original_certificates μ₁ μ₂ μW M model
    _ Pplus Pminus _ Qplus Qminus pp pm (p P) d.1 qp qm (q Q) d.2 ψ hψ.1 rmod s hMod.2.1.1
    hTime hM hPlus hMinus hLaw.2.2 hpAE hqAE hgAE hkAE hPRep hQRep

/-- Assume [the reference measure `μ₁`](hyp:μ₁); [the reference measure `μ₂`](hyp:μ₂); [the reference measure `μW`](hyp:μW); [the function `M` of type `Set (Z₂ × W → ℝ)`](hyp:M); [the set `model` in `(ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂))`](hyp:model); [the probability law `P`](hyp:P); [the probability law `Q`](hyp:Q); [the function `phat` of type `(Z₁ × Z₂) × W → ℝ`](hyp:phat); [the function `qhat` of type `Z₁ × Z₂ → ℝ`](hyp:qhat); [the raw direction density pair `d`](hyp:d); [the real parameter `rmod`](hyp:rmod); [the probability law `γClass`](hyp:γClass); [the probability law `αClass`](hyp:αClass); [the function `valueγ` of type `Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ`](hyp:valueγ); [the function `valueα` of type `Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ`](hyp:valueα). Then [Compatible density presentations give coherent versions of both actual nuisance law paths, with their pointwise rescaling identities](goal). -/
def CompatibleNuisanceVersions {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ) : Prop :=
  ∃ p0 : (Z₁ × Z₂) × W → ℝ, ∃ q0 : Z₁ × Z₂ → ℝ, ∃ e : RawDirection (Z₁ × Z₂) W,
    IsCompatibleBumpPresentation μ₁ μ₂ μW M model P Q phat qhat d rmod p0 q0 e ∧
    (∀ t : ℝ, |t| ≤ rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t))
        (rawGamma valueγ (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t)) ∧
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) t)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ d.2) t))
        (rawAlpha valueα (Definitions.affineDensity p0 e.1 t) (Definitions.affineDensity q0 e.2 t))) ∧
    (∀ (ψ : Z₁ → ℝ) (C : ℝ), Assumptions.BumpFunctionBounded ψ C →
      RawCentered μ₁ μ₂ μW (modulateRaw ψ d) → ∀ s : ℝ, |s| ≤ C⁻¹*rmod →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (γClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s))
        (rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s)) ∧
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂)
        (αClass (signedPathLaw P (((μ₁.prod μ₂).prod μW).withDensityᵥ (modulateRaw ψ d).1) s)
          (signedPathLaw Q ((μ₁.prod μ₂).withDensityᵥ (modulateRaw ψ d).2) s))
        (rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s))) ∧
    (∀ (ψ : Z₁ → ℝ) (s : ℝ) (z : Z₁ × Z₂),
      rawGamma valueγ (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawGamma valueγ (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z ∧
      rawAlpha valueα (Definitions.affineDensity p0 (modulateRaw ψ e).1 s) (Definitions.affineDensity q0 (modulateRaw ψ e).2 s) z =
        rawAlpha valueα (Definitions.affineDensity p0 e.1 (s*ψ z.1)) (Definitions.affineDensity q0 e.2 (s*ψ z.1)) z) ∧
    ∀ ψ : Z₁ → ℝ, Assumptions.RawBumpDerivativeExistence p0 q0 valueγ valueα e →
      (∀ z, rawFirst (rawGamma valueγ) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawGamma valueγ) p0 q0 e z) ∧
      (∀ z, rawFirst (rawAlpha valueα) p0 q0 (modulateRaw ψ e) z = ψ z.1*rawFirst (rawAlpha valueα) p0 q0 e z)

/-- Assume [selected L2 nuisance versions for every admissible raw presentation `∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g → Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawGamma valueγ f g)`](hyp:hVersionΓ), and [selected L2 nuisance versions for every admissible raw presentation `∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g → Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass A B) (rawAlpha valueα f g)`](hyp:hVersionΑ), and [one common pair of anchor density versions and direction version agreeing almost everywhere with the originals and giving admissible literal affine presentations on all original and bounded centered modulation intervals (`CompatibleBumpPresentations μ₁ μ₂ μW M model P Q phat qhat d rmod`)](hyp:hPresentation). Then [One compatible pair of density versions and direction version provides selected L2 versions of both actual nuisance law paths throughout the original and bounded centered modulation intervals, their pointwise time-rescaling identities, and the corresponding first-raw-derivative modulation identities whenever those derivatives exist](goal).

The conclusion in notation is `BumpPresentationComponents.Full.CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα`. -/
lemma compatible_nuisance_versions_of_presentations {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W) (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (phat : (Z₁ × Z₂) × W → ℝ) (qhat : Z₁ × Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (rmod : ℝ)
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (hVersionΓ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (γClass A) (rawGamma valueγ f g))
    (hVersionΑ : ∀ A B f g, Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B f g →
      Assumptions.IsSelectedL2Version (μ₁.prod μ₂) (αClass A B) (rawAlpha valueα f g))
    (hPresentation : CompatibleBumpPresentations μ₁ μ₂ μW M model P Q phat qhat d rmod) :
    CompatibleNuisanceVersions μ₁ μ₂ μW M model P Q phat qhat d rmod γClass αClass valueγ valueα := by
  obtain ⟨p0,q0,e,hData⟩ := hPresentation
  refine ⟨p0,q0,e,hData,?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨hVersionΓ _ _ _ _ (hData.2.2.2.2.1 t ht),hVersionΑ _ _ _ _ (hData.2.2.2.2.1 t ht)⟩
  · intro ψ C hψ hc s hs
    exact ⟨hVersionΓ _ _ _ _ (hData.2.2.2.2.2 ψ C hψ hc s hs),
      hVersionΑ _ _ _ _ (hData.2.2.2.2.2 ψ C hψ hc s hs)⟩
  · intro ψ s z
    exact ⟨modulated_gamma_path_eq valueγ p0 e.1 ψ s z,
      modulated_alpha_path_eq valueα p0 e.1 q0 e.2 ψ s z⟩
  · intro ψ hRaw
    exact BumpPathComponents.raw_derivative_modulation p0 q0 valueγ valueα e ψ hRaw

end Papers.GeneralFunctional.BumpPresentationComponents.Full
