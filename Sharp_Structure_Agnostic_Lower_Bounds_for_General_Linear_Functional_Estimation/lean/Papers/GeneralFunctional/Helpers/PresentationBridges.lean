module

public import Papers.GeneralFunctional.Helpers.Slices
public import Papers.GeneralFunctional.Helpers.NuisanceRegularity
public import Papers.GeneralFunctional.DensityPresentationComponents
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Selected versions and statistical nuisance classes

The bridges compare one supplied measurable version with one statistical L2
class. They preserve almost-everywhere quantifiers and make no simultaneous
pointwise assertion about different presentations of a probability law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.GeneralFunctional

-- Preserve the existing public section signature of nuisanceFirst_congr_ae.
set_option linter.unusedSectionVars false

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For an [L2 class](hyp:v), a [function version](hyp:f), and [its selected-version certificate](hyp:h), [the function agrees almost everywhere with the class representative](goal) under the fixed reference measure μ. The certificate supplies square-integrability and equality of the resulting L2 class. -/
lemma selectedVersion_ae_eq (v : Lp ℝ 2 μ) (f : X → ℝ)
    (h : Assumptions.IsSelectedL2Version μ v f) : f =ᵐ[μ] v := by
  obtain ⟨_, hf, heq⟩ := h
  rw [← heq]
  exact hf.coeFn_toLp.symm

/-- For an [L2 class](hyp:v), two [first](hyp:f) and [second](hyp:g) function versions with [f representing v](hyp:hf) and [g representing v](hyp:hg) as selected-version certificates, [the two functions agree almost everywhere](goal) under μ. The conclusion does not identify them at every point. -/
lemma selectedVersions_ae_eq (v : Lp ℝ 2 μ) (f g : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f)
    (hg : Assumptions.IsSelectedL2Version μ v g) : f =ᵐ[μ] g := by
  obtain ⟨_, hf, heqf⟩ := hf
  obtain ⟨_, hg, heqg⟩ := hg
  exact (hf.toLp_eq_toLp_iff hg).mp (heqf.trans heqg.symm)

/-- Let a [candidate measure](hyp:ν) be [absolutely continuous with respect to the fixed reference μ](hyp:hν). For an [L2 class under μ](hyp:v) and [first](hyp:f) and [second](hyp:g) functions with [first](hyp:hf) and [second](hyp:hg) selected-version certificates, [the functions agree almost everywhere under ν](goal). The same versions are retained after changing the measure. -/
lemma selectedVersions_ae_eq_of_ac (ν : Measure X) (hν : ν ≪ μ)
    (v : Lp ℝ 2 μ) (f g : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f)
    (hg : Assumptions.IsSelectedL2Version μ v g) : f =ᵐ[ν] g := by
  exact hν.ae_le (selectedVersions_ae_eq v f g hf hg)

/-- Let a [candidate measure](hyp:ν) be [absolutely continuous with respect to μ](hyp:hν). For an [L2 class under μ](hyp:v), [first](hyp:f) and [second](hyp:g) versions, and a [center function](hyp:center), assume [f represents v](hyp:hf) and [g represents v](hyp:hg) through selected-version certificates. [The two candidate-measure L2 errors from the same center are equal](goal). The statement uses extended seminorms and includes infinite errors and zero radii. -/
-- @node: l2Error_congr_selected
lemma l2Error_congr_selected (ν : Measure X) (hν : ν ≪ μ)
    (v : Lp ℝ 2 μ) (f g center : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f)
    (hg : Assumptions.IsSelectedL2Version μ v g) :
    l2Error ν center f = l2Error ν center g := by
  apply eLpNorm_congr_ae
  filter_upwards [selectedVersions_ae_eq_of_ac ν hν v f g hf hg] with x hx
  exact congrArg (fun y => center x - y) hx

-- keep: Currently unused saved-checkpoint/API compatibility endpoint integratedExtension_congr_selected in PresentationBridges; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [candidate measure](hyp:ν) [absolutely continuous with respect to μ](hyp:hν), fix a [bounded linear functional on its L2 space](hyp:extension) and an [L2 class under μ](hyp:v). Let [first](hyp:f) and [second](hyp:g) functions have [first](hyp:hf) and [second](hyp:hg) selected-version certificates, together with [first](hyp:hfν) and [second](hyp:hgν) L2 membership under ν. [The functional has the same value on the two ν-classes](goal). Agreement with a raw target-moment map is a separate domain statement. -/
lemma integratedExtension_congr_selected (ν : Measure X) (hν : ν ≪ μ)
    (extension : Lp ℝ 2 ν →L[ℝ] ℝ)
    (v : Lp ℝ 2 μ) (f g : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f)
    (hg : Assumptions.IsSelectedL2Version μ v g)
    (hfν : MemLp f 2 ν) (hgν : MemLp g 2 ν) :
    extension (hfν.toLp f) = extension (hgν.toLp g) := by
  apply congrArg extension
  exact (hfν.toLp_eq_toLp_iff hgν).mpr
    (selectedVersions_ae_eq_of_ac ν hν v f g hf hg)

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

-- keep: Currently unused saved-checkpoint/API compatibility endpoint selected_nuisances_memLp in PresentationBridges; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Fix [first-coordinate](hyp:μ₁), [second-coordinate](hyp:μ₂), and [outcome](hyp:μW) references, a [slice class](hyp:M), and a [law-pair model](hyp:model). Let [regression](hyp:γClass) and [auxiliary](hyp:αClass) statistical classes, [regression](hyp:Γγ) and [auxiliary](hyp:Γα) slice classes, and [regression](hyp:valueγ) and [auxiliary](hyp:valueα) value maps be fixed. For [training](hyp:pStat) and [target](hyp:qStat) density selectors satisfying [the owner convention](hyp:howner), take a [training](hyp:P) and [target](hyp:Q) law with [training](hyp:p) and [target](hyp:q) raw densities and [an admissible presentation](hyp:hpres). [Both selected nuisances are almost-everywhere strongly measurable, square-integrable, and equal almost everywhere to their statistical classes](goal) under the fixed product reference μ₁ × μ₂. These are consequences of the owner certificate at that same presentation. -/
lemma selected_nuisances_memLp
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    {pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ}
    {qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ}
    (howner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hpres : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q) :
    AEStronglyMeasurable (Definitions.selectedGamma valueγ p) (μ₁.prod μ₂) ∧
      MemLp (Definitions.selectedGamma valueγ p) 2 (μ₁.prod μ₂) ∧
      AEStronglyMeasurable (Definitions.selectedAlpha valueα p q) (μ₁.prod μ₂) ∧
      MemLp (Definitions.selectedAlpha valueα p q) 2 (μ₁.prod μ₂) ∧
      Definitions.selectedGamma valueγ p =ᵐ[μ₁.prod μ₂] γClass P ∧
      Definitions.selectedAlpha valueα p q =ᵐ[μ₁.prod μ₂] αClass P Q := by
  obtain ⟨hγ, hα, _⟩ := howner P Q p q hpres
  exact ⟨hγ.1, hγ.2.choose, hα.1, hα.2.choose,
    selectedVersion_ae_eq _ _ hγ, selectedVersion_ae_eq _ _ hα⟩

/-- For an [L2 class](hyp:v) and a [raw function](hyp:f) with [a selected-version certificate](hyp:hf), [the fixed presentationL2 constructor returns v](goal). Its zero fallback is not used because the certificate supplies L2 membership under μ. -/
lemma presentationL2_eq_class (v : Lp ℝ 2 μ) (f : X → ℝ)
    (hf : Assumptions.IsSelectedL2Version μ v f) : presentationL2 μ f = v := by
  obtain ⟨_, hm, heq⟩ := hf
  simpa only [presentationL2, dif_pos hm] using heq


-- keep: Currently unused saved-checkpoint/API compatibility endpoint l2_path_derivative_eq_scalar_ae in PresentationBridges; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [reference measure](hyp:μ), a [raw scalar-parameter path](hyp:F), an [L2 derivative vector](hyp:g), and a [neighborhood radius](hyp:a) with [positive radius](hyp:ha), assume [local L2 membership of every path function](hyp:hm). Given [a genuine L2 derivative at zero](hyp:hd) and [scalar differentiability at zero for almost every fixed point](hyp:hscalar), [the pointwise scalar derivative agrees almost everywhere with g](goal). The pointwise differentiability premise is essential to this bridge; it is not deduced from L2 differentiation alone. -/
lemma l2_path_derivative_eq_scalar_ae (μ : Measure X) (F : ℝ → X → ℝ)
    (g : Lp ℝ 2 μ) (a : ℝ) (ha : 0 < a)
    (hm : ∀ t : ℝ, |t| < a → MemLp (F t) 2 μ)
    (hd : HasDerivAt (fun t => presentationL2 μ (F t)) g 0)
    (hscalar : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t => F t x) 0) :
    (fun x => deriv (fun t => F t x) 0) =ᵐ[μ] (g : X → ℝ) := by
  let L : ℝ → Lp ℝ 2 μ := fun t => presentationL2 μ (F t)
  let V : ℝ → Lp ℝ 2 μ := fun t => t⁻¹ • (L t - L 0)
  have ht : Tendsto V (𝓝[≠] 0) (𝓝 g) := by
    simpa only [V, L, zero_add] using hd.tendsto_slope_zero
  obtain ⟨ts, hts, hgae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have hzero : |(0 : ℝ)| < a := by simpa using ha
  have hL (t : ℝ) (hta : |t| < a) : (L t : X → ℝ) =ᵐ[μ] F t := by
    simpa only [L, presentationL2, dif_pos (hm t hta)] using (hm t hta).coeFn_toLp
  have hco (t : ℝ) (hta : |t| < a) :
      (V t : X → ℝ) =ᵐ[μ] (fun x => t⁻¹ * (F t x - F 0 x)) := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (L t - L 0),
      Lp.coeFn_sub (L t) (L 0), hL t hta, hL 0 hzero] with x hs hdif hx hx0
    change (t⁻¹ • (L t - L 0) : Lp ℝ 2 μ) x = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hdif, Pi.sub_apply, hx, hx0]
  have hseq : ∀ᵐ x ∂μ, ∀ n : ℕ, |ts n| < a →
      (V (ts n) : X → ℝ) x = (ts n)⁻¹ * (F (ts n) x - F 0 x) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : |ts n| < a
    · exact (hco (ts n) hn).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x hx => False.elim (hn hx)
  have hsmall : ∀ᶠ n in atTop, |ts n| < a := by
    have hmem : Set.Ioo (-a) a ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) ha
    exact ((hts.mono_right nhdsWithin_le_nhds).eventually hmem).mono fun n hn => abs_lt.mpr hn
  filter_upwards [hgae, hseq, hscalar] with x hx hseqx hdx
  have hraw : Tendsto (fun n => (ts n)⁻¹ * (F (ts n) x - F 0 x)) atTop
      (𝓝 (deriv (fun t => F t x) 0)) := by
    simpa only [Function.comp_def, zero_add, smul_eq_mul] using hdx.hasDerivAt.tendsto_slope_zero.comp hts
  have hsame : (fun n => (V (ts n) : X → ℝ) x) =ᶠ[atTop]
      (fun n => (ts n)⁻¹ * (F (ts n) x - F 0 x)) :=
    hsmall.mono fun n hn => hseqx n hn
  exact (tendsto_nhds_unique hx (hraw.congr' hsame.symm)).symm


-- keep: Currently unused saved-checkpoint/API compatibility endpoint nuisanceFirst_congr_ae in PresentationBridges; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For a [reference measure](hyp:μ), [first](hyp:η) and [second](hyp:θ) raw nuisance maps, [base training](hyp:p) and [target](hyp:q) densities, and a [joint raw direction](hyp:d), fix a [neighborhood radius](hyp:a) with [positive radius](hyp:ha). If [the first](hyp:hmη) and [second](hyp:hmθ) path versions are locally square-integrable and [agree almost everywhere at each local parameter](hyp:heq), [their nuisanceFirst L2 vectors are equal](goal). This compares the total L2 derivative expressions; it assumes neither genuine differentiability nor one pointwise equality set common to all parameters. -/
lemma nuisanceFirst_congr_ae {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (η θ : (Z × W → ℝ) → (Z → ℝ) → Z → ℝ)
    (p : Z × W → ℝ) (q : Z → ℝ) (d : RawDirection Z W)
    (a : ℝ) (ha : 0 < a)
    (hmη : ∀ t : ℝ, |t| < a → MemLp
      (η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ)
    (hmθ : ∀ t : ℝ, |t| < a → MemLp
      (θ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ)
    (heq : ∀ t : ℝ, |t| < a →
      η (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) =ᵐ[μ]
      θ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) :
    nuisanceFirst μ η p q d = nuisanceFirst μ θ p q d := by
  unfold nuisanceFirst
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
  have hta : |t| < a := abs_lt.mpr ht
  simp only [presentationL2, dif_pos (hmη t hta), dif_pos (hmθ t hta)]
  exact ((hmη t hta).toLp_eq_toLp_iff (hmθ t hta)).mpr (heq t hta)


-- keep: Currently unused saved-checkpoint/API compatibility endpoint slice_factorization_ae in PresentationBridges; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- With sigma-finite [first-coordinate](hyp:μ₁) and [second-coordinate](hyp:μ₂) references and an [outcome reference](hyp:μW), fix a [slice class](hyp:M) and a [law-pair model](hyp:model). Let [regression](hyp:γClass) and [auxiliary](hyp:αClass) statistical classes, [regression](hyp:Γγ) and [auxiliary](hyp:Γα) slice classes, [regression](hyp:valueγ) and [auxiliary](hyp:valueα) value maps, and [training](hyp:pStat) and [target](hyp:qStat) selectors be given. Under [the owner convention](hyp:howner) and [the slice-factorization premise](hyp:hslice), take a [training](hyp:P) and [target](hyp:Q) law with [training](hyp:p) and [target](hyp:q) densities and [admissibility](hyp:hp). [The two statistical classes agree almost everywhere with the selected raw nuisances](goal) under μ₁ × μ₂. The conclusion preserves almost-everywhere scope. -/
lemma slice_factorization_ae
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂]
    (M : Set (Z₂ × W → ℝ))
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
    (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) →
      ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod μ₂))
    (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
    (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    {pStat : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ}
    {qStat : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ}
    (howner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα pStat qStat)
    (hslice : Assumptions.NewPin64 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (hp : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q p q) :
    (γClass P : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] Definitions.selectedGamma valueγ p ∧
    (αClass P Q : Z₁ × Z₂ → ℝ) =ᵐ[μ₁.prod μ₂] Definitions.selectedAlpha valueα p q := by
  have _ := hslice
  obtain ⟨hγ, hα, _⟩ := howner P Q p q hp
  exact ⟨(selectedVersion_ae_eq _ _ hγ).symm, (selectedVersion_ae_eq _ _ hα).symm⟩


/-- For a [reference measure](hyp:μ), [base](hyp:P) and [path](hyp:Q) probability laws, and [base](hyp:p), [path](hyp:q), and [direction](hyp:g) functions, assume [the base density certificate](hyp:hp), [the path density certificate](hyp:hq), [direction measurability](hyp:hgm), and [direction integrability](hyp:hg). At a [time](hyp:t), [the signed-law path identity](hyp:hpath) implies [that p + t × g is a certified density of Q](goal). The conclusion concerns the supplied literal affine presentation and makes no pointwise identification with q. -/
lemma presented_affine_density {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P Q : ProbabilityMeasure E) (p q g : E → ℝ)
    (hp : RepresentsDensity μ P p) (hq : RepresentsDensity μ Q q)
    (hgm : Measurable g) (hg : Integrable g μ) (t : ℝ)
    (hpath : (Q : Measure E).toSignedMeasure =
      (P : Measure E).toSignedMeasure + t • μ.withDensityᵥ g) :
    RepresentsDensity μ Q (fun x => p x + t * g x) :=
  DensityPresentationComponents.affine_density_represents μ P Q p q g hp hq hgm hg t hpath

end Papers.GeneralFunctional
