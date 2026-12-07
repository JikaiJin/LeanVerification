module

public import Papers.GeneralFunctional.T24
public import Papers.GeneralFunctional.ParametricPathComponents
public import Papers.GeneralFunctional.ApplicationDensityComponents

set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.PhysicalAffinePathComponents

/-- For a [baseline and signed density direction](hyp:phat,h), an [amplitude bound](hyp:ct), and a [raw density path](hyp:rawPath), [physical affine agreement](goal) means exact affine equality for every bounded amplitude and every covariate, treatment and outcome in the two closed unit intervals; off-domain values are unconstrained. -/
def PhysicalAffinePath {X : Type*}
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ ct → ∀ x t y,
    t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    rawPath s ((x,t),y) = phat ((x,t),y) + s * h ((x,t),y)

/-- For a [covariate reference](hyp:μX), [baseline law](hyp:P), [signed direction measure](hyp:H), [baseline and direction densities](hyp:phat,h), [amplitude bound](hyp:ct), and [raw path](hyp:rawPath), [the source affine density-path condition](goal) requires equality on the physical domain and valid representation of the actual signed-path probability law at every allowed amplitude. -/
def RepresentedPhysicalAffinePath {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (H : SignedMeasure ((X × ℝ) × ℝ))
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ) : Prop :=
  PhysicalAffinePath phat h ct rawPath ∧
    ∀ s : ℝ, |s| ≤ ct →
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
        (signedPathLaw P H s) (rawPath s)

/-- For [baseline and direction functions](hyp:phat,h), an [amplitude bound](hyp:ct), and a [raw path](hyp:rawPath), [the old globally affine condition](hyp:hglobal) implies [the physical-domain condition](goal), preserving the very same functions and amplitudes. -/
lemma global_affine_path_restrict {X : Type*} [MeasurableSpace X]
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hglobal : Assumptions.NewPin63 phat h ct rawPath) :
    PhysicalAffinePath phat h ct rawPath := by
  intro s hs x t y _ht _hy
  exact congrFun (hglobal s hs) ((x,t),y)

/-- For a [covariate reference](hyp:μX) and [two functions with any common value type](hyp:f,g), [equality at every physical observation](hyp:heq) gives [almost-everywhere equality under the full product reference](goal). The two interval references assign full measure to their closed unit intervals. -/
lemma physical_eq_ae {X Y : Type*} [MeasurableSpace X]
    (μX : Measure X) (f g : (X × ℝ) × ℝ → Y)
    (heq : ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      f ((x,t),y) = g ((x,t),y)) :
    f =ᵐ[(μX.prod intervalReference).prod intervalReference] g := by
  have hi : ∀ᵐ t ∂intervalReference, t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have ht := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hi
  have ht3 := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference)).ae ht
  have hy3 := (Measure.quasiMeasurePreserving_snd (μ := μX.prod intervalReference) (ν := intervalReference)).ae hi
  filter_upwards [ht3,hy3] with o ht hy
  exact heq o.1.1 o.1.2 o.2 ht hy

/-- For a [covariate reference](hyp:μX), [baseline and direction](hyp:phat,h), [amplitude bound](hyp:ct), and [raw path](hyp:rawPath) satisfying [physical affine agreement](hyp:hphysical), [one full-measure observation set supports affine equality at every allowed amplitude](goal). The exceptional set does not depend on amplitude. -/
lemma physical_path_common_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hphysical : PhysicalAffinePath phat h ct rawPath) :
    ∀ᵐ o ∂(μX.prod intervalReference).prod intervalReference,
      ∀ s : ℝ, |s| ≤ ct → rawPath s o = Definitions.affineDensity phat h s o := by
  have heq := physical_eq_ae μX
    (fun o => fun s : {s : ℝ // |s| ≤ ct} => rawPath s o)
    (fun o => fun s : {s : ℝ // |s| ≤ ct} => Definitions.affineDensity phat h s o)
    (by
      intro x t y ht hy
      funext s
      exact hphysical s s.property x t y ht hy)
  filter_upwards [heq] with o ho
  intro s hs
  exact congrFun ho ⟨s,hs⟩

/-- For a [covariate reference](hyp:μX), [baseline and direction](hyp:phat,h), [amplitude bound](hyp:ct), and [raw path](hyp:rawPath), assume [physical affine agreement](hyp:hphysical) and an [allowed amplitude](hyp:s,hs). [The raw path and literal affine density agree almost everywhere](goal), by specialization of the common full-measure set. -/
lemma physical_path_ae {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hphysical : PhysicalAffinePath phat h ct rawPath)
    (s : ℝ) (hs : |s| ≤ ct) :
    rawPath s =ᵐ[(μX.prod intervalReference).prod intervalReference]
      Definitions.affineDensity phat h s := by
  filter_upwards [physical_path_common_ae μX phat h ct rawPath hphysical] with o ho
  exact ho s hs

/-- For a [reference](hyp:μX), [baseline law and signed measure](hyp:P,H), [baseline and direction functions](hyp:phat,h), [amplitude bound](hyp:ct), and [raw path](hyp:rawPath), assume [measurability](hyp:hphat,hh), [the represented physical-path condition](hyp:hpath), and an [allowed amplitude](hyp:s,hs). [The literal affine density represents the same signed-path probability law](goal), using the existing density-version congruence theorem. -/
lemma affine_represents_same_path_law {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (H : SignedMeasure ((X × ℝ) × ℝ))
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hphat : Measurable phat) (hh : Measurable h)
    (hpath : RepresentedPhysicalAffinePath μX P H phat h ct rawPath)
    (s : ℝ) (hs : |s| ≤ ct) :
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
      (signedPathLaw P H s) (Definitions.affineDensity phat h s) := by
  exact ParametricPathComponents.represents_density_congr_ae _ _ _ _ (hpath.2 s hs)
    (hphat.add (measurable_const.mul hh)) (physical_path_ae μX phat h ct rawPath hpath.1 s hs).symm

/-- For [baseline and direction functions](hyp:phat,h), an [amplitude bound](hyp:ct), and a [raw path](hyp:rawPath) with [physical affine agreement](hyp:hphysical), take an [allowed amplitude](hyp:s,hs), any [quantile level](hyp:q), [covariate](hyp:x), and [physical treatment coordinate](hyp:t,ht). [The raw and affine paths give exactly the same conditional quantile](goal), because their complete outcome sections agree under the interval reference. -/
lemma physical_path_quantile_eq {X : Type*} [MeasurableSpace X]
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hphysical : PhysicalAffinePath phat h ct rawPath)
    (s : ℝ) (hs : |s| ≤ ct) (q : ℝ) (x : X) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    eqdQuantileRaw (rawPath s) q (x,t) =
      eqdQuantileRaw (Definitions.affineDensity phat h s) q (x,t) := by
  apply ApplicationDensityComponents.eqd_quantile_eq_of_section_ae
  have hy01 : ∀ᵐ y ∂intervalReference, y ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hy01] with y hy
  exact hphysical s hs x t y ht hy

/-- For a [reference](hyp:μX), [baseline law and signed measure](hyp:P,H), [baseline and direction functions](hyp:phat,h), [amplitude bound](hyp:ct), and [raw path](hyp:rawPath), [global affine equality](hyp:hglobal) and [actual signed-path density representations](hyp:hrep) yield [the source physical-domain condition with its law interpretation](goal). -/
lemma represented_physical_path_of_global {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × ℝ) × ℝ))
    (H : SignedMeasure ((X × ℝ) × ℝ))
    (phat h : (X × ℝ) × ℝ → ℝ) (ct : ℝ)
    (rawPath : ℝ → (X × ℝ) × ℝ → ℝ)
    (hglobal : Assumptions.NewPin63 phat h ct rawPath)
    (hrep : ∀ s : ℝ, |s| ≤ ct →
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
        (signedPathLaw P H s) (rawPath s)) :
    RepresentedPhysicalAffinePath μX P H phat h ct rawPath :=
  ⟨global_affine_path_restrict phat h ct rawPath hglobal,hrep⟩

/-- For a [probability covariate reference](hyp:μX), [baseline law and density](hyp:P,p), [density bounds, derivative budgets and level](hyp:l,u,CX,CY₁,CY₂,q), assume an [interior quantile level](hyp:hq), [valid baseline density](hyp:hp), [source differentiability](hyp:hc), [positive density bounds](hyp:hb), [derivative budgets](hyp:hd), and [mixed regularity](hyp:hmixed). [One nonzero signed direction and positive common radius satisfy the full original feasible-path, fixed-marginal, moving-quantile and positive-prefix conclusions](goal), with affine representative equality required only on the physical domain. The proof reuses the complete existing corollary and its same witnesses. -/
theorem SourceCorEqdAlphaInvariantPerturbation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    -- @realizes \hat H_0(constructed feasible signed training measure)
    -- @realizes \hat h_0(single measurable signed density shared by all three conclusions)
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      ∃ ct : ℝ, 0 < ct ∧
      ∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,
      RepresentedPhysicalAffinePath μX P H pa h ct rawPath ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0) ∧
      (∀ s : ℝ, |s| ≤ ct →
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
          (signedPathLaw P H s) (rawPath s) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧
        EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧
        ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          let γs := eqdQuantileRaw (rawPath s) q (x, t)
          rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) =
          eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)) := by
  obtain ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,hPin,hzero,hPaths,hPref⟩ :=
    CorEqdAlphaInvariantPerturbation μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,?_,hzero,hPaths,hPref⟩
  exact represented_physical_path_of_global μX P H _ h ct rawPath hPin
    (fun s hs => (hPaths s hs).1)

end Papers.GeneralFunctional.PhysicalAffinePathComponents

#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.PhysicalAffinePath
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.RepresentedPhysicalAffinePath
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.global_affine_path_restrict
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.physical_eq_ae
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.physical_path_common_ae
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.physical_path_ae
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.affine_represents_same_path_law
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.physical_path_quantile_eq
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.represented_physical_path_of_global
#print axioms Papers.GeneralFunctional.PhysicalAffinePathComponents.SourceCorEqdAlphaInvariantPerturbation
