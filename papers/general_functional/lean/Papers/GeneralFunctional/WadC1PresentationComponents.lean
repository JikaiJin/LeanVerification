module
public import Papers.GeneralFunctional.WadSliceComponents
public import Papers.GeneralFunctional.WadAnchorComponents
public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadC1PresentationComponents

/-- Assume [the real parameter `Cd`](hyp:Cd); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p). Then [The paper's physical C1 density condition, with its exact derivative budget and pointwise nonnegativity on the dose interval](goal). -/
def c1Domain {X : Type*} (Cd : ℝ) (p : (X × ℝ) × Bool → ℝ) : Prop :=
  ∀ x y, ContDiffOn ℝ 1 (fun d => p ((x,d),y)) (Set.Icc (0 : ℝ) 1) ∧
    ∀ d ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p ((x,d),y) ∧
      |derivWithin (fun t => p ((x,t),y)) (Set.Icc 0 1) d| ≤ 2*Cd

/-- Assume [the set `G` in `X`](hyp:G); [the function `p` of type `(X × ℝ) × Bool → ℝ`](hyp:p); [the evaluation point `o`](hyp:o). Then [Replaces only bad covariate fibres by zero; the physical dose variable is unchanged](goal). -/
noncomputable def clearBadFibres {X : Type*} (G : Set X)
    (p : (X × ℝ) × Bool → ℝ) (o : (X × ℝ) × Bool) : ℝ := by
  classical
  exact if o.1.1 ∈ G then p o else 0

/-- Assume [measurability of the set (`MeasurableSet G`)](hyp:hG); [measurability (`Measurable p`)](hyp:hp). Then [Clearing a measurable collection of exceptional covariate fibres preserves density measurability](goal).

In notation: `Measurable (WadC1PresentationComponents.clearBadFibres G p)`. -/
lemma clear_measurable {X : Type*} [MeasurableSpace X] (G : Set X)
    (hG : MeasurableSet G) (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) :
    Measurable (clearBadFibres G p) := by
  classical
  exact Measurable.ite (hG.preimage measurable_fst.fst) hp measurable_const

/-- Assume [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG). Then [Clearing the exceptional covariate fibres preserves the original density almost everywhere](goal).

In notation: `WadC1PresentationComponents.clearBadFibres G p =ᵐ[continuousReference μX] p`. -/
lemma clear_ae {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (hG : ∀ᵐ x ∂μX, x ∈ G) (p : (X × ℝ) × Bool → ℝ) :
    clearBadFibres G p =ᵐ[continuousReference μX] p := by
  classical
  let : SigmaFinite intervalReference := by unfold intervalReference; infer_instance
  have hLift := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool)))).ae hG
  exact hLift.mono fun o ho => by
    change o.1.1 ∈ G at ho
    simp only [clearBadFibres,if_pos ho]

/-- Assume [measurability of the set `G`](hyp:hGM), and [the almost-everywhere membership `∀ᵐ x ∂μX, x ∈ G`](hyp:hG), and [the density representation `RepresentsDensity (continuousReference μX) P p`](hyp:hp). Then [Clearing the exceptional covariate fibres preserves the represented probability density](goal).

The conclusion in notation is `RepresentsDensity (continuousReference μX) P (WadC1PresentationComponents.clearBadFibres G p)`. -/
lemma clear_represents {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p) :
    RepresentsDensity (continuousReference μX) P (clearBadFibres G p) := by
  have hEq := clear_ae μX G hG p
  refine ⟨clear_measurable G hGM p hp.1,?_,?_⟩
  · filter_upwards [hEq,hp.2.1] with o ho hn
    simpa only [ho] using hn
  · exact (withDensity_congr_ae (hEq.fun_comp ENNReal.ofReal)).trans hp.2.2

/-- Assume [`l` is positive](hyp:hl); [`Cd` is positive](hyp:hCd); [for every `x ∈ G`, `(fun dy : ℝ × Bool => p ((x,dy.1),dy.2))` belongs to `wadSliceClass l u Cd`](hyp:hSlice). Then [Clearing the bad covariate fibres produces a density in the stated physical C1 domain](goal). -/
lemma clear_c1_domain {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (l u Cd : ℝ) (hl : 0 < l) (hCd : 0 < Cd)
    (hSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    c1Domain Cd (clearBadFibres G p) := by
  classical
  intro x y
  by_cases hx : x ∈ G
  · have hF : (fun d => clearBadFibres G p ((x,d),y)) = (fun d => p ((x,d),y)) := by
      funext d
      simp only [clearBadFibres,if_pos hx]
    rw [hF]
    refine ⟨(hSlice x hx).1 y,?_⟩
    intro d hd
    have hB := (hSlice x hx).2 d hd y
    refine ⟨?_,hB.2.2⟩
    simpa only [clearBadFibres,if_pos hx] using (half_pos hl).le.trans hB.1
  · have hF : (fun d => clearBadFibres G p ((x,d),y)) = (fun _ : ℝ => (0 : ℝ)) := by
      funext d
      simp only [clearBadFibres,if_neg hx]
    rw [hF]
    refine ⟨contDiffOn_const,?_⟩
    intro d _hd
    constructor
    · simp only [clearBadFibres,if_neg hx,le_refl]
    · simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hCd).le

/-- With [measurability of `p`](hyp:hp); [strict positivity of `Cd`](hyp:hCd); [C1 treatment sections at every covariate and binary outcome, pointwise nonnegativity and absolute treatment derivative bounded by 2*Cd on the closed unit interval for `Cd p`](hyp:hC1), [The exact2Cd classical derivative bound gives the exact2Cd weak budget, without enlarging it](goal). -/
lemma c1_domain_weak {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (p : (X × ℝ) × Bool → ℝ) (hp : Measurable p) (Cd : ℝ) (hCd : 0 < Cd)
    (hC1 : c1Domain Cd p) : WadWeakDomain μX Cd p := by
  have hd : Assumptions.WadAnchorDensityDerivative p (2*Cd) := by
    refine ⟨mul_pos (by norm_num) hCd,?_⟩
    intro x y
    exact ⟨(hC1 x y).1,fun d hd => ((hC1 x y).2 d hd).2⟩
  exact ⟨WadAnchorComponents.weakDensityDerivative p,
    WadAnchorComponents.weak_density_derivative_measurable p hp,
    ae_of_all _ (fun x y => WadAnchorComponents.density_sections_weak p (2*Cd) hd x y),
    WadAnchorComponents.weak_density_derivative_bound μX p hp (2*Cd) hd⟩

/-- Assume [positivity `0 < Cd`](hyp:hCd). Then [The C1 law class is contained in the original weak law class with the same local density restrictions](goal).

The conclusion in notation is `applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r lo hi ⊆ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r lo hi`. -/
lemma c1_application_subset_weak {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (r lo hi Cd : ℝ) (hCd : 0 < Cd) :
    applicationLawClass (continuousReference μX) (c1Domain Cd) phat r lo hi ⊆
      applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r lo hi := by
  rintro P ⟨p,hp,hC1,hDist,hBox⟩
  exact ⟨p,hp,c1_domain_weak μX p hp.1 Cd hCd hC1,hDist,hBox⟩

/-- Assume [positivity of `l`](hyp:hl); [positivity of `Cd`](hyp:hCd); [measurability of the set (`MeasurableSet G`)](hyp:hGM); [almost-everywhere fibre membership `∀ᵐ (x : X) ∂μX, x ∈ G`](hyp:hG); [membership `P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l / 2) (2 * u)`](hyp:hP); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity (continuousReference μX) P p`)](hyp:hp); [the quantified membership requirements `∀ x ∈ G, (fun dy => p ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd`](hyp:hSlice). Then [A law with the original local bounds and one smooth physical version belongs to the paper C1 class with the same local bounds](goal).

In notation: `P ∈ applicationLawClass (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd) phat r (l / 2) (2 * u)`. -/
lemma c1_application_of_good_slices {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (phat : (X × ℝ) × Bool → ℝ) (l u Cd r : ℝ) (hl : 0 < l) (hCd : 0 < Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (P : ProbabilityMeasure ((X × ℝ) × Bool))
    (hP : P ∈ applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat r (l/2) (2*u))
    (p : (X × ℝ) × Bool → ℝ) (hp : RepresentsDensity (continuousReference μX) P p)
    (hSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => p ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    P ∈ applicationLawClass (continuousReference μX) (c1Domain Cd) phat r (l/2) (2*u) := by
  let : SigmaFinite intervalReference := by unfold intervalReference; infer_instance
  let : SigmaFinite (continuousReference μX) := by unfold continuousReference; infer_instance
  obtain ⟨w,hw,_hWeak,hDist,hBox⟩ := hP
  have hEq : clearBadFibres G p =ᵐ[continuousReference μX] w :=
    (clear_ae μX G hG p).trans
      ((ApplicationDensityComponents.density_rn_toReal_ae _ P p hp).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae _ P w hw))
  have hDEq : densityDistance (continuousReference μX) (clearBadFibres G p) phat =
      densityDistance (continuousReference μX) w phat := by
    unfold densityDistance
    apply eLpNorm_congr_ae
    filter_upwards [hEq] with o ho
    rw [ho]
  refine ⟨clearBadFibres G p,clear_represents μX G hGM hG P p hp,
    clear_c1_domain G p l u Cd hl hCd hSlice,?_,?_⟩
  · rw [hDEq]
    exact hDist
  · filter_upwards [hEq,hBox] with o ho hb
    rw [ho]
    exact hb

/-- Assume [membership or inclusion `x ∈ G`](hyp:hx). Then [The cleared density keeps each point of a retained covariate fibre](goal).

The conclusion in notation is `WadC1PresentationComponents.clearBadFibres G p ((x, d), y) = p ((x, d), y)`. -/
lemma clear_apply_of_mem {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (x : X) (hx : x ∈ G) (d : ℝ) (y : Bool) :
    clearBadFibres G p ((x,d),y) = p ((x,d),y) := by
  classical
  simp only [clearBadFibres,if_pos hx]

/-- With [`x` lying outside `G`](hyp:hx), [The cleared density vanishes at each point of an exceptional covariate fibre](goal). -/
lemma clear_apply_of_not_mem {X : Type*} (G : Set X) (p : (X × ℝ) × Bool → ℝ)
    (x : X) (hx : x ∉ G) (d : ℝ) (y : Bool) :
    clearBadFibres G p ((x,d),y) = 0 := by
  classical
  simp only [clearBadFibres,if_neg hx]

end Papers.GeneralFunctional.WadC1PresentationComponents