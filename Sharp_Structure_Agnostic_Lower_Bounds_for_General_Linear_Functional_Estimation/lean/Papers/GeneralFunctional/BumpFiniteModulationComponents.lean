module
public import Papers.GeneralFunctional.BumpPathComponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Function.SimpleFunc

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical

namespace Papers.GeneralFunctional.BumpFiniteModulationComponents
variable {X : Type*} [MeasurableSpace X]

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), and [an L2 class](hyp:f), [the restricted ambient L2 class](goal) is represented by f on the set and zero outside it. The ambient reference space is retained. -/
noncomputable def cut (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (MemLp.indicator hs (Lp.memLp f)).toLp (s.indicator f)

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), and [an L2 class](hyp:f), [the function selected from the restricted class agrees almost everywhere with the indicator of the set times the original representative](goal). -/
lemma cut_coe (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    (cut μ s hs f : X → ℝ)=ᵐ[μ] s.indicator f := MemLp.coeFn_toLp _

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), and [two L2 classes](hyp:f,g), [restriction of their sum equals the sum of their restrictions](goal). This equality holds in the original ambient L2 space. -/
lemma cut_add (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (f g : Lp ℝ 2 μ) :
    cut μ s hs (f+g)=cut μ s hs f+cut μ s hs g := by
  apply Lp.ext
  filter_upwards [cut_coe μ s hs (f+g),cut_coe μ s hs f,cut_coe μ s hs g,
    Lp.coeFn_add f g,Lp.coeFn_add (cut μ s hs f) (cut μ s hs g)] with x hfg hf hg hsum hcut
  rw [hfg,hcut]
  by_cases hx : x ∈ s
  · simpa only [Set.indicator_of_mem hx,Pi.add_apply,hf,hg] using hsum
  · simp only [Set.indicator_of_notMem hx,Pi.add_apply,hf,hg,zero_add]

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), [a real scalar](hyp:c), and [an L2 class](hyp:f), [restriction commutes with real scalar multiplication](goal). -/
lemma cut_smul (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (c : ℝ) (f : Lp ℝ 2 μ) :
    cut μ s hs (c • f)=c • cut μ s hs f := by
  apply Lp.ext
  filter_upwards [cut_coe μ s hs (c • f),cut_coe μ s hs f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (cut μ s hs f)] with x hcf hf hsmul hcut
  rw [hcf,hcut]
  by_cases hx : x ∈ s
  · simpa only [Set.indicator_of_mem hx,Pi.smul_apply,smul_eq_mul,hf] using hsmul
  · simp only [Set.indicator_of_notMem hx,Pi.smul_apply,smul_eq_mul,hf,mul_zero]

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), and [an L2 class](hyp:f), [restriction to that set does not increase the ambient L2 norm](goal). -/
lemma norm_cut_le (μ : Measure X) (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ 2 μ) :
    ‖cut μ s hs f‖ ≤ ‖f‖ := by
  rw [cut,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f)

/-- For [a reference measure](hyp:μ) and [a measurable set](hyp:s,hs), [ambient L2 restriction is a continuous real linear map](goal), constructed with the norm bound one. -/
noncomputable def cutOperator (μ : Measure X) (s : Set X) (hs : MeasurableSet s) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (show Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ from
    { toFun := cut μ s hs
      map_add' := cut_add μ s hs
      map_smul' := cut_smul μ s hs }).mkContinuous 1 (fun f => by
      change ‖cut μ s hs f‖ ≤ 1*‖f‖
      simpa only [one_mul] using norm_cut_le μ s hs f)

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), [two real functions](hyp:f,g), and [their L2 membership certificates](hyp:hf,hg), [the class of the piecewise function equals the sum of the two classes restricted to the set and its complement](goal). Both restrictions use the original ambient L2 space. -/
lemma presentation_piecewise (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    presentationL2 μ (s.piecewise f g)=cutOperator μ s hs (presentationL2 μ f)+
      cutOperator μ sᶜ hs.compl (presentationL2 μ g) := by
  classical
  have hPiece : MemLp (s.piecewise f g) 2 μ := MemLp.piecewise hs (hf.restrict s) (hg.restrict sᶜ)
  have hF : (presentationL2 μ f : X → ℝ)=ᵐ[μ] f := by
    simpa only [presentationL2,dif_pos hf] using hf.coeFn_toLp
  have hG : (presentationL2 μ g : X → ℝ)=ᵐ[μ] g := by
    simpa only [presentationL2,dif_pos hg] using hg.coeFn_toLp
  have hP : (presentationL2 μ (s.piecewise f g) : X → ℝ)=ᵐ[μ] s.piecewise f g := by
    simpa only [presentationL2,dif_pos hPiece] using hPiece.coeFn_toLp
  apply Lp.ext
  filter_upwards [hF,hG,hP,cut_coe μ s hs (presentationL2 μ f),
    cut_coe μ sᶜ hs.compl (presentationL2 μ g),
    Lp.coeFn_add (cut μ s hs (presentationL2 μ f)) (cut μ sᶜ hs.compl (presentationL2 μ g))] with x hxF hxG hxP hx1 hx2 hxSum
  change _=cut μ s hs (presentationL2 μ f) x+cut μ sᶜ hs.compl (presentationL2 μ g) x at hxSum
  change (presentationL2 μ (s.piecewise f g) : X → ℝ) x=
    ((cut μ s hs (presentationL2 μ f)+cut μ sᶜ hs.compl (presentationL2 μ g) : Lp ℝ 2 μ) : X → ℝ) x
  rw [hxP,hxSum,hx1,hx2]
  by_cases hx : x ∈ s <;> simp [Set.piecewise,hx,hxF,hxG]

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), [two raw parameter paths](hyp:F,G), and [their derivative classes](hyp:u,v), assume [both paths belong to L2 near zero](hyp:hFmem,hGmem) and [both class-valued paths have the stated derivatives at zero](hyp:hF,hG). Then [the piecewise class-valued path has the sum of the correspondingly restricted derivatives](goal). -/
lemma piecewise_path_hasDerivAt (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (F G : ℝ → X → ℝ) (u v : Lp ℝ 2 μ)
    (hFmem : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (F t) 2 μ)
    (hGmem : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (G t) 2 μ)
    (hF : HasDerivAt (fun t => presentationL2 μ (F t)) u 0)
    (hG : HasDerivAt (fun t => presentationL2 μ (G t)) v 0) :
    HasDerivAt (fun t => presentationL2 μ (s.piecewise (F t) (G t)))
      (cutOperator μ s hs u+cutOperator μ sᶜ hs.compl v) 0 := by
  have h1 := (cutOperator μ s hs).hasFDerivAt.comp_hasDerivAt 0 hF
  have h2 := (cutOperator μ sᶜ hs.compl).hasFDerivAt.comp_hasDerivAt 0 hG
  apply (h1.add h2).congr_of_eventuallyEq
  filter_upwards [hFmem,hGmem] with t htF htG
  exact presentation_piecewise μ s hs (F t) (G t) htF htG

/-- For [a reference measure](hyp:μ), [a measurable set](hyp:s,hs), [an original path and an assembled path](hyp:F,H), and [a derivative class](hyp:u), assume [nearby L2 membership of the original path](hyp:hMem), [its stated derivative at zero](hyp:hD), and [the exact piecewise assembly identity for every parameter](hyp:hLocal). Then [the assembled class-valued path has the original derivative restricted to the measurable set](goal). -/
lemma indicator_path_hasDerivAt (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
    (F H : ℝ → X → ℝ) (u : Lp ℝ 2 μ)
    (hMem : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (F t) 2 μ)
    (hD : HasDerivAt (fun t => presentationL2 μ (F t)) u 0)
    (hLocal : ∀ t,H t=s.piecewise (F t) (F 0)) :
    HasDerivAt (fun t => presentationL2 μ (H t)) (cutOperator μ s hs u) 0 := by
  have h0 := hMem.self_of_nhds
  have h := piecewise_path_hasDerivAt μ s hs F (fun _ => F 0) u 0 hMem
    (Filter.Eventually.of_forall fun _ => h0) (hD) (hasDerivAt_const 0 _)
  have hEq : (fun t => presentationL2 μ (H t))=(fun t => presentationL2 μ (s.piecewise (F t) (F 0))) := by
    funext t
    rw [hLocal t]
  rw [hEq]
  simpa only [map_zero,add_zero] using h

-- keep: Currently unused saved-checkpoint/API compatibility endpoint indicator_nuisance_derivatives in BumpFiniteModulationComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- For [the covariate references](hyp:μ₁,μ₂), [base densities](hyp:p,q), [both nuisance slice-value maps](hyp:valueγ,valueα), [a raw paired direction](hyp:d), and [a measurable first-coordinate set](hyp:A,hA), assume [the original L2 derivative-existence certificate](hyp:hOrig). Then [both selected statistical derivative functions for the indicator-modulated direction equal the corresponding original derivative times that indicator almost everywhere](goal). No prescribed direction-norm membership of the modulated direction is an additional premise. -/
lemma indicator_nuisance_derivatives {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (A : Set Z₁) (hA : MeasurableSet A)
    (hOrig : Assumptions.BumpDerivativeExistence μ₁ μ₂ p q valueγ valueα d) :
    let ψ : Z₁ → ℝ := A.indicator (fun _ => 1)
    (l2First (μ₁.prod μ₂) (rawGamma valueγ) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d z)) ∧
    (l2First (μ₁.prod μ₂) (rawAlpha valueα) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d z)) := by
  dsimp only
  let μ := μ₁.prod μ₂
  let ψ : Z₁ → ℝ := A.indicator (fun _ => 1)
  let S : Set (Z₁ × Z₂) := Prod.fst ⁻¹' A
  have hS : MeasurableSet S := hA.preimage measurable_fst
  let Fg := fun t => rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)
  let Fa := fun t => rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)
  let Hg := fun t => rawGamma valueγ (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t)
  let Ha := fun t => rawAlpha valueα (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t)
  obtain ⟨a,ha,hMem⟩ := hOrig.1
  have hMg : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (Fg t) 2 μ := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hMem t (abs_lt.mpr ht)).1
  have hMa : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (Fa t) 2 μ := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hMem t (abs_lt.mpr ht)).2
  have hLocG : ∀ t,Hg t=S.piecewise (Fg t) (Fg 0) := by
    intro t
    funext z
    change Definitions.selectedGamma valueγ (Definitions.affineDensity p (modulateRaw ψ d).1 t) z=_
    dsimp only [modulateRaw]
    rw [modulated_gamma_path_eq]
    by_cases hz : z.1 ∈ A
    · simp [ψ,S,Fg,rawGamma,Set.piecewise,hz]
    · simp [ψ,S,Fg,rawGamma,Set.piecewise,hz]
  have hLocA : ∀ t,Ha t=S.piecewise (Fa t) (Fa 0) := by
    intro t
    funext z
    change Definitions.selectedAlpha valueα (Definitions.affineDensity p (modulateRaw ψ d).1 t)
      (Definitions.affineDensity q (modulateRaw ψ d).2 t) z=_
    dsimp only [modulateRaw]
    rw [modulated_alpha_path_eq]
    by_cases hz : z.1 ∈ A
    · simp [ψ,S,Fa,rawAlpha,Set.piecewise,hz]
    · simp [ψ,S,Fa,rawAlpha,Set.piecewise,hz]
  have hDg := indicator_path_hasDerivAt μ S hS Fg Hg (nuisanceFirst μ (rawGamma valueγ) p q d) hMg hOrig.2.1 hLocG
  have hDa := indicator_path_hasDerivAt μ S hS Fa Ha (nuisanceFirst μ (rawAlpha valueα) p q d) hMa hOrig.2.2 hLocA
  have hEg : nuisanceFirst μ (rawGamma valueγ) p q (modulateRaw ψ d)=cutOperator μ S hS (nuisanceFirst μ (rawGamma valueγ) p q d) := hDg.deriv
  have hEa : nuisanceFirst μ (rawAlpha valueα) p q (modulateRaw ψ d)=cutOperator μ S hS (nuisanceFirst μ (rawAlpha valueα) p q d) := hDa.deriv
  constructor
  · change (nuisanceFirst μ (rawGamma valueγ) p q (modulateRaw ψ d) : Z₁ × Z₂ → ℝ)=ᵐ[μ] _
    rw [hEg]
    have hCut := cut_coe μ S hS (nuisanceFirst μ (rawGamma valueγ) p q d)
    filter_upwards [hCut] with z hzCut
    change cut μ S hS (nuisanceFirst μ (rawGamma valueγ) p q d) z=ψ z.1*l2First μ (rawGamma valueγ) p q d z
    rw [hzCut]
    by_cases hz : z.1 ∈ A <;> simp [ψ,S,hz,Set.indicator,l2First]
  · change (nuisanceFirst μ (rawAlpha valueα) p q (modulateRaw ψ d) : Z₁ × Z₂ → ℝ)=ᵐ[μ] _
    rw [hEa]
    have hCut := cut_coe μ S hS (nuisanceFirst μ (rawAlpha valueα) p q d)
    filter_upwards [hCut] with z hzCut
    change cut μ S hS (nuisanceFirst μ (rawAlpha valueα) p q d) z=ψ z.1*l2First μ (rawAlpha valueα) p q d z
    rw [hzCut]
    by_cases hz : z.1 ∈ A <;> simp [ψ,S,hz,Set.indicator,l2First]


/-- For [a reference measure](hyp:μ), take [a raw path](hyp:F), [an L2 derivative class](hyp:u), [nearby L2 membership](hyp:hMem), and [the derivative certificate at zero](hyp:hD). Given [a measurable simple multiplier](hyp:ψ), [the path evaluated at the parameter multiplied by that coefficient remains locally in L2 and has a derivative represented by the coefficient times the original derivative](goal). The coefficient may take any finite set of real values. -/
lemma simple_time_path (μ : Measure X) (F : ℝ → X → ℝ) (u : Lp ℝ 2 μ)
    (hMem : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (F t) 2 μ)
    (hD : HasDerivAt (fun t => presentationL2 μ (F t)) u 0) (ψ : SimpleFunc X ℝ) :
    (∀ᶠ t in 𝓝 (0 : ℝ),MemLp (fun x => F (t*ψ x) x) 2 μ) ∧
    ∃ v : Lp ℝ 2 μ,HasDerivAt (fun t => presentationL2 μ (fun x => F (t*ψ x) x)) v 0 ∧
      (v : X → ℝ)=ᵐ[μ] (fun x => ψ x*u x) := by
  induction ψ using SimpleFunc.induction' with
  | const c =>
    have hInner : HasDerivAt (fun t : ℝ => t*c) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    have hT : Tendsto (fun t : ℝ => t*c) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,zero_mul] using hInner.continuousAt
    refine ⟨?_,c • u,?_,?_⟩
    · simpa only [SimpleFunc.const_apply] using hT.eventually hMem
    · have hOuter : HasDerivAt (fun t => presentationL2 μ (F t)) u ((0 : ℝ)*c) := by simpa only [zero_mul] using hD
      simpa only [SimpleFunc.const_apply,Function.comp_def] using hOuter.scomp 0 hInner
    · filter_upwards [Lp.coeFn_smul c u] with x hx
      simpa only [SimpleFunc.const_apply,Pi.smul_apply,smul_eq_mul] using hx
  | @pcw f g s hs ihF ihG =>
    obtain ⟨hMF,vF,hDF,hVF⟩ := ihF
    obtain ⟨hMG,vG,hDG,hVG⟩ := ihG
    have hPoint (t : ℝ) : (fun x => F (t*(f.piecewise s hs g) x) x)=
        s.piecewise (fun x => F (t*f x) x) (fun x => F (t*g x) x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [SimpleFunc.coe_piecewise,Set.piecewise,hx]
    refine ⟨?_,cutOperator μ s hs vF+cutOperator μ sᶜ hs.compl vG,?_,?_⟩
    · filter_upwards [hMF,hMG] with t htF htG
      rw [hPoint t]
      exact MemLp.piecewise hs (htF.restrict s) (htG.restrict sᶜ)
    · have h := piecewise_path_hasDerivAt μ s hs (fun t x => F (t*f x) x) (fun t x => F (t*g x) x)
        vF vG hMF hMG hDF hDG
      have hEq : (fun t => presentationL2 μ (fun x => F (t*(f.piecewise s hs g) x) x))=
          (fun t => presentationL2 μ (s.piecewise (fun x => F (t*f x) x) (fun x => F (t*g x) x))) := by
        funext t
        rw [hPoint t]
      rw [hEq]
      exact h
    · have h1 := cut_coe μ s hs vF
      have h2 := cut_coe μ sᶜ hs.compl vG
      filter_upwards [h1,h2,hVF,hVG,Lp.coeFn_add (cut μ s hs vF) (cut μ sᶜ hs.compl vG)] with x hx1 hx2 hxF hxG hxSum
      change ((cut μ s hs vF+cut μ sᶜ hs.compl vG : Lp ℝ 2 μ) : X → ℝ) x=_
      change ((cut μ s hs vF+cut μ sᶜ hs.compl vG : Lp ℝ 2 μ) : X → ℝ) x=
        cut μ s hs vF x+cut μ sᶜ hs.compl vG x at hxSum
      rw [hxSum,hx1,hx2]
      by_cases hx : x ∈ s <;> simp [SimpleFunc.coe_piecewise,Set.piecewise,Set.indicator,hx,hxF,hxG]

/-- For [a reference measure](hyp:μ), take [a raw path](hyp:F), [its L2 derivative class](hyp:u), [nearby L2 membership](hyp:hMem), and [the derivative certificate at zero](hyp:hD). Given [a measurable simple multiplier](hyp:ψ), [the selected function of the actual modulated-path derivative equals the coefficient times the original derivative almost everywhere](goal). -/
lemma simple_time_deriv_ae (μ : Measure X) (F : ℝ → X → ℝ) (u : Lp ℝ 2 μ)
    (hMem : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (F t) 2 μ)
    (hD : HasDerivAt (fun t => presentationL2 μ (F t)) u 0) (ψ : SimpleFunc X ℝ) :
    ((show Lp ℝ 2 μ from deriv (fun t => presentationL2 μ (fun x => F (t*ψ x) x)) 0) : X → ℝ)=ᵐ[μ]
      (fun x => ψ x*u x) := by
  obtain ⟨_hM,v,hV,hAE⟩ := simple_time_path μ F u hMem hD ψ
  rw [hV.deriv]
  exact hAE


/-- For [the covariate references](hyp:μ₁,μ₂), [base densities](hyp:p,q), [both nuisance slice-value maps](hyp:valueγ,valueα), [a raw paired direction](hyp:d), and [a measurable simple multiplier](hyp:ψ), assume [the original L2 derivative-existence certificate](hyp:hOrig). Then [both modulated statistical derivative functions agree almost everywhere with the corresponding original derivative multiplied by the simple coefficient](goal). -/
lemma simple_nuisance_derivatives {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : SimpleFunc Z₁ ℝ)
    (hOrig : Assumptions.BumpDerivativeExistence μ₁ μ₂ p q valueγ valueα d) :
    (l2First (μ₁.prod μ₂) (rawGamma valueγ) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d z)) ∧
    (l2First (μ₁.prod μ₂) (rawAlpha valueα) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d z)) := by
  let μ := μ₁.prod μ₂
  let ψZ : SimpleFunc (Z₁ × Z₂) ℝ := ψ.comp Prod.fst measurable_fst
  let Fg := fun t => rawGamma valueγ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)
  let Fa := fun t => rawAlpha valueα (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)
  obtain ⟨a,ha,hMem⟩ := hOrig.1
  have hMg : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (Fg t) 2 μ := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hMem t (abs_lt.mpr ht)).1
  have hMa : ∀ᶠ t in 𝓝 (0 : ℝ),MemLp (Fa t) 2 μ := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hMem t (abs_lt.mpr ht)).2
  have hG := simple_time_deriv_ae μ Fg (nuisanceFirst μ (rawGamma valueγ) p q d) hMg hOrig.2.1 ψZ
  have hA := simple_time_deriv_ae μ Fa (nuisanceFirst μ (rawAlpha valueα) p q d) hMa hOrig.2.2 ψZ
  have hCurveG : (fun t => presentationL2 μ (rawGamma valueγ
      (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t)))=
      (fun t => presentationL2 μ (fun z => Fg (t*ψZ z) z)) := by
    funext t
    apply congrArg (presentationL2 μ)
    funext z
    exact modulated_gamma_path_eq valueγ p d.1 ψ t z
  have hCurveA : (fun t => presentationL2 μ (rawAlpha valueα
      (Definitions.affineDensity p (modulateRaw ψ d).1 t) (Definitions.affineDensity q (modulateRaw ψ d).2 t)))=
      (fun t => presentationL2 μ (fun z => Fa (t*ψZ z) z)) := by
    funext t
    apply congrArg (presentationL2 μ)
    funext z
    exact modulated_alpha_path_eq valueα p d.1 q d.2 ψ t z
  constructor
  · change (nuisanceFirst μ (rawGamma valueγ) p q (modulateRaw ψ d) : Z₁ × Z₂ → ℝ)=ᵐ[μ] _
    unfold nuisanceFirst
    rw [hCurveG]
    exact hG
  · change (nuisanceFirst μ (rawAlpha valueα) p q (modulateRaw ψ d) : Z₁ × Z₂ → ℝ)=ᵐ[μ] _
    unfold nuisanceFirst
    rw [hCurveA]
    exact hA


/-- For [the covariate references](hyp:μ₁,μ₂), [base densities](hyp:p,q), [both nuisance slice-value maps](hyp:valueγ,valueα), [a raw paired direction](hyp:d), and [a measurable finite-range multiplier](hyp:ψ,hψ,hRange), assume [the original L2 derivative-existence certificate](hyp:hOrig). Then [both selected statistical derivative functions of the modulated direction are the original derivatives multiplied by that coefficient almost everywhere under the product covariate reference](goal). -/
lemma finite_range_nuisance_derivatives {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    (p : (Z₁ × Z₂) × W → ℝ) (q : Z₁ × Z₂ → ℝ)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (d : RawDirection (Z₁ × Z₂) W) (ψ : Z₁ → ℝ) (hψ : Measurable ψ)
    (hRange : (Set.range ψ).Finite)
    (hOrig : Assumptions.BumpDerivativeExistence μ₁ μ₂ p q valueγ valueα d) :
    (l2First (μ₁.prod μ₂) (rawGamma valueγ) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawGamma valueγ) p q d z)) ∧
    (l2First (μ₁.prod μ₂) (rawAlpha valueα) p q (modulateRaw ψ d)=ᵐ[μ₁.prod μ₂]
      (fun z => ψ z.1*l2First (μ₁.prod μ₂) (rawAlpha valueα) p q d z)) := by
  let ψS : SimpleFunc Z₁ ℝ := ⟨ψ,fun r => hψ (measurableSet_singleton r),hRange⟩
  exact simple_nuisance_derivatives μ₁ μ₂ p q valueγ valueα d ψS hOrig

end Papers.GeneralFunctional.BumpFiniteModulationComponents
