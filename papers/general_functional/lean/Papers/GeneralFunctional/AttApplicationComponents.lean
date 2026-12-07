module
public import Papers.GeneralFunctional.AttMainDirectionComponents
public import Papers.GeneralFunctional.AteConcreteApplicationComponents
import all Papers.GeneralFunctional.AttScoreComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttApplicationComponents

universe v

/-- [The original finite singleton-by-binary ATT cell box is convex with integrable raw sections](goal). -/
lemma att_slice_box_convex (l u : ℝ) :
    Assumptions.SliceClassConvex (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,l ≤ h o ∧ h o ≤ u} := by
  constructor
  · intro f hf g hg a b ha hb hab o
    change l ≤ a*f o+b*g o ∧ a*f o+b*g o ≤ u
    have hL : a*l+b*l=l := by rw [← add_mul,hab,one_mul]
    have hU : a*u+b*u=u := by rw [← add_mul,hab,one_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hf o).1 ha,mul_le_mul_of_nonneg_left (hg o).1 hb]
    · linarith [mul_le_mul_of_nonneg_left (hf o).2 ha,mul_le_mul_of_nonneg_left (hg o).2 hb]
  · intro f _hf
    exact Integrable.of_finite

/-- With [`phat` representing the density of `P` relative to `(μX.prod Measure.count)`](hyp:hp); [the overlap constant lying strictly between zero and one half for `c`](hyp:hc); [pointwise bounds between c and 1-c for the density-defined propensity and both arm means for `(fun o => phat (o.1.1, o.1.2, o.2)) c`](hyp:hOverlap); [positive lower and upper constants bounding both the binary training covariate mass and target density at every point for `(fun o => phat (o.1.1, o.1.2, o.2)) (applicationDensity μX (fun x => True) (attTargetLaw P)) l u`](hyp:hBounds); [a probability covariate measure admitting an order-ten nondegenerate family for `μX`](hyp:hNondeg); [strict positivity of `r`](hyp:hr), [Original ATT assumptions imply the complete original full-model application framework with its literal score and constants above any prescribed floor](goal). -/
lemma concrete_att_application_framework {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r) (floor : ℝ) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let pSel : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let qSel := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (pSel R)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u} model Phat Qhat pSel qSel attGammaSlice attAlphaSlice
      (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χ false floor := by
  classical
  dsimp only
  let ell := l*c^2
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let nG := ReferenceDirectionNormComponents.referenceDensityGauge μ
  let nK := ReferenceDirectionNormComponents.referenceDensityGauge ν
  change ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false floor
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hG : IsDirectionNorm μ nG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ
  have hK : IsDirectionNorm ν nK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν
  have hModG : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ g : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ,Integrable g μ →
        nG (μ.withDensityᵥ (fun o => ψ o.1.1*g o)) ≤ ENNReal.ofReal C*nG (μ.withDensityᵥ g) := by
    intro ψ C hψ hBound g hg
    exact ReferenceDirectionNormComponents.gauge_modulation μ (fun o => ψ o.1.1) g
      (hψ.comp (measurable_fst.comp measurable_fst)) hg C (fun o => hBound o.1.1)
  have hModK : ∀ (ψ : X → ℝ) (C : ℝ),Measurable ψ → (∀ x,|ψ x| ≤ C) →
      ∀ k : X × PUnit.{v+1} → ℝ,Integrable k ν →
        nK (ν.withDensityᵥ (fun z => ψ z.1*k z)) ≤ ENNReal.ofReal C*nK (ν.withDensityᵥ k) := by
    intro ψ C hψ hBound k hk
    exact ReferenceDirectionNormComponents.gauge_modulation ν (fun z => ψ z.1) k
      (hψ.comp measurable_fst) hk C (fun z => hBound z.1)
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hLaw : P ∈ applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u) := by
    refine ⟨phat,hp,True.intro,?_,?_⟩
    · change eLpNorm (fun o => phat o-phat o) ⊤ _ ≤ _
      simp only [sub_self]
      change eLpNorm (0 : X × (Bool × Bool) → ℝ) ⊤ _ ≤ _
      rw [eLpNorm_zero]
      exact bot_le
    · exact ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).2,hBounds.2.1]⟩
  have hMem : (Phat,Qhat) ∈ model := ⟨P,hLaw,rfl,rfl⟩
  have hAnchor := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) Phat Qhat hMem
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  obtain ⟨hOwner,hSlice,hRep⟩ := AttOwnerSliceComponents.concrete_att_owner_slices_and_target μX P phat hp r (ell/2) (2*u) (half_pos hell)
  obtain ⟨hRiesz,hIntegrable⟩ := AttRieszComponents.concrete_att_riesz_and_expectations μX P phat hp r (ell/2) (2*u) (half_pos hell)
  obtain ⟨d₀,d₁,e₀,e₁,dc,ct,hMain,hInv,hTwo,hCurv,hParam,hMod,hPure⟩ :=
    AttMainDirectionComponents.concrete_att_main_directions μX P phat hp c l u r hc hOverlap hBounds hNondeg hr
  obtain ⟨L₁,L₂,hL₁,hL₂,hFloor,hUniform⟩ := AttUniformNuisanceComponents.concrete_att_uniform_nuisance_regularity
    μX P phat hp r (ell/2) (2*u) (half_pos hell) nG nK hG hK floor
  obtain ⟨hC2,hDeriv,hTaylor,hChanges⟩ := hUniform r ct
  obtain ⟨hDom,hTargetC2⟩ := AttTargetRegularityComponents.concrete_att_slice_and_target_C2
    μX P phat hp r (ell/2) (2*u) r (half_pos hell) nG nK hG hK
  obtain ⟨Lχ₂,Lχ₃,hLχ₂,hLχ₃,hHess⟩ := AttTargetHessianComponents.concrete_att_target_hessian_bounds
    μX P phat hp r (ell/2) (2*u) (half_pos hell) nG nK hG hK
  have hMom : ∀ RS ∈ model,Definitions.ScoreMoment RS.1 γ AttScoreComponents.attMeanScore := by
    intro RS hRS
    have hAd := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) RS.1 RS.2 hRS
    exact AttScoreComponents.candidate_score_moment μX (ell/2) (2*u) (half_pos hell) model RS.1 RS.2 (p RS.1) (q RS.2) hAd
  refine ⟨nG,nK,AteRieszComponents.referenceFunctionDomain ν,AttOwnerSliceComponents.attTargetSlice,
    r,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,hG,hK,hModG,hModK,hAnchor,
    att_slice_box_convex (ell/2) (2*u),hOwner,hSlice,hRiesz,hIntegrable,hRep,
    (fun _ _ => rfl),hDom,hFloor,⟨hr,hMain.1,hL₁,hL₂,hLχ₂,hLχ₃⟩,
    hC2,hDeriv,hTaylor,hChanges,hTargetC2,hHess r ct,hMain,?_,?_,hCurv,hParam,hMod rfl,hPure,hMom⟩
  · rw [hSelf]
    exact hInv
  · rw [hSelf]
    exact hTwo

/-- Assume [`phat` represents the density of `P` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hp); [the overlap constant lies strictly between zero and one half (`Assumptions.AttConstant c`)](hyp:hc); [the binary propensity and both binary arm means lie pointwise between the margin and one minus that margin (`Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c`)](hyp:hOverlap); [both positive constants bound the binary covariate mass and the target covariate density pointwise (`Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2))) (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u`)](hyp:hBounds); [`μX` is a probability reference admitting the specified ten-dimensional nondegenerate slicing object](hyp:hNondeg); [`r` is positive](hyp:hr); [`ξ` lies strictly between one half and one](hyp:hξ); [`cmin` is positive](hyp:hFloor). Then [The original ATT assumptions yield the exact full-model control-mean lower rate in the singleton-lifted experiment,with original unsquared radius sequences and all orderings](goal). -/
lemma concrete_att_lifted_lower_rate {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      (applicationDensity μX (fun _ => True) (attTargetLaw P)) l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ cmin : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ) (hFloor : 0 < cmin) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{v+1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ConcreteLowerRate χ γ α model Phat Qhat ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let M : Set (PUnit.{v+1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let μ := (μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{v+1})
  let Phat : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{v+1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure (Bool × Bool)) (p R) AttScoreComponents.attMeanScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure PUnit.{v+1}) (attAlphaSlice x h k)
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q attGammaSlice attAlphaSlice (fun z h => h z) AttScoreComponents.attMeanScore χ false :=
    concrete_att_application_framework μX P phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u) (half_pos hell) PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) M model p q hAdAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hDeriv,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ attGammaSlice attAlphaSlice true false :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hSelf : p Phat=(fun o => phat (o.1.1,o.2)) := AttUniformNuisanceComponents.absent_anchor_value μX
    (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  let b₁ := max (2*u) ((2*u)/(ell/2))
  have hb₁ : ell/2 ≤ b₁ := by
    obtain ⟨o⟩ := P.nonempty
    have hL : ell/2 ≤ 2*u := by linarith [(hPoint o).1,(hPoint o).2,hBounds.2.1]
    exact hL.trans (le_max_left _ _)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨ell/2,b₁,hAnchor.2.1,hAnchor.2.2.1,half_pos hell,hb₁,?_,?_⟩
    · rw [hSelf]
      exact ae_of_all _ fun o => ⟨by linarith [(hPoint (o.1.1,o.2)).1],
        (hPoint (o.1.1,o.2)).2.trans ((by linarith [hBounds.2.1] : u ≤ 2*u).trans (le_max_left _ _))⟩
    · have hB := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u) (half_pos hell) Phat Qhat hAnchor.1
      filter_upwards [hB] with z hz
      change 2*(ell/2) ≤ q Qhat z ∧ q Qhat z ≤ (2*u)/(ell/2) at hz
      exact ⟨by linarith [hz.1],hz.2.trans (le_max_right _ _)⟩
  have hNontrivial : Assumptions.CondSpaceNontrivial μX := by
    simpa only [Assumptions.CondSpaceNontrivial,Definitions.NondegeneracyIndex] using Classical.choice hNondeg.2
  obtain ⟨_δ,_hδ,C,hC,hRate⟩ := MainMixedBias
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{v+1})) (μW := (Measure.count : Measure (Bool × Bool)))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := (fun z h => h z)) (ρ := AttScoreComponents.attMeanScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := attGammaSlice) (valueα := attAlphaSlice)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hDeriv)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hTargetC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ) (h_floorConstant := hFloor)
    (h_affine := AttScoreComponents.score_affine)
    (h_score := by simpa only [hModelEq] using hScore)
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  have hReg := AteConcreteApplicationComponents.example_regime_main_floor cmin εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hReg.1 hReg.2
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  simp only [hModelEq] at hBound
  change ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+0+(Real.sqrt n)⁻¹)) ≤ _
  simpa only [add_zero,csRiskAt,dif_pos hN] using hBound

end Papers.GeneralFunctional.AttApplicationComponents
