module
public import Papers.GeneralFunctional.ParametricPathComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- Assume [positivity of `a`](hyp:ha); [the quantified bounds `∀ (t : ℝ), |t| ≤ a → F t = A * t + B`](hyp:hF). Then [A locally affine scalar function has derivative whose derivative at zero is zero](goal).

In notation: `HasDerivAt (deriv F) 0 0`. -/
lemma local_affine_second_zero (F : ℝ → ℝ) (A B a : ℝ) (ha : 0 < a)
    (hF : ∀ t : ℝ, |t| ≤ a → F t=A*t+B) :
    HasDerivAt (deriv F) 0 0 := by
  have hD (t : ℝ) (ht : |t| < a) : HasDerivAt F A t := by
    have hAffine : HasDerivAt (fun x : ℝ => A*x+B) A t := by
      simpa only [Function.id_def,mul_one] using ((hasDerivAt_id t).const_mul A).add_const B
    apply hAffine.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with x hx
    exact hF x (abs_lt.mpr hx).le
  have hEq : deriv F =ᶠ[𝓝 (0 : ℝ)] (fun _ => A) := by
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with t ht
    exact (hD t (abs_lt.mpr ht)).deriv
  exact (hasDerivAt_const (0 : ℝ) A).congr_of_eventuallyEq hEq

/-- With [strict positivity of `a`](hyp:ha); [for every `(s : ℝ)`, whenever the bound `|s| ≤ a`, existence of `R` such that the equality `(↑R).toSignedMeasure = (↑P).toSignedMeasure + s • G`](hyp:hP); [for every `(s : ℝ)`, whenever the bound `|s| ≤ a`, existence of `S` such that the equality `(↑S).toSignedMeasure = (↑Q).toSignedMeasure + s • K`](hyp:hQ); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a`, the equality `χ (signedPathLaw P G t) (signedPathLaw Q K t) = A * t + B`](hyp:hAffine); [`(fun u => deriv (fun v => χ (signedTwoParameterLaw P G G u v) (signedTwoParameterLaw Q K K u v)) 0)` having derivative `D` at `0`](hyp:hSecond), [The exact identity `D = 0` holds](goal). -/
lemma diagonal_second_zero_of_affine {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) (G : SignedMeasure X) (K : SignedMeasure Y)
    (χ : ProbabilityMeasure X → ProbabilityMeasure Y → ℝ) (a A B D : ℝ) (ha : 0 < a)
    (hP : ∀ s : ℝ, |s| ≤ a → ∃ R : ProbabilityMeasure X,
      (R : Measure X).toSignedMeasure=(P : Measure X).toSignedMeasure+s • G)
    (hQ : ∀ s : ℝ, |s| ≤ a → ∃ S : ProbabilityMeasure Y,
      (S : Measure Y).toSignedMeasure=(Q : Measure Y).toSignedMeasure+s • K)
    (hAffine : ∀ t : ℝ, |t| ≤ a → χ (signedPathLaw P G t) (signedPathLaw Q K t)=A*t+B)
    (hSecond : HasDerivAt (fun u => deriv (fun v => χ (signedTwoParameterLaw P G G u v)
      (signedTwoParameterLaw Q K K u v)) 0) D 0) : D=0 := by
  have hDiag := Case1GapComponents.diagonal_scalar_second_derivative P Q G K χ (a/4) a 0 D
    (by positivity) (by simpa using (show 0 ≤ a/4 by positivity)) (by linarith) hP hQ
    (by simpa only [Case1GapComponents.signedPathLaw_time_zero] using hSecond)
  exact hDiag.unique (local_affine_second_zero _ A B a ha hAffine)

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents
open Case1GapComponents

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- With [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μ₁.prod μ₂).prod μW)`](hyp:h_normG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μ₁.prod μ₂)`](hyp:h_normK); [density representations for both anchor laws with one common positive lower bound and finite upper bound almost everywhere](hyp:h_density); [strict positivity of the density radius, path radius and four derivative-control constants for `r ct L₁ L₂ Lχ₂ Lχ₃`](hyp:h_neighborhood); [L2 membership and genuine first and mixed second L2 path derivatives of both nuisances at every regular base, with linear first derivatives and separate linearity of second derivatives on admitted direction pairs](hyp:h_nuisanceC2); [bounds on the sums of both first-derivative essential norms by the first coefficient times direction size and both second-derivative essential norms by the second coefficient times the two direction sizes, under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`](hyp:h_nuisanceBounds); [a bound on the sum of both L2 Taylor remainders by the quadratic coefficient times squared time and squared direction size under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`](hyp:h_remainder); [an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`](hyp:h_change); [actual first signed-law path derivatives on local directions and iterated mixed derivatives on admitted regular rectangles at every regular base for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`](hyp:h_targetC2); [a bilinear direction-size bound for the target Hessian and a path-change bound proportional to time and all three direction sizes for `μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`](hyp:h_hessian); [the raw slice class is convex and every member is integrable under the product reference (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [selected raw slice values representing the fixed fibre L2 maps and agreeing with the global nuisance-class restrictions almost everywhere for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`](hyp:h_slice); [on every model pair, a dense linear domain containing the regression and supporting moment linearity, a measurable score-derivative version that agrees with the density-defined derivative and is nonzero almost everywhere under the training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer giving a continuous extension of all domain target pairings](hyp:h_riesz); [absolute integrability of domain moments, their training Riesz products, true scores and every ordered cross-law auxiliary times score difference for `model γ α νm m₁ ρ domain`](hyp:h_integrable); [the target equals an integrable outer integral of the designated raw slice functional for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation); [admitted finite-norm rectangles have local integrable envelopes for the slice integrand and its genuine first and mixed derivatives (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [one jointly selected tuple of four finite feasible directions and a feasible parametric direction, with positive common radius, pointwise nuisance invariance, two-step rectangles and nonzero mixed and parametric derivatives](hyp:h_directions); [selected versions of the global and fibre L2 nuisance classes at every admissible raw presentation and measurability at statistical density choices for `μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`](hyp:h_owner); [the direction `d` has finite size and a positive feasible affine segment (`LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d`)](hyp:hd); [pointwise constancy of the selected regression along the training affine direction at every time in the given cap](hyp:hInv), [The actual diagonal target derivative along d is zero in the pointwise regression-invariant subcase](goal). -/
lemma invariant_target_diagonal_zero
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (hInv : Assumptions.TargetInvariantSubcase (p Phat) ct valueγ d.1) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d=0 := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let b := min δ ct
  have hb : 0 < b := lt_min hδ h_neighborhood.2.1
  have hbδ : b ≤ δ := min_le_left _ _
  have hbct : b ≤ ct := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hAt (t : ℝ) (ht : |t| ≤ b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans hbδ)
  have hInvAE (t : ℝ) (ht : |t| ≤ b) : γ (PF t) =ᵐ[(trainingMarginal (PF t) : Measure (Z₁ × Z₂))] γ Phat := by
    apply actual_invariant_gamma_ae μ₁ μ₂ μW M p q coupling γClass αClass Γγ Γα valueγ valueα h_owner
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) (γ Phat) (hAt t ht).1
    exact hInv t (ht.trans hbct)
  have hγAnchor : γ Phat ∈ domain := (h_riesz (Phat,Qhat) h_anchor.1).2.1
  have hFixed (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=∫ z, m₁ z (γ Phat) ∂(QF t : Measure (Z₁ × Z₂)) := by
    obtain ⟨_hDense,hγt,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L,_hLν,hExt⟩ := h_riesz (PF t,QF t) (hAt t ht).1.1
    exact target_integral_of_domain_ae (PF t) (QF t) m₁ γ (γ Phat) domain L hExt hγt hγAnchor (hInvAE t ht)
  have hP (t : ℝ) (ht : |t| ≤ b) : ∃ R : ProbabilityMeasure ((Z₁ × Z₂) × W),
      (R : Measure _).toSignedMeasure=(Phat : Measure _).toSignedMeasure+t • G := by
    obtain ⟨R,S,hR,_hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨R,hR⟩
  have hQ (t : ℝ) (ht : |t| ≤ b) : ∃ S : ProbabilityMeasure (Z₁ × Z₂),
      (S : Measure _).toSignedMeasure=(Qhat : Measure _).toSignedMeasure+t • K := by
    obtain ⟨R,S,_hR,hS,_hBase⟩ := hSeg t (ht.trans hbδ)
    exact ⟨S,hS⟩
  have hm : |(-b)| ≤ b := by rw [abs_neg,abs_of_pos hb]
  have hp : |b| ≤ b := by rw [abs_of_pos hb]
  have hMinus : Integrable (fun z => m₁ z (γ Phat)) (QF (-b) : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF (-b),QF (-b)) (hAt (-b) hm).1.1).1 _ hγAnchor).1
  have hPlus : Integrable (fun z => m₁ z (γ Phat)) (QF b : Measure (Z₁ × Z₂)) :=
    ((h_integrable (PF b,QF b) (hAt b hp).1.1).1 _ hγAnchor).1
  let Eminus := ∫ z, m₁ z (γ Phat) ∂(QF (-b) : Measure (Z₁ × Z₂))
  let Eplus := ∫ z, m₁ z (γ Phat) ∂(QF b : Measure (Z₁ × Z₂))
  let A := (Eplus-Eminus)/(2*b)
  let B := (Eplus+Eminus)/2
  have hAffine (t : ℝ) (ht : |t| ≤ b) : χ (PF t) (QF t)=A*t+B := by
    rw [hFixed t ht,signed_path_expectation_affine Qhat K b hb hQ (fun z => m₁ z (γ Phat)) hMinus hPlus t ht]
    dsimp only [A,B,Eminus,Eplus,QF]
    field_simp
    ring
  have hDiag := regular_segment_diagonal_rectangle μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ hSeg
  have hSecond := (h_targetC2 Phat Qhat (p Phat) (q Qhat) hBase).2 d hd d hd hDiag
  exact diagonal_second_zero_of_affine Phat Qhat G K χ b A B
    (targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d d) hb hP hQ hAffine hSecond

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- Assume [density of the raw function domain in the actual population L2 space (`Assumptions.IsDenseFunctionDomain P H`)](hyp:hDense); [agreement of the continuous linear functional with the integrated map on every L2 member of the raw function domain (`ExtendsDomainIntegral P H I L`)](hyp:hL); [agreement of the continuous linear functional with the integrated map on every L2 member of the raw function domain (`ExtendsDomainIntegral P H I K`)](hyp:hK). Then [Two continuous linear extensions agreeing on the dense function domain are equal](goal).

In notation: `L = K`. -/
lemma domain_extension_unique {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L K : StrongDual ℝ (PopulationL2 P))
    (hL : ExtendsDomainIntegral P H I L) (hK : ExtendsDomainIntegral P H I K) : L=K := by
  apply DFunLike.ext'
  apply Continuous.ext_on hDense.2.2.2.2 L.continuous K.continuous
  intro v hv
  obtain ⟨f,hf,hF,rfl⟩ := hv
  exact (hL f hf hF).trans (hK f hf hF).symm

/-- Assume [the family of finite Lp memberships `∀ f ∈ H, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), L (hf.toLp f)=I f`](hyp:hL). Then [The specified continuous linear operator extends the domain integral](goal).

The conclusion in notation is `ExtendsDomainIntegral P H I L`. -/
lemma extends_domain_of_witnesses {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (L : StrongDual ℝ (PopulationL2 P))
    (hL : ∀ f ∈ H, ∃ hf : MemLp f 2 (trainingMarginal P : Measure Z), L (hf.toLp f)=I f) :
    ExtendsDomainIntegral P H I L := by
  intro f hf hF
  obtain ⟨hG,hGVal⟩ := hL f hf
  exact hGVal

/-- Assume [the domain contains zero, is closed under addition and real scaling, consists of measurable population-L2 functions, and its classes are dense in population L2 (`Assumptions.IsDenseFunctionDomain P H`)](hyp:hDense); [the given continuous linear functional agrees with the designated integral on the L2 class of every domain function (`ExtendsDomainIntegral P H I L`)](hyp:hL). Then [The selected extended domain integral equals the given extending functional applied to the population L2 presentation class](goal). -/
lemma extended_domain_integral_eq {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L) (f : Z → ℝ) :
    extendedDomainIntegral P H I f=L (presentationL2 (trainingMarginal P : Measure Z) f) := by
  classical
  have hex : ∃ K : StrongDual ℝ (PopulationL2 P), ExtendsDomainIntegral P H I K := ⟨L,hL⟩
  have hChoose : Classical.choose hex=L :=
    domain_extension_unique P H I hDense _ L (Classical.choose_spec hex) hL
  unfold extendedDomainIntegral
  simp only [dif_pos hex,hChoose]

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- Assume [the scalar `c`](hyp:c), and [nonvanishing or inequality `c ≠ ⊤`](hyp:hc), and [the quantitative bound `μ ≤ c • ν`](hyp:hBound), and [finite Lp membership `MemLp f 2 ν`](hyp:hν), and [finite Lp membership `MemLp f 2 μ`](hyp:hμ). Then [The Lp measure-transfer map sends the source toLp representative to the target toLp representative](goal).

The conclusion in notation is `(Lp.LpToLpOfMeasureLeSMul hc hBound) (MemLp.toLp f hν) = MemLp.toLp f hμ`. -/
lemma lp_transfer_toLp {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f : X → ℝ) (hν : MemLp f 2 ν) (hμ : MemLp f 2 μ) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (hν.toLp f)=hμ.toLp f := by
  have hAC : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hBound
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul hc hBound (hν.toLp f)).trans
    ((hν.coeFn_toLp.filter_mono hAC.ae_le).trans hμ.coeFn_toLp.symm)

/-- Assume [the extended nonnegative parameter `c`](hyp:c); [`c` differs from `⊤`](hyp:hc); [`μ` is at most `c • ν`](hyp:hBound); [`f` belongs to L`2` under `ν`](hyp:hν). Then [The canonical L2 transfer under measure domination sends the presentation class of `f` under `ν` to its presentation class under `μ`](goal). -/
lemma lp_transfer_presentation {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f : X → ℝ) (hν : MemLp f 2 ν) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=presentationL2 μ f := by
  have hμ : MemLp f 2 μ := hν.of_measure_le_smul hc hBound
  simp only [presentationL2,dif_pos hν,dif_pos hμ]
  exact lp_transfer_toLp μ ν c hc hBound f hν hμ

/-- With [`p` representing the density of `P` relative to `μ`](hyp:hp); [for almost every `x` under `μ`, the bound `p x ≤ C`](hyp:hUpper), [The bound `↑P ≤ ENNReal.ofReal C • μ` holds](goal). -/
lemma measure_domination_of_density_upper {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : ProbabilityMeasure X) (p : X → ℝ)
    (hp : RepresentsDensity μ P p) (C : ℝ) (hUpper : ∀ᵐ x ∂μ, p x ≤ C) :
    (P : Measure X) ≤ ENNReal.ofReal C • μ := by
  calc
    _ = μ.withDensity (fun x => ENNReal.ofReal (p x)) := hp.2.2.symm
    _ ≤ μ.withDensity (fun _ => ENNReal.ofReal C) := withDensity_mono (hUpper.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = _ := withDensity_const _

/-- Assume [the density representation `RepresentsDensity (μZ.prod μW) P p`](hyp:hp), and [the density representation `RepresentsDensity μZ Q q`](hyp:hq), and [positivity `0 < b₀`](hyp:hb₀), and [the almost-everywhere bounds `∀ᵐ o ∂μZ.prod μW, b₀ ≤ p o`](hyp:hLower), and [the almost-everywhere bounds `∀ᵐ o ∂μZ.prod μW, p o ≤ b₁`](hyp:hUpper). Then [The actual training marginal is dominated by some finite scalar multiple of the reference measure](goal).

The conclusion in notation is `∃ C, C ≠ ⊤ ∧ ↑(trainingMarginal P) ≤ C • μZ`. -/
lemma anchor_marginal_reference_domination {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μZ : Measure Z) (μW : Measure W) [SigmaFinite μZ] [SigmaFinite μW]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (p : Z × W → ℝ) (q : Z → ℝ)
    (hp : RepresentsDensity (μZ.prod μW) P p) (hq : RepresentsDensity μZ Q q)
    (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (hLower : ∀ᵐ o ∂μZ.prod μW, b₀ ≤ p o)
    (hUpper : ∀ᵐ o ∂μZ.prod μW, p o ≤ b₁) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (trainingMarginal P : Measure Z) ≤ C • μZ := by
  let : IsFiniteMeasure (μZ.prod μW) := ParametricPathComponents.reference_finite_of_positive_density (μZ.prod μW) P p hp b₀ hb₀ hLower
  have hZ : μZ univ ≠ 0 := by
    intro hz
    have hμ : μZ=0 := Measure.measure_univ_eq_zero.mp hz
    have hmass := GeneralUpperBiasComponents.represented_density_mass μZ Q q hq
    rw [hμ,integral_zero_measure] at hmass
    norm_num at hmass
  have hProd : μZ univ*μW univ < ⊤ := by
    have hh : (μZ.prod μW) (univ ×ˢ univ) < ⊤ := measure_lt_top _ _
    simpa only [Measure.prod_prod] using hh
  have hW : μW univ ≠ ⊤ := by
    intro hw
    rw [hw,ENNReal.mul_top hZ] at hProd
    exact lt_irrefl _ hProd
  let C := ENNReal.ofReal b₁*μW univ
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW
  have hJoint := measure_domination_of_density_upper (μZ.prod μW) P p hp b₁ hUpper
  have hMarg := Measure.map_mono hJoint (measurable_fst : Measurable (Prod.fst : Z × W → Z))
  refine ⟨C,hc,?_⟩
  change Measure.map Prod.fst (P : Measure (Z × W)) ≤ C • μZ
  simpa only [Measure.map_smul,Measure.map_fst_prod,smul_smul] using hMarg

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- With [strict positivity of `a`](hyp:ha); [`(Definitions.affineDensity q k (-a))` representing the density of `Qminus` relative to `μ`](hyp:hMinus); [`(Definitions.affineDensity q k a)` representing the density of `Qplus` relative to `μ`](hyp:hPlus); [absolute integrability of `F` under `↑Qminus`](hyp:hFm); [absolute integrability of `F` under `↑Qplus`](hyp:hFp), [The product F·k is integrable under μ, and the expectation of F under Qplus minus its expectation under Qminus equals 2a times the μ-integral of F·k](goal). -/
lemma endpoint_integral_difference {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Qminus Qplus : ProbabilityMeasure Z) (q k : Z → ℝ) (a : ℝ) (ha : 0 < a)
    (hMinus : RepresentsDensity μ Qminus (Definitions.affineDensity q k (-a)))
    (hPlus : RepresentsDensity μ Qplus (Definitions.affineDensity q k a))
    (F : Z → ℝ) (hFm : Integrable F (Qminus : Measure Z)) (hFp : Integrable F (Qplus : Measure Z)) :
    Integrable (fun z => F z*k z) μ ∧
      (∫ z, F z ∂(Qplus : Measure Z))-(∫ z, F z ∂(Qminus : Measure Z))=
        (2*a)*(∫ z, F z*k z ∂μ) := by
  have hM := (GeneralUpperBiasComponents.represented_integrable_iff μ Qminus _ F hMinus).mp hFm
  have hP := (GeneralUpperBiasComponents.represented_integrable_iff μ Qplus _ F hPlus).mp hFp
  have hDiff (z : Z) : F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z=(2*a)*(F z*k z) := by
    dsimp only [Definitions.affineDensity]
    ring
  have hKI : Integrable (fun z => F z*k z) μ := by
    apply ((hP.sub hM).div_const (2*a)).congr
    apply Filter.Eventually.of_forall
    intro z
    change (F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z)/(2*a)=F z*k z
    rw [hDiff]
    field_simp
  refine ⟨hKI,?_⟩
  have hSub : (∫ z, F z*Definitions.affineDensity q k a z ∂μ)-
      (∫ z, F z*Definitions.affineDensity q k (-a) z ∂μ)=
      ∫ z, F z*Definitions.affineDensity q k a z-F z*Definitions.affineDensity q k (-a) z ∂μ :=
    (integral_sub hP hM).symm
  rw [GeneralUpperBiasComponents.represented_integral μ Qplus _ F hPlus,
    GeneralUpperBiasComponents.represented_integral μ Qminus _ F hMinus,hSub]
  calc
    _ = ∫ z, (2*a)*(F z*k z) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hDiff)
    _ = _ := by rw [integral_const_mul]

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents
/-- Assume [`a` is positive](hyp:ha); [`(Definitions.affineDensity q k (-a))` represents the density of `Qminus` relative to `μ`](hyp:hQminus); [`(Definitions.affineDensity q k a)` represents the density of `Qplus` relative to `μ`](hyp:hQplus); [the given continuous linear functional agrees with the designated integral on the L2 class of every domain function (`ExtendsDomainIntegral Pminus H (fun f => ∫ z, m₁ z f ∂(Qminus : Measure Z)) Lminus`)](hyp:hLminus); [the given continuous linear functional agrees with the designated integral on the L2 class of every domain function (`ExtendsDomainIntegral Pplus H (fun f => ∫ z, m₁ z f ∂(Qplus : Measure Z)) Lplus`)](hyp:hLplus); [for every `f ∈ H`, `(fun z => m₁ z f)` is integrable under `(Qminus : Measure Z)`](hyp:hIminus); [for every `f ∈ H`, `(fun z => m₁ z f)` is integrable under `(Qplus : Measure Z)`](hyp:hIplus); [the extended nonnegative parameters `Cm Cp`](hyp:Cm,Cp); [`Cm` differs from `⊤`](hyp:hCm); [`Cp` differs from `⊤`](hyp:hCp); [`(trainingMarginal Pminus : Measure Z)` is at most `Cm • (trainingMarginal P₀ : Measure Z)`](hyp:hBm); [`(trainingMarginal Pplus : Measure Z)` is at most `Cp • (trainingMarginal P₀ : Measure Z)`](hyp:hBp). Then [The endpoint integral extensions give a continuous population-L2 extension of the direction-density-weighted operator integral at the base law](goal). -/
lemma directional_extension_from_endpoints {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) (P₀ Pminus Pplus : ProbabilityMeasure (Z × W))
    (Qminus Qplus : ProbabilityMeasure Z) (q k : Z → ℝ) (a : ℝ) (ha : 0 < a)
    (hQminus : RepresentsDensity μ Qminus (Definitions.affineDensity q k (-a)))
    (hQplus : RepresentsDensity μ Qplus (Definitions.affineDensity q k a))
    (H : Set (Z → ℝ)) (m₁ : Z → (Z → ℝ) → ℝ)
    (Lminus : StrongDual ℝ (PopulationL2 Pminus)) (Lplus : StrongDual ℝ (PopulationL2 Pplus))
    (hLminus : ExtendsDomainIntegral Pminus H (fun f => ∫ z, m₁ z f ∂(Qminus : Measure Z)) Lminus)
    (hLplus : ExtendsDomainIntegral Pplus H (fun f => ∫ z, m₁ z f ∂(Qplus : Measure Z)) Lplus)
    (hIminus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qminus : Measure Z))
    (hIplus : ∀ f ∈ H, Integrable (fun z => m₁ z f) (Qplus : Measure Z))
    (Cm Cp : ℝ≥0∞) (hCm : Cm ≠ ⊤) (hCp : Cp ≠ ⊤)
    (hBm : (trainingMarginal Pminus : Measure Z) ≤ Cm • (trainingMarginal P₀ : Measure Z))
    (hBp : (trainingMarginal Pplus : Measure Z) ≤ Cp • (trainingMarginal P₀ : Measure Z)) :
    ∃ L : StrongDual ℝ (PopulationL2 P₀),
      ExtendsDomainIntegral P₀ H (fun f => ∫ z, m₁ z f*k z ∂μ) L := by
  let Tm : PopulationL2 P₀ →L[ℝ] PopulationL2 Pminus := Lp.LpToLpOfMeasureLeSMul hCm hBm
  let Tp : PopulationL2 P₀ →L[ℝ] PopulationL2 Pplus := Lp.LpToLpOfMeasureLeSMul hCp hBp
  let L : StrongDual ℝ (PopulationL2 P₀) := (2*a)⁻¹ • (Lplus.comp Tp-Lminus.comp Tm)
  refine ⟨L,?_⟩
  intro f hf hF₀
  have hFm : MemLp f 2 (trainingMarginal Pminus : Measure Z) := hF₀.of_measure_le_smul hCm hBm
  have hFp : MemLp f 2 (trainingMarginal Pplus : Measure Z) := hF₀.of_measure_le_smul hCp hBp
  have hVm : Lminus (Tm (hF₀.toLp f))=∫ z, m₁ z f ∂(Qminus : Measure Z) := by
    rw [show Tm (hF₀.toLp f)=hFm.toLp f from lp_transfer_toLp _ _ Cm hCm hBm f hF₀ hFm]
    exact hLminus f hf hFm
  have hVp : Lplus (Tp (hF₀.toLp f))=∫ z, m₁ z f ∂(Qplus : Measure Z) := by
    rw [show Tp (hF₀.toLp f)=hFp.toLp f from lp_transfer_toLp _ _ Cp hCp hBp f hF₀ hFp]
    exact hLplus f hf hFp
  have hDiff := endpoint_integral_difference μ Qminus Qplus q k a ha hQminus hQplus (fun z => m₁ z f) (hIminus f hf) (hIplus f hf)
  change (2*a)⁻¹*(Lplus (Tp (hF₀.toLp f))-Lminus (Tm (hF₀.toLp f)))=∫ z, m₁ z f*k z ∂μ
  rw [hVm,hVp,hDiff.2]
  field_simp
end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- With [`g` having derivative `v` at `0`](hyp:hg), [The conclusion gives `(fun t => A (g t) + t * B (g t))` having derivative `(A v + B (g 0))` at `0`](goal). -/
lemma affine_functional_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : StrongDual ℝ E) (g : ℝ → E) (v : E) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => A (g t)+t*B (g t)) (A v+B (g 0)) 0 := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  have hA : HasDerivAt (fun t => A (g t)) (A v) 0 := A.hasFDerivAt.comp_hasDerivAt 0 hg
  have hB : HasDerivAt (fun t => B (g t)) (B v) 0 := B.hasFDerivAt.comp_hasDerivAt 0 hg
  have hSum : HasDerivAt (fun t => A (g t)+t*B (g t))
      (A v+(1*B (g 0)+0*B v)) 0 := hA.add ((hasDerivAt_id (0 : ℝ)).mul hB)
  simpa only [one_mul,zero_mul,add_zero] using hSum

/-- Assume [`a` is positive](hyp:ha); [for every `s : ℝ`, `|s|` is strictly less than `a` implies `(g s)` has derivative `(u s)` at `0`](hyp:hInner); [`u` has derivative `du` at `0`](hyp:hOuter); [`(fun s => g s 0)` has derivative `v` at `0`](hyp:hBase). Then [The mixed derivative of the affine combination of linear functionals is `A du + B (u 0) + C v`](goal). -/
lemma affine_functional_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : StrongDual ℝ E) (g : ℝ → ℝ → E) (u : ℝ → E) (du v : E)
    (a : ℝ) (ha : 0 < a)
    (hInner : ∀ s : ℝ, |s| < a → HasDerivAt (g s) (u s) 0)
    (hOuter : HasDerivAt u du 0) (hBase : HasDerivAt (fun s => g s 0) v 0) :
    HasDerivAt (fun s => deriv (fun t => A (g s t)+s*B (g s t)+t*C (g s t)) 0)
      (A du+B (u 0)+C v) 0 := by
  let : NormedAlgebra ℝ ℝ := NormedAlgebra.id ℝ
  have hValue (s : ℝ) (hs : |s| < a) :
      HasDerivAt (fun t => A (g s t)+s*B (g s t)+t*C (g s t))
        (A (u s)+s*B (u s)+C (g s 0)) 0 := by
    have hA : HasDerivAt (fun t => A (g s t)) (A (u s)) 0 := A.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hB : HasDerivAt (fun t => B (g s t)) (B (u s)) 0 := B.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hC : HasDerivAt (fun t => C (g s t)) (C (u s)) 0 := C.hasFDerivAt.comp_hasDerivAt 0 (hInner s hs)
    have hSum : HasDerivAt (fun t => A (g s t)+s*B (g s t)+t*C (g s t))
        (A (u s)+s*B (u s)+(1*C (g s 0)+0*C (u s))) 0 :=
      (hA.add (hB.const_mul s)).add ((hasDerivAt_id (0 : ℝ)).mul hC)
    simpa only [one_mul,zero_mul,add_zero] using hSum
  have hA : HasDerivAt (fun s => A (u s)) (A du) 0 := A.hasFDerivAt.comp_hasDerivAt 0 hOuter
  have hB : HasDerivAt (fun s => B (u s)) (B du) 0 := B.hasFDerivAt.comp_hasDerivAt 0 hOuter
  have hC : HasDerivAt (fun s => C (g s 0)) (C v) 0 := C.hasFDerivAt.comp_hasDerivAt 0 hBase
  have hDerivative : HasDerivAt (fun s => A (u s)+s*B (u s)+C (g s 0))
      (A du+B (u 0)+C v) 0 := by
    have hSum : HasDerivAt (fun s => A (u s)+s*B (u s)+C (g s 0))
        (A du+(1*B (u 0)+0*B du)+C v) 0 :=
      (hA.add ((hasDerivAt_id (0 : ℝ)).mul hB)).add hC
    simpa only [one_mul,zero_mul,add_zero] using hSum
  apply hDerivative.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
  exact (hValue s (abs_lt.mpr hs)).deriv

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- With [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μ₁.prod μ₂).prod μW) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μ₁.prod μ₂) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d`](hyp:hd), [The bound `eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d) ∧ eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d)` holds](goal). -/
lemma finite_direction_density_le_norm {Z₁ Z₂ W : Type*}
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞) (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG) (hK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (d : RawDirection (Z₁ × Z₂) W)
    (hd : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK d) :
    eLpNorm d.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d) ∧
      eLpNorm d.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d) := by
  have hSum : ENNReal.ofReal (rawDirectionNorm μ₁ μ₂ μW normG normK d)=
      normG (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)+normK ((μ₁.prod μ₂).withDensityᵥ d.2) :=
    ENNReal.ofReal_toReal hd.2.2.2.2.ne
  rw [hSum]
  exact ⟨(hG.2.2.2.2 d.1 hd.2.1).trans (le_add_right le_rfl),
    (hK.2.2.2.2 d.2 hd.2.2.2.1).trans (le_add_left le_rfl)⟩

/-- Assume [the numerical bounds `eLpNorm g ⊤ μ ≤ ENNReal.ofReal n`](hyp:hNorm). Then [The distance from an affine density to its base is bounded by absolute time times the direction bound](goal).

In notation: `densityDistance μ (Definitions.affineDensity p g t) p ≤ ENNReal.ofReal (|t| * n)`. -/
lemma single_density_distance_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p g : X → ℝ) (n t : ℝ) (hNorm : eLpNorm g ⊤ μ ≤ ENNReal.ofReal n) :
    densityDistance μ (Definitions.affineDensity p g t) p ≤ ENNReal.ofReal (|t| *n) := by
  have heq : (fun x => Definitions.affineDensity p g t x-p x)=t • g := by
    funext x
    dsimp only [Definitions.affineDensity,Pi.smul_apply,smul_eq_mul]
    ring
  unfold densityDistance
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
  exact (mul_le_mul' le_rfl hNorm).trans_eq (ENNReal.ofReal_mul (abs_nonneg t)).symm

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
omit [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW] in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [a common tuple of finite feasible directions with the designated raw-nuisance invariance, two shared feasible rectangles, nonzero mixed curvature, and a nonzero parametric first derivative (`Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ valueγ valueα`)](hyp:h_directions), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d`)](hyp:hd). Then [There is a continuous linear extension of the specified local-direction integral, and its integrand is integrable for every function in the domain](goal).

The conclusion in notation is `∃ L, ExtendsDomainIntegral Phat domain (fun f => ∫ (z : Z₁ × Z₂), m₁ z f * d.2 z ∂μ₁.prod μ₂) L ∧ ∀ f ∈ domain, Integrable (fun z => m₁ z f * d.2 z) (μ₁.prod μ₂)`. -/
lemma local_direction_integral_extension
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    ∃ L : StrongDual ℝ (PopulationL2 Phat),
      ExtendsDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂) L ∧
      ∀ f ∈ domain, Integrable (fun z => m₁ z f*d.2 z) (μ₁.prod μ₂) := by
  classical
  obtain ⟨b₀,b₁,hDens⟩ := h_density
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK d
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  let C := max 1 n
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := min δ (b₀/(2*C))
  have ha : 0 < a := lt_min hδ (div_pos hDens.2.2.1 (by positivity))
  have haδ : a ≤ δ := min_le_left _ _
  have haCap : a ≤ b₀/(2*C) := min_le_right _ _
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  have hAt (t : ℝ) (ht : |t| ≤ a) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.trans haδ)
  have hDir := finite_direction_density_le_norm μ₁ μ₂ μW normG normK h_normG h_normK d hd.1
  have hTrain (t : ℝ) (ht : |t| ≤ a) : (PF t : Measure ((Z₁ × Z₂) × W)) ≤ (2 : ℝ≥0∞) • (Phat : Measure _) := by
    have hStep := single_density_distance_le ((μ₁.prod μ₂).prod μW) (p Phat) d.1 n t hDir.1
    have htn : |t| *n ≤ b₀ := by
      have htC := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) n) (abs_nonneg t)
      have haC := (le_div_iff₀ (by positivity : 0 < 2*C)).mp haCap
      have htt := mul_le_mul_of_nonneg_right ht hC.le
      change |t| *n ≤ |t| *C at htC
      nlinarith [hDens.2.2.1]
    exact Case1FeasibilityComponents.measure_le_twice ((μ₁.prod μ₂).prod μW) Phat (PF t) (p Phat)
      (Definitions.affineDensity (p Phat) d.1 t) hDens.1 (hAt t ht).1.2.1 b₀ hDens.2.2.1
      (hDens.2.2.2.2.1.mono fun _ hx => hx.1) (hStep.trans (ENNReal.ofReal_le_ofReal htn))
  have hm : |(-a)| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hp : |a| ≤ a := by rw [abs_of_pos ha]
  obtain ⟨_hDenseM,_hγM,_hLinearM,_hMeasM,_hNZM,_hEqM,_hAM,_hνM,Lm,_hRepM,hExtM⟩ :=
    h_riesz (PF (-a),QF (-a)) (hAt (-a) hm).1.1
  obtain ⟨_hDenseP,_hγP,_hLinearP,_hMeasP,_hNZP,_hEqP,_hAP,_hνP,Lp,_hRepP,hExtP⟩ :=
    h_riesz (PF a,QF a) (hAt a hp).1.1
  have hLm := extends_domain_of_witnesses (PF (-a)) domain (fun f => ∫ z, m₁ z f ∂(QF (-a) : Measure _)) Lm hExtM
  have hLp := extends_domain_of_witnesses (PF a) domain (fun f => ∫ z, m₁ z f ∂(QF a : Measure _)) Lp hExtP
  have hIm (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF (-a) : Measure _) :=
    ((h_integrable (PF (-a),QF (-a)) (hAt (-a) hm).1.1).1 f hf).1
  have hIp (f : Z₁ × Z₂ → ℝ) (hf : f ∈ domain) : Integrable (fun z => m₁ z f) (QF a : Measure _) :=
    ((h_integrable (PF a,QF a) (hAt a hp).1.1).1 f hf).1
  have hQm := (hAt (-a) hm).1.2.2.1
  have hQp := (hAt a hp).1.2.2.1
  obtain ⟨L,hL⟩ := directional_extension_from_endpoints (μ₁.prod μ₂) Phat (PF (-a)) (PF a) (QF (-a)) (QF a)
    (q Qhat) d.2 a ha hQm hQp domain m₁ Lm Lp hLm hLp hIm hIp 2 2 (by norm_num) (by norm_num)
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF (-a)) (hTrain (-a) hm))
    (Case1FeasibilityComponents.training_marginal_domination Phat (PF a) (hTrain a hp))
  refine ⟨L,hL,?_⟩
  intro f hf
  exact (endpoint_integral_difference (μ₁.prod μ₂) (QF (-a)) (QF a) (q Qhat) d.2 a ha hQm hQp
    (fun z => m₁ z f) (hIm f hf) (hIp f hf)).1

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

/-- With [the parameter `c` in `ENNReal`](hyp:c); [finiteness of `c`](hyp:hc); [the bound `μ ≤ c • ν`](hyp:hBound), [The exact identity `(Lp.LpToLpOfMeasureLeSMul hc hBound) v = presentationL2 μ ↑↑v` holds](goal). -/
lemma lp_transfer_coe_class {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν) (v : Lp ℝ 2 ν) :
    Lp.LpToLpOfMeasureLeSMul hc hBound v=presentationL2 μ (v : X → ℝ) := by
  have hf : MemLp (v : X → ℝ) 2 ν := Lp.memLp v
  have heq : presentationL2 ν (v : X → ℝ)=v := by
    simp only [presentationL2,dif_pos hf]
    exact Lp.toLp_coeFn v hf
  have h := TargetDifferentialComponents.lp_transfer_presentation μ ν c hc hBound (v : X → ℝ) hf
  rwa [heq] at h

/-- Assume [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ Q₀ q`)](hyp:hQ₀); [representation of the probability law by the raw density relative to its reference measure (`RepresentsDensity μ Qt (Definitions.affineDensity q k t)`)](hyp:hQt); [absolute integrability (`Integrable F ↑Q₀`)](hyp:hF); [absolute integrability (`Integrable (fun z => F z * k z) μ`)](hyp:hK). Then [An integrable affine signed-density change gives the affine integral identity under the actual probability endpoints](goal).

In notation: `∫ (z : Z), F z ∂↑Qt = ∫ (z : Z), F z ∂↑Q₀ + t * ∫ (z : Z), F z * k z ∂μ`. -/
lemma affine_measure_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Q₀ Qt : ProbabilityMeasure Z) (q k : Z → ℝ) (t : ℝ)
    (hQ₀ : RepresentsDensity μ Q₀ q) (hQt : RepresentsDensity μ Qt (Definitions.affineDensity q k t))
    (F : Z → ℝ) (hF : Integrable F (Q₀ : Measure Z)) (hK : Integrable (fun z => F z*k z) μ) :
    (∫ z, F z ∂(Qt : Measure Z))=(∫ z, F z ∂(Q₀ : Measure Z))+t*(∫ z, F z*k z ∂μ) := by
  have hBase := (GeneralUpperBiasComponents.represented_integrable_iff μ Q₀ q F hQ₀).mp hF
  rw [GeneralUpperBiasComponents.represented_integral μ Qt _ F hQt,
    GeneralUpperBiasComponents.represented_integral μ Q₀ q F hQ₀]
  have heq : (fun z => F z*Definitions.affineDensity q k t z)=(fun z => F z*q z+t*(F z*k z)) := by
    funext z
    dsimp only [Definitions.affineDensity]
    ring
  rw [heq,integral_add hBase (hK.const_mul t),integral_const_mul]

/-- Assume [`q` represents the density of `Q₀` relative to `μ`](hyp:hQ₀); [`(Definitions.twoParameterDensity q k l s t)` represents the density of `Qst` relative to `μ`](hyp:hQst); [`F` is integrable under `(Q₀ : Measure Z)`](hyp:hF); [`(fun z => F z*k z)` is integrable under `μ`](hyp:hK); [`(fun z => F z*l z)` is integrable under `μ`](hyp:hL). Then [Integration under the two-parameter probability law equals the base integral plus the two time-weighted direction-density integrals](goal). -/
lemma rectangle_measure_integral {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (Q₀ Qst : ProbabilityMeasure Z) (q k l : Z → ℝ) (s t : ℝ)
    (hQ₀ : RepresentsDensity μ Q₀ q) (hQst : RepresentsDensity μ Qst (Definitions.twoParameterDensity q k l s t))
    (F : Z → ℝ) (hF : Integrable F (Q₀ : Measure Z))
    (hK : Integrable (fun z => F z*k z) μ) (hL : Integrable (fun z => F z*l z) μ) :
    (∫ z, F z ∂(Qst : Measure Z))=(∫ z, F z ∂(Q₀ : Measure Z))+
      s*(∫ z, F z*k z ∂μ)+t*(∫ z, F z*l z ∂μ) := by
  have hBase := (GeneralUpperBiasComponents.represented_integrable_iff μ Q₀ q F hQ₀).mp hF
  rw [GeneralUpperBiasComponents.represented_integral μ Qst _ F hQst,
    GeneralUpperBiasComponents.represented_integral μ Q₀ q F hQ₀]
  have heq : (fun z => F z*Definitions.twoParameterDensity q k l s t z)=
      (fun z => F z*q z+s*(F z*k z)+t*(F z*l z)) := by
    funext z
    dsimp only [Definitions.twoParameterDensity]
    ring
  have hFirst : Integrable (fun z => F z*q z+s*(F z*k z)) μ := hBase.add (hK.const_mul s)
  rw [heq,integral_add hFirst (hL.const_mul t),
    integral_add hBase (hK.const_mul s),integral_const_mul,integral_const_mul]

end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents
/-- Assume [the extended nonnegative scalar `c`](hyp:c); [nonvanishing `c ≠ ⊤`](hyp:hc); [the numerical bounds `μ ≤ c • ν`](hyp:hBound); [finite Lp membership (`MemLp f 2 ν`)](hyp:hF); [finite Lp membership (`MemLp g 2 μ`)](hyp:hG); [almost-everywhere equality `f =ᵐ[ν] g`](hyp:hAE). Then [The dominated-measure L2 transfer of the reference presentation class equals the actual target-measure class of the almost-everywhere matching raw version](goal).

In notation: `(Lp.LpToLpOfMeasureLeSMul hc hBound) (presentationL2 ν f) = MemLp.toLp g hG`. -/
lemma lp_transfer_raw_version {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : μ ≤ c • ν)
    (f g : X → ℝ) (hF : MemLp f 2 ν) (hG : MemLp g 2 μ) (hAE : f =ᵐ[ν] g) :
    Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=hG.toLp g := by
  have hFμ : MemLp f 2 μ := hF.of_measure_le_smul hc hBound
  have hAC : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hBound
  have hT : Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f)=hFμ.toLp f := by
    rw [presentationL2,dif_pos hF]
    exact TargetDifferentialComponents.lp_transfer_toLp μ ν c hc hBound f hF hFμ
  exact hT.trans (hFμ.toLp_congr hG (hAE.filter_mono hAC.ae_le))

/-- Assume [a real linear domain of measurable square-integrable functions whose L2 classes are dense (`Assumptions.IsDenseFunctionDomain P H`)](hyp:hDense), and [agreement of the specified continuous linear functional with the domain integral (`ExtendsDomainIntegral P H I L`)](hyp:hL), and [the scalar `c`](hyp:c), and [nonvanishing or inequality `c ≠ ⊤`](hyp:hc), and [the quantitative bound `(trainingMarginal P : Measure Z) ≤ c • ν`](hyp:hBound), and [finite Lp membership `MemLp f 2 ν`](hyp:hF), and [membership or inclusion `g ∈ H`](hyp:hg), and [almost-everywhere equality `f =ᵐ[ν] g`](hyp:hAE). Then [The transferred L2 presentation is mapped by the displayed continuous linear operator to the specified domain integral](goal).

The conclusion in notation is `(L ∘SL Lp.LpToLpOfMeasureLeSMul hc hBound) (presentationL2 ν f) = I g`. -/
lemma domain_operator_raw_presentation {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L)
    (ν : Measure Z) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : (trainingMarginal P : Measure Z) ≤ c • ν)
    (f g : Z → ℝ) (hF : MemLp f 2 ν) (hg : g ∈ H) (hAE : f =ᵐ[ν] g) :
    (L.comp (Lp.LpToLpOfMeasureLeSMul hc hBound)) (presentationL2 ν f)=I g := by
  have hG : MemLp g 2 (trainingMarginal P : Measure Z) := (hDense.2.2.2.1 g hg).2
  change L (Lp.LpToLpOfMeasureLeSMul hc hBound (presentationL2 ν f))=I g
  rw [lp_transfer_raw_version _ ν c hc hBound f g hF hG hAE]
  exact hL g hg hG

/-- Assume [density of the raw function domain in the actual population L2 space (`Assumptions.IsDenseFunctionDomain P H`)](hyp:hDense); [agreement of the continuous linear functional with the integrated map on every L2 member of the raw function domain (`ExtendsDomainIntegral P H I L`)](hyp:hL); [the extended nonnegative scalar `c`](hyp:c); [nonvanishing `c ≠ ⊤`](hyp:hc); [the numerical bounds `↑(trainingMarginal P) ≤ c • ν`](hyp:hBound). Then [The extended domain integral of the represented L2 function equals the continuous linear extension composed with the dominated-measure L2 transfer](goal).

In notation: `extendedDomainIntegral P H I ↑↑v = (L ∘SL Lp.LpToLpOfMeasureLeSMul hc hBound) v`. -/
lemma extended_integral_ref_class {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (H : Set (Z → ℝ)) (I : (Z → ℝ) → ℝ)
    (hDense : Assumptions.IsDenseFunctionDomain P H)
    (L : StrongDual ℝ (PopulationL2 P)) (hL : ExtendsDomainIntegral P H I L)
    (ν : Measure Z) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hBound : (trainingMarginal P : Measure Z) ≤ c • ν)
    (v : Lp ℝ 2 ν) :
    extendedDomainIntegral P H I (v : Z → ℝ)=(L.comp (Lp.LpToLpOfMeasureLeSMul hc hBound)) v := by
  rw [TargetDifferentialComponents.extended_domain_integral_eq P H I hDense L hL]
  change L (presentationL2 _ (v : Z → ℝ))=L (Lp.LpToLpOfMeasureLeSMul hc hBound v)
  rw [lp_transfer_coe_class _ ν c hc hBound v]
end Papers.GeneralFunctional.TargetDifferentialComponents

namespace Papers.GeneralFunctional.TargetDifferentialComponents

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK); [existence of valid anchor density representations with a common positive lower bound and finite upper bound almost everywhere (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density); [positivity of the regularity radii and derivative-bound constants (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood); [existence of both nuisance statistical L2 directional derivatives, with first-derivative linearity and mixed-derivative bilinearity on the admitted directions and rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2); [uniform first and mixed second nuisance derivative bounds with their direction-norm factors (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds); [the two nuisance L2 Taylor remainder bounds along admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder); [the nuisance first-derivative change bounds along admitted paths (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change); [twice differentiability of the target along admissible density paths (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r`)](hyp:h_targetC2); [the target second derivative bounds and their change bounds (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) r ct Lχ₂ Lχ₃`)](hyp:h_hessian); [convexity of the raw conditional density slice class (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex); [almost-everywhere agreement of global nuisance classes with their conditional-slice constructions (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice); [the common dense function domain, continuous linear moment extension, its Riesz representation, and the score-derivative identity (`Assumptions.LinearRieszObjects μW (feasibleModel μ₁ μ₂ μW M p q coupling) p (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm νρ m₁ ρ domain`)](hyp:h_riesz); [integrability of the domain target moments, Riesz products, true score, and cross-law auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable (feasibleModel μ₁ μ₂ μW M p q coupling) (fun P => Definitions.selectedGamma valueγ (p P)) (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q)) νm m₁ ρ domain`)](hyp:h_integrable); [the target representation as the integral of conditional slice functionals (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) m₁ (fun P => Definitions.selectedGamma valueγ (p P)) Φ`)](hyp:h_representation); [one common almost-everywhere set, parameter neighborhood, and integrable derivative envelopes for each fixed admissible slice path (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated); [existence of the designated feasible main-direction tuple with pointwise raw nuisance invariance (`Assumptions.MainDirectionsExist μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) Phat Qhat p q (p Phat) (q Qhat) normG normK (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) valueγ valueα`)](hyp:h_directions); [global and fibre selected-L2-version agreement on every admissible presentation, and measurability at the statistical density selectors (`Assumptions.BkOwner1 μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner); [local admissibility and finite norms of the density direction (`LocalDirection μ₁ μ₂ μW M (feasibleModel μ₁ μ₂ μW M p q coupling) (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d`)](hyp:hd). Then [The actual first Cs target derivative equals the continuous extension applied to the first regression derivative plus the integral of the anchor moment map against the target density direction](goal).

In notation: `targetFirstRaw μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d = extendedDomainIntegral Phat domain (fun f => ∫ (z : Z₁ × Z₂), m₁ z f ∂↑Qhat) (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) + ∫ (z : Z₁ × Z₂), m₁ z ((fun P => Definitions.selectedGamma valueγ (p P)) Phat) * d.2 z ∂μ₁.prod μ₂`. -/
lemma actual_target_first
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d) :
    targetFirstRaw μ₁ μ₂ μW Phat Qhat χ d =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+
      ∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨a,ha,hMem⟩,hg⟩ := hC2.2.1 d hd
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let g := fun t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t))
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ d.1
  let K := (μ₁.prod μ₂).withDensityᵥ d.2
  let PF := fun t => signedPathLaw Phat G t
  let QF := fun t => signedPathLaw Qhat K t
  let b := min δ a
  have hb : 0 < b := lt_min hδ ha
  have hAt (t : ℝ) (ht : |t| < b) : RegularBase μ₁ μ₂ μW M model (p Phat) (q Qhat) r
      (PF t) (QF t) (Definitions.affineDensity (p Phat) d.1 t) (Definitions.affineDensity (q Qhat) d.2 t) :=
    ParametricPathComponents.regular_segment_actual_base μ₁ μ₂ μW M model Phat Qhat
      (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ t hSeg (ht.le.trans (min_le_left _ _))
  have hEq (t : ℝ) (ht : |t| < b) : χ (PF t) (QF t)=A (g t)+t*B (g t) := by
    have hRaw := (hAt t ht).1
    have hγ : γ (PF t) ∈ domain := (h_riesz (PF t,QF t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF t) (QF t) _ _ hRaw).2.2.2.2.1
    have hM := hMem t (ht.trans_le (min_le_right _ _))
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF t)) ∂(QF t : Measure _))=A (g t)+t*B (g t)
    rw [affine_measure_integral (μ₁.prod μ₂) Qhat (QF t) (q Qhat) d.2 t hDens.2.1 hRaw.2.2.1
      _ hF (hIntd _ hγ)]
    exact congrArg₂ (fun x y : ℝ => x+t*y) hA.symm hB.symm
  have hProxy := affine_functional_first A B g _ hg
  have hActual : HasDerivAt (fun t => χ (PF t) (QF t))
      (A (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)+B (g 0)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq t (abs_lt.mpr ht)
  have hE := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hZero : rawGamma valueγ (Definitions.affineDensity (p Phat) d.1 0)
      (Definitions.affineDensity (q Qhat) d.2 0)=γ Phat := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    rw [hpZero]
    rfl
  have hB₀ : B (g 0)=∫ z, m₁ z (γ Phat)*d.2 z ∂μ₁.prod μ₂ := by
    apply domain_operator_raw_presentation Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
      _ (γ Phat) (hMem 0 (by simpa using ha)) hγ₀
    exact Filter.EventuallyEq.of_eq hZero
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) hE.symm hB₀)
end Papers.GeneralFunctional.TargetDifferentialComponents
namespace Papers.GeneralFunctional.TargetDifferentialComponents

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ cmin ξ : ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
local notation "χ" => Definitions.CsTargetFunctional m₁ γ


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Assume [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)`)](hyp:h_anchor), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG`)](hyp:h_normG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μ₁.prod μ₂) normK`)](hyp:h_normK), and [existence of common positive ordered almost-everywhere bounds for both represented anchor densities (`Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat)`)](hyp:h_density), and [positivity of the neighborhood radius, path cap, both nuisance derivative coefficients, and both target Hessian coefficients (`Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃`)](hyp:h_neighborhood), and [L2 raw C2 regularity of both nuisances at every regular base, on finite locally feasible directions and regular mixed rectangles (`Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r valueγ valueα`)](hyp:h_nuisanceC2), and [the fixed-anchor essential-norm bounds on the sums of both first and both mixed nuisance derivatives, with one and two direction-size factors respectively (`Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂`)](hyp:h_nuisanceBounds), and [the sum of both fixed-anchor L2 Taylor errors bounded by the quadratic coefficient times squared time and squared direction size on admitted paths (`Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₂`)](hyp:h_remainder), and [the fixed-anchor essential-norm changes of both first nuisance derivatives bounded by absolute path time and both direction-size factors, with the comparison direction locally feasible at both bases (`Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r ct valueγ valueα L₁`)](hyp:h_change), and [existence of the actual first and iterated mixed target derivatives on finite locally feasible directions and regular rectangles at every regular base (`Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r`)](hyp:h_targetC2), and [the mixed target-derivative magnitude bound with both direction sizes and its path-variation bound with absolute time and all three direction sizes (`Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK χ r ct Lχ₂ Lχ₃`)](hyp:h_hessian), and [convexity of the slice class and integrability of every member (`Assumptions.SliceClassConvex μ₂ μW M`)](hyp:h_convex), and [agreement of the global and selected fibre L2 nuisance classes on almost every first-coordinate fibre for every admissible raw presentation (`Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα`)](hyp:h_slice), and [for every model pair, a dense linear raw function domain containing the regression, moment linearity on that domain, a measurable score-derivative version that is nonzero and agrees with the density-defined derivative almost everywhere under the actual training marginal, the auxiliary negative-quotient identity almost everywhere, and a population-L2 Riesz representer with a continuous linear extension matching every domain target pairing](hyp:h_riesz), and [integrability of domain moment pairings, their Riesz pairings, actual regression scores, and cross-model auxiliary-weighted score differences (`Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain`)](hyp:h_integrable), and [integrability of the actual raw target slice and equality of the target with its first-coordinate integral for every admissible presentation (`Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ`)](hyp:h_representation), and [integrable local envelopes and genuine first and mixed slice derivatives, with their required measurability, on the admitted finite-direction rectangles at every regular base (`Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ`)](hyp:h_dominated), and [a common tuple of finite feasible directions with the designated raw-nuisance invariance, two shared feasible rectangles, nonzero mixed curvature, and a nonzero parametric first derivative (`Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ valueγ valueα`)](hyp:h_directions), and [selected global and fibre L2 versions for every admissible raw presentation, and measurability at the statistical density choices (`Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q`)](hyp:h_owner), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d`)](hyp:hd), and [finite direction size together with a positive feasible regular segment (`LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) e`)](hyp:he), and [a positive presented rectangle whose raw densities stay within the anchor neighborhood (`RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e`)](hyp:hReg). Then [The actual mixed target derivative equals the sum of three continuous-domain pairings: the target-law moment pairing with the mixed regression derivative, the first target-density direction pairing with the regression derivative in the second direction, and the second target-density direction pairing with the regression derivative in the first direction](goal).

The conclusion in notation is `targetSecondRaw μ₁ μ₂ μW Phat Qhat (Definitions.CsTargetFunctional m₁ fun P => Definitions.selectedGamma valueγ (p P)) d e = extendedDomainIntegral Phat domain (fun f => ∫ (z : Z₁ × Z₂), m₁ z f ∂↑Qhat) (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e) + extendedDomainIntegral Phat domain (fun f => ∫ (z : Z₁ × Z₂), m₁ z f * d.2 z ∂μ₁.prod μ₂) (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e) + extendedDomainIntegral Phat domain (fun f => ∫ (z : Z₁ × Z₂), m₁ z f * e.2 z ∂μ₁.prod μ₂) (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)`. -/
lemma actual_target_mixed
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q
      Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_riesz : Assumptions.LinearRieszObjects μW model p γ α νm νρ m₁ ρ domain)
    (h_integrable : Assumptions.ExpectationsIntegrable model γ α νm m₁ ρ domain)
    (h_representation : Assumptions.TargetSliceIntegral μ₁ μ₂ μW M model m₁ γ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q
      Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsExist μ₁ μ₂ μW M model Phat Qhat p q
      (p Phat) (q Qhat) normG normK χ valueγ valueα)
    (h_owner : Assumptions.BkOwner1 μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα p q)

    (d : RawDirection (Z₁ × Z₂) W)
    (hd : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) d)
    (e : RawDirection (Z₁ × Z₂) W)
    (he : LocalDirection μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Phat Qhat (p Phat) (q Qhat) e)
    (hReg : RegularRectangle μ₁ μ₂ μW M model (p Phat) (q Qhat) r Phat Qhat (p Phat) (q Qhat) d e) :
    targetSecondRaw μ₁ μ₂ μW Phat Qhat χ d e =
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f ∂(Qhat : Measure _))
        (l2Second (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*d.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)+
      extendedDomainIntegral Phat domain (fun f => ∫ z, m₁ z f*e.2 z ∂μ₁.prod μ₂)
        (l2First (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) := by
  classical
  obtain ⟨δ,hδ,hSeg⟩ := hd.2
  have hBase := Case1FeasibilityComponents.regular_base_of_segment μ₁ μ₂ μW M model Phat Qhat
    (p Phat) (p Phat) (q Qhat) (q Qhat) d r δ hδ.le hSeg
  have hC2 := (h_nuisanceC2 Phat Qhat (p Phat) (q Qhat) hBase).1
  obtain ⟨⟨aG,bG,haG,hbG,hGamma⟩,hOuter⟩ := hC2.2.2.1 d hd e he hReg
  have hDensityCopy := h_density
  obtain ⟨b₀,b₁,hDens⟩ := hDensityCopy
  obtain ⟨C,hC,hBound⟩ := anchor_marginal_reference_domination (μ₁.prod μ₂) μW Phat Qhat
    (p Phat) (q Qhat) hDens.1 hDens.2.1 b₀ b₁ hDens.2.2.1
    (hDens.2.2.2.2.1.mono fun _ hz => hz.1) (hDens.2.2.2.2.1.mono fun _ hz => hz.2)
  obtain ⟨hDense,hγ₀,_hLin,_hMeas,_hNZ,_hNuEq,_hAeq,_hNu,L₀,_hLν,hExt₀⟩ := h_riesz (Phat,Qhat) h_anchor.1
  have hL₀ := extends_domain_of_witnesses Phat domain _ L₀ hExt₀
  obtain ⟨Ld,hLd,hIntd⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner d hd
  obtain ⟨Le,hLe,hInte⟩ := local_direction_integral_extension μ₁ μ₂ μW M p q coupling Phat Qhat
    normG normK m₁ ρ νm νρ domain γClass αClass Γγ Γα valueγ valueα Φ r ct L₁ L₂ Lχ₂ Lχ₃
    h_anchor h_normG h_normK h_density h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder
    h_change h_targetC2 h_hessian h_convex h_slice h_riesz h_integrable h_representation h_dominated h_directions h_owner e he
  let T : Lp ℝ 2 (μ₁.prod μ₂) →L[ℝ] PopulationL2 Phat := Lp.LpToLpOfMeasureLeSMul hC hBound
  let A := L₀.comp T
  let B := Ld.comp T
  let COp := Le.comp T
  let g := fun s t => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
    (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
    (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t))
  let u := fun s => nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ)
    (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s) e
  let PF := fun s t => signedTwoParameterLaw Phat
    (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1) (((μ₁.prod μ₂).prod μW).withDensityᵥ e.1) s t
  let QF := fun s t => signedTwoParameterLaw Qhat
    ((μ₁.prod μ₂).withDensityᵥ d.2) ((μ₁.prod μ₂).withDensityᵥ e.2) s t
  obtain ⟨aR,bR,haR,hbR,hRect,_hDist⟩ := hReg
  let a := min aR aG
  let b := min bR bG
  have ha : 0 < a := lt_min haR haG
  have hb : 0 < b := lt_min hbR hbG
  have hAt (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model (PF s t) (QF s t)
        (Definitions.twoParameterDensity (p Phat) d.1 e.1 s t)
        (Definitions.twoParameterDensity (q Qhat) d.2 e.2 s t) :=
    Case1GapComponents.rectangle_actual_admissible μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat)
      d e aR bR s t hRect (hs.le.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))
  have hEq (s t : ℝ) (hs : |s| < a) (ht : |t| < b) :
      χ (PF s t) (QF s t)=A (g s t)+s*B (g s t)+t*COp (g s t) := by
    have hRaw := hAt s t hs ht
    have hγ : γ (PF s t) ∈ domain := (h_riesz (PF s t,QF s t) hRaw.1).2.1
    have hAE := (Case1FeasibilityComponents.actual_nuisance_versions μ₁ μ₂ μW M p q coupling
      γClass αClass Γγ Γα valueγ valueα h_owner (PF s t) (QF s t) _ _ hRaw).2.2.2.2.1
    have hM := (hGamma s t (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))).1
    have hA := domain_operator_raw_presentation Phat domain _ hDense L₀ hL₀
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hB := domain_operator_raw_presentation Phat domain _ hDense Ld hLd
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hE := domain_operator_raw_presentation Phat domain _ hDense Le hLe
      (μ₁.prod μ₂) C hC hBound _ (γ (PF s t)) hM hγ hAE
    have hF := ((h_integrable (Phat,Qhat) h_anchor.1).1 _ hγ).1
    change (∫ z, m₁ z (γ (PF s t)) ∂(QF s t : Measure _))=A (g s t)+s*B (g s t)+t*COp (g s t)
    rw [rectangle_measure_integral (μ₁.prod μ₂) Qhat (QF s t) (q Qhat) d.2 e.2 s t
      hDens.2.1 hRaw.2.2.1 _ hF (hIntd _ hγ) (hInte _ hγ)]
    rw [show A (g s t)=_ from hA,show B (g s t)=_ from hB,show COp (g s t)=_ from hE]
  have hInner (s : ℝ) (hs : |s| < a) : HasDerivAt (g s) (u s) 0 := by
    have h := (hGamma s 0 (hs.trans_le (min_le_right _ _)) (by simpa using hbG)).2
    convert h using 1
    rfl
  have hBaseG : HasDerivAt (fun s => g s 0)
      (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d) 0 := by
    have hpZero (s : ℝ) : Definitions.twoParameterDensity (p Phat) d.1 e.1 s 0=
        Definitions.affineDensity (p Phat) d.1 s := by
      funext o
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hqZero (s : ℝ) : Definitions.twoParameterDensity (q Qhat) d.2 e.2 s 0=
        Definitions.affineDensity (q Qhat) d.2 s := by
      funext z
      simp only [Definitions.twoParameterDensity,Definitions.affineDensity,zero_mul,add_zero]
    have hCurve : (fun s => g s 0)=(fun s => presentationL2 (μ₁.prod μ₂) (rawGamma valueγ
        (Definitions.affineDensity (p Phat) d.1 s) (Definitions.affineDensity (q Qhat) d.2 s))) := by
      funext s
      dsimp only [g]
      rw [hpZero,hqZero]
    rw [hCurve]
    exact (hC2.2.1 d hd).2
  have hProxy := affine_functional_mixed A B COp g u _ _ a ha hInner hOuter hBaseG
  have hActual : HasDerivAt (fun s => deriv (fun t => χ (PF s t) (QF s t)) 0)
      (A (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)+
        B (u 0)+COp (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)) 0 := by
    apply hProxy.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -a < (0 : ℝ) by linarith) ha] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -b < (0 : ℝ) by linarith) hb] with t ht
    exact hEq s t (abs_lt.mpr hs) (abs_lt.mpr ht)
  have hA := extended_integral_ref_class Phat domain _ hDense L₀ hL₀ (μ₁.prod μ₂) C hC hBound
    (nuisanceSecond (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d e)
  have hB := extended_integral_ref_class Phat domain _ hDense Ld hLd (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e)
  have hE := extended_integral_ref_class Phat domain _ hDense Le hLe (μ₁.prod μ₂) C hC hBound
    (nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) d)
  have hu : u 0=nuisanceFirst (μ₁.prod μ₂) (rawGamma valueγ) (p Phat) (q Qhat) e := by
    have hpZero : Definitions.affineDensity (p Phat) d.1 0=p Phat := by
      funext o
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    have hqZero : Definitions.affineDensity (q Qhat) d.2 0=q Qhat := by
      funext z
      simp only [Definitions.affineDensity,zero_mul,add_zero]
    dsimp only [u]
    rw [hpZero,hqZero]
  rw [hu] at hActual
  exact hActual.deriv.trans (congrArg₂ (fun x y : ℝ => x+y) (congrArg₂ (fun x y : ℝ => x+y) hA.symm hB.symm) hE.symm)
end Papers.GeneralFunctional.TargetDifferentialComponents