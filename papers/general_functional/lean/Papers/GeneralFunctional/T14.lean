module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.LodApplicationComponents
public import Papers.GeneralFunctional.ExpectedRiskComponents
public import Papers.GeneralFunctional.LodCubeComponents

/-!
# Log-odds difference with genuine single-sample expected risk
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

attribute [local instance 2000] ConditionallyCompletePartialOrderSup.toSupSet


/-- With [`1` is at most `K`](hyp:hK); [representation of the anchor law by the raw joint density, positive l≤u and pointwise bounds l≤p≤u on all binary observation cells](hyp:hb); [a margin η strictly between zero and one half bounding the propensity and both arm means between η and 1-η almost everywhere under the actual covariate marginal](hyp:hoverlap); [positive actual covariate probability of treated-arm mean differing from one half](hyp:hnonzero); [a nondegeneracy object of order K+1 for the K-dimensional cube reference](hyp:hnondeg); [`cmin` is positive](hyp:hfloor), [There is a positive local radius no larger than l/2 for which the selected LOD functions admit one common choice of direction-size functions, dense moment domain, slice integrand, positive neighborhood and path radii, positive derivative constants with the first two at least the specified floor, four finite feasible directions and one parametric direction; these satisfy norm and modulation laws, anchor admissibility, convex integrable slices, compatible measurable L2 nuisance versions, conditional slice dependence, actual Riesz and score equations, all moment and ordered cross-score integrability, equality of the target with the moment functional on every model law pair, target slice representation, differentiated integrable slice envelopes, nuisance first/second derivative bounds and Taylor/change bounds, target derivatives and Hessian bounds, pointwise invariant directions, two-step rectangles, nonzero mixed and parametric derivatives and centered modulation closure, as well as nonzero diagonal curvature in the auxiliary-invariant direction. One positive C, chosen before all admissible vanishing radius sequences, gives eventually the lower bound C times the regression radius squared plus the product of the two radii plus the inverse square root of sample count, for minimax expected absolute error over every measurable estimator under the full candidate IID sample law](goal).

Expected loss is an extended nonnegative integral under the entire
candidate IID sample. Every measurable estimator remains in scope. -/
theorem Lod (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u η cmin : ℝ)
    (hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u)
    (hoverlap : Assumptions.LodOverlap Phat phat η)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hnondeg : Assumptions.LodCovariateNondegeneracy K) (hfloor : 0 < cmin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := binaryLocalLaws (ateCubeReference K) phat r l u
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) =>
      Definitions.LodTarget (ateCubeReference K) P
    ApplicationFramework (ateCubeReference K) (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) (binarySliceClass l u) model Phat (trainingMarginal Phat)
      p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _)) := by
  classical
  have _hSourceOverlap := hoverlap
  obtain ⟨_hSourceNondegenerate⟩ := hnondeg
  let μX := ateCubeReference K
  let : IsProbabilityMeasure μX := AteCubeComponents.reference_probability K
  let r := l/2
  have hr : 0 < r := half_pos hb.2.1
  refine ⟨r,hr,le_rfl,?_⟩
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hFrame := LodApplicationComponents.actual_framework μX Phat phat l u r hb hr hnonzero 0
  refine ⟨hFrame,?_⟩
  have hNontrivial := LodCubeComponents.reference_cond_space_nontrivial K hK
  obtain ⟨C,hC,hRate⟩ := LodApplicationComponents.concrete_integral_lower_rate μX Phat phat l u r (3/4) cmin
    hb hr hnonzero hNontrivial (by norm_num [Assumptions.ExamplesQuantileLevel]) hfloor
  refine ⟨C/4,by positivity,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hnPos
  have hQuant := hLarge n hn hnPos
  simp only [csRiskAt,dif_pos hnPos,ite_true] at hQuant
  let classOfLaws := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
  have hGraph : ∀ PQ ∈ classOfLaws,PQ.2=trainingMarginal PQ.1 := fun PQ hPQ => hPQ.1.2
  have hTarget : ∀ PQ ∈ classOfLaws,χIntegral PQ.1 PQ.2=Definitions.LodTarget μX PQ.1 := by
    intro PQ hPQ
    exact (LodTargetSliceComponents.concrete_lod_target_agreement μX Phat phat hb.1 l u r PQ hPQ.1).symm
  have hExpected := ExpectedRiskComponents.cs_quantile_le_single_expected_on_graph χIntegral
    (Definitions.LodTarget μX) trainingMarginal n hnPos classOfLaws hGraph hTarget
  have hScale : ENNReal.ofReal ((C/4)*((εγ n : ℝ)^2+(εγ n : ℝ)*(εα n : ℝ)+(Real.sqrt n)⁻¹))=
      ENNReal.ofReal (1/4 : ℝ)*ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+(εγ n : ℝ)^2+(Real.sqrt n)⁻¹)) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
    congr 1
    ring
  rw [hScale]
  exact (mul_le_mul_right hQuant _).trans hExpected

end Papers.GeneralFunctional
