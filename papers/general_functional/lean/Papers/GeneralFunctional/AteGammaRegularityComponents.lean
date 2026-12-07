module
public import Papers.GeneralFunctional.AteRatioLinearityComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteGammaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents
/-- With [nonnegativity of `R`](hyp:hR); [the bound `|n| ≤ R`](hyp:hn); [the bound `|m| ≤ R`](hyp:hm); [the bound `|ad| ≤ R`](hyp:had); [the bound `|bd| ≤ R`](hyp:hbd); [the bound `|ae| ≤ R`](hyp:hae); [the bound `|be| ≤ R`](hyp:hbe), [The bound `|2 * n * bd * be - ad * m * be - ae * m * bd| ≤ 4 * R ^ 3` holds](goal). -/
lemma mixed_ratio_coefficient_bound (n m ad bd ae be R : ℝ) (hR : 0 ≤ R)
    (hn : |n| ≤ R) (hm : |m| ≤ R) (had : |ad| ≤ R) (hbd : |bd| ≤ R) (hae : |ae| ≤ R) (hbe : |be| ≤ R) :
    |2*n*bd*be-ad*m*be-ae*m*bd| ≤ 4*R^3 := by
  have h₁ := abs_triple_bound n bd be R hR hn hbd hbe
  have h₂ := abs_triple_bound ad m be R hR had hm hbe
  have h₃ := abs_triple_bound ae m bd R hR hae hm hbd
  have hTwo : |2*n*bd*be| ≤ 2*R^3 := by
    calc
      |2*n*bd*be| = 2*|n*bd*be| := by rw [show 2*n*bd*be=2*(n*bd*be) by ring,abs_mul];norm_num
      _ ≤ 2*R^3 := mul_le_mul_of_nonneg_left h₁ (by norm_num)
  exact (abs_sub _ _).trans (by linarith [abs_sub (2*n*bd*be) (ad*m*be)])

/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`)](hyp:hd); [measurability and integrability of both raw densities and finiteness of the sum of their signed-measure sizes (`FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`)](hyp:he). Then [The binary regression mixed rational derivative formula belongs to reference L2](goal).

In notation: `MemLp (fun z => (2 * p (z, true) * (d.1 (z, false) + d.1 (z, true)) * (e.1 (z, false) + e.1 (z, true)) - d.1 (z, true) * (p (z, false) + p (z, true)) * (e.1 (z, false) + e.1 (z, true)) - e.1 (z, true) * (p (z, false) + p (z, true)) * (d.1 (z, false) + d.1 (z, true))) / (p (z, false) + p (z, true)) ^ 3) 2 (μX.prod Measure.count)`. -/
lemma binary_rawGamma_second_formula_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    MemLp (fun z : X × Bool =>
      (2*p (z,true)*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
        d.1 (z,true)*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
        e.1 (z,true)*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3) 2 (μX.prod (Measure.count : Measure Bool)) := by
  obtain ⟨Rd,hRd,hn,hm,had,hbd,hCd⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK d hd
  obtain ⟨Re,hRe,_hn,_hm,hae,hbe,hCe⟩ := binary_rawGamma_coefficients μX l u hl model P Q p q hAd normG normK hG hK e he
  let R := Rd+Re
  have hR : 0 ≤ R := (add_pos hRd hRe).le
  apply ratio_memLp (μX.prod (Measure.count : Measure Bool)) _ _ (((((hn.const_mul 2).mul hbd).mul hbe).sub ((had.mul hm).mul hbe)).sub ((hae.mul hm).mul hbd)) (hm.pow_const 3)
    (l^3) (4*R^3) (by positivity) ?_ ?_
  · filter_upwards [hCd] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 3
  · filter_upwards [hCd,hCe] with z hz hez
    obtain ⟨_hl,hnR,hmR,hadR,hbdR⟩ := hz
    obtain ⟨_hl',_hn',_hm',haeR,hbeR⟩ := hez
    exact mixed_ratio_coefficient_bound _ _ _ _ _ _ R hR
      (hnR.trans (by dsimp only [R];linarith)) (hmR.trans (by dsimp only [R];linarith))
      (hadR.trans (by dsimp only [R];linarith)) (hbdR.trans (by dsimp only [R];linarith))
      (haeR.trans (by dsimp only [R];linarith)) (hbeR.trans (by dsimp only [R];linarith))

/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:he). Then [The mixed second derivative class of the binary regression is the L2 class of the symmetric rational coefficient with the cube of the binary marginal in its denominator](goal). -/
lemma binary_rawGamma_second_class {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (d : RawDirection (X × Bool) Bool)
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (e : RawDirection (X × Bool) Bool)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK e) :
    nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e=
      presentationL2 (μX.prod (Measure.count : Measure Bool)) (fun z : X × Bool =>
      (2*p (z,true)*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
        d.1 (z,true)*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
        e.1 (z,true)*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3) := by
  exact (binary_rawGamma_mixed μX l u hl model P Q p q hAd normG normK hG hK d hd e he).2.deriv
end Papers.GeneralFunctional.AteGammaRegularityComponents

namespace Papers.GeneralFunctional.AteGammaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents
/-- Assume [membership or inclusion `T ⊆ S`](hyp:hSub). Then [Restricting a linear-on-domain function to a subset preserves linearity on the smaller domain](goal).

The conclusion in notation is `LinearOnDomain T f`. -/
lemma linearOnDomain_restrict {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (S T : Set E) (f : E → F) (h : LinearOnDomain S f) (hSub : T ⊆ S) : LinearOnDomain T f := by
  constructor
  · intro d hd e he hde
    exact h.1 d (hSub hd) e (hSub he) (hSub hde)
  · intro a d hd had
    exact h.2 a d (hSub hd) (hSub had)

set_option maxHeartbeats 10000000 in
/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [for every `d ∈ S`, measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hS), [The binary regression mixed L2 derivative is linear in its second direction on {e∈S | rel d e} for every fixed d∈S, and linear in its first direction on {d∈S | rel d e} for every fixed e∈S](goal). -/
lemma binary_rawGamma_second_bilinear {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (S : Set (RawDirection (X × Bool) Bool))
    (hS : ∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (rel : RawDirection (X × Bool) Bool → RawDirection (X × Bool) Bool → Prop) :
    (∀ d ∈ S, LinearOnDomain {e | e ∈ S ∧ rel d e}
      (fun e => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e)) ∧
    (∀ e ∈ S, LinearOnDomain {d | d ∈ S ∧ rel d e}
      (fun d => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e)) := by
  let F := fun (d e : RawDirection (X × Bool) Bool) (z : X × Bool) =>
    (2*p (z,true)*(d.1 (z,false)+d.1 (z,true))*(e.1 (z,false)+e.1 (z,true))-
      d.1 (z,true)*(p (z,false)+p (z,true))*(e.1 (z,false)+e.1 (z,true))-
      e.1 (z,true)*(p (z,false)+p (z,true))*(d.1 (z,false)+d.1 (z,true)))/(p (z,false)+p (z,true))^3
  have hClass (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e=
        presentationL2 (μX.prod (Measure.count : Measure Bool)) (F d e) :=
    binary_rawGamma_second_class μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
  have hMem (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) : MemLp (F d e) 2 (μX.prod (Measure.count : Measure Bool)) :=
    binary_rawGamma_second_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
  have hSymm (d : RawDirection (X × Bool) Bool) (hd : d ∈ S)
      (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e=
        nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e d := by
    rw [hClass d hd e he,hClass e he d hd]
    congr 1
    funext z
    dsimp only [F]
    ring
  have hLeft (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      LinearOnDomain S (fun d => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e) := by
    constructor
    · intro d hd f hf hdf
      change nuisanceSecond _ _ p q (d+f) e=nuisanceSecond _ _ p q d e+nuisanceSecond _ _ p q f e
      rw [hClass (d+f) hdf e he,hClass d hd e he,hClass f hf e he]
      have hF : F (d+f) e=F d e+F f e := by
        funext z
        dsimp only [F]
        rw [show (d+f).1=d.1+f.1 by rfl]
        simp only [Pi.add_apply]
        ring
      rw [hF]
      exact AteRatioLinearityComponents.presentationL2_add _ _ _ (hMem d hd e he) (hMem f hf e he)
    · intro a d hd had
      change nuisanceSecond _ _ p q (a • d) e=a • nuisanceSecond _ _ p q d e
      rw [hClass (a • d) had e he,hClass d hd e he]
      have hF : F (a • d) e=a • F d e := by
        funext z
        dsimp only [F]
        rw [show (a • d).1=a • d.1 by rfl]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      rw [hF]
      exact AteRatioLinearityComponents.presentationL2_smul _ _ (hMem d hd e he) a
  have hRight (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) :
      LinearOnDomain S (fun e => nuisanceSecond (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q d e) := by
    constructor
    · intro e he f hf hef
      change nuisanceSecond _ _ p q d (e+f)=nuisanceSecond _ _ p q d e+nuisanceSecond _ _ p q d f
      rw [hSymm d hd (e+f) hef,hSymm d hd e he,hSymm d hd f hf]
      exact (hLeft d hd).1 e he f hf hef
    · intro a e he hae
      change nuisanceSecond _ _ p q d (a • e)=a • nuisanceSecond _ _ p q d e
      rw [hSymm d hd (a • e) hae,hSymm d hd e he]
      exact (hLeft d hd).2 a e he hae
  constructor
  · intro d hd
    exact linearOnDomain_restrict S _ _ (hRight d hd) (fun _ h => h.1)
  · intro e he
    exact linearOnDomain_restrict S _ _ (hLeft e he) (fun _ h => h.1)
end Papers.GeneralFunctional.AteGammaRegularityComponents

namespace Papers.GeneralFunctional.AteGammaRegularityComponents
open AteApplicationComponents AteRatioLinearityComponents
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd). Then [The base binary raw regression is square integrable](goal).

The conclusion in notation is `MemLp (rawGamma binaryGammaSlice p q) 2 (μX.prod Measure.count)`. -/
lemma binary_rawGamma_base_memLp {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
 :
    MemLp (rawGamma binaryGammaSlice p q) 2 (μX.prod (Measure.count : Measure Bool)) := by
  have hp : Measurable p := hAd.2.1.1
  have hn : Measurable (fun z : X × Bool => p (z,true)) := hp.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun z : X × Bool => p (z,false)+p (z,true)) :=
    (hp.comp (measurable_id.prodMk measurable_const)).add (hp.comp (measurable_id.prodMk measurable_const))
  have hSlices := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae hAd.2.2.2
  change MemLp (fun z : X × Bool => p (z,true)/(p (z,false)+p (z,true))) 2 (μX.prod (Measure.count : Measure Bool))
  apply ratio_memLp _ _ _ hn hm l (2*|u|) hl ?_ ?_
  · filter_upwards [hSlices] with z hz
    have hf := hz.1 (z.2,false)
    have ht := hz.1 (z.2,true)
    change l/2 ≤ p (z,false) ∧ p (z,false) ≤ 2*u at hf
    change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at ht
    linarith [hf.1,ht.1]
  · filter_upwards [hSlices] with z hz
    have ht := hz.1 (z.2,true)
    change l/2 ≤ p (z,true) ∧ p (z,true) ≤ 2*u at ht
    rw [abs_of_nonneg (show 0 ≤ p (z,true) by linarith [ht.1])]
    linarith [ht.2,le_abs_self u]

set_option maxHeartbeats 10000000 in
/-- Assume [positivity of `l`](hyp:hl); [joint and target density representations, model membership, and almost-everywhere membership of conditional density slices in the slice class (`Assumptions.AdmissiblePresentation μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × Bool) × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × Bool) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK); [the quantified membership requirements `∀ d ∈ S, FiniteRawDirection ((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hS). Then [The binary raw regression satisfies the raw twice differentiable predicate on the indicated direction and rectangle domains](goal).

In notation: `RawC2At (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q S rel`. -/
lemma binary_rawGamma_RawC2At {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (P : ProbabilityMeasure ((X × Bool) × Bool)) (Q : ProbabilityMeasure (X × Bool))
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model P Q p q)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK)
    (S : Set (RawDirection (X × Bool) Bool))
    (hS : ∀ d ∈ S, FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (rel : RawDirection (X × Bool) Bool → RawDirection (X × Bool) Bool → Prop) :
    RawC2At (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q S rel := by
  have hBilin := binary_rawGamma_second_bilinear μX l u hl model P Q p q hAd normG normK hG hK S hS rel
  refine ⟨binary_rawGamma_base_memLp μX l u hl model P Q p q hAd,?_,?_,
    binary_rawGamma_first_linear μX l u hl model P Q p q hAd normG normK hG hK S hS,hBilin.1,hBilin.2⟩
  · intro d hd
    exact binary_rawGamma_first_regular μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd)
  · intro d hd e he _hRel
    exact binary_rawGamma_mixed_regular μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
end Papers.GeneralFunctional.AteGammaRegularityComponents
