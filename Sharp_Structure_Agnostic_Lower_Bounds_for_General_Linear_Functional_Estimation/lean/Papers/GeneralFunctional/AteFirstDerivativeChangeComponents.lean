module
public import Papers.GeneralFunctional.AteUniformBoundsComponents
@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
/-- With [strict positivity of `l`](hyp:hl); [the bound `l ≤ m`](hyp:hm); [the bound `l ≤ v`](hyp:hv); [the bound `|v - m| ≤ δ`](hyp:hDiff), [The bound `|1 / v - 1 / m| ≤ δ / l ^ 2` holds](goal). -/
lemma reciprocal_change_bound (m v l δ : ℝ) (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hDiff : |v-m| ≤ δ) : |1/v-1/m| ≤ δ/l^2 := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDiff
  have hDen : l^2 ≤ m*v := by nlinarith [mul_le_mul hm hv hl.le hmPos.le]
  have hEq : 1/v-1/m=(m-v)/(m*v) := by field_simp
  calc
    |1/v-1/m| = |v-m|/(m*v) := by rw [hEq,abs_div,abs_of_pos (mul_pos hmPos hvPos),abs_sub_comm]
    _ ≤ δ/(m*v) := div_le_div_of_nonneg_right hDiff (by positivity)
    _ ≤ δ/l^2 := div_le_div_of_nonneg_left hδ (by positivity) hDen

/-- Assume [`l` is positive](hyp:hl); [`l` is at most `m`](hyp:hm); [`l` is at most `v`](hyp:hv); [`|m|` is at most `B`](hyp:hmB); [`|v|` is at most `B`](hyp:hvB); [`|v-m|` is at most `δ`](hyp:hDiff). Then [The inverse-square difference is at most `2 * B * δ / l ^ 4` in absolute value](goal). -/
lemma reciprocal_square_change_bound (m v l B δ : ℝ) (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hmB : |m| ≤ B) (hvB : |v| ≤ B) (hDiff : |v-m| ≤ δ) :
    |1/v^2-1/m^2| ≤ 2*B*δ/l^4 := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg _).trans hmB
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDiff
  have hDen : l^4 ≤ m^2*v^2 := by
    have hh := mul_le_mul (pow_le_pow_left₀ hl.le hm 2) (pow_le_pow_left₀ hl.le hv 2) (sq_nonneg l) (sq_nonneg m)
    nlinarith
  have hEq : 1/v^2-1/m^2=(m-v)*(m+v)/(m^2*v^2) := by field_simp;ring
  have hSum : |m+v| ≤ 2*B := (abs_add_le _ _).trans (by linarith)
  have hNum : |(m-v)*(m+v)| ≤ δ*(2*B) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul hDiff hSum (abs_nonneg _) hδ
  calc
    |1/v^2-1/m^2| = |(m-v)*(m+v)|/(m^2*v^2) := by rw [hEq,abs_div,abs_of_pos (by positivity : 0 < m^2*v^2)]
    _ ≤ δ*(2*B)/(m^2*v^2) := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ δ*(2*B)/l^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = 2*B*δ/l^4 := by ring

/-- Assume [positivity `0 < l`](hyp:hl), and [the quantitative bound `l ≤ m`](hyp:hm), and [the quantitative bound `l ≤ v`](hyp:hv), and [the quantitative bound `|n| ≤ B`](hyp:hn), and [the quantitative bound `|m| ≤ B`](hyp:hmB), and [the quantitative bound `|v| ≤ B`](hyp:hvB), and [the quantitative bound `|u-n| ≤ δ`](hyp:hNdiff), and [the quantitative bound `|v-m| ≤ δ`](hyp:hMdiff). Then [The change of a numerator divided by a squared denominator is bounded by (1/l²+2B²/l⁴)δ](goal).

The conclusion in notation is `|u / v ^ 2 - n / m ^ 2| ≤ (1 / l ^ 2 + 2 * B ^ 2 / l ^ 4) * δ`. -/
lemma numerator_over_square_change_bound (n u m v l B δ : ℝ) (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hn : |n| ≤ B) (hmB : |m| ≤ B) (hvB : |v| ≤ B) (hNdiff : |u-n| ≤ δ) (hMdiff : |v-m| ≤ δ) :
    |u/v^2-n/m^2| ≤ (1/l^2+2*B^2/l^4)*δ := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg _).trans hn
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hNdiff
  have hInv := reciprocal_square_change_bound m v l B δ hl hm hv hmB hvB hMdiff
  have hOne : |(u-n)/v^2| ≤ δ/l^2 := by
    rw [abs_div,abs_pow,abs_of_pos hvPos]
    exact (div_le_div_of_nonneg_right hNdiff (sq_nonneg v)).trans
      (div_le_div_of_nonneg_left hδ (by positivity) (pow_le_pow_left₀ hl.le hv 2))
  have hTwo : |n*(1/v^2-1/m^2)| ≤ B*(2*B*δ/l^4) := by
    rw [abs_mul]
    exact mul_le_mul hn hInv (abs_nonneg _) hB
  have hEq : u/v^2-n/m^2=(u-n)/v^2+n*(1/v^2-1/m^2) := by ring
  calc
    |u/v^2-n/m^2| ≤ |(u-n)/v^2|+|n*(1/v^2-1/m^2)| := by rw [hEq];exact abs_add_le _ _
    _ ≤ δ/l^2+B*(2*B*δ/l^4) := add_le_add hOne hTwo
    _ = (1/l^2+2*B^2/l^4)*δ := by ring

/-- Assume [positivity of `l`](hyp:hl); [the numerical bounds `l ≤ m`](hyp:hm); [the numerical bounds `l ≤ v`](hyp:hv); [the numerical bounds `|n| ≤ B`](hyp:hn); [the numerical bounds `|m| ≤ B`](hyp:hmB); [the numerical bounds `|v| ≤ B`](hyp:hvB); [the numerical bounds `|a| ≤ E`](hyp:ha); [the numerical bounds `|b| ≤ E`](hyp:hb); [the numerical bounds `|u - n| ≤ δ`](hyp:hNdiff); [the numerical bounds `|v - m| ≤ δ`](hyp:hMdiff). Then [The first rational derivative change is bounded by the endpoint difference and direction bound with the indicated denominator-dependent constant](goal).

In notation: `|(a * v - u * b) / v ^ 2 - (a * m - n * b) / m ^ 2| ≤ (2 / l ^ 2 + 2 * B ^ 2 / l ^ 4) * E * δ`. -/
lemma first_ratio_change_bound (n u m v a b l B E δ : ℝ) (hl : 0 < l) (hm : l ≤ m) (hv : l ≤ v)
    (hn : |n| ≤ B) (hmB : |m| ≤ B) (hvB : |v| ≤ B) (ha : |a| ≤ E) (hb : |b| ≤ E)
    (hNdiff : |u-n| ≤ δ) (hMdiff : |v-m| ≤ δ) :
    |(a*v-u*b)/v^2-(a*m-n*b)/m^2| ≤ (2/l^2+2*B^2/l^4)*E*δ := by
  have hmPos : 0 < m := hl.trans_le hm
  have hvPos : 0 < v := hl.trans_le hv
  have hB : 0 ≤ B := (abs_nonneg _).trans hn
  have hE : 0 ≤ E := (abs_nonneg _).trans ha
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hNdiff
  have hInv := reciprocal_change_bound m v l δ hl hm hv hMdiff
  have hRatio := numerator_over_square_change_bound n u m v l B δ hl hm hv hn hmB hvB hNdiff hMdiff
  have hEq : (a*v-u*b)/v^2-(a*m-n*b)/m^2=a*(1/v-1/m)-b*(u/v^2-n/m^2) := by
    field_simp
    ring
  have hOne : |a*(1/v-1/m)| ≤ E*(δ/l^2) := by
    rw [abs_mul]
    exact mul_le_mul ha hInv (abs_nonneg _) hE
  have hTwo : |b*(u/v^2-n/m^2)| ≤ E*((1/l^2+2*B^2/l^4)*δ) := by
    rw [abs_mul]
    exact mul_le_mul hb hRatio (abs_nonneg _) hE
  calc
    |(a*v-u*b)/v^2-(a*m-n*b)/m^2| ≤ |a*(1/v-1/m)|+|b*(u/v^2-n/m^2)| := by rw [hEq];exact abs_sub _ _
    _ ≤ E*(δ/l^2)+E*((1/l^2+2*B^2/l^4)*δ) := add_le_add hOne hTwo
    _ = (2/l^2+2*B^2/l^4)*E*δ := by ring
end Papers.GeneralFunctional.AteFirstDerivativeChangeComponents

namespace Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
open AteApplicationComponents AteUniformBoundsComponents
set_option maxHeartbeats 16000000 in
/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK e`)](hyp:he), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)`)](hyp:hAt), and [absolute continuity `ν ≪ μX.prod (Measure.count : Measure Bool)`](hyp:hAC). Then [Writing B=1+8|u|, K=2/l²+2B²/l⁴ and Nd,Ne for the two raw direction norms, the maximum of the regression and auxiliary first-derivative changes in essential norm under ν is at most 16K|t|NdNe](goal).

The conclusion in notation is `have B := 1 + 8 * |u|; have K := 2 / l ^ 2 + 2 * B ^ 2 / l ^ 4; have Nd := rawDirectionNorm μX Measure.count Measure.count normG normK d; have Ne := rawDirectionNorm μX Measure.count Measure.count normG normK e; max (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawGamma binaryGammaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawGamma binaryGammaSlice) p q e z) ⊤ ν) (eLpNorm (fun z => l2First (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z - l2First (μX.prod Measure.count) (rawAlpha binaryAlphaSlice) p q e z) ⊤ ν) ≤ ENNReal.ofReal (16 * K * |t| * Nd * Ne)`. -/
lemma binary_first_derivative_change_bounds {X : Type*} [MeasurableSpace X]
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
      (μX.prod (Measure.count : Measure Bool)) normG normK e)
    (Pt : ProbabilityMeasure ((X × Bool) × Bool)) (Qt : ProbabilityMeasure (X × Bool)) (t : ℝ)
    (hAt : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Pt Qt (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))
    (ν : Measure (X × Bool)) (hAC : ν ≪ μX.prod (Measure.count : Measure Bool)) :
    let B := 1+8*|u|
    let K := 2/l^2+2*B^2/l^4
    let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
    let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
    max
      (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice)
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
        l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e z) ⊤ ν)
      (eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice)
        (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) e z-
        l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e z) ⊤ ν) ≤
      ENNReal.ofReal ((16*K)*|t| *Nd*Ne) := by
  dsimp only
  let B := 1+8*|u|
  let K := 2/l^2+2*B^2/l^4
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  let pt := Definitions.affineDensity p d.1 t
  let qt := Definitions.affineDensity q d.2 t
  let ng := fun z : X × Bool => p (z,true)
  let na := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(p ((z.1,false),false)+p ((z.1,false),true)+p ((z.1,true),false)+p ((z.1,true),true))
  let m := fun z : X × Bool => p (z,false)+p (z,true)
  let nsg := fun z : X × Bool => pt (z,true)
  let nsa := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(pt ((z.1,false),false)+pt ((z.1,false),true)+pt ((z.1,true),false)+pt ((z.1,true),true))
  let ms := fun z : X × Bool => pt (z,false)+pt (z,true)
  let ag := fun z : X × Bool => d.1 (z,true)
  let aa := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(d.1 ((z.1,false),false)+d.1 ((z.1,false),true)+d.1 ((z.1,true),false)+d.1 ((z.1,true),true))
  let b := fun z : X × Bool => d.1 (z,false)+d.1 (z,true)
  let aeg := fun z : X × Bool => e.1 (z,true)
  let aea := fun z : X × Bool => (if z.2 then (1 : ℝ) else -1)*(e.1 ((z.1,false),false)+e.1 ((z.1,false),true)+e.1 ((z.1,true),false)+e.1 ((z.1,true),true))
  let be := fun z : X × Bool => e.1 (z,false)+e.1 (z,true)
  let FG := fun z => (aeg z*m z-ng z*be z)/(m z)^2
  let FA := fun z => (aea z*m z-na z*be z)/(m z)^2
  let FSG := fun z => (aeg z*ms z-nsg z*be z)/(ms z)^2
  let FSA := fun z => (aea z*ms z-nsa z*be z)/(ms z)^2
  have hCd := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK d hd
  have hCe := binary_separate_coefficient_bounds μX l u hl model P Q p q hAd normG normK hG hK e he
  have hCt := binary_separate_coefficient_bounds μX l u hl model Pt Qt pt qt hAt normG normK hG hK e he
  have hMG (z : X × Bool) : ms z-m z=t*b z := by dsimp only [ms,m,pt,b,Definitions.affineDensity];ring
  have hNG (z : X × Bool) : nsg z-ng z=t*ag z := by dsimp only [nsg,ng,pt,ag,Definitions.affineDensity];ring
  have hNA (z : X × Bool) : nsa z-na z=t*aa z := by dsimp only [nsa,na,pt,aa,Definitions.affineDensity];ring
  have hGMem := AteRatioLinearityComponents.binary_rawGamma_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK e he
  have hGSMem := AteRatioLinearityComponents.binary_rawGamma_first_formula_memLp μX l u hl model Pt Qt pt qt hAt normG normK hG hK e he
  have hGClass := AteRatioLinearityComponents.binary_rawGamma_first_class μX l u hl model P Q p q hAd normG normK hG hK e he
  have hGSClass := AteRatioLinearityComponents.binary_rawGamma_first_class μX l u hl model Pt Qt pt qt hAt normG normK hG hK e he
  have hGAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e =ᵐ[μX.prod (Measure.count : Measure Bool)] FG := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e : X × Bool → ℝ) =ᵐ[_] FG
    rw [hGClass]
    exact presentationL2_ae_of_memLp _ _ hGMem
  have hGSAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) pt qt e =ᵐ[μX.prod (Measure.count : Measure Bool)] FSG := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) pt qt e : X × Bool → ℝ) =ᵐ[_] FSG
    rw [hGSClass]
    exact presentationL2_ae_of_memLp _ _ hGSMem
  have hGBound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      |l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) pt qt e z-
        l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e z| ≤
          (16*K)*|t| *Nd*Ne := by
    filter_upwards [hCd,hCe,hCt,hGAE,hGSAE] with z hd0 he0 ht0 hbase hstep
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hd0
    obtain ⟨_hl0,_hng,_hna,_hmB,haeg,haea,hbe⟩ := he0
    obtain ⟨hlt,_hnsg,_hnsa,hmsB,_haeg,_haea,_hbe⟩ := ht0
    have hMDiff : |ms z-m z| ≤ |t| *(4*Nd) := by rw [hMG,abs_mul];exact mul_le_mul_of_nonneg_left hbd (abs_nonneg t)
    have hNDiff : |nsg z-ng z| ≤ |t| *(4*Nd) := by
      rw [hNG,abs_mul]
      exact mul_le_mul_of_nonneg_left hag (abs_nonneg t)
    rw [hstep,hbase]
    change |((aeg z)*ms z-nsg z*be z)/(ms z)^2-
      ((aeg z)*m z-ng z*be z)/(m z)^2| ≤ _
    have h := first_ratio_change_bound _ _ _ _ _ _ l B (4*Ne) (|t| *(4*Nd)) hl hl0 hlt
      hng hmB hmsB haeg hbe hNDiff hMDiff
    exact h.trans_eq (by dsimp only [K];ring)
  have hGNorm : eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) pt qt e z-
      l2First (μX.prod (Measure.count : Measure Bool)) (rawGamma binaryGammaSlice) p q e z) ⊤ ν ≤
        ENNReal.ofReal ((16*K)*|t| *Nd*Ne) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ((hGBound.filter_mono hAC.ae_le).mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  have hAMem := AteAlphaRegularityComponents.binary_rawAlpha_first_formula_memLp μX l u hl model P Q p q hAd normG normK hG hK e he
  have hASMem := AteAlphaRegularityComponents.binary_rawAlpha_first_formula_memLp μX l u hl model Pt Qt pt qt hAt normG normK hG hK e he
  have hAClass := AteAlphaRegularityComponents.binary_rawAlpha_first_class μX l u hl model P Q p q hAd normG normK hG hK e he
  have hASClass := AteAlphaRegularityComponents.binary_rawAlpha_first_class μX l u hl model Pt Qt pt qt hAt normG normK hG hK e he
  have hAAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e =ᵐ[μX.prod (Measure.count : Measure Bool)] FA := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e : X × Bool → ℝ) =ᵐ[_] FA
    rw [hAClass]
    exact presentationL2_ae_of_memLp _ _ hAMem
  have hASAE : l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) pt qt e =ᵐ[μX.prod (Measure.count : Measure Bool)] FSA := by
    change (nuisanceFirst (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) pt qt e : X × Bool → ℝ) =ᵐ[_] FSA
    rw [hASClass]
    exact presentationL2_ae_of_memLp _ _ hASMem
  have hABound : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      |l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) pt qt e z-
        l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e z| ≤
          (16*K)*|t| *Nd*Ne := by
    filter_upwards [hCd,hCe,hCt,hAAE,hASAE] with z hd0 he0 ht0 hbase hstep
    obtain ⟨hl0,hng,hna,hmB,hag,haa,hbd⟩ := hd0
    obtain ⟨_hl0,_hng,_hna,_hmB,haeg,haea,hbe⟩ := he0
    obtain ⟨hlt,_hnsg,_hnsa,hmsB,_haeg,_haea,_hbe⟩ := ht0
    have hMDiff : |ms z-m z| ≤ |t| *(4*Nd) := by rw [hMG,abs_mul];exact mul_le_mul_of_nonneg_left hbd (abs_nonneg t)
    have hNDiff : |nsa z-na z| ≤ |t| *(4*Nd) := by
      rw [hNA,abs_mul]
      exact mul_le_mul_of_nonneg_left haa (abs_nonneg t)
    rw [hstep,hbase]
    change |((aea z)*ms z-nsa z*be z)/(ms z)^2-
      ((aea z)*m z-na z*be z)/(m z)^2| ≤ _
    have h := first_ratio_change_bound _ _ _ _ _ _ l B (4*Ne) (|t| *(4*Nd)) hl hl0 hlt
      hna hmB hmsB haea hbe hNDiff hMDiff
    exact h.trans_eq (by dsimp only [K];ring)
  have hANorm : eLpNorm (fun z => l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) pt qt e z-
      l2First (μX.prod (Measure.count : Measure Bool)) (rawAlpha binaryAlphaSlice) p q e z) ⊤ ν ≤
        ENNReal.ofReal ((16*K)*|t| *Nd*Ne) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ((hABound.filter_mono hAC.ae_le).mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  exact max_le hGNorm hANorm

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model Phat Qhat phat qhat`](hyp:hAnchor); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK), [The conclusion gives an essential-norm bound on both nuisance first-derivative changes by the variation coefficient times absolute time and both direction sizes under the fixed anchor marginal for `μX Measure.count Measure.count (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice (16 * (2 / l ^ 2 + 2 * (1 + 8 * |u|) ^ 2 / l ^ 4))`](goal). -/
lemma binary_first_derivative_changes {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r ct : ℝ) :
    Assumptions.FirstDerivativeChanges μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice
      (16*(2/l^2+2*(1+8*|u|)^2/l^4)) := by
  have hMarg := GeneralUpperBiasComponents.marginal_represents (μX.prod (Measure.count : Measure Bool))
    (Measure.count : Measure Bool) Phat phat hAnchor.2.1
  have hAC : (trainingMarginal Phat : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool) := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  intro P Q p q hBase d e a t hDomain he _heAt
  obtain ⟨Pt,Qt,_hP,_hQ,hAt⟩ := hDomain.2.1 t hDomain.2.2.1
  exact binary_first_derivative_change_bounds μX l u hl model P Q p q hBase.1 normG normK hG hK d hDomain.1.1
    e he.1 Pt Qt t hAt.1 _ hAC
end Papers.GeneralFunctional.AteFirstDerivativeChangeComponents

namespace Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
open AteApplicationComponents
set_option maxHeartbeats 12000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model Phat Qhat phat qhat`)](hyp:hAnchor); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [There are positive uniform constants for the full binary nuisance first and mixed second differentiability, derivative essential-supremum bounds, second-order L2 Taylor remainders, and first-derivative change bounds on the specified original local path domains](goal). -/
lemma binary_uniform_nuisance_regularity {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (Qhat : ProbabilityMeasure (X × Bool))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (hAnchor : Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model Phat Qhat phat qhat)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r ct : ℝ) :
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧
      Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model phat qhat normG normK r binaryGammaSlice binaryAlphaSlice ∧
      Assumptions.NuisanceDerivativesBounded μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r binaryGammaSlice binaryAlphaSlice L₁ L₂ ∧
      Assumptions.NuisanceTaylorRemainders μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice L₂ ∧
      Assumptions.FirstDerivativeChanges μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
        (binarySliceClass l u) model Phat phat qhat normG normK r ct binaryGammaSlice binaryAlphaSlice L₁ := by
  let B := 1+8*|u|
  let Cfirst := 16*B/l^2
  let Cchange := 16*(2/l^2+2*B^2/l^4)
  let L₁ := 1+Cfirst+Cchange
  let L₂ := 128*B/l^3
  have hB : 0 < B := by dsimp only [B];positivity
  have hFirst : 0 < Cfirst := by dsimp only [Cfirst];positivity
  have hChange : 0 < Cchange := by dsimp only [Cchange];positivity
  have hL₁ : 0 < L₁ := by dsimp only [L₁];linarith
  have hL₂ : 0 < L₂ := by dsimp only [L₂];positivity
  have hFirstLe : Cfirst ≤ L₁ := by dsimp only [L₁];linarith
  have hChangeLe : Cchange ≤ L₁ := by dsimp only [L₁];linarith
  have hC2 := AteAlphaRegularityComponents.binary_nuisances_twice_differentiable μX l u hl model phat qhat normG normK hG hK r
  have hBound := AteUniformBoundsComponents.binary_nuisance_derivatives_bounded μX l u hl model Phat Qhat phat qhat hAnchor normG normK hG hK r
  have hTaylor := AteUniformBoundsComponents.binary_nuisance_taylor_remainders μX l u hl model Phat Qhat phat qhat hAnchor normG normK hG hK r ct
  have hChanges := binary_first_derivative_changes μX l u hl model Phat Qhat phat qhat hAnchor normG normK hG hK r ct
  refine ⟨L₁,L₂,hL₁,hL₂,hC2,?_,hTaylor,?_⟩
  · intro P Q p q hBase
    have hb := hBound P Q p q hBase
    constructor
    · intro d hd
      apply (hb.1 d hd).trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hFirstLe ENNReal.toReal_nonneg
    · exact hb.2
  · intro P Q p q hBase d e a t hDomain he heAt
    apply (hChanges P Q p q hBase d e a t hDomain he heAt).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChangeLe (abs_nonneg t)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
end Papers.GeneralFunctional.AteFirstDerivativeChangeComponents
