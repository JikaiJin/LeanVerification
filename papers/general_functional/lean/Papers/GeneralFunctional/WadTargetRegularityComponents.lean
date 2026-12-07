module
public import Papers.GeneralFunctional.WadTargetCoefficientComponents
public import Papers.GeneralFunctional.DsTargetRegularityComponents
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadTargetRegularityComponents

/-- Assume [absolute integrability (`Integrable g μ`)](hyp:hg); [the almost-everywhere bounds `∀ᵐ (y : Y) ∂μ, |f y| ≤ g y`](hyp:hfg). Then [An integrable real envelope bounds the actual integral through its absolute integral](goal).

In notation: `|∫ (y : Y), f y ∂μ| ≤ ∫ (y : Y), ‖g y‖ ∂μ`. -/
lemma abs_integral_le_envelope {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f g : Y → ℝ) (hg : Integrable g μ)
    (hfg : ∀ᵐ y ∂μ,|f y| ≤ g y) : |∫ y,f y ∂μ| ≤ ∫ y,‖g y‖ ∂μ := by
  have h := norm_integral_le_of_norm_le hg.norm (hfg.mono fun y hy =>
    (show ‖f y‖ ≤ ‖g y‖ from by simpa only [Real.norm_eq_abs] using hy.trans (le_abs_self (g y))))
  simpa only [Real.norm_eq_abs] using h

/-- With [the strict bound `|x0| < a`](hyp:hx0); [absolute integrability of `B0` under `μ`](hyp:hB0); [absolute integrability of `B1` under `μ`](hyp:hB1); [for every `(t : ℝ)`, whenever the bound `|t| ≤ a`, almost-everywhere strong measurability of `(F t)` under `μ`](hyp:hF); [almost-everywhere strong measurability of `(fun y => deriv (fun t => F t y) x0)` under `μ`](hyp:hD); [for almost every `y` under `μ`, for every `(t : ℝ)`, whenever the bound `|t| ≤ a`, `(fun t => F t y)` having derivative `(deriv (fun t => F t y) t)` at `t` and the bound `|F t y| ≤ B0 y` and the bound `|deriv (fun t => F t y) t| ≤ B1 y`](hyp:hAE), [Dominated differentiation holds at every interior parameter point with the actual scalar derivative and integrable derivative witness](goal). -/
lemma dominated_derivative_at_point {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (F : ℝ → Y → ℝ) (B0 B1 : Y → ℝ) (a x0 : ℝ) (hx0 : |x0| < a)
    (hB0 : Integrable B0 μ) (hB1 : Integrable B1 μ)
    (hF : ∀ t : ℝ,|t| ≤ a → AEStronglyMeasurable (F t) μ)
    (hD : AEStronglyMeasurable (fun y => deriv (fun t => F t y) x0) μ)
    (hAE : ∀ᵐ y ∂μ,∀ t : ℝ,|t| ≤ a →
      HasDerivAt (fun t => F t y) (deriv (fun t => F t y) t) t ∧
      |F t y| ≤ B0 y ∧ |deriv (fun t => F t y) t| ≤ B1 y) :
    Integrable (fun y => deriv (fun t => F t y) x0) μ ∧
    HasDerivAt (fun t => ∫ y,F t y ∂μ) (∫ y,deriv (fun t => F t y) x0 ∂μ) x0 := by
  have hn : Ioo (-a) a ∈ 𝓝 x0 := Ioo_mem_nhds (abs_lt.mp hx0).1 (abs_lt.mp hx0).2
  have hFm : ∀ᶠ t in 𝓝 x0,AEStronglyMeasurable (F t) μ := by
    filter_upwards [hn] with t ht
    exact hF t (abs_lt.mpr ht).le
  have hFi : Integrable (F x0) μ := hB0.mono' (hF x0 hx0.le)
    (hAE.mono fun y hy => by simpa only [Real.norm_eq_abs] using (hy x0 hx0.le).2.1)
  have hb : ∀ᵐ y ∂μ,∀ t ∈ Ioo (-a) a,‖deriv (fun t => F t y) t‖ ≤ B1 y := by
    filter_upwards [hAE] with y hy
    intro t ht
    simpa only [Real.norm_eq_abs] using (hy t (abs_lt.mpr ht).le).2.2
  have hd : ∀ᵐ y ∂μ,∀ t ∈ Ioo (-a) a,HasDerivAt (fun t => F t y) (deriv (fun t => F t y) t) t := by
    filter_upwards [hAE] with y hy
    intro t ht
    exact (hy t (abs_lt.mpr ht).le).1
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := fun t y => deriv (fun t => F t y) t) (bound := B1)
    (s := Ioo (-a) a) hn hFm hFi hD hb hB1 hd

/-- Assume [absolute integrability (`Integrable B0 μ`)](hyp:hB0); [absolute integrability (`Integrable B1 μ`)](hyp:hB1); [absolute integrability (`Integrable B2 μ`)](hyp:hB2); [the quantified measurability, bound requirements `∀ (s t : ℝ), |s| ≤ a → |t| ≤ b → AEStronglyMeasurable (F s t) μ ∧ AEStronglyMeasurable (fun y => deriv (fun v => F s v y) t) μ ∧ AEStronglyMeasurable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ`](hyp:hMeas); [existence of the indicated parameter derivative almost everywhere (`∀ᵐ (y : Y) ∂μ, ∀ (s t : ℝ), |s| ≤ a → |t| ≤ b → HasDerivAt (fun v => F s v y) (deriv (fun v => F s v y) t) t ∧ HasDerivAt (fun u => deriv (fun v => F u v y) t) (deriv (fun u => deriv (fun v => F u v y) t) s) s ∧ |F s t y| ≤ B0 y ∧ |deriv (fun v => F s v y) t| ≤ B1 y ∧ |deriv (fun u => deriv (fun v => F u v y) t) s| ≤ B2 y`)](hyp:hAE). Then [A dominated parameter rectangle yields genuine first and nested mixed derivatives of the actual integral at every interior point](goal).

In notation: `Integrable (F s t) μ ∧ Integrable (fun y => deriv (fun v => F s v y) t) μ ∧ Integrable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ ∧ HasDerivAt (fun v => ∫ (y : Y), F s v y ∂μ) (∫ (y : Y), deriv (fun v => F s v y) t ∂μ) t ∧ HasDerivAt (fun u => deriv (fun v => ∫ (y : Y), F u v y ∂μ) t) (∫ (y : Y), deriv (fun u => deriv (fun v => F u v y) t) s ∂μ) s ∧ |∫ (y : Y), F s t y ∂μ| ≤ ∫ (y : Y), ‖B0 y‖ ∂μ ∧ |deriv (fun v => ∫ (y : Y), F s v y ∂μ) t| ≤ ∫ (y : Y), ‖B1 y‖ ∂μ ∧ |deriv (fun u => deriv (fun v => ∫ (y : Y), F u v y ∂μ) t) s| ≤ ∫ (y : Y), ‖B2 y‖ ∂μ`. -/
lemma rectangle_integral_data {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (F : ℝ → ℝ → Y → ℝ) (B0 B1 B2 : Y → ℝ) (a b : ℝ)
    (hB0 : Integrable B0 μ) (hB1 : Integrable B1 μ) (hB2 : Integrable B2 μ)
    (hMeas : ∀ s t : ℝ,|s| ≤ a → |t| ≤ b →
      AEStronglyMeasurable (F s t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun v => F s v y) t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ)
    (hAE : ∀ᵐ y ∂μ,∀ s t : ℝ,|s| ≤ a → |t| ≤ b →
      HasDerivAt (fun v => F s v y) (deriv (fun v => F s v y) t) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v y) t) (deriv (fun u => deriv (fun v => F u v y) t) s) s ∧
      |F s t y| ≤ B0 y ∧ |deriv (fun v => F s v y) t| ≤ B1 y ∧
      |deriv (fun u => deriv (fun v => F u v y) t) s| ≤ B2 y) :
    ∀ s t : ℝ,|s| < a → |t| < b →
      Integrable (F s t) μ ∧ Integrable (fun y => deriv (fun v => F s v y) t) μ ∧
      Integrable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ ∧
      HasDerivAt (fun v => ∫ y,F s v y ∂μ) (∫ y,deriv (fun v => F s v y) t ∂μ) t ∧
      HasDerivAt (fun u => deriv (fun v => ∫ y,F u v y ∂μ) t)
        (∫ y,deriv (fun u => deriv (fun v => F u v y) t) s ∂μ) s ∧
      |∫ y,F s t y ∂μ| ≤ ∫ y,‖B0 y‖ ∂μ ∧
      |deriv (fun v => ∫ y,F s v y ∂μ) t| ≤ ∫ y,‖B1 y‖ ∂μ ∧
      |deriv (fun u => deriv (fun v => ∫ y,F u v y ∂μ) t) s| ≤ ∫ y,‖B2 y‖ ∂μ := by
  intro s t hs ht
  have hInner (u : ℝ) (hu : |u| ≤ a) :
      Integrable (fun y => deriv (fun v => F u v y) t) μ ∧
      HasDerivAt (fun v => ∫ y,F u v y ∂μ) (∫ y,deriv (fun v => F u v y) t ∂μ) t := by
    apply dominated_derivative_at_point μ (F u) B0 B1 b t ht hB0 hB1
      (fun v hv => (hMeas u v hu hv).1) (hMeas u t hu ht.le).2.1
    filter_upwards [hAE] with y hy
    intro v hv
    exact ⟨(hy u v hu hv).1,(hy u v hu hv).2.2.1,(hy u v hu hv).2.2.2.1⟩
  have hOuter := dominated_derivative_at_point μ (fun u y => deriv (fun v => F u v y) t) B1 B2 a s hs hB1 hB2
    (fun u hu => (hMeas u t hu ht.le).2.1) (hMeas s t hs.le ht.le).2.2 (by
      filter_upwards [hAE] with y hy
      intro u hu
      exact ⟨(hy u t hu ht.le).2.1,(hy u t hu ht.le).2.2.2.1,(hy u t hu ht.le).2.2.2.2⟩)
  have hEq : (fun u => deriv (fun v => ∫ y,F u v y ∂μ) t)=ᶠ[𝓝 s]
      (fun u => ∫ y,deriv (fun v => F u v y) t ∂μ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2] with u hu
    exact (hInner u (abs_lt.mpr hu).le).2.deriv
  have hMixed := hOuter.2.congr_of_eventuallyEq hEq
  have hValueInt : Integrable (F s t) μ := hB0.mono' (hMeas s t hs.le ht.le).1
    (hAE.mono fun y hy => by simpa only [Real.norm_eq_abs] using (hy s t hs.le ht.le).2.2.1)
  refine ⟨hValueInt,(hInner s hs.le).1,hOuter.1,(hInner s hs.le).2,hMixed,?_,?_,?_⟩
  · exact abs_integral_le_envelope μ _ B0 hB0 (hAE.mono fun y hy => (hy s t hs.le ht.le).2.2.1)
  · rw [(hInner s hs.le).2.deriv]
    exact abs_integral_le_envelope μ _ B1 hB1 (hAE.mono fun y hy => (hy s t hs.le ht.le).2.2.2.1)
  · rw [hMixed.deriv]
    exact abs_integral_le_envelope μ _ B2 hB2 (hAE.mono fun y hy => (hy s t hs.le ht.le).2.2.2.2)

/-- Assume [measurability (`Measurable n`)](hyp:hn); [measurability (`Measurable m`)](hyp:hm); [measurability (`Measurable w`)](hyp:hw); [measurability (`Measurable ad`)](hyp:had); [measurability (`Measurable bd`)](hyp:hbd); [measurability (`Measurable ae`)](hyp:hae); [measurability (`Measurable be`)](hyp:hbe); [measurability (`Measurable kd`)](hyp:hkd); [measurability (`Measurable ke`)](hyp:hke); [almost-everywhere nonvanishing (`∀ᵐ (y : Y) ∂μ, ∀ (s t : ℝ), |s| ≤ a → |t| ≤ b → m y + s * bd y + t * be y ≠ 0`)](hyp:hPos). Then [Explicit rational partial formulas give fibre measurability on one common nonzero-denominator set without intersecting parameter-dependent null sets](goal).

In notation: `have F := fun s t y => (w y + s * kd y + t * ke y) * ((n y + s * ad y + t * ae y) / (m y + s * bd y + t * be y)); ∀ (s t : ℝ), |s| ≤ a → |t| ≤ b → AEStronglyMeasurable (F s t) μ ∧ AEStronglyMeasurable (fun y => deriv (fun v => F s v y) t) μ ∧ AEStronglyMeasurable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ`. -/
lemma weighted_ratio_fibre_measurable {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (n m w ad bd ae be kd ke : Y → ℝ)
    (hn : Measurable n) (hm : Measurable m) (hw : Measurable w)
    (had : Measurable ad) (hbd : Measurable bd) (hae : Measurable ae) (hbe : Measurable be)
    (hkd : Measurable kd) (hke : Measurable ke) (a b : ℝ)
    (hPos : ∀ᵐ y ∂μ,∀ s t : ℝ,|s| ≤ a → |t| ≤ b → m y+s*bd y+t*be y ≠ 0) :
    let F := fun s t y => (w y+s*kd y+t*ke y)*((n y+s*ad y+t*ae y)/(m y+s*bd y+t*be y))
    ∀ s t : ℝ,|s| ≤ a → |t| ≤ b →
      AEStronglyMeasurable (F s t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun v => F s v y) t) μ ∧
      AEStronglyMeasurable (fun y => deriv (fun u => deriv (fun v => F u v y) t) s) μ := by
  dsimp only
  intro s t hs ht
  let F := fun s t y => (w y+s*kd y+t*ke y)*((n y+s*ad y+t*ae y)/(m y+s*bd y+t*be y))
  have hN : Measurable (fun y => n y+s*ad y+t*ae y) := (hn.add (had.const_mul s)).add (hae.const_mul t)
  have hM : Measurable (fun y => m y+s*bd y+t*be y) := (hm.add (hbd.const_mul s)).add (hbe.const_mul t)
  have hW : Measurable (fun y => w y+s*kd y+t*ke y) := (hw.add (hkd.const_mul s)).add (hke.const_mul t)
  let N := fun y => n y+s*ad y+t*ae y
  let M := fun y => m y+s*bd y+t*be y
  let W := fun y => w y+s*kd y+t*ke y
  let G1 := fun y => ke y*(N y/M y)+W y*((ae y*M y-N y*be y)/(M y)^2)
  let G2 := fun y => kd y*((ae y*M y-N y*be y)/(M y)^2)+
    ke y*((ad y*M y-N y*bd y)/(M y)^2)+
    W y*((2*N y*bd y*be y-ad y*M y*be y-ae y*M y*bd y)/(M y)^3)
  have hF : Measurable (F s t) := hW.mul (hN.div hM)
  have hG1 : Measurable G1 := (hke.mul (hN.div hM)).add
    (hW.mul (((hae.mul hM).sub (hN.mul hbe)).div (hM.pow_const 2)))
  have hG2 : Measurable G2 := ((hkd.mul (((hae.mul hM).sub (hN.mul hbe)).div (hM.pow_const 2))).add
    (hke.mul (((had.mul hM).sub (hN.mul hbd)).div (hM.pow_const 2)))).add
    (hW.mul ((((((hN.const_mul 2).mul hbd).mul hbe).sub ((had.mul hM).mul hbe)).sub
      ((hae.mul hM).mul hbd)).div (hM.pow_const 3)))
  have hEq1 : (fun y => deriv (fun v => F s v y) t)=ᵐ[μ] G1 := by
    filter_upwards [hPos] with y hy
    exact (AteTargetRegularityComponents.weighted_affine_ratio_partial (n y) (m y) (ad y) (bd y) (ae y) (be y)
      (w y) (kd y) (ke y) s t (hy s t hs ht)).deriv
  have hEq2 : (fun y => deriv (fun u => deriv (fun v => F u v y) t) s)=ᵐ[μ] G2 := by
    filter_upwards [hPos] with y hy
    exact (AteTargetRegularityComponents.weighted_affine_ratio_mixed_partial (n y) (m y) (ad y) (bd y) (ae y) (be y)
      (w y) (kd y) (ke y) s t (hy s t hs ht)).deriv
  exact ⟨hF.aestronglyMeasurable,hG1.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hEq1),
    hG2.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hEq2)⟩

/-- With [strict positivity of `l`](hyp:hl); [a C1 probability-density weight on the unit interval that vanishes at both endpoints for `ω`](hyp:hω); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX intervalReference Measure.count (wadSliceClass l u Cd) model P Q p q`](hyp:hAd); [the equality `Q = trainingMarginal P`](hyp:hQ); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(continuousReference μX) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod intervalReference) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `(continuousReference μX) (μX.prod intervalReference) normG normK e`](hyp:he), [Actual WAD coefficient sections have one full-measure covariate set supporting all-parameter fibre measurability of the genuine partial derivatives](goal). -/
lemma wad_fibre_measurable_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
      AEStronglyMeasurable (fun v => WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e s t (x,v)) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun b => WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e s b (x,v)) t) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun a => deriv (fun b => WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e a b (x,v)) t) s) intervalReference := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  obtain ⟨B,hB,hWeight⟩ := WadTargetComponents.weight_derivative_bound ω hω
  obtain ⟨R,hR,hn,hm,hw,had,hbd,hae,hbe,hkd,hke,hCoeff⟩ :=
    WadTargetCoefficientComponents.weighted_coefficients μX l u Cd hl ω hω B hB.le hWeight model P Q p q hAd hQ normG normK hG hK d e hd he
  let δ := min 1 (l/(4*R))
  have hδ : 0 < δ := by dsimp only [δ];positivity
  have hPos : ∀ᵐ z ∂μX.prod intervalReference,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
      WadCoefficientComponents.denominatorMap (p,q) z+s*WadCoefficientComponents.denominatorMap d z+t*WadCoefficientComponents.denominatorMap e z ≠ 0 := by
    filter_upwards [hCoeff] with z hz
    intro s t hs ht
    obtain ⟨hml,hnB,hmB,hwB,hadB,hbdB,haeB,hbeB,hkdB,hkeB⟩ := hz
    have h := AteTargetRegularityComponents.affine_rectangle_coefficient_bounds _ _ _ _ _ _ _ _ _ R l s t
      hl hR hml hnB hmB hwB hadB hbdB haeB hbeB hkdB hkeB hs ht
    exact ne_of_gt ((half_pos hl).trans_le h.1)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hPos] with x hx
  have hSection : Measurable (fun v : ℝ => (x,v)) := measurable_const.prodMk measurable_id
  exact weighted_ratio_fibre_measurable intervalReference _ _ _ _ _ _ _ _ _
    (hn.comp hSection) (hm.comp hSection) (hw.comp hSection) (had.comp hSection) (hbd.comp hSection)
    (hae.comp hSection) (hbe.comp hSection) (hkd.comp hSection) (hke.comp hSection) δ δ hx

/-- Assume [`a` is positive](hyp:ha); [`B0` is integrable under `(μX.prod intervalReference)`](hyp:hB0); [`B1` is integrable under `(μX.prod intervalReference)`](hyp:hB1); [`B2` is integrable under `(μX.prod intervalReference)`](hyp:hB2); [for every `s t : ℝ`, `|s|` is at most `a` implies `|t|` is at most `a` implies `(F s t)` is almost everywhere strongly measurable under `(μX.prod intervalReference)` and `(fun z => deriv (fun v => F s v z) t)` is almost everywhere strongly measurable under `(μX.prod intervalReference)` and `(fun z => deriv (fun u => deriv (fun v => F u v z) t) s)` is almost everywhere strongly measurable under `(μX.prod intervalReference)`](hyp:hMeas); [for almost every `z ∂μX.prod intervalReference`, for every `s t : ℝ`, `|s|` is at most `a` implies `|t|` is at most `a` implies `(fun v => F s v z)` has derivative `(deriv (fun v => F s v z) t)` at `t` and `(fun u => deriv (fun v => F u v z) t)` has derivative `(deriv (fun u => deriv (fun v => F u v z) t) s)` at `s` and `|F s t z|` is at most `B0 z` and `|deriv (fun v => F s v z) t|` is at most `B1 z` and `|deriv (fun u => deriv (fun v => F u v z) t) s|` is at most `B2 z`](hyp:hAE); [for almost every `x ∂μX`, for every `s t : ℝ`, `|s|` is at most `a` implies `|t|` is at most `a` implies `(fun v => F s t (x,v))` is almost everywhere strongly measurable under `intervalReference` and `(fun v => deriv (fun b => F s b (x,v)) t)` is almost everywhere strongly measurable under `intervalReference` and `(fun v => deriv (fun c => deriv (fun b => F c b (x,v)) t) s)` is almost everywhere strongly measurable under `intervalReference`](hyp:hFibreMeas); [for almost every `x ∂μX`, for every `s t : ℝ`, `f s t x` equals `∫ v,F s t (x,v) ∂intervalReference`](hyp:hValue). Then [Uniform fibre data transports joint dominated derivatives to the actual integrated scalar family with outer integrable envelopes](goal). -/
lemma fibre_integrated_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX]
    (F : ℝ → ℝ → X × ℝ → ℝ) (f : ℝ → ℝ → X → ℝ)
    (B0 B1 B2 : X × ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hB0 : Integrable B0 (μX.prod intervalReference))
    (hB1 : Integrable B1 (μX.prod intervalReference))
    (hB2 : Integrable B2 (μX.prod intervalReference))
    (hMeas : ∀ s t : ℝ,|s| ≤ a → |t| ≤ a →
      AEStronglyMeasurable (F s t) (μX.prod intervalReference) ∧
      AEStronglyMeasurable (fun z => deriv (fun v => F s v z) t) (μX.prod intervalReference) ∧
      AEStronglyMeasurable (fun z => deriv (fun u => deriv (fun v => F u v z) t) s) (μX.prod intervalReference))
    (hAE : ∀ᵐ z ∂μX.prod intervalReference,∀ s t : ℝ,|s| ≤ a → |t| ≤ a →
      HasDerivAt (fun v => F s v z) (deriv (fun v => F s v z) t) t ∧
      HasDerivAt (fun u => deriv (fun v => F u v z) t) (deriv (fun u => deriv (fun v => F u v z) t) s) s ∧
      |F s t z| ≤ B0 z ∧ |deriv (fun v => F s v z) t| ≤ B1 z ∧
      |deriv (fun u => deriv (fun v => F u v z) t) s| ≤ B2 z)
    (hFibreMeas : ∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ a → |t| ≤ a →
      AEStronglyMeasurable (fun v => F s t (x,v)) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun b => F s b (x,v)) t) intervalReference ∧
      AEStronglyMeasurable (fun v => deriv (fun c => deriv (fun b => F c b (x,v)) t) s) intervalReference)
    (hValue : ∀ᵐ x ∂μX,∀ s t : ℝ,f s t x=∫ v,F s t (x,v) ∂intervalReference) :
    ∃ C0 C1 C2 : X → ℝ,Integrable C0 μX ∧ Integrable C1 μX ∧ Integrable C2 μX ∧
      (∀ s t : ℝ,|s| ≤ a/2 → |t| ≤ a/2 →
        AEStronglyMeasurable (f s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => f s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => f u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ a/2 → |t| ≤ a/2 →
        HasDerivAt (fun v => f s v x) (deriv (fun v => f s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => f u v x) t) (deriv (fun u => deriv (fun v => f u v x) t) s) s ∧
        |f s t x| ≤ C0 x ∧ |deriv (fun v => f s v x) t| ≤ C1 x ∧
        |deriv (fun u => deriv (fun v => f u v x) t) s| ≤ C2 x) := by
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference];infer_instance
  let C0 := fun x => ∫ v,‖B0 (x,v)‖ ∂intervalReference
  let C1 := fun x => ∫ v,‖B1 (x,v)‖ ∂intervalReference
  let C2 := fun x => ∫ v,‖B2 (x,v)‖ ∂intervalReference
  have hGood : ∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ a/2 → |t| ≤ a/2 →
      deriv (fun v => f s v x) t=(∫ v,deriv (fun b => F s b (x,v)) t ∂intervalReference) ∧
      deriv (fun u => deriv (fun v => f u v x) t) s=
        (∫ v,deriv (fun c => deriv (fun b => F c b (x,v)) t) s ∂intervalReference) ∧
      HasDerivAt (fun v => f s v x) (deriv (fun v => f s v x) t) t ∧
      HasDerivAt (fun u => deriv (fun v => f u v x) t) (deriv (fun u => deriv (fun v => f u v x) t) s) s ∧
      |f s t x| ≤ C0 x ∧ |deriv (fun v => f s v x) t| ≤ C1 x ∧
      |deriv (fun u => deriv (fun v => f u v x) t) s| ≤ C2 x := by
    filter_upwards [hB0.prod_right_ae,hB1.prod_right_ae,hB2.prod_right_ae,
      Measure.ae_ae_of_ae_prod hAE,hFibreMeas,hValue] with x hB0x hB1x hB2x hAEx hMx hVx
    intro s t hs ht
    obtain ⟨_hI0,_hI1,_hI2,hD,hDD,hNorm0,hNorm1,hNorm2⟩ := rectangle_integral_data intervalReference
      (fun s t v => F s t (x,v)) (fun v => B0 (x,v)) (fun v => B1 (x,v)) (fun v => B2 (x,v)) a a
      hB0x hB1x hB2x hMx hAEx s t (hs.trans_lt (half_lt_self ha)) (ht.trans_lt (half_lt_self ha))
    have hFirst := hD.congr_of_eventuallyEq (Eventually.of_forall (fun v => hVx s v))
    have hMixed := hDD.congr_of_eventuallyEq (Eventually.of_forall (fun u =>
      congrArg (fun g : ℝ → ℝ => deriv g t) (funext fun v => hVx u v)))
    refine ⟨hFirst.deriv,hMixed.deriv,hFirst.differentiableAt.hasDerivAt,hMixed.differentiableAt.hasDerivAt,?_,?_,?_⟩
    · rw [hVx s t]
      exact hNorm0
    · rw [hFirst.deriv]
      rw [hD.deriv] at hNorm1
      exact hNorm1
    · rw [hMixed.deriv]
      rw [hDD.deriv] at hNorm2
      exact hNorm2
  refine ⟨C0,C1,C2,hB0.norm.integral_prod_left,hB1.norm.integral_prod_left,hB2.norm.integral_prod_left,?_,?_⟩
  · intro s t hs ht
    have hsA : |s| ≤ a := hs.trans (half_le_self ha.le)
    have htA : |t| ≤ a := ht.trans (half_le_self ha.le)
    have hI0 : Integrable (F s t) (μX.prod intervalReference) :=
      hB0.mono' (hMeas s t hsA htA).1 (hAE.mono fun z hz => by
        simpa only [Real.norm_eq_abs] using (hz s t hsA htA).2.2.1)
    have hI1 : Integrable (fun z => deriv (fun v => F s v z) t) (μX.prod intervalReference) :=
      hB1.mono' (hMeas s t hsA htA).2.1 (hAE.mono fun z hz => by
        simpa only [Real.norm_eq_abs] using (hz s t hsA htA).2.2.2.1)
    have hI2 : Integrable (fun z => deriv (fun u => deriv (fun v => F u v z) t) s) (μX.prod intervalReference) :=
      hB2.mono' (hMeas s t hsA htA).2.2 (hAE.mono fun z hz => by
        simpa only [Real.norm_eq_abs] using (hz s t hsA htA).2.2.2.2)
    refine ⟨hI0.integral_prod_left.aestronglyMeasurable.congr
      (Filter.EventuallyEq.symm (hValue.mono fun x hx => hx s t)),?_,?_⟩
    · exact hI1.integral_prod_left.aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm (hGood.mono fun x hx => (hx s t hs ht).1))
    · exact hI2.integral_prod_left.aestronglyMeasurable.congr
        (Filter.EventuallyEq.symm (hGood.mono fun x hx => (hx s t hs ht).2.1))
  · exact hGood.mono fun x hx => fun s t hs ht => (hx s t hs ht).2.2

/-- Assume [`l` is positive](hyp:hl); [`ω` is a C1 unit-interval density vanishing at both endpoints](hyp:hω); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q`)](hyp:hAd); [`Q` equals `trainingMarginal P`](hyp:hQ); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(continuousReference μX)`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod intervalReference)`](hyp:hK); [`d` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:hd); [`e` has measurable integrable component densities and finite total signed-direction size for `(continuousReference μX) (μX.prod intervalReference) normG normK`](hyp:he). Then [The actual WAD slice family has one positive parameter rectangle and three integrable envelopes; its value, first-partial, and mixed-partial sections are almost-everywhere strongly measurable at each fixed parameter pair, and on one common full-measure covariate set the genuine first and mixed derivatives and all three envelope bounds hold throughout that rectangle](goal). -/
lemma wad_slice_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (Q : ProbabilityMeasure (X × ℝ))
    (p : (X × ℝ) × Bool → ℝ) (q : X × ℝ → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX intervalReference (Measure.count : Measure Bool) (wadSliceClass l u Cd) model P Q p q)
    (hQ : Q=trainingMarginal P)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (d e : RawDirection (X × ℝ) Bool)
    (hd : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK d)
    (he : FiniteRawDirection (continuousReference μX) (μX.prod intervalReference) normG normK e) :
    let f := fun s t x => WadPhysicalSliceComponents.wadTargetSlice ω x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ,0 < δ ∧ ∃ C0 C1 C2 : X → ℝ,Integrable C0 μX ∧ Integrable C1 μX ∧ Integrable C2 μX ∧
      (∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (f s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => f s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => f u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX,∀ s t : ℝ,|s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => f s v x) (deriv (fun v => f s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => f u v x) t) (deriv (fun u => deriv (fun v => f u v x) t) s) s ∧
        |f s t x| ≤ C0 x ∧ |deriv (fun v => f s v x) t| ≤ C1 x ∧
        |deriv (fun u => deriv (fun v => f u v x) t) s| ≤ C2 x) := by
  dsimp only
  let F := WadTargetCoefficientComponents.jointTargetIntegrand ω p q d e
  let f := fun s t x => WadPhysicalSliceComponents.wadTargetSlice ω x
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
    (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
      (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
  obtain ⟨δ0,hδ0,B0,B1,B2,hB0,hB1,hB2,hJM,hJA⟩ :=
    WadTargetCoefficientComponents.joint_integrand_rectangle_data μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  obtain ⟨δ1,hδ1,hFM⟩ := wad_fibre_measurable_data μX l u Cd hl ω hω model P Q p q hAd hQ normG normK hG hK d e hd he
  let a := min δ0 δ1
  have ha : 0 < a := lt_min hδ0 hδ1
  refine ⟨a/2,half_pos ha,?_⟩
  refine fibre_integrated_rectangle_data μX F f B0 B1 B2 a ha hB0 hB1 hB2 ?_ ?_ ?_ ?_
  · intro s t hs ht
    exact hJM s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · exact hJA.mono fun z hz => fun s t hs ht => hz s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · exact hFM.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact WadTargetCoefficientComponents.target_slice_joint_integral_ae μX ω p q d e
      (DensityPresentationComponents.represented_density_integrable (μX.prod intervalReference) Q q hAd.2.2.1)
      hd.2.2.2.1 he.2.2.2.1

/-- Assume [positivity `0 < l`](hyp:hl), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK), and [the quantified identities and implications `∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1`](hyp:hNoShift). Then [The exact original WAD slice differentiation-under-integral predicate holds on the original feasible direction and presented rectangle domains](goal).

The conclusion in notation is `Assumptions.SliceDifferentiationUnderIntegral μX intervalReference Measure.count (wadSliceClass l u Cd) model phat qhat normG normK r (WadPhysicalSliceComponents.wadTargetSlice ω)`. -/
lemma slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (l u Cd : ℝ) (hl : 0 < l) (ω : ℝ → ℝ) (hω : WadWeight ω)
    (model : Set (ProbabilityMeasure ((X × ℝ) × Bool) × ProbabilityMeasure (X × ℝ)))
    (phat : (X × ℝ) × Bool → ℝ) (qhat : X × ℝ → ℝ)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK)
    (r : ℝ) (hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1) :
    Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model phat qhat normG normK r (WadPhysicalSliceComponents.wadTargetSlice ω) := by
  intro P Q p q hBase d e hd he hRect
  obtain ⟨δ,hδ,B0,B1,B2,hB0,hB1,hB2,hMeas,hAE⟩ :=
    wad_slice_rectangle_data μX l u Cd hl ω hω model P Q p q hBase.1 (hNoShift (P,Q) hBase.1.1) normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B0,B1,B2,hB0,hB1,hB2,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

-- keep: Currently unused saved-checkpoint/API compatibility endpoint concrete_slice_and_actual_target_C2 in WadTargetRegularityComponents; retain the existing proof/interface under the explicit old-proof preservation instruction, without asserting current reachability.
/-- Assume [the density representation `RepresentsDensity (continuousReference μX) Phat phat`](hyp:hp), and [positive lower and upper anchor-density bounds holding almost everywhere under the continuous-dose binary-outcome reference (`Assumptions.WadAnchorDensityBounds μX phat l u`)](hyp:hb), and [positive dose-derivative budget, C1 dose sections, and the stated within-derivative cap at every covariate and outcome (`Assumptions.WadAnchorDensityDerivative phat Cd`)](hyp:hd), and [C1 regularity on the closed unit interval, unit-interval density normalization, and zero values at both endpoints (`WadWeight ω`)](hyp:hω), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (continuousReference μX) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod intervalReference) normK`)](hyp:hK). Then [The full original WAD smooth model satisfies exact slice differentiation and genuine C2 of both its integral target and actual fixed-weak target](goal).

The conclusion in notation is `have p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat; have q := applicationDensity (μX.prod intervalReference) fun x => True; have laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l / 2) (2 * u); have smooth := {P | P ∈ laws ∧ ∀ᵐ (x : X) ∂μX, (fun dy => p P ((x, dy.1), dy.2)) ∈ wadSliceClass l u Cd}; have model := noShiftLocalModel smooth; have γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P); have χIntegral := Definitions.CsTargetFunctional (wadLinearMap ω) γ; have χActual := fun P _Q => Definitions.WadTarget μX P ω; Assumptions.SliceDifferentiationUnderIntegral μX intervalReference Measure.count (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (WadPhysicalSliceComponents.wadTargetSlice ω) ∧ Assumptions.TargetTwiceDifferentiable μX intervalReference Measure.count (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral rReg ∧ Assumptions.TargetTwiceDifferentiable μX intervalReference Measure.count (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg`. -/
lemma concrete_slice_and_actual_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd rModel rReg : ℝ)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (normG : SignedMeasure ((X × ℝ) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × ℝ) → ℝ≥0∞)
    (hG : IsDirectionNorm (continuousReference μX) normG) (hK : IsDirectionNorm (μX.prod intervalReference) normK) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
    let smooth := {P ∈ laws | ∀ᵐ x ∂μX,(fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
    let model := noShiftLocalModel smooth
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let χIntegral := Definitions.CsTargetFunctional (wadLinearMap ω) γ
    let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    Assumptions.SliceDifferentiationUnderIntegral μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg (WadPhysicalSliceComponents.wadTargetSlice ω) ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χIntegral rReg ∧
    Assumptions.TargetTwiceDifferentiable μX intervalReference (Measure.count : Measure Bool)
      (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK χActual rReg := by
  dsimp only
  let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let laws := applicationLawClass (continuousReference μX) (WadWeakDomain μX Cd) phat rModel (l/2) (2*u)
  let model := noShiftLocalModel {P ∈ laws | ∀ᵐ x ∂μX,
    (fun dy : ℝ × Bool => p P ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd}
  let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
  let χIntegral := Definitions.CsTargetFunctional (wadLinearMap ω) γ
  let χActual := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  have hNoShift : ∀ PQ ∈ model,PQ.2=trainingMarginal PQ.1 := by intro PQ hPQ;exact hPQ.2
  have hDom := slice_differentiation_under_integral μX l u Cd hb.1 ω hω model (p Phat) (q (trainingMarginal Phat)) normG normK hG hK rReg hNoShift
  have hRep := WadPhysicalSliceComponents.concrete_target_slice_representation μX Phat phat hp l u Cd rModel hb hd ω hω
  have hC2 := TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX intervalReference
    (Measure.count : Measure Bool) (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg
    (wadLinearMap ω) γ (WadPhysicalSliceComponents.wadTargetSlice ω) hRep hDom
  have hEq : ∀ PQ ∈ model,χActual PQ.1 PQ.2=χIntegral PQ.1 PQ.2 :=
    WadTargetComponents.concrete_actual_target_agreement μX Phat phat hp l u Cd rModel hb hd ω hω
  exact ⟨hDom,hC2,DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference
    (Measure.count : Measure Bool) (wadSliceClass l u Cd) model (p Phat) (q (trainingMarginal Phat)) normG normK rReg χActual χIntegral hEq hC2⟩
end Papers.GeneralFunctional.WadTargetRegularityComponents
