module

public import Papers.GeneralFunctional.AttUniformNuisanceComponents
public import Papers.GeneralFunctional.AteTargetRegularityComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.AttTargetRegularityComponents

universe v

/-- Assume [`n` is measurable](hyp:hn); [`m` is measurable](hyp:hm); [`w` is measurable](hyp:hw); [`ad` is measurable](hyp:had); [`bd` is measurable](hyp:hbd); [`ae` is measurable](hyp:hae); [`be` is measurable](hyp:hbe); [`kd` is measurable](hyp:hkd); [`ke` is measurable](hyp:hke); [`R` is positive](hyp:hR); [`l` is positive](hyp:hl); [for almost every `x ∂μ`, `l` is at most `m x` and `|n x|` is at most `R` and `|m x|` is at most `R` and `|w x|` is at most `R` and `|ad x|` is at most `R` and `|bd x|` is at most `R` and `|ae x|` is at most `R` and `|be x|` is at most `R` and `|kd x|` is at most `R` and `|ke x|` is at most `R`](hyp:hCoeff). Then [A measured weighted affine ratio has one common positive rectangle,actual first and mixed derivatives,and parameter-independent integrable envelopes from primitive coefficient bounds](goal). -/
lemma weighted_ratio_rectangle_data {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (n m w ad bd ae be kd ke : X → ℝ)
    (hn : Measurable n) (hm : Measurable m) (hw : Measurable w)
    (had : Measurable ad) (hbd : Measurable bd) (hae : Measurable ae) (hbe : Measurable be)
    (hkd : Measurable kd) (hke : Measurable ke)
    (R l : ℝ) (hR : 0 < R) (hl : 0 < l)
    (hCoeff : ∀ᵐ x ∂μ,l ≤ m x ∧ |n x| ≤ R ∧ |m x| ≤ R ∧ |w x| ≤ R ∧
      |ad x| ≤ R ∧ |bd x| ≤ R ∧ |ae x| ≤ R ∧ |be x| ≤ R ∧ |kd x| ≤ R ∧ |ke x| ≤ R) :
    let F := fun s t x => (w x+s*kd x+t*ke x)*((n x+s*ad x+t*ae x)/(m x+s*bd x+t*be x))
    ∃ δ : ℝ, 0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ, -- @realizes t_0(positive local ATT ratio radius from actual coefficient and denominator bounds)
      Integrable B₀ μ ∧ Integrable B₁ μ ∧ Integrable B₂ μ ∧
      (∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μ ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μ) ∧
      (∀ᵐ x ∂μ, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t) (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  let nb := fun (b : Bool) (x : X) => if b then n x else 0
  let mb := fun (b : Bool) (x : X) => if b then m x else l
  let adb := fun (b : Bool) (x : X) => if b then ad x else 0
  let bdb := fun (b : Bool) (x : X) => if b then bd x else 0
  let aeb := fun (b : Bool) (x : X) => if b then ae x else 0
  let beb := fun (b : Bool) (x : X) => if b then be x else 0
  have hRR : R ≤ R+l := by linarith
  have hZero : 0 ≤ R+l := (add_pos hR hl).le
  have hLCap : l ≤ R+l := by linarith
  have hBoolCoeff : ∀ᵐ x ∂μ, ∀ b : Bool,l ≤ mb b x ∧ |nb b x| ≤ R+l ∧ |mb b x| ≤ R+l ∧ |w x| ≤ R+l ∧
      |adb b x| ≤ R+l ∧ |bdb b x| ≤ R+l ∧ |aeb b x| ≤ R+l ∧ |beb b x| ≤ R+l ∧ |kd x| ≤ R+l ∧ |ke x| ≤ R+l := by
    filter_upwards [hCoeff] with x hx
    obtain ⟨hml,hnR,hmR,hwR,hadR,hbdR,haeR,hbeR,hkdR,hkeR⟩ := hx
    intro b
    cases b
    · change l ≤ l ∧ |(0 : ℝ)| ≤ R+l ∧ |l| ≤ R+l ∧ |w x| ≤ R+l ∧
        |(0 : ℝ)| ≤ R+l ∧ |(0 : ℝ)| ≤ R+l ∧ |(0 : ℝ)| ≤ R+l ∧ |(0 : ℝ)| ≤ R+l ∧ |kd x| ≤ R+l ∧ |ke x| ≤ R+l
      simp only [abs_zero,abs_of_pos hl]
      exact ⟨le_rfl,hZero,hLCap,hwR.trans hRR,hZero,hZero,hZero,hZero,hkdR.trans hRR,hkeR.trans hRR⟩
    · exact ⟨hml,hnR.trans hRR,hmR.trans hRR,hwR.trans hRR,hadR.trans hRR,hbdR.trans hRR,
        haeR.trans hRR,hbeR.trans hRR,hkdR.trans hRR,hkeR.trans hRR⟩
  have hData := AteTargetRegularityComponents.weighted_binary_rectangle_data μ nb mb adb bdb aeb beb w kd ke
    (by intro b;cases b;exact measurable_const;exact hn)
    (by intro b;cases b;exact measurable_const;exact hm)
    (by intro b;cases b;exact measurable_const;exact had)
    (by intro b;cases b;exact measurable_const;exact hbd)
    (by intro b;cases b;exact measurable_const;exact hae)
    (by intro b;cases b;exact measurable_const;exact hbe)
    hw hkd hke (R+l) l (add_pos hR hl) hl hBoolCoeff
  simpa only [nb,mb,adb,bdb,aeb,beb,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero,
    zero_add,zero_div,mul_zero,sub_zero] using hData

/-- [Identifies the exact original ATT target slice family with the weighted control ratio while retaining both target density perturbations](goal). -/
lemma target_slice_two_parameter_curve {X : Type*}
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool)) (s t : ℝ) (x : X) :
    AttOwnerSliceComponents.attTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2 =
    (q (x,PUnit.unit)+s*d.2 (x,PUnit.unit)+t*e.2 (x,PUnit.unit))*
      ((p ((x,PUnit.unit),(false,true))+s*d.1 ((x,PUnit.unit),(false,true))+t*e.1 ((x,PUnit.unit),(false,true)))/
        ((p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)))+
          s*(d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true)))+
          t*(e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true))))) := by
  simp only [AttOwnerSliceComponents.attTargetSlice,Definitions.ConditionalDensitySlices,attGammaSlice,
    Definitions.twoParameterDensity]
  have hDen : (p ((x,PUnit.unit),(false,false))+s*d.1 ((x,PUnit.unit),(false,false))+t*e.1 ((x,PUnit.unit),(false,false)))+
      (p ((x,PUnit.unit),(false,true))+s*d.1 ((x,PUnit.unit),(false,true))+t*e.1 ((x,PUnit.unit),(false,true))) =
      (p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)))+
        s*(d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true)))+
        t*(e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true))) := by ring
  rw [hDen]

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model P Q p q`](hyp:hAd); [for almost every `z` under `μX.prod Measure.count`, the bound `|q z| ≤ Bq`](hyp:hqB); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he), [Derives one fixed covariate full-measure coefficient set for the original base and both joint and target directions before all path parameters](goal). -/
lemma target_coefficients {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μX,
      2*l ≤ p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)) ∧
      |p ((x,PUnit.unit),(false,true))| ≤ R ∧
      |p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true))| ≤ R ∧ |q (x,PUnit.unit)| ≤ R ∧
      |d.1 ((x,PUnit.unit),(false,true))| ≤ R ∧
      |d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true))| ≤ R ∧
      |e.1 ((x,PUnit.unit),(false,true))| ≤ R ∧
      |e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true))| ≤ R ∧
      |d.2 (x,PUnit.unit)| ≤ R ∧ |e.2 (x,PUnit.unit)| ≤ R := by
  let C := 1+4*|u|+|Bq|
  let Nd := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp only [C];positivity
  let R := 1+C+2*Nd+2*Ne
  have hR : 0 < R := by dsimp only [R];positivity
  obtain ⟨_hn,_hm,_had,_hbd,hgd⟩ := AttUniformNuisanceComponents.separate_coefficients μX false l u Bq hl
    model P Q p q hAd hqB normG normK hG hK d hd
  obtain ⟨_hna,_hma,_hakd,_hbkd,had⟩ := AttUniformNuisanceComponents.separate_coefficients μX true l u Bq hl
    model P Q p q hAd hqB normG normK hG hK d hd
  obtain ⟨_hne,_hme,_hae,_hbe,hge⟩ := AttUniformNuisanceComponents.separate_coefficients μX false l u Bq hl
    model P Q p q hAd hqB normG normK hG hK e he
  obtain ⟨_hnae,_hmae,_hake,_hbke,hae⟩ := AttUniformNuisanceComponents.separate_coefficients μX true l u Bq hl
    model P Q p q hAd hqB normG normK hG hK e he
  refine ⟨R,hR,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hgd,Measure.ae_ae_of_ae_prod had,
    Measure.ae_ae_of_ae_prod hge,Measure.ae_ae_of_ae_prod hae] with x hgd had hge hae
  have gd := Measure.ae_count_iff.mp hgd PUnit.unit
  have ad := Measure.ae_count_iff.mp had PUnit.unit
  have ge := Measure.ae_count_iff.mp hge PUnit.unit
  have ae := Measure.ae_count_iff.mp hae PUnit.unit
  have hCR : C ≤ R := by dsimp only [R];linarith
  have hDR : 2*Nd ≤ R := by dsimp only [R];linarith
  have hER : 2*Ne ≤ R := by dsimp only [R];linarith
  exact ⟨gd.1,gd.2.1.trans hCR,gd.2.2.1.trans hCR,ad.2.1.trans hCR,
    gd.2.2.2.1.trans hDR,gd.2.2.2.2.trans hDR,ge.2.2.2.1.trans hER,ge.2.2.2.2.trans hER,
    ad.2.2.2.1.trans hDR,ae.2.2.2.1.trans hER⟩

/-- Assume [positivity `0 < l`](hyp:hl), and [model membership, density representations of both laws, and integrable admitted raw slices on almost every first-coordinate fibre (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q`)](hyp:hAd), and [the almost-everywhere bounds `∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq`](hyp:hqB), and [the extended nonnegative size function on signed measures `normG`](hyp:normG), and [the extended nonnegative size function on signed measures `normK`](hyp:normK), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG`)](hyp:hG), and [vanishing and nondegeneracy at zero, subadditivity, absolute scalar homogeneity, and domination of integrable density essential norms (`IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK`)](hyp:hK), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d`)](hyp:hd), and [measurability and integrability of both direction densities and finiteness of their summed signed-measure sizes (`FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e`)](hyp:he). Then [There is a positive common parameter rectangle with integrable value, first-partial, and mixed-partial envelopes; at each fixed parameter pair these three sections are almost-everywhere strongly measurable, and on one common full-measure covariate set the genuine first and mixed derivatives and all three envelope bounds hold throughout the rectangle](goal).

The conclusion in notation is `have F := fun s t x => AttOwnerSliceComponents.attTargetSlice x (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).1 (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t) x).2; ∃ δ, 0 < δ ∧ ∃ B₀ B₁ B₂, Integrable B₀ μX ∧ Integrable B₁ μX ∧ Integrable B₂ μX ∧ (∀ (s t : ℝ), |s| ≤ δ → |t| ≤ δ → AEStronglyMeasurable (F s t) μX ∧ AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μX ∧ AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μX) ∧ ∀ᵐ (x : X) ∂μX, ∀ (s t : ℝ), |s| ≤ δ → |t| ≤ δ → HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧ HasDerivAt (fun u => deriv (fun v => F u v x) t) (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧ |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧ |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x`. -/
lemma slice_rectangle_data {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (P : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool))) (Q : ProbabilityMeasure (X × PUnit.{v+1}))
    (p : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (q : X × PUnit.{v+1} → ℝ)
    (hAd : Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model P Q p q)
    (hqB : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK)
    (d e : RawDirection (X × PUnit.{v+1}) (Bool × Bool))
    (hd : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK d)
    (he : FiniteRawDirection ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{v+1})) normG normK e) :
    let F := fun s t x => AttOwnerSliceComponents.attTargetSlice x
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).1
      (Definitions.ConditionalDensitySlices (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t) x).2
    ∃ δ : ℝ, 0 < δ ∧ ∃ B₀ B₁ B₂ : X → ℝ,
      Integrable B₀ μX ∧ Integrable B₁ μX ∧ Integrable B₂ μX ∧
      (∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        AEStronglyMeasurable (F s t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun v => F s v x) t) μX ∧
        AEStronglyMeasurable (fun x => deriv (fun u => deriv (fun v => F u v x) t) s) μX) ∧
      (∀ᵐ x ∂μX, ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ →
        HasDerivAt (fun v => F s v x) (deriv (fun v => F s v x) t) t ∧
        HasDerivAt (fun u => deriv (fun v => F u v x) t)
          (deriv (fun u => deriv (fun v => F u v x) t) s) s ∧
        |F s t x| ≤ B₀ x ∧ |deriv (fun v => F s v x) t| ≤ B₁ x ∧
        |deriv (fun u => deriv (fun v => F u v x) t) s| ≤ B₂ x) := by
  obtain ⟨R,hR,hCoeff⟩ := target_coefficients μX l u Bq hl model P Q p q hAd hqB normG normK hG hK d e hd he
  have hpc (y : Bool) : Measurable (fun x : X => p ((x,PUnit.unit),(false,y))) :=
    hAd.2.1.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hdc (y : Bool) : Measurable (fun x : X => d.1 ((x,PUnit.unit),(false,y))) :=
    hd.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hec (y : Bool) : Measurable (fun x : X => e.1 ((x,PUnit.unit),(false,y))) :=
    he.1.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hw : Measurable (fun x : X => q (x,PUnit.unit)) := hAd.2.2.1.1.comp (measurable_id.prodMk measurable_const)
  have hkd : Measurable (fun x : X => d.2 (x,PUnit.unit)) := hd.2.2.1.comp (measurable_id.prodMk measurable_const)
  have hke : Measurable (fun x : X => e.2 (x,PUnit.unit)) := he.2.2.1.comp (measurable_id.prodMk measurable_const)
  dsimp only
  simp_rw [target_slice_two_parameter_curve]
  exact weighted_ratio_rectangle_data μX
    (fun x => p ((x,PUnit.unit),(false,true)))
    (fun x => p ((x,PUnit.unit),(false,false))+p ((x,PUnit.unit),(false,true)))
    (fun x => q (x,PUnit.unit))
    (fun x => d.1 ((x,PUnit.unit),(false,true)))
    (fun x => d.1 ((x,PUnit.unit),(false,false))+d.1 ((x,PUnit.unit),(false,true)))
    (fun x => e.1 ((x,PUnit.unit),(false,true)))
    (fun x => e.1 ((x,PUnit.unit),(false,false))+e.1 ((x,PUnit.unit),(false,true)))
    (fun x => d.2 (x,PUnit.unit)) (fun x => e.2 (x,PUnit.unit))
    (hpc true) ((hpc false).add (hpc true)) hw (hdc true) ((hdc false).add (hdc true))
    (hec true) ((hec false).add (hec true)) hkd hke R (2*l) hR (by positivity) hCoeff

/-- Assume [positivity of `l`](hyp:hl); [the quantified bounds `∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2)`](hyp:hAdAll); [the quantified bounds `∀ PQ ∈ model, ∀ᵐ (z : X × PUnit.{v + 1}) ∂μX.prod Measure.count, |qSelected PQ.2 z| ≤ Bq`](hyp:hqB); [the signed-measure norm functional `normG` of type `SignedMeasure ((X × PUnit.{v + 1}) × Bool × Bool) → ENNReal`](hyp:normG); [the signed-measure norm functional `normK` of type `SignedMeasure (X × PUnit.{v + 1}) → ENNReal`](hyp:normK); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm ((μX.prod Measure.count).prod Measure.count) normG`)](hyp:hG); [zero normalization, nondegeneracy, the triangle inequality, absolute scalar homogeneity, and domination of every integrable density essential supremum (`IsDirectionNorm (μX.prod Measure.count) normK`)](hyp:hK). Then [Proves the complete original ATT dominated slice-differentiation predicate at every original regular base and feasible direction rectangle](goal).

In notation: `Assumptions.SliceDifferentiationUnderIntegral μX Measure.count Measure.count {h | ∀ (o : PUnit.{v + 1} × Bool × Bool), l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r AttOwnerSliceComponents.attTargetSlice`. -/
lemma slice_differentiation_under_integral {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u Bq : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) × ProbabilityMeasure (X × PUnit.{v+1})))
    (pSelected : ProbabilityMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → (X × PUnit.{v+1}) × (Bool × Bool) → ℝ)
    (qSelected : ProbabilityMeasure (X × PUnit.{v+1}) → X × PUnit.{v+1} → ℝ)
    (hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (pSelected PQ.1) (qSelected PQ.2))
    (hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |qSelected PQ.2 z| ≤ Bq)
    (phatRaw : (X × PUnit.{v+1}) × (Bool × Bool) → ℝ) (qhatRaw : X × PUnit.{v+1} → ℝ)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure PUnit.{v+1})).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure PUnit.{v+1})) normK) (r : ℝ) :
    Assumptions.SliceDifferentiationUnderIntegral μX (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model phatRaw qhatRaw normG normK r AttOwnerSliceComponents.attTargetSlice := by
  intro P Q p q hBase d e hd he hRect
  have hLaw := hAdAll (P,Q) hBase.1.1
  have heq : q =ᵐ[μX.prod (Measure.count : Measure PUnit.{v+1})] qSelected Q :=
    (ApplicationDensityComponents.density_rn_toReal_ae _ Q q hBase.1.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae _ Q (qSelected Q) hLaw.2.2.1)
  have hRawQ : ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q z| ≤ Bq := by
    filter_upwards [heq,hqB (P,Q) hBase.1.1] with z hz hb
    rw [hz]
    exact hb
  obtain ⟨δ,hδ,B₀,B₁,B₂,hB₀,hB₁,hB₂,hMeas,hAE⟩ :=
    slice_rectangle_data μX l u Bq hl model P Q p q hBase.1 hRawQ normG normK hG hK d e hd.1 he.1
  obtain ⟨a,b,ha,hb,hPresented,_hNeighborhood⟩ := hRect
  refine ⟨min a δ,min b δ,lt_min ha hδ,lt_min hb hδ,?_,B₀,B₁,B₂,hB₀,hB₁,hB₂,?_,?_⟩
  · intro s t hs ht
    exact hPresented s t (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · intro s t hs ht
    exact hMeas s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  · exact hAE.mono fun x hx => fun s t hs ht => hx s t (hs.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))

/-- Assume [`phat` represents the density of `Phat` relative to `(μX.prod (Measure.count : Measure (Bool × Bool)))`](hyp:hAnchor); [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool)))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod absentReference)`](hyp:hK). Then [Derives original dominated slice differentiation and actual target twice differentiability for the full original ATT model and target without assuming target C2](goal). -/
lemma concrete_att_slice_and_target_C2 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hAnchor : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (rModel l u rReg : ℝ) (hl : 0 < l)
    (normG : SignedMeasure ((X × PUnit.{v+1}) × (Bool × Bool)) → ℝ≥0∞)
    (normK : SignedMeasure (X × PUnit.{v+1}) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod absentReference).prod (Measure.count : Measure (Bool × Bool))) normG)
    (hK : IsDirectionNorm (μX.prod absentReference) normK) :
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat rModel l u) attTargetLaw
    let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod absentReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma attGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    Assumptions.SliceDifferentiationUnderIntegral μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
        normG normK rReg AttOwnerSliceComponents.attTargetSlice ∧
    Assumptions.TargetTwiceDifferentiable μX absentReference (Measure.count : Measure (Bool × Bool))
      {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
        normG normK χ rReg := by
  dsimp only
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat rModel l u) attTargetLaw
  let p := absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) Phat phat
  let q := applicationDensity (μX.prod absentReference) (fun _ => True)
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure PUnit.{v+1})
      (Measure.count : Measure (Bool × Bool)) {h | ∀ o, l ≤ h o ∧ h o ≤ u} model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX Phat phat hAnchor rModel l u hl PQ.1 PQ.2 hPQ
  have hqB : ∀ PQ ∈ model, ∀ᵐ z ∂μX.prod (Measure.count : Measure PUnit.{v+1}), |q PQ.2 z| ≤ u/l := by
    intro PQ hPQ
    filter_upwards [AttScoreComponents.full_model_target_bounds μX phat rModel l u hl PQ.1 PQ.2 hPQ] with z hz
    change |applicationDensity (μX.prod absentReference) (fun _ => True) PQ.2 z| ≤ u/l
    rw [abs_of_nonneg (by linarith [hz.1])]
    exact hz.2
  have hDom := slice_differentiation_under_integral μX l u (u/l) hl model p q hAdAll hqB
    (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat))) normG normK hG hK rReg
  have hRep := (AttOwnerSliceComponents.concrete_att_owner_slices_and_target μX Phat phat hAnchor rModel l u hl).2.2
  exact ⟨hDom,TargetSliceRegularityComponents.target_C2_from_slice_hypotheses μX
    (Measure.count : Measure PUnit.{v+1}) (Measure.count : Measure (Bool × Bool))
    {h | ∀ o, l ≤ h o ∧ h o ≤ u} model (p (liftAbsentLaw Phat)) (q (liftAbsentTarget (attTargetLaw Phat)))
    normG normK rReg (fun z h => h z) (fun P => Definitions.selectedGamma attGammaSlice (p P))
    AttOwnerSliceComponents.attTargetSlice hRep hDom⟩

end Papers.GeneralFunctional.AttTargetRegularityComponents
