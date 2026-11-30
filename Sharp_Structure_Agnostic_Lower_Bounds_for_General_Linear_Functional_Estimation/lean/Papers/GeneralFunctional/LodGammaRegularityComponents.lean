module
public import Papers.GeneralFunctional.LodLogPathComponents
public import Papers.GeneralFunctional.AteAlphaRegularityComponents
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace Papers.GeneralFunctional.LodGammaRegularityComponents
open AteApplicationComponents LodLogPathComponents

/-- Assume [finite Lp membership (`MemLp f 2 μ`)](hyp:hf); [finite Lp membership (`MemLp g 2 μ`)](hyp:hg). Then [Subtraction of two genuine reference L2 functions agrees with subtraction of their represented L2 classes](goal).

In notation: `(presentationL2 μ fun z => f z - g z) = presentationL2 μ f - presentationL2 μ g`. -/
lemma presentationL2_sub {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f g : Z → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    presentationL2 μ (fun z => f z-g z)=presentationL2 μ f-presentationL2 μ g := by
  have hfg : MemLp (fun z => f z-g z) 2 μ := hf.sub hg
  simp only [presentationL2,dif_pos hf,dif_pos hg,dif_pos hfg]
  exact MemLp.toLp_sub hf hg

/-- With [for almost every `z` under `μ`, strict positivity of `p (z, false)` and strict positivity of `p (z, true)`](hyp:hPos); [square integrability of `(fun z => Real.log (p (z, true)))` under `μ`](hyp:ht); [square integrability of `(fun z => Real.log (p (z, false)))` under `μ`](hyp:hf), [On positive almost everywhere binary cells, the original raw log-odds L2 class equals the difference of the two log-cell classes](goal). -/
lemma gamma_log_difference_class {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ)
    (hPos : ∀ᵐ z ∂μ,0 < p (z,false) ∧ 0 < p (z,true))
    (ht : MemLp (fun z => Real.log (p (z,true))) 2 μ)
    (hf : MemLp (fun z => Real.log (p (z,false))) 2 μ) :
    presentationL2 μ (rawGamma lodGammaSlice p q)=
      presentationL2 μ (fun z => Real.log (p (z,true)))-
        presentationL2 μ (fun z => Real.log (p (z,false))) := by
  have hEq : rawGamma lodGammaSlice p q =ᵐ[μ]
      (fun z => Real.log (p (z,true))-Real.log (p (z,false))) := by
    filter_upwards [hPos] with z hz
    exact LodRieszComponents.logOdds_mean_eq_logs p z hz.1 hz.2
  rw [presentationL2_congr_ae μ _ _ hEq]
  exact presentationL2_sub μ _ _ ht hf

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable d.1`)](hyp:hd); [positivity of `l`](hyp:hl); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), l ≤ p (z, y) ∧ |p (z, y)| ≤ R ∧ |d.1 (z, y)| ≤ R`](hyp:hBox). Then [The explicit log-odds first derivative formula belongs to reference L2 under primitive positive bounded cell and direction coefficients](goal).

In notation: `MemLp (fun z => d.1 (z, true) / p (z, true) - d.1 (z, false) / p (z, false)) 2 μ`. -/
lemma first_formula_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l R : ℝ) (hl : 0 < l)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    MemLp (fun z => d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false)) 2 μ := by
  have hT := ratio_memLp μ (fun z => d.1 (z,true)) (fun z => p (z,true))
    (hd.comp (measurable_id.prodMk measurable_const)) (hp.comp (measurable_id.prodMk measurable_const))
    l R hl (hBox.mono fun z hz => (hz true).1) (hBox.mono fun z hz => (hz true).2.2)
  have hF := ratio_memLp μ (fun z => d.1 (z,false)) (fun z => p (z,false))
    (hd.comp (measurable_id.prodMk measurable_const)) (hp.comp (measurable_id.prodMk measurable_const))
    l R hl (hBox.mono fun z hz => (hz false).1) (hBox.mono fun z hz => (hz false).2.2)
  exact hT.sub hF

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `d.1`](hyp:hd), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R`](hyp:hBox). Then [The original raw log-odds affine path has a full local L2 neighborhood under primitive almost everywhere cell bounds](goal).

The conclusion in notation is `MemLp (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ`. -/
lemma gamma_affine_local_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    ∀ t : ℝ,|t| < l/(2*R) → MemLp
      (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ := by
  intro t ht
  apply LodRieszComponents.gamma_memLp μ _ (hp.add (hd.const_mul t)) (l/2) (R+|t| * R) (half_pos hl)
  filter_upwards [hBox] with z hz
  have hCell (y : Bool) : l/2 ≤ p (z,y)+t*d.1 (z,y) ∧ p (z,y)+t*d.1 (z,y) ≤ R+|t| * R := by
    refine ⟨small_affine_denominator _ _ l R t hl hR (hz y).1 (hz y).2.2 ht.le,?_⟩
    calc
      p (z,y)+t*d.1 (z,y) ≤ |p (z,y)|+|t*d.1 (z,y)| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |p (z,y)|+|t| * |d.1 (z,y)| := by rw [abs_mul]
      _ ≤ R+|t| * R := add_le_add (hz y).2.1 (mul_le_mul_of_nonneg_left (hz y).2.2 (abs_nonneg t))
  exact ⟨hCell false,hCell true⟩

/-- Assume [`p` is measurable](hyp:hp); [`d.1` is measurable](hyp:hd); [`l` is positive](hyp:hl); [`R` is positive](hyp:hR); [for almost every `z ∂μ`, for every `y`, `l` is at most `p (z,y)` and `|p (z,y)|` is at most `R` and `|d.1 (z,y)|` is at most `R`](hyp:hBox). Then [The genuine first L2 derivative of the original raw log-odds path equals the difference of the two cell direction-to-base quotients](goal). -/
lemma gamma_first_derivative {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ
      (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 μ (fun z => d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false))) 0 := by
  have hT := hasDerivAt_L2_affine_log μ (fun z => p (z,true)) (fun z => d.1 (z,true))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => hz true)
  have hF := hasDerivAt_L2_affine_log μ (fun z => p (z,false)) (fun z => d.1 (z,false))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => hz false)
  have hMT := ratio_memLp μ (fun z => d.1 (z,true)) (fun z => p (z,true))
    (hd.comp (measurable_id.prodMk measurable_const)) (hp.comp (measurable_id.prodMk measurable_const))
    l R hl (hBox.mono fun z hz => (hz true).1) (hBox.mono fun z hz => (hz true).2.2)
  have hMF := ratio_memLp μ (fun z => d.1 (z,false)) (fun z => p (z,false))
    (hd.comp (measurable_id.prodMk measurable_const)) (hp.comp (measurable_id.prodMk measurable_const))
    l R hl (hBox.mono fun z hz => (hz false).1) (hBox.mono fun z hz => (hz false).2.2)
  have hD := hT.sub hF
  rw [← presentationL2_sub μ _ _ hMT hMF] at hD
  apply hD.congr_of_eventuallyEq
  have hδ : 0 < l/(2*R) := by positivity
  filter_upwards [Ioo_mem_nhds (show -(l/(2*R)) < (0 : ℝ) by linarith) hδ] with t ht
  have htAbs := abs_lt.mpr ht
  have hPos : ∀ᵐ z ∂μ,0 < p (z,false)+t*d.1 (z,false) ∧ 0 < p (z,true)+t*d.1 (z,true) := by
    filter_upwards [hBox] with z hz
    exact ⟨(half_pos hl).trans_le (small_affine_denominator _ _ l R t hl hR (hz false).1 (hz false).2.2 htAbs.le),
      (half_pos hl).trans_le (small_affine_denominator _ _ l R t hl hR (hz true).1 (hz true).2.2 htAbs.le)⟩
  have hLogT := affine_log_local_memLp μ (fun z => p (z,true)) (fun z => d.1 (z,true))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    l R hl hR (hBox.mono fun z hz => hz true) t htAbs
  have hLogF := affine_log_local_memLp μ (fun z => p (z,false)) (fun z => d.1 (z,false))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    l R hl hR (hBox.mono fun z hz => hz false) t htAbs
  exact gamma_log_difference_class μ (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t) hPos hLogT hLogF

/-- With [measurability of `p`](hyp:hp); [measurability of `d.1`](hyp:hd); [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y)` and the bound `|p (z, y)| ≤ R` and the bound `|d.1 (z, y)| ≤ R`](hyp:hBox), [The original nuisanceFirst class is identified by uniqueness with the proved quotient-difference derivative formula](goal). -/
lemma gamma_first_class {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    nuisanceFirst μ (rawGamma lodGammaSlice) p q d=
      presentationL2 μ (fun z => d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false)) :=
  (gamma_first_derivative μ p q d hp hd l R hl hR hBox).deriv

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `d.1`](hyp:hd), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R`](hyp:hBox). Then [Supplies both original first-path regularity clauses with local L2 membership and the genuine original nuisanceFirst derivative](goal).

The conclusion in notation is `(∃ a, 0 < a ∧ ∀ (t : ℝ), |t| < a → MemLp (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ) ∧ HasDerivAt (fun t => presentationL2 μ (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) (nuisanceFirst μ (rawGamma lodGammaSlice) p q d) 0`. -/
lemma gamma_first_regular {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    (∃ a : ℝ,0 < a ∧ ∀ t : ℝ,|t| < a → MemLp
      (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)) 2 μ) ∧
    HasDerivAt (fun t => presentationL2 μ
      (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (nuisanceFirst μ (rawGamma lodGammaSlice) p q d) 0 := by
  refine ⟨⟨l/(2*R),by positivity,gamma_affine_local_memLp μ p q d hp hd l R hl hR hBox⟩,?_⟩
  rw [gamma_first_class μ p q d hp hd l R hl hR hBox]
  exact gamma_first_derivative μ p q d hp hd l R hl hR hBox

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable d.1`)](hyp:hd); [positivity of `l`](hyp:hl); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), l ≤ p (z, y) + τ * d.1 (z, y) ∧ |p (z, y) + τ * d.1 (z, y)| ≤ R ∧ |d.1 (z, y)| ≤ R`](hyp:hBox). Then [The original raw log-odds affine path has its genuine L2 derivative at every parameter satisfying the primitive positive cell box](goal).

In notation: `HasDerivAt (fun t => presentationL2 μ (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t))) (presentationL2 μ fun z => d.1 (z, true) / (p (z, true) + τ * d.1 (z, true)) - d.1 (z, false) / (p (z, false) + τ * d.1 (z, false))) τ`. -/
lemma gamma_first_derivative_at {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (τ l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y)+τ*d.1 (z,y) ∧ |p (z,y)+τ*d.1 (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R) :
    HasDerivAt (fun t => presentationL2 μ
      (rawGamma lodGammaSlice (Definitions.affineDensity p d.1 t) (Definitions.affineDensity q d.2 t)))
      (presentationL2 μ (fun z => d.1 (z,true)/(p (z,true)+τ*d.1 (z,true))-
        d.1 (z,false)/(p (z,false)+τ*d.1 (z,false)))) τ := by
  have hShift := gamma_first_derivative μ (Definitions.affineDensity p d.1 τ) (Definitions.affineDensity q d.2 τ)
    d (hp.add (hd.const_mul τ)) hd l R hl hR hBox
  have h := hShift.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (by simp)
  simp only [Function.comp_def,Function.id_def,one_smul] at h
  have hP (t : ℝ) : Definitions.affineDensity (Definitions.affineDensity p d.1 τ) d.1 (t-τ)=
      Definitions.affineDensity p d.1 t := by
    funext o
    dsimp only [Definitions.affineDensity]
    ring
  have hQ (t : ℝ) : Definitions.affineDensity (Definitions.affineDensity q d.2 τ) d.2 (t-τ)=
      Definitions.affineDensity q d.2 t := by
    funext z
    dsimp only [Definitions.affineDensity]
    ring
  simp_rw [hP,hQ] at h
  exact h

/-- Assume [measurability of `m`](hyp:hm), and [measurability of `b`](hyp:hb), and [measurability of `c`](hyp:hc), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ z ∂μ,l ≤ m z ∧ |b z| ≤ R ∧ |c z| ≤ R`](hyp:hBox). Then [A bounded pair of numerator coefficients over a positively bounded squared base gives a genuine reference L2 mixed coefficient](goal).

The conclusion in notation is `MemLp (fun z => -b z * c z / m z ^ 2) 2 μ`. -/
lemma product_square_memLp {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (m b c : Z → ℝ)
    (hm : Measurable m) (hb : Measurable b) (hc : Measurable c)
    (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,l ≤ m z ∧ |b z| ≤ R ∧ |c z| ≤ R) :
    MemLp (fun z => -b z*c z/(m z)^2) 2 μ := by
  apply ratio_memLp μ _ _ (hb.neg.mul hc) (hm.pow_const 2) (l^2) (R^2) (sq_pos_of_pos hl)
  · filter_upwards [hBox] with z hz
    exact pow_le_pow_left₀ hl.le hz.1 2
  · filter_upwards [hBox] with z hz
    simpa only [Pi.mul_apply,Pi.neg_apply,abs_mul,abs_neg,pow_two] using mul_le_mul hz.2.1 hz.2.2 (abs_nonneg _) hR.le

/-- With [measurability of `p`](hyp:hp); [measurability of `d.1`](hyp:hd); [measurability of `e.1`](hyp:he); [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y)` and the bound `|p (z, y)| ≤ R` and the bound `|d.1 (z, y)| ≤ R` and the bound `|e.1 (z, y)| ≤ R`](hyp:hBox), [The complete explicit log-odds mixed derivative formula belongs to reference L2 under the primitive bounded coefficient conditions](goal). -/
lemma second_formula_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R) :
    MemLp (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+
      d.1 (z,false)*e.1 (z,false)/(p (z,false))^2) 2 μ := by
  have hT := product_square_memLp μ (fun z => p (z,true)) (fun z => d.1 (z,true)) (fun z => e.1 (z,true))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => ⟨(hz true).1,(hz true).2.2.1,(hz true).2.2.2⟩)
  have hF := product_square_memLp μ (fun z => p (z,false)) (fun z => d.1 (z,false)) (fun z => e.1 (z,false))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => ⟨(hz false).1,(hz false).2.2.1,(hz false).2.2.2⟩)
  exact (hT.sub hF).ae_eq (ae_of_all _ fun z => by
    change -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2-
      (-d.1 (z,false)*e.1 (z,false)/(p (z,false))^2)=_
    ring)

/-- Assume [`p` is measurable](hyp:hp); [`d.1` is measurable](hyp:hd); [`e.1` is measurable](hyp:he); [`l` is positive](hyp:hl); [`R` is positive](hyp:hR); [for almost every `z ∂μ`, for every `y`, `l` is at most `p (z,y)` and `|p (z,y)|` is at most `R` and `|d.1 (z,y)|` is at most `R` and `|e.1 (z,y)|` is at most `R`](hyp:hBox). Then [Differentiates the actual bumped-base nuisanceFirst family to obtain the genuine mixed L2 derivative of original log-odds](goal). -/
lemma gamma_mixed_derivative {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R) :
    HasDerivAt (fun s => nuisanceFirst μ (rawGamma lodGammaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (presentationL2 μ (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+
        d.1 (z,false)*e.1 (z,false)/(p (z,false))^2)) 0 := by
  have hT := hasDerivAt_L2_constant_over_affine μ (fun z => p (z,true)) (fun z => d.1 (z,true)) (fun z => e.1 (z,true))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR (hBox.mono fun z hz => hz true)
  have hF := hasDerivAt_L2_constant_over_affine μ (fun z => p (z,false)) (fun z => d.1 (z,false)) (fun z => e.1 (z,false))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR (hBox.mono fun z hz => hz false)
  have hMT := product_square_memLp μ (fun z => p (z,true)) (fun z => d.1 (z,true)) (fun z => e.1 (z,true))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => ⟨(hz true).1,(hz true).2.2.1,(hz true).2.2.2⟩)
  have hMF := product_square_memLp μ (fun z => p (z,false)) (fun z => d.1 (z,false)) (fun z => e.1 (z,false))
    (hp.comp (measurable_id.prodMk measurable_const)) (hd.comp (measurable_id.prodMk measurable_const))
    (he.comp (measurable_id.prodMk measurable_const)) l R hl hR
    (hBox.mono fun z hz => ⟨(hz false).1,(hz false).2.2.1,(hz false).2.2.2⟩)
  have hOuter := hT.sub hF
  rw [← presentationL2_sub μ _ _ hMT hMF] at hOuter
  have hVec : (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2-
      (-d.1 (z,false)*e.1 (z,false)/(p (z,false))^2))=
      (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+d.1 (z,false)*e.1 (z,false)/(p (z,false))^2) := by
    funext z
    ring
  rw [hVec] at hOuter
  apply hOuter.congr_of_eventuallyEq
  let δ := min 1 (l/(2*R))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhds (show -δ < (0 : ℝ) by linarith) hδ] with s hs
  have hsAbs : |s| < δ := abs_lt.mpr hs
  have hShift : ∀ᵐ z ∂μ,∀ y,l/2 ≤ p (z,y)+s*d.1 (z,y) ∧
      |p (z,y)+s*d.1 (z,y)| ≤ 2*R ∧ |e.1 (z,y)| ≤ 2*R := by
    filter_upwards [hBox] with z hz
    intro y
    exact ⟨small_affine_denominator _ _ l R s hl hR (hz y).1 (hz y).2.2.1 (hsAbs.le.trans (min_le_right _ _)),
      affine_abs_bound _ _ R s (hz y).2.1 (hz y).2.2.1 (hsAbs.le.trans (min_le_left _ _)),by linarith [(hz y).2.2.2]⟩
  have hClass := gamma_first_class μ (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e
    (hp.add (hd.const_mul s)) he (l/2) (2*R) (half_pos hl) (by positivity) hShift
  have hRT := ratio_memLp μ (fun z => e.1 (z,true)) (fun z => p (z,true)+s*d.1 (z,true))
    (he.comp (measurable_id.prodMk measurable_const))
    ((hp.comp (measurable_id.prodMk measurable_const)).add ((hd.comp (measurable_id.prodMk measurable_const)).const_mul s))
    (l/2) (2*R) (half_pos hl) (hShift.mono fun z hz => (hz true).1) (hShift.mono fun z hz => (hz true).2.2)
  have hRF := ratio_memLp μ (fun z => e.1 (z,false)) (fun z => p (z,false)+s*d.1 (z,false))
    (he.comp (measurable_id.prodMk measurable_const))
    ((hp.comp (measurable_id.prodMk measurable_const)).add ((hd.comp (measurable_id.prodMk measurable_const)).const_mul s))
    (l/2) (2*R) (half_pos hl) (hShift.mono fun z hz => (hz false).1) (hShift.mono fun z hz => (hz false).2.2)
  exact hClass.trans (presentationL2_sub μ _ _ hRT hRF)

/-- Assume [measurability (`Measurable p`)](hyp:hp); [measurability (`Measurable d.1`)](hyp:hd); [measurability (`Measurable e.1`)](hyp:he); [positivity of `l`](hyp:hl); [positivity of `R`](hyp:hR); [the almost-everywhere bounds `∀ᵐ (z : X × Bool) ∂μ, ∀ (y : Bool), l ≤ p (z, y) ∧ |p (z, y)| ≤ R ∧ |d.1 (z, y)| ≤ R ∧ |e.1 (z, y)| ≤ R`](hyp:hBox). Then [The original raw log-odds two-parameter path has common local L2 membership and inner L2 differentiability on a full rectangle](goal).

In notation: `∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ ∧ HasDerivAt (fun v => presentationL2 μ (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) (deriv (fun v => presentationL2 μ (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t`. -/
lemma gamma_mixed_rectangle {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R) :
    ∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ s t : ℝ,|s| < a → |t| < b →
      MemLp (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ (rawGamma lodGammaSlice
        (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 μ (rawGamma lodGammaSlice
          (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t := by
  let δ := min 1 (l/(4*R))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,δ,hδ,hδ,?_⟩
  intro s t hs ht
  have hBounds : ∀ᵐ z ∂μ,∀ y,l/4 ≤ p (z,y)+s*d.1 (z,y)+t*e.1 (z,y) ∧
      |p (z,y)+s*d.1 (z,y)+t*e.1 (z,y)| ≤ 3*R ∧ |e.1 (z,y)| ≤ 3*R := by
    filter_upwards [hBox] with z hz
    intro y
    have hC := rectangle_cell_bounds _ _ _ l R s t hl hR (hz y).1 (hz y).2.1
      (hz y).2.2.1 (hz y).2.2.2 hs.le ht.le
    exact ⟨hC.1,hC.2,by linarith [(hz y).2.2.2]⟩
  constructor
  · apply LodRieszComponents.gamma_memLp μ _ ((hp.add (hd.const_mul s)).add (he.const_mul t)) (l/4) (3*R) (by positivity)
    exact hBounds.mono fun z hz => ⟨⟨(hz false).1,(le_abs_self _).trans (hz false).2.1⟩,
      ⟨(hz true).1,(le_abs_self _).trans (hz true).2.1⟩⟩
  · have hD := gamma_first_derivative_at μ (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e
      (hp.add (hd.const_mul s)) he t (l/4) (3*R) (by positivity) (by positivity) hBounds
    exact hD.congr_deriv hD.deriv.symm

/-- With [measurability of `p`](hyp:hp); [measurability of `d.1`](hyp:hd); [measurability of `e.1`](hyp:he); [strict positivity of `l`](hyp:hl); [strict positivity of `R`](hyp:hR); [for almost every `z` under `μ`, for every `(y : Bool)`, the bound `l ≤ p (z, y)` and the bound `|p (z, y)| ≤ R` and the bound `|d.1 (z, y)| ≤ R` and the bound `|e.1 (z, y)| ≤ R`](hyp:hBox), [The original nuisanceSecond class is identified with minus the true-cell product quotient plus the false-cell product quotient](goal). -/
lemma gamma_second_class {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R) :
    nuisanceSecond μ (rawGamma lodGammaSlice) p q d e=
      presentationL2 μ (fun z => -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+
        d.1 (z,false)*e.1 (z,false)/(p (z,false))^2) :=
  (gamma_mixed_derivative μ p q d e hp hd he l R hl hR hBox).deriv

/-- Assume [measurability of `p`](hyp:hp), and [measurability of `d.1`](hyp:hd), and [measurability of `e.1`](hyp:he), and [positivity `0 < l`](hyp:hl), and [positivity `0 < R`](hyp:hR), and [the almost-everywhere bounds `∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R`](hyp:hBox). Then [Supplies both original mixed-path regularity clauses with the actual inner and outer L2 derivative operators](goal).

The conclusion in notation is `(∃ a b, 0 < a ∧ 0 < b ∧ ∀ (s t : ℝ), |s| < a → |t| < b → MemLp (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t) (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ ∧ HasDerivAt (fun v => presentationL2 μ (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) (deriv (fun v => presentationL2 μ (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧ HasDerivAt (fun s => nuisanceFirst μ (rawGamma lodGammaSlice) (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e) (nuisanceSecond μ (rawGamma lodGammaSlice) p q d e) 0`. -/
lemma gamma_mixed_regular {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × Bool)) [IsFiniteMeasure μ]
    (p : (X × Bool) × Bool → ℝ) (q : X × Bool → ℝ) (d e : RawDirection (X × Bool) Bool)
    (hp : Measurable p) (hd : Measurable d.1) (he : Measurable e.1) (l R : ℝ) (hl : 0 < l) (hR : 0 < R)
    (hBox : ∀ᵐ z ∂μ,∀ y,l ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R) :
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ s t : ℝ,|s| < a → |t| < b →
      MemLp (rawGamma lodGammaSlice (Definitions.twoParameterDensity p d.1 e.1 s t)
        (Definitions.twoParameterDensity q d.2 e.2 s t)) 2 μ ∧
      HasDerivAt (fun v => presentationL2 μ (rawGamma lodGammaSlice
        (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v)))
        (deriv (fun v => presentationL2 μ (rawGamma lodGammaSlice
          (Definitions.twoParameterDensity p d.1 e.1 s v) (Definitions.twoParameterDensity q d.2 e.2 s v))) t) t) ∧
    HasDerivAt (fun s => nuisanceFirst μ (rawGamma lodGammaSlice)
      (Definitions.affineDensity p d.1 s) (Definitions.affineDensity q d.2 s) e)
      (nuisanceSecond μ (rawGamma lodGammaSlice) p q d e) 0 := by
  refine ⟨gamma_mixed_rectangle μ p q d e hp hd he l R hl hR hBox,?_⟩
  rw [gamma_second_class μ p q d e hp hd he l R hl hR hBox]
  exact gamma_mixed_derivative μ p q d e hp hd he l R hl hR hBox

/-- With [strict positivity of `l`](hyp:hl); [membership of the law pair in the model, representation by both densities, and admissible integrable raw conditional slices almost everywhere for `μX Measure.count Measure.count (binarySliceClass l u) model P Q p q`](hyp:hAd); [the extended nonnegative signed-measure size function `normG`](hyp:normG); [the extended nonnegative signed-measure size function `normK`](hyp:normK); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `((μX.prod Measure.count).prod Measure.count) normG`](hyp:hG); [zero, nondegeneracy, triangle and absolute homogeneity laws, together with domination of density essential suprema for `(μX.prod Measure.count) normK`](hyp:hK); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK d`](hyp:hd); [measurability and integrability of both direction densities and finiteness of their combined signed-measure size for `((μX.prod Measure.count).prod Measure.count) (μX.prod Measure.count) normG normK e`](hyp:he), [Original admissibility and finite direction gauges yield common positive cell and finite coefficient bounds for any pair of original directions](goal). -/
lemma candidate_coefficients_pair {X : Type*} [MeasurableSpace X]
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
    ∃ R : ℝ,0 < R ∧ ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),∀ y,
      l/2 ≤ p (z,y) ∧ |p (z,y)| ≤ R ∧ |d.1 (z,y)| ≤ R ∧ |e.1 (z,y)| ≤ R := by
  let Nd := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK d
  let Ne := rawDirectionNorm μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) normG normK e
  have hNd : 0 ≤ Nd := ENNReal.toReal_nonneg
  have hNe : 0 ≤ Ne := ENNReal.toReal_nonneg
  have hD := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK d hd
  have hE := TargetDifferentialComponents.finite_direction_density_le_norm μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) normG normK hG hK e he
  have hDRef := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) d.1 Nd hNd hD.1
  have hERef := Case1FeasibilityComponents.ae_abs_of_top_bound
    ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) e.1 Ne hNe hE.1
  have hDZ := (Measure.ae_ae_of_ae_prod hDRef).mono fun z hz => Measure.ae_count_iff.mp hz
  have hEZ := (Measure.ae_ae_of_ae_prod hERef).mono fun z hz => Measure.ae_count_iff.mp hz
  let R := 1+2*|u|+Nd+Ne
  have hR : 0 < R := by dsimp only [R];positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [LodRieszComponents.candidate_cells μX l u model P Q p q hAd,hDZ,hEZ] with z hz hdz hez
  intro y
  have hCell : l/2 ≤ p (z,y) ∧ p (z,y) ≤ 2*u := by
    cases y
    · exact hz.1
    · exact hz.2
  have hP : |p (z,y)| ≤ 2*|u| := by
    rw [abs_of_pos ((half_pos hl).trans_le hCell.1)]
    linarith [hCell.2,le_abs_self u]
  refine ⟨hCell.1,hP.trans ?_,(hdz y).trans ?_,(hez y).trans ?_⟩ <;> dsimp only [R] <;> linarith [abs_nonneg u]

set_option maxHeartbeats 12000000 in
/-- Assume [`l` is positive](hyp:hl); [the law pair belongs to the model, both raw densities represent their laws, and the raw sections are admissible and integrable almost everywhere (`Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) (binarySliceClass l u) model P Q p q`)](hyp:hAd); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK); [for every `d ∈ S`, `d` has measurable integrable component densities and finite total signed-direction size for `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) (μX.prod (Measure.count : Measure Bool)) normG normK`](hyp:hS). Then [Proves every clause of the complete original log-odds RawC2At predicate, including first linearity and both conditional bilinear clauses](goal). -/
lemma candidate_rawGamma_RawC2At {X : Type*} [MeasurableSpace X]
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
    (hS : ∀ d ∈ S,FiniteRawDirection ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))
      (μX.prod (Measure.count : Measure Bool)) normG normK d)
    (rel : RawDirection (X × Bool) Bool → RawDirection (X × Bool) Bool → Prop) :
    RawC2At (μX.prod (Measure.count : Measure Bool)) (rawGamma lodGammaSlice) p q S rel := by
  let μ := μX.prod (Measure.count : Measure Bool)
  let F := fun (d : RawDirection (X × Bool) Bool) (z : X × Bool) =>
    d.1 (z,true)/p (z,true)-d.1 (z,false)/p (z,false)
  let G := fun (d e : RawDirection (X × Bool) Bool) (z : X × Bool) =>
    -d.1 (z,true)*e.1 (z,true)/(p (z,true))^2+d.1 (z,false)*e.1 (z,false)/(p (z,false))^2
  have hFirstClass (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) :
      nuisanceFirst μ (rawGamma lodGammaSlice) p q d=presentationL2 μ (F d) := by
    obtain ⟨R,hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) d (hS d hd)
    exact gamma_first_class μ p q d hAd.2.1.1 (hS d hd).1 (l/2) R (half_pos hl) hR
      (hBox.mono fun z hz y => ⟨(hz y).1,(hz y).2.1,(hz y).2.2.1⟩)
  have hFirstMem (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) : MemLp (F d) 2 μ := by
    obtain ⟨R,_hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) d (hS d hd)
    exact first_formula_memLp μ p d hAd.2.1.1 (hS d hd).1 (l/2) R (half_pos hl)
      (hBox.mono fun z hz y => ⟨(hz y).1,(hz y).2.1,(hz y).2.2.1⟩)
  have hClass (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond μ (rawGamma lodGammaSlice) p q d e=presentationL2 μ (G d e) := by
    obtain ⟨R,hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
    exact gamma_second_class μ p q d e hAd.2.1.1 (hS d hd).1 (hS e he).1 (l/2) R (half_pos hl) hR hBox
  have hMem (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      MemLp (G d e) 2 μ := by
    obtain ⟨R,hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
    exact second_formula_memLp μ p d e hAd.2.1.1 (hS d hd).1 (hS e he).1 (l/2) R (half_pos hl) hR hBox
  have hFirstLin : LinearOnDomain S (fun d => nuisanceFirst μ (rawGamma lodGammaSlice) p q d) := by
    constructor
    · intro d hd e he hde
      change nuisanceFirst μ (rawGamma lodGammaSlice) p q (d+e)=
        nuisanceFirst μ (rawGamma lodGammaSlice) p q d+nuisanceFirst μ (rawGamma lodGammaSlice) p q e
      rw [hFirstClass (d+e) hde,hFirstClass d hd,hFirstClass e he]
      have hF : F (d+e)=F d+F e := by
        funext z
        dsimp only [F]
        rw [show (d+e).1=d.1+e.1 from rfl]
        simp only [Pi.add_apply]
        ring
      rw [hF]
      exact AteApplicationComponents.presentationL2_add μ _ _ (hFirstMem d hd) (hFirstMem e he)
    · intro a d hd had
      change nuisanceFirst μ (rawGamma lodGammaSlice) p q (a • d)=a • nuisanceFirst μ (rawGamma lodGammaSlice) p q d
      rw [hFirstClass (a • d) had,hFirstClass d hd]
      have hF : F (a • d)=a • F d := by
        funext z
        dsimp only [F]
        rw [show (a • d).1=a • d.1 from rfl]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      rw [hF]
      exact AteApplicationComponents.presentationL2_smul μ _ a (hFirstMem d hd)
  have hSymm (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      nuisanceSecond μ (rawGamma lodGammaSlice) p q d e=nuisanceSecond μ (rawGamma lodGammaSlice) p q e d := by
    rw [hClass d hd e he,hClass e he d hd]
    congr 1
    funext z
    dsimp only [G]
    ring
  have hLeft (e : RawDirection (X × Bool) Bool) (he : e ∈ S) :
      LinearOnDomain S (fun d => nuisanceSecond μ (rawGamma lodGammaSlice) p q d e) := by
    constructor
    · intro d hd f hf hdf
      change nuisanceSecond μ (rawGamma lodGammaSlice) p q (d+f) e=
        nuisanceSecond μ (rawGamma lodGammaSlice) p q d e+nuisanceSecond μ (rawGamma lodGammaSlice) p q f e
      rw [hClass (d+f) hdf e he,hClass d hd e he,hClass f hf e he]
      have hF : G (d+f) e=G d e+G f e := by
        funext z
        dsimp only [G]
        rw [show (d+f).1=d.1+f.1 from rfl]
        simp only [Pi.add_apply]
        ring
      rw [hF]
      exact AteApplicationComponents.presentationL2_add μ _ _ (hMem d hd e he) (hMem f hf e he)
    · intro a d hd had
      change nuisanceSecond μ (rawGamma lodGammaSlice) p q (a • d) e=a • nuisanceSecond μ (rawGamma lodGammaSlice) p q d e
      rw [hClass (a • d) had e he,hClass d hd e he]
      have hF : G (a • d) e=a • G d e := by
        funext z
        dsimp only [G]
        rw [show (a • d).1=a • d.1 from rfl]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
      rw [hF]
      exact AteApplicationComponents.presentationL2_smul μ _ a (hMem d hd e he)
  have hRight (d : RawDirection (X × Bool) Bool) (hd : d ∈ S) :
      LinearOnDomain S (fun e => nuisanceSecond μ (rawGamma lodGammaSlice) p q d e) := by
    constructor
    · intro e he f hf hef
      change nuisanceSecond μ (rawGamma lodGammaSlice) p q d (e+f)=
        nuisanceSecond μ (rawGamma lodGammaSlice) p q d e+nuisanceSecond μ (rawGamma lodGammaSlice) p q d f
      rw [hSymm d hd (e+f) hef,hSymm d hd e he,hSymm d hd f hf]
      exact (hLeft d hd).1 e he f hf hef
    · intro a e he hae
      change nuisanceSecond μ (rawGamma lodGammaSlice) p q d (a • e)=a • nuisanceSecond μ (rawGamma lodGammaSlice) p q d e
      rw [hSymm d hd (a • e) hae,hSymm d hd e he]
      exact (hLeft d hd).2 a e he hae
  refine ⟨(LodRieszComponents.candidate_domain μX l u hl model P Q p q hAd).2.2,?_,?_,hFirstLin,?_,?_⟩
  · intro d hd
    obtain ⟨R,hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) d (hS d hd)
    exact gamma_first_regular μ p q d hAd.2.1.1 (hS d hd).1 (l/2) R (half_pos hl) hR
      (hBox.mono fun z hz y => ⟨(hz y).1,(hz y).2.1,(hz y).2.2.1⟩)
  · intro d hd e he _hRel
    obtain ⟨R,hR,hBox⟩ := candidate_coefficients_pair μX l u hl model P Q p q hAd normG normK hG hK d (hS d hd) e (hS e he)
    exact gamma_mixed_regular μ p q d e hAd.2.1.1 (hS d hd).1 (hS e he).1 (l/2) R (half_pos hl) hR hBox
  · intro d hd
    exact AteGammaRegularityComponents.linearOnDomain_restrict S _ _ (hRight d hd) (fun _ he => he.1)
  · intro e he
    exact AteGammaRegularityComponents.linearOnDomain_restrict S _ _ (hLeft e he) (fun _ hd => hd.1)

/-- Assume [`l` is positive](hyp:hl); [the extended signed-direction size function `normG`](hyp:normG); [the extended signed-direction size function `normK`](hyp:normK); [`normG` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool))`](hyp:hG); [`normK` is a nondegenerate homogeneous subadditive direction size dominating density essential suprema relative to `(μX.prod (Measure.count : Measure Bool))`](hyp:hK). Then [Proves complete original NuisanceTwiceDifferentiable for log-odds and the unchanged binary auxiliary operator at every original regular base](goal). -/
lemma lod_nuisances_twice_differentiable {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsFiniteMeasure μX] (l u : ℝ) (hl : 0 < l)
    (model : Set (ProbabilityMeasure ((X × Bool) × Bool) × ProbabilityMeasure (X × Bool)))
    (phat : (X × Bool) × Bool → ℝ) (qhat : X × Bool → ℝ)
    (normG : SignedMeasure ((X × Bool) × Bool) → ℝ≥0∞) (normK : SignedMeasure (X × Bool) → ℝ≥0∞)
    (hG : IsDirectionNorm ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)) normG)
    (hK : IsDirectionNorm (μX.prod (Measure.count : Measure Bool)) normK) (r : ℝ) :
    Assumptions.NuisanceTwiceDifferentiable μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      (binarySliceClass l u) model phat qhat normG normK r lodGammaSlice binaryAlphaSlice := by
  intro P Q p q hBase
  constructor
  · exact candidate_rawGamma_RawC2At μX l u hl model P Q p q hBase.1 normG normK hG hK _ (fun _ hd => hd.1) _
  · exact AteAlphaRegularityComponents.binary_rawAlpha_RawC2At μX l u hl model P Q p q hBase.1 normG normK hG hK
      _ (fun _ hd => hd.1) _

end Papers.GeneralFunctional.LodGammaRegularityComponents
