module

public import Papers.CateLrNov22.Prior.Helpers.NativeFourier.TIAngularWeightFinite
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section
namespace Papers.CateLrNov22.Prior.NativeFourier.SchwartzSobolevBridge

/-- If [a complex-valued Schwartz function equals the complex embedding of f at every point](hyp:hΦ),
[the real-valued function f is square-integrable with respect to Lebesgue measure](goal). -/
lemma real_memLp {d : ℕ} (f : Euclid d → ℝ) (Φ : SchwartzMap (Euclid d) ℂ)
    (hΦ : ∀ x, Φ x = (f x : ℂ)) : MemLp f 2 (volume : Measure (Euclid d)) := by
  have hRe : (fun x => (Φ x).re) = f := by
    funext x
    rw [hΦ]
    simp
  have h : MemLp (fun x => (Φ x).re) 2 (volume : Measure (Euclid d)) := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.comp_memLp' (Φ.memLp 2)
  rw [hRe] at h
  exact h

/-- If [a complex-valued Schwartz function equals the complex embedding of f pointwise](hyp:hΦ)
and [f is square-integrable](hyp:hf), [complexifying the real L2 equivalence class of f
gives the complex L2 equivalence class of that Schwartz function](goal). -/
lemma complexify_toLp {d : ℕ} (f : Euclid d → ℝ) (Φ : SchwartzMap (Euclid d) ℂ)
    (hΦ : ∀ x, Φ x = (f x : ℂ)) (hf : MemLp f 2 (volume : Measure (Euclid d))) :
    complexifyL2 (hf.toLp f) = Φ.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf.toLp f), hf.coeFn_toLp,
    Φ.coeFn_toLp 2 volume] with x ho hr hφ
  change (Complex.ofRealCLM.compLp (hf.toLp f)) x = (Φ.toLp 2 volume) x
  rw [ho, hr, hφ, hΦ]
  rfl

/-- If [s exceeds half the dimension](hyp:hs) and [a complex-valued Schwartz function equals
the complex embedding of f pointwise](hyp:hΦ), [there is a continuous Sobolev representative equal to f everywhere,
whose squared norm equals the integral of the squared magnitude of the angular Fourier transform of f
weighted by (1+‖ξ‖²) to the power s](goal). -/
lemma representative {d : ℕ} (s : ℝ) (hs : (d : ℝ) / 2 < s)
    (f : Euclid d → ℝ) (Φ : SchwartzMap (Euclid d) ℂ) (hΦ : ∀ x, Φ x = (f x : ℂ)) :
    ∃ G : ContinuousSobolevRepresentative d s hs, (∀ x, G.toContinuousMap x = f x) ∧
      ENNReal.ofReal (G.norm ^ 2) =
        ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
          ‖angularFourier (fun x => (f x : ℂ)) ξ‖ₑ ^ 2 := by
  have hf := real_memLp f Φ hΦ
  let r := hf.toLp f
  have hFT : (𝓕 (complexifyL2 r) : Lp ℂ 2 (volume : Measure (Euclid d))) = (𝓕 Φ).toLp 2 volume := by
    rw [complexify_toLp f Φ hΦ hf, SchwartzMap.toLp_fourier_eq]
  have hFn : (Φ : Euclid d → ℂ) = (fun x => (f x : ℂ)) := funext hΦ
  have ha : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hAE : (fun ξ => (𝓕 (complexifyL2 r)) ((2 * Real.pi)⁻¹ • ξ)) =ᵐ[volume]
      angularFourier (fun x => (f x : ℂ)) := by
    have ht := (Measure.quasiMeasurePreserving_smul (volume : Measure (Euclid d)) ha).ae
      ((𝓕 Φ).coeFn_toLp 2 volume)
    filter_upwards [ht] with ξ hx
    change (𝓕 (complexifyL2 r)) ((2 * Real.pi)⁻¹ • ξ) =
      𝓕 (fun x => (f x : ℂ)) ((2 * Real.pi)⁻¹ • ξ)
    rw [hFT]
    have he : (𝓕 Φ) ((2 * Real.pi)⁻¹ • ξ) =
        𝓕 (fun x => (f x : ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
      change 𝓕 (Φ : Euclid d → ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
      rw [hFn]
    exact hx.trans he
  have hB : besselNormSq s r = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖angularFourier (fun x => (f x : ℂ)) ξ‖ₑ ^ 2 := by
    unfold besselNormSq
    apply lintegral_congr_ae
    filter_upwards [hAE] with ξ hx
    change ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 (complexifyL2 r)) ((2 * Real.pi)⁻¹ • ξ)‖ₑ ^ 2 = _
    rw [hx]
  have hAng : angularFourier (fun x => Φ x) = angularFourier (fun x => (f x : ℂ)) :=
    congrArg (fun h : Euclid d → ℂ => angularFourier h) hFn
  have hE : (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
      ‖angularFourier (fun x => (f x : ℂ)) ξ‖ₑ ^ 2) ≠ ⊤ := by
    simpa only [hAng] using TIAngularWeightFinite.weighted_finite Φ s
  have hr : r ∈ wholeSobolev d s := by
    change besselNormSq s r < ⊤
    rw [hB]
    exact lt_top_iff_ne_top.mpr hE
  have hRe : (fun x => (Φ x).re) = f := by funext x; rw [hΦ]; simp
  have hc : Continuous f := by
    rw [← hRe]
    exact Complex.continuous_re.comp Φ.continuous
  let G : ContinuousSobolevRepresentative d s hs := ⟨⟨f, hc⟩, r, hr, hf.coeFn_toLp.symm⟩
  refine ⟨G, fun _ => rfl, ?_⟩
  have hfinite : besselNormSq s r ≠ ⊤ := (show besselNormSq s r < ⊤ from hr).ne
  change ENNReal.ofReal ((Real.sqrt (besselNormSq s r).toReal)^2) = _
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinite]
  exact hB

end Papers.CateLrNov22.Prior.NativeFourier.SchwartzSobolevBridge
