module

public import Papers.CateLrNov22.Prior.Helpers.PeriodicRealFourier
public import Mathlib.Tactic

/-! Complete real periodic Fourier basis with the exact square-root-two envelope. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Papers.CateLrNov22.Prior.PeriodicRealBasis
open PeriodicRealFourier

/-- In [dimension d](hyp:d), the [chosen half of the integer frequency lattice](goal)
consists of vectors whose encoding is smaller than the encoding of their negative. -/
abbrev HalfFreq (d : ℕ) := {k : Fin d → ℤ // Encodable.encode k < Encodable.encode (-k)}
/-- In [dimension d](hyp:d), the [real Fourier index set](goal) consists of a constant-mode
index and pairs of a chosen half-lattice frequency with a Boolean selecting cosine or sine. -/
abbrev Index (d : ℕ) := Option (HalfFreq d × Bool)

/-- Every chosen half-lattice frequency [is nonzero](goal). -/
lemma half_ne_zero {d : ℕ} (k : HalfFreq d) : k.val ≠ 0 := by
  intro h
  have hp := k.property
  simpa [h] using hp

/-- Any two chosen half-lattice frequencies [cannot be negatives of one another](goal). -/
lemma half_ne_neg {d : ℕ} (k l : HalfFreq d) : k.val ≠ -l.val := by
  intro h
  have hp := k.property
  rw [h, neg_neg] at hp
  exact (lt_asymm hp l.property)

/-- Every integer frequency vector [is zero, a chosen half-lattice frequency, or the
negative of a chosen half-lattice frequency](goal). -/
lemma frequency_cases {d : ℕ} (k : Fin d → ℤ) :
    k=0 ∨ (∃ l : HalfFreq d, k=l.val) ∨ (∃ l : HalfFreq d, k = -l.val) := by
  by_cases hk : k=0
  · exact Or.inl hk
  have hn : k ≠ -k := by
    intro he
    apply hk
    funext j
    have hj := congrFun he j
    simp only [Pi.neg_apply] at hj
    change k j = 0
    omega
  have hc : Encodable.encode k ≠ Encodable.encode (-k) :=
    fun h => hn (Encodable.encode_injective h)
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · exact Or.inr (Or.inl ⟨⟨k,hlt⟩,rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨-k,by simpa only [neg_neg] using hgt⟩,by simp⟩)

/-- Negating an integer frequency vector [leaves the real part of its Fourier mode
unchanged in the real square-integrable function space](goal). -/
lemma reMode_neg (d : ℕ) (k : Fin d → ℤ) : reMode d (-k) = reMode d k := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d (-k)),
    Complex.reCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k),
    PeriodicCubeTransport.cubeFourierBasis_coeFn d (-k), PeriodicCubeTransport.cubeFourierBasis_coeFn d k]
    with x hn hp hkn hkp
  change (Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d (-k))) x =
    (Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)) x
  rw [hn, hp, hkn, hkp]
  simp only [UnitAddTorus.mFourier_neg, Complex.conj_re]
  rfl

/-- Negating an integer frequency vector [negates the imaginary part of its Fourier
mode in the real square-integrable function space](goal). -/
lemma imMode_neg (d : ℕ) (k : Fin d → ℤ) : imMode d (-k) = -imMode d k := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d (-k)),
    Complex.imCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k),
    Lp.coeFn_neg (imMode d k),
    PeriodicCubeTransport.cubeFourierBasis_coeFn d (-k), PeriodicCubeTransport.cubeFourierBasis_coeFn d k]
    with x hn hp hneg hkn hkp
  change (Complex.imCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d (-k))) x = _
  rw [hn, hneg]
  change Complex.imCLM ((PeriodicCubeTransport.cubeFourierBasis d (-k)) x) =
    -(Complex.imCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k)) x
  rw [hp, hkn, hkp]
  simp only [UnitAddTorus.mFourier_neg, Complex.conj_im]
  rfl

/-- In every dimension, [the imaginary part of the zero-frequency Fourier mode is
the zero square-integrable function](goal). -/
lemma imMode_zero (d : ℕ) : imMode d 0 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_im_im, neg_zero, if_pos rfl, sub_self]

/-- In [dimension d](hyp:d), the [family of real Fourier modes on the cube](goal)
assigns [the real zero-frequency mode to the constant index](step:1) and
[the imaginary part for the sine index or the real part for the cosine index,
multiplied by the square root of two, to each half-lattice frequency](step:2). -/
def mode (d : ℕ) : Index d → Lp ℝ 2 (cubeMeasure d)
  | none => reMode d 0
  | some (k,b) => Real.sqrt 2 • (if b then imMode d k.val else reMode d k.val)

/-- The constant real Fourier mode [has zero real inner product with either the
cosine or sine mode at any chosen half-lattice frequency](goal). -/
lemma mode_none_inner (d : ℕ) (k : HalfFreq d) (b : Bool) :
    ⟪mode d none, mode d (some (k,b))⟫_ℝ = 0 := by
  have hk : (0 : Fin d → ℤ) ≠ k.val := (half_ne_zero k).symm
  have hkn : (0 : Fin d → ℤ) ≠ -k.val := (neg_ne_zero.mpr (half_ne_zero k)).symm
  cases b <;>
    simp only [mode, Bool.false_eq_true, if_false, if_true, inner_smul_right,
      inner_re_re, inner_re_im, if_neg hk, if_neg hkn, zero_add, mul_zero]

/-- In every dimension, [the real Fourier modes form an orthonormal family in the
real square-integrable function space on the cube](goal). -/
lemma mode_orthonormal (d : ℕ) : Orthonormal ℝ (mode d) := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with _ | ⟨k,b⟩
  · rcases j with _ | ⟨l,c⟩
    · simp only [mode, inner_re_re, neg_zero, if_pos rfl, if_true]
      norm_num
    · simp only [mode_none_inner, reduceCtorEq, if_false]
  · rcases j with _ | ⟨l,c⟩
    · rw [real_inner_comm, mode_none_inner]
      simp
    · have hkn := half_ne_neg k l
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      cases b <;> cases c
      all_goals simp only [mode, Bool.false_eq_true, if_false, if_true,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      · rw [inner_re_re]
        simp only [if_neg hkn, add_zero, mul_assoc, ← mul_assoc, hs]
        by_cases he : k=l
        · subst l
          simp
        · have hv : k.val ≠ l.val := fun h => he (Subtype.ext h)
          simp [he, hv]
      · rw [inner_re_im]
        simp
      · rw [real_inner_comm, inner_re_im]
        simp
      · rw [inner_im_im]
        simp only [if_neg hkn, sub_zero, mul_assoc, ← mul_assoc, hs]
        by_cases he : k=l
        · subst l
          simp
        · have hv : k.val ≠ l.val := fun h => he (Subtype.ext h)
          simp [he, hv]

/-- Each complex Fourier basis function [equals its real part embedded into the
complex function space plus the imaginary unit times its similarly embedded
imaginary part](goal). -/
lemma basis_eq_parts (d : ℕ) (k : Fin d → ℤ) :
    PeriodicCubeTransport.cubeFourierBasis d k =
      RealLpComplexification.complexify (cubeMeasure d) (reMode d k) +
      Complex.I • RealLpComplexification.complexify (cubeMeasure d) (imMode d k) := by
  rw [complexify_reMode, complexify_imMode, smul_smul]
  have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    ring_nf
    norm_num [Complex.I_sq]
  rw [hI]
  module

/-- If [a real square-integrable function on the cube has zero inner product with
every real Fourier mode](hyp:hf), then [it is the zero element of that function space](goal). -/
lemma complete (d : ℕ) (f : Lp ℝ 2 (cubeMeasure d))
    (hf : ∀ i : Index d, ⟪mode d i, f⟫_ℝ = 0) : f=0 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ)<2)).ne'
  have hpair (k : HalfFreq d) :
      ⟪reMode d k.val,f⟫_ℝ = 0 ∧ ⟪imMode d k.val,f⟫_ℝ = 0 := by
    have hr := hf (some (k,false))
    have hi := hf (some (k,true))
    simp only [mode, Bool.false_eq_true, if_false, if_true, inner_smul_left,
      starRingEnd_apply, star_trivial] at hr hi
    exact ⟨(mul_eq_zero.mp hr).resolve_left hs,(mul_eq_zero.mp hi).resolve_left hs⟩
  have hall (k : Fin d → ℤ) : ⟪reMode d k,f⟫_ℝ = 0 ∧ ⟪imMode d k,f⟫_ℝ = 0 := by
    rcases frequency_cases k with hk | ⟨l,hl⟩ | ⟨l,hl⟩
    · subst k
      exact ⟨hf none,by rw [imMode_zero, inner_zero_left]⟩
    · rw [hl]
      exact hpair l
    · rw [hl,reMode_neg,imMode_neg,inner_neg_left]
      exact ⟨(hpair l).1,by simp only [(hpair l).2,neg_zero]⟩
  have hzero : RealLpComplexification.complexify (cubeMeasure d) f = 0 := by
    apply (PeriodicCubeTransport.cubeFourierBasis d).repr.injective
    apply lp.ext
    funext k
    rw [HilbertBasis.repr_apply_apply, basis_eq_parts, inner_add_left, inner_smul_left,
      RealLpComplexification.complexify_inner, RealLpComplexification.complexify_inner]
    simp only [(hall k).1,(hall k).2,Complex.ofReal_zero,mul_zero,zero_add]
    simp
  apply RealLpComplexification.complexify_injective (cubeMeasure d)
  simpa only [map_zero] using hzero

/-- In every dimension, [the orthogonal complement of the real linear span of the
real Fourier modes consists only of the zero function](goal). -/
lemma orthogonal_eq_bot (d : ℕ) :
    (Submodule.span ℝ (Set.range (mode d)))ᗮ = ⊥ := by
  apply le_antisymm
  · intro f hf
    change f=0
    apply complete d f
    intro i
    exact (Submodule.span ℝ (Set.range (mode d))).inner_right_of_mem_orthogonal
      (Submodule.subset_span ⟨i,rfl⟩) hf
  · exact bot_le

/-- In [dimension d](hyp:d), the [real Fourier Hilbert basis on the cube](goal)
is the complete orthonormal family of real Fourier modes. -/
def basis (d : ℕ) : HilbertBasis (Index d) ℝ (Lp ℝ 2 (cubeMeasure d)) :=
  HilbertBasis.mkOfOrthogonalEqBot (mode_orthonormal d) (orthogonal_eq_bot d)

/-- At every real Fourier index, [the Hilbert basis element equals the corresponding
real Fourier mode](goal). -/
lemma basis_apply (d : ℕ) (i : Index d) : basis d i = mode d i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (mode_orthonormal d) (orthogonal_eq_bot d)) i

/-- In [dimension d](hyp:d), the [continuous real Fourier eigenfunctions on the cube](goal)
are [the constant function one at the constant index](step:1) and
[the imaginary part of the Fourier character for a sine index or its real part
for a cosine index, multiplied by the square root of two](step:2). -/
def eigenfunction (d : ℕ) : Index d → C((Fin d → unitInterval), ℝ)
  | none => 1
  | some (k,b) =>
    { toFun := fun x => Real.sqrt 2 * (if b then (PeriodicRealFourier.character d k.val x).im
        else (PeriodicRealFourier.character d k.val x).re)
      continuous_toFun := by
        cases b
        · exact continuous_const.mul (Complex.continuous_re.comp
            (PeriodicRealFourier.character d k.val).continuous)
        · exact continuous_const.mul (Complex.continuous_im.comp
            (PeriodicRealFourier.character d k.val).continuous) }

/-- Each real Fourier mode [agrees almost everywhere under the cube measure with
its continuous eigenfunction representative](goal). -/
lemma mode_coeFn (d : ℕ) (i : Index d) :
    mode d i =ᵐ[cubeMeasure d] eigenfunction d i := by
  rcases i with _ | ⟨k,b⟩
  · filter_upwards [Complex.reCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d 0),
      PeriodicCubeTransport.cubeFourierBasis_coeFn d 0] with x hr hc
    change (Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d 0)) x = 1
    rw [hr,hc]
    simp [UnitAddTorus.mFourier_zero]
  · have hsmul := Lp.coeFn_smul (Real.sqrt 2)
      (if b then imMode d k.val else reMode d k.val)
    cases b
    · simp only [Bool.false_eq_true,if_false,if_true] at hsmul
      filter_upwards [hsmul,Complex.reCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k.val),
        PeriodicCubeTransport.cubeFourierBasis_coeFn d k.val] with x hs hr hc
      change ((Real.sqrt 2) • reMode d k.val) x = _
      rw [hs]
      simp only [Pi.smul_apply,smul_eq_mul]
      change Real.sqrt 2 * (Complex.reCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k.val)) x = _
      rw [hr,hc]
      rfl
    · simp only [if_true] at hsmul
      filter_upwards [hsmul,Complex.imCLM.coeFn_compLp (PeriodicCubeTransport.cubeFourierBasis d k.val),
        PeriodicCubeTransport.cubeFourierBasis_coeFn d k.val] with x hs hi hc
      change ((Real.sqrt 2) • imMode d k.val) x = _
      rw [hs]
      simp only [Pi.smul_apply,smul_eq_mul]
      change Real.sqrt 2 * (Complex.imCLM.compLp (PeriodicCubeTransport.cubeFourierBasis d k.val)) x = _
      rw [hi,hc]
      rfl

/-- Each real Fourier Hilbert basis element [is the square-integrable equivalence
class of its continuous eigenfunction](goal). -/
lemma basis_eq_toLp (d : ℕ) (i : Index d) :
    basis d i = ContinuousMap.toLp 2 (cubeMeasure d) ℝ (eigenfunction d i) := by
  rw [basis_apply]
  apply Lp.ext
  exact (mode_coeFn d i).trans (ContinuousMap.coeFn_toLp (cubeMeasure d) (eigenfunction d i)).symm

/-- In every dimension and at every real Fourier index, [the absolute value of the
continuous eigenfunction at any cube point is at most the square root of two](goal). -/
lemma eigenfunction_bound (d : ℕ) (i : Index d) (x : Fin d → unitInterval) :
    ‖eigenfunction d i x‖ ≤ Real.sqrt 2 := by
  rcases i with _ | ⟨k,b⟩
  · change ‖(1 : ℝ)‖ ≤ Real.sqrt 2
    rw [norm_one]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2 : ℝ)]
  · have hnorm : ‖PeriodicRealFourier.character d k.val x‖ ≤ 1 :=
      ((PeriodicRealFourier.character d k.val).norm_coe_le_norm x).trans
        (PeriodicRealFourier.character_norm_le d k.val)
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    cases b
    · change ‖Real.sqrt 2 * (PeriodicRealFourier.character d k.val x).re‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hnorm) hs).trans_eq (mul_one _)
    · change ‖Real.sqrt 2 * (PeriodicRealFourier.character d k.val x).im‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hnorm) hs).trans_eq (mul_one _)

/-- Every continuous real Fourier eigenfunction [has essential supremum norm under
the cube measure at most the square root of two](goal). -/
lemma eigenfunction_envelope (d : ℕ) (i : Index d) :
    eLpNorm (eigenfunction d i) ⊤ (cubeMeasure d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
  simpa using (eLpNorm_le_of_ae_bound (p := ⊤) (μ := cubeMeasure d)
    (ae_of_all _ (eigenfunction_bound d i)))

end Papers.CateLrNov22.Prior.PeriodicRealBasis
