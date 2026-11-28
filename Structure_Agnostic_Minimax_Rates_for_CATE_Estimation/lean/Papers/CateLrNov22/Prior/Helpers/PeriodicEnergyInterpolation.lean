module
public import Papers.CateLrNov22.Prior.Helpers.TiledPacketEnergy
public import Mathlib.Analysis.MeanInequalities

/-! Hölder interpolation for the literal periodic Fourier energies.
The summability conclusion is proved along with the bound; real `tsum` is never
used as a substitute for finiteness. The endpoint orders and zero energy are included.
-/

public section

namespace Papers.CateLrNov22.Prior
open scoped BigOperators

/-- If [f is summable](hyp:hf), [g is summable](hyp:hg),
[f is nonnegative term by term](hyp:hf0), [g is nonnegative term by term](hyp:hg0),
and [t is at least zero](hyp:ht) and [at most one](hyp:ht1), then
[the series with terms $f_i^{1-t}g_i^t$ is summable and its sum is at most
the sum of f to power one minus t times the sum of g to power t](goal). -/
lemma periodic_series_geometric_mean {I : Type*} {f g : I → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun i => (f i)^(1-t) * (g i)^t) ∧
      (∑' i, (f i)^(1-t) * (g i)^t) ≤ (∑' i, f i)^(1-t) * (∑' i, g i)^t := by
  by_cases hzero : t = 0
  · subst t
    simpa using And.intro hf (le_refl (∑' i, f i))
  by_cases hone : t = 1
  · subst t
    simpa using And.intro hg (le_refl (∑' i, g i))
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
  have ht1' : t < 1 := lt_of_le_of_ne ht1 hone
  have hp : (1-t)⁻¹.HolderConjugate t⁻¹ :=
    Real.HolderConjugate.one_sub_inv_inv ht' ht1'
  have hf' : Summable (fun i => ((f i)^(1-t))^((1-t)⁻¹)) := by
    simpa only [← Real.rpow_mul (hf0 _), mul_inv_cancel₀ (by linarith : 1-t ≠ 0),
      Real.rpow_one] using hf
  have hg' : Summable (fun i => ((g i)^t)^(t⁻¹)) := by
    simpa only [← Real.rpow_mul (hg0 _), mul_inv_cancel₀ ht'.ne', Real.rpow_one] using hg
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hp
    (fun i => Real.rpow_nonneg (hf0 i) _) (fun i => Real.rpow_nonneg (hg0 i) _) hf' hg'
  simpa only [← Real.rpow_mul (hf0 _), ← Real.rpow_mul (hg0 _),
    mul_inv_cancel₀ (by linarith : 1-t ≠ 0), mul_inv_cancel₀ ht'.ne',
    Real.rpow_one, one_div, inv_inv] using h

/-- If [the weights w are strictly positive](hyp:hw), [the coefficients v are
nonnegative](hyp:hv), [t is at least zero](hyp:ht) and [at most one](hyp:ht1),
and [the series with terms $w_i^a v_i$](hyp:ha) and
[the series with terms $w_i^b v_i$](hyp:hb) are summable, then
[the series with terms $w_i^{a(1-t)+bt}v_i$ is summable and its sum is at most
the first endpoint sum to power one minus t times the second endpoint sum to power t](goal). -/
lemma periodic_weighted_series_interpolation {I : Type*} (w v : I → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i) (a b t : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : Summable (fun i => (w i) ^ a * v i))
    (hb : Summable (fun i => (w i) ^ b * v i)) :
    Summable (fun i => (w i)^(a*(1-t)+b*t) * v i) ∧
      (∑' i, (w i)^(a*(1-t)+b*t) * v i) ≤
        (∑' i, (w i) ^ a * v i)^(1-t) * (∑' i, (w i) ^ b * v i)^t := by
  have hid (i : I) :
      ((w i) ^ a * v i)^(1-t) * ((w i) ^ b * v i)^t =
        (w i)^(a*(1-t)+b*t) * v i := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i).le _) (hv i),
      Real.mul_rpow (Real.rpow_nonneg (hw i).le _) (hv i),
      ← Real.rpow_mul (hw i).le, ← Real.rpow_mul (hw i).le]
    calc
      _ = ((w i)^(a*(1-t)) * (w i)^(b*t)) * ((v i)^(1-t) * (v i)^t) := by ring
      _ = _ := by
        rw [← Real.rpow_add (hw i),
          ← Real.rpow_add_of_nonneg (hv i) (sub_nonneg.mpr ht1) ht]
        simp
  simpa only [hid] using periodic_series_geometric_mean ha hb
    (fun i => mul_nonneg (Real.rpow_nonneg (hw i).le _) (hv i))
    (fun i => mul_nonneg (Real.rpow_nonneg (hw i).le _) (hv i)) ht ht1

/-- For every continuous real function F and real order r,
[the squared periodic norm equals the sum of its squared Fourier coefficient
moduli weighted at frequency k by $(1+4π^2\sum_j k_j^2)^r$](goal).

Summability of this series is a separate condition. -/
lemma periodicNorm_sq {d : ℕ} (r : ℝ) (F : C(Euclid d, ℝ)) :
    periodicNorm d r F ^ 2 =
      ∑' k : Fin d → ℤ,
        (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^r * ‖periodicFourierCoefficient d F k‖^2 := by
  apply Real.sq_sqrt
  exact tsum_nonneg (fun k => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))

/-- If [t is at least zero](hyp:ht) and [at most one](hyp:ht1), and the Fourier
energy series of F is summable [at order a](hyp:ha) and [at order b](hyp:hb),
then [it is summable at order $a(1-t)+bt$, and the squared periodic norm at
that order is at most the squared norm at order a to power one minus t times
the squared norm at order b to power t](goal).

The coefficients are cube integrals and the frequency weight is $1+4π^2\sum_j k_j^2$. -/
lemma periodic_fourier_energy_interpolation {d : ℕ} (F : C(Euclid d, ℝ))
    (a b t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^a * ‖periodicFourierCoefficient d F k‖^2))
    (hb : Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^b * ‖periodicFourierCoefficient d F k‖^2)) :
    Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(a*(1-t)+b*t) *
        ‖periodicFourierCoefficient d F k‖^2) ∧
    periodicNorm d (a*(1-t)+b*t) F ^ 2 ≤
      (periodicNorm d a F ^ 2)^(1-t) * (periodicNorm d b F ^ 2)^t := by
  have h := periodic_weighted_series_interpolation
    (fun k : Fin d → ℤ => 1+4*Real.pi^2*∑ j, (k j : ℝ)^2)
    (fun k => ‖periodicFourierCoefficient d F k‖^2)
    (fun k => by positivity) (fun k => sq_nonneg _) a b t ht ht1 ha hb
  exact ⟨h.1, by simpa only [periodicNorm_sq] using h.2⟩

/-- If [eps is positive](hyp:heps), [S is nonnegative](hyp:hS),
[C0 is nonnegative](hyp:hC0), [C1 is nonnegative](hyp:hC1), the Fourier energy
series of F is summable [at the integer part of alpha](hyp:hlo) and
[at the next integer](hyp:hhi), and the squared periodic norms are bounded
[at the lower order by $C0\,eps^{d-2\lfloor alpha\rfloor}S$](hyp:hblo) and
[at the upper order by $C1\,eps^{d-2(\lfloor alpha\rfloor+1)}S$](hyp:hbhi),
then [the order-alpha Fourier energy series is summable and the squared
periodic norm is at most
$C0^{1-(alpha-\lfloor alpha\rfloor)}C1^{alpha-\lfloor alpha\rfloor}eps^{d-2alpha}S$](goal). -/
lemma periodic_tiled_fractional_energy {d : ℕ} (F : C(Euclid d, ℝ))
    (alpha eps S C0 C1 : ℝ) (heps : 0 < eps) (hS : 0 ≤ S)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hlo : Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^(⌊alpha⌋ : ℝ) *
        ‖periodicFourierCoefficient d F k‖^2))
    (hhi : Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^((⌊alpha⌋ : ℝ)+1) *
        ‖periodicFourierCoefficient d F k‖^2))
    (hblo : periodicNorm d (⌊alpha⌋ : ℝ) F ^ 2 ≤ C0 * eps^((d : ℝ)-2*(⌊alpha⌋ : ℝ)) * S)
    (hbhi : periodicNorm d ((⌊alpha⌋ : ℝ)+1) F ^ 2 ≤
      C1 * eps^((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1)) * S) :
    Summable (fun k : Fin d → ℤ =>
      (1+4*Real.pi^2*∑ j, (k j : ℝ)^2)^alpha * ‖periodicFourierCoefficient d F k‖^2) ∧
    periodicNorm d alpha F ^ 2 ≤
      C0^(1-(alpha-(⌊alpha⌋ : ℝ))) * C1^(alpha-(⌊alpha⌋ : ℝ)) *
        eps^((d : ℝ)-2*alpha) * S := by
  let t := alpha-(⌊alpha⌋ : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le alpha)
  have ht1 : t ≤ 1 := by
    change alpha-(⌊alpha⌋ : ℝ) ≤ 1
    linarith [Int.lt_floor_add_one alpha]
  have hexp : (⌊alpha⌋ : ℝ)*(1-t)+((⌊alpha⌋ : ℝ)+1)*t = alpha := by
    change (⌊alpha⌋ : ℝ)*(1-(alpha-(⌊alpha⌋ : ℝ))) +
      ((⌊alpha⌋ : ℝ)+1)*(alpha-(⌊alpha⌋ : ℝ)) = alpha
    ring
  have h := periodic_fourier_energy_interpolation F _ _ t ht ht1 hlo hhi
  rw [hexp] at h
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ (C0 * eps^((d : ℝ)-2*(⌊alpha⌋ : ℝ)) * S)^(1-t) *
        (C1 * eps^((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1)) * S)^t := by
      exact mul_le_mul
        (Real.rpow_le_rpow (sq_nonneg _) hblo (sub_nonneg.mpr ht1))
        (Real.rpow_le_rpow (sq_nonneg _) hbhi ht)
        (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [tiled_energy_geometric_scaling eps S C0 C1 _ _ t heps hS hC0 hC1 ht ht1]
      have he : ((d : ℝ)-2*(⌊alpha⌋ : ℝ))*(1-t) +
          ((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1))*t = (d : ℝ)-2*alpha := by
        change ((d : ℝ)-2*(⌊alpha⌋ : ℝ))*(1-(alpha-(⌊alpha⌋ : ℝ))) +
          ((d : ℝ)-2*((⌊alpha⌋ : ℝ)+1))*(alpha-(⌊alpha⌋ : ℝ)) = (d : ℝ)-2*alpha
        ring
      rw [he]

/-- For [a family F of continuous functions indexed by a finite coefficient vector
and a scale](hyp:F), suppose [at every nonnegative integer order j there is a
nonnegative constant, uniform over all finite coefficient vectors and scales
strictly above zero and at most one, ensuring periodic Sobolev membership and
bounding the squared periodic norm by that constant times $eps^{d-2j}$ times
the sum of squared coefficients](hyp:hint). Then, for [nonnegative alpha](hyp:ha),
[there is a nonnegative constant with the same uniformity ensuring periodic
Sobolev membership at order alpha and bounding the squared periodic norm by
that constant times $eps^{d-2alpha}$ times the sum of squared coefficients](goal). -/
-- keep: Part of the earlier verified development (Papers.CateLrRevised), copied whole as the reuse base for this draft; kept so the copy stays complete.
lemma periodic_tiled_energy_of_integer_bounds {d : ℕ}
    (F : ∀ N : ℕ, ℝ → (Fin N → ℝ) → C(Euclid d, ℝ))
    (hint : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N eps, 0 < eps → eps ≤ 1 → ∀ b : Fin N → ℝ,
        assumption_pin_23 d j (F N eps b) ∧
        periodicNorm d j (F N eps b)^2 ≤ C * eps^((d : ℝ)-2*j) * ∑ i, b i^2)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N eps, 0 < eps → eps ≤ 1 → ∀ b : Fin N → ℝ,
      assumption_pin_23 d alpha (F N eps b) ∧
      periodicNorm d alpha (F N eps b)^2 ≤ C * eps^((d : ℝ)-2*alpha) * ∑ i, b i^2 := by
  let j := (⌊alpha⌋).toNat
  have hj : (j : ℝ) = (⌊alpha⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)
  obtain ⟨C0, hC0, hlo⟩ := hint j
  by_cases halpha : alpha = (⌊alpha⌋ : ℝ)
  · refine ⟨C0, hC0, ?_⟩
    intro N eps heps heps1 b
    simpa only [hj, ← halpha] using hlo N eps heps heps1 b
  obtain ⟨C1, hC1, hhi⟩ := hint (j+1)
  refine ⟨C0^(1-(alpha-(⌊alpha⌋ : ℝ))) * C1^(alpha-(⌊alpha⌋ : ℝ)),
    mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg hC1 _), ?_⟩
  intro N eps heps heps1 b
  have h0 := hlo N eps heps heps1 b
  have h1 := hhi N eps heps heps1 b
  have h := periodic_tiled_fractional_energy (F N eps b) alpha eps (∑ i, b i^2)
    C0 C1 heps (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hC0 hC1
    (by simpa only [hj] using h0.1.2)
    (by simpa only [Nat.cast_add, Nat.cast_one, hj] using h1.1.2)
    (by simpa only [hj] using h0.2)
    (by simpa only [Nat.cast_add, Nat.cast_one, hj] using h1.2)
  exact ⟨⟨h0.1.1, h.1⟩, h.2⟩

end Papers.CateLrNov22.Prior
