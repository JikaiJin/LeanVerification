module
public import Papers.CateLrNov22.Prior.Helpers.TIProfileBounds
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Physical grid, support separation, and counting for the tiled packets. -/

@[expose] public section

namespace Papers.CateLrNov22.Prior
open MeasureTheory
open scoped BigOperators ContDiff
noncomputable section

/-- From [a box corner q](hyp:q), [a grid spacing ε](hyp:eps), and [a vector of
cell indices](hyp:k), the [grid center](goal) has each coordinate equal to the
corresponding coordinate of q plus ε times the sum of the cell index and one half. -/
def tiledGridCenter {d : ℕ} (q : Euclid d) (eps : ℝ) {G : ℕ}
    (k : Fin d → Fin G) : Euclid d :=
  WithLp.toLp 2 (fun j => q j + eps*((k j : ℕ)+1/2))

/-- If [the grid spacing ε is positive](hyp:heps) and [two cell index vectors
are distinct](hyp:hkl), then [their grid centers are at least ε apart](goal). -/
lemma tiled_grid_separation {d G : ℕ} (q : Euclid d) (eps : ℝ) (heps : 0 < eps)
    (k l : Fin d → Fin G) (hkl : k ≠ l) :
    eps ≤ dist (tiledGridCenter q eps k) (tiledGridCenter q eps l) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hkl
  have hj' : (k j : ℕ) ≠ (l j : ℕ) := fun h => hj (Fin.ext h)
  have hdiff : (1 : ℝ) ≤ |((k j : ℕ) : ℝ) - ((l j : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hj' with h | h
    · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]
      have : (k j : ℕ)+1 ≤ (l j : ℕ) := h
      have hcast : ((k j : ℕ) : ℝ)+1 ≤ ((l j : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h))]
      have : (l j : ℕ)+1 ≤ (k j : ℕ) := h
      have hcast : ((l j : ℕ) : ℝ)+1 ≤ ((k j : ℕ) : ℝ) := by exact_mod_cast this
      linarith
  have hcoord := PiLp.norm_apply_le
    (tiledGridCenter q eps k - tiledGridCenter q eps l) j
  have heq : (tiledGridCenter q eps k - tiledGridCenter q eps l) j =
      eps*(((k j : ℕ) : ℝ)-((l j : ℕ) : ℝ)) := by
    simp only [tiledGridCenter, PiLp.sub_apply, PiLp.toLp_apply]
    ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos heps] at hcoord
  rw [dist_eq_norm]
  exact (by nlinarith : eps ≤ eps*|((k j : ℕ) : ℝ)-((l j : ℕ) : ℝ)|).trans hcoord

/-- If [the spacing ε is positive](hyp:heps) and [G spacings fit within the box
side length L](hyp:hG), then [the open ball of radius ε/4 around any grid center
lies in the coordinate box from q to q + L](goal). -/
lemma tiled_grid_ball_in_box {d G : ℕ} (q : Euclid d) (eps L : ℝ)
    (heps : 0 < eps) (hG : eps*(G : ℝ) ≤ L) (k : Fin d → Fin G) :
    Metric.ball (tiledGridCenter q eps k) (eps/4) ⊆
      {x | ∀ j, q j ≤ x j ∧ x j ≤ q j+L} := by
  intro x hx j
  have hx' : ‖x-tiledGridCenter q eps k‖ < eps/4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hc := (PiLp.norm_apply_le (x-tiledGridCenter q eps k) j).trans_lt hx'
  simp only [PiLp.sub_apply, tiledGridCenter, PiLp.toLp_apply, Real.norm_eq_abs] at hc
  have hb := abs_lt.mp hc
  have hk : (0 : ℝ) ≤ (k j : ℕ) := Nat.cast_nonneg _
  have hkG : ((k j : ℕ) : ℝ)+1 ≤ (G : ℝ) := by exact_mod_cast (k j).isLt
  constructor <;> nlinarith

/-- If [the side length L is positive](hyp:hL), then [the coordinate box from q
to q + L lies in the open ball centered at q with radius (d + 1)L](goal). -/
lemma tiled_box_in_ball {d : ℕ} (q : Euclid d) (L : ℝ) (hL : 0 < L) :
    {x : Euclid d | ∀ j, q j ≤ x j ∧ x j ≤ q j+L} ⊆
      Metric.ball q (((d : ℝ)+1)*L) := by
  intro x hx
  have hs : ‖x-q‖^2 ≤ (d : ℝ)*L^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin d, L^2 := Finset.sum_le_sum (fun j _ => by
        have hj := hx j
        simp only [PiLp.sub_apply]
        nlinarith)
      _ = _ := by simp
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hstrict : (d : ℝ)*L^2 < (((d : ℝ)+1)*L)^2 := by
    have hdim : (d : ℝ) < ((d : ℝ)+1)^2 := by nlinarith
    have := mul_lt_mul_of_pos_right hdim (sq_pos_of_pos hL)
    nlinarith
  rw [Metric.mem_ball, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (hs.trans_lt hstrict)

/-- If [the spacing ε is positive](hyp:heps) and [does not exceed the box side
length L](hyp:hepsL), then [the integer part of L/ε is at least one, that many
spacings fit within L, and the d-dimensional grid has at least
(L/2)^d times ε raised to minus d points](goal). -/
lemma tiled_grid_count (d : ℕ) (L eps : ℝ) (heps : 0 < eps) (hepsL : eps ≤ L) :
    1 ≤ ⌊L/eps⌋₊ ∧ eps*(⌊L/eps⌋₊ : ℝ) ≤ L ∧
      (L/2)^d*eps^(-(d : ℝ)) ≤ (Fintype.card (Fin d → Fin ⌊L/eps⌋₊) : ℝ) := by
  have hdiv : 1 ≤ L/eps := (one_le_div heps).mpr hepsL
  have hf : L/eps/2 ≤ (⌊L/eps⌋₊ : ℝ) := (Nat.div_two_lt_floor hdiv).le
  refine ⟨Nat.le_floor (by simpa using hdiv), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ L/eps)) heps.le).trans_eq
      (mul_div_cancel₀ L heps.ne')
  · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ L/eps/2) hf d
    have he : (L/eps/2)^d = (L/2)^d*eps^(-(d : ℝ)) := by
      rw [Real.rpow_neg heps.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
      congr 1
      ring
    simpa only [he, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hp

/-- If [a Schwartz profile has compact support](hyp:hc), [the dilation ε is
positive](hyp:heps), and [the profile's closed support lies in the open ball of
radius one quarter about zero](hyp:hs), then [there is a Schwartz function equal
to the profile evaluated at the displacement from q divided by ε, whose closed
support lies in the open ball of radius ε/4 about q](goal). -/
lemma tiled_dilated_profile_exists {d : ℕ} (phi : SchwartzMap (Euclid d) ℝ)
    (hc : HasCompactSupport (phi : Euclid d → ℝ))
    (q : Euclid d) (eps : ℝ) (heps : 0 < eps)
    (hs : tsupport phi ⊆ Metric.ball 0 (1/4)) :
    ∃ F : SchwartzMap (Euclid d) ℝ,
      (∀ x, F x = phi (eps⁻¹ • (x-q))) ∧
      tsupport F ⊆ Metric.ball q (eps/4) := by
  let e : Euclid d ≃ₜ Euclid d := (Homeomorph.subRight q).trans
    (Homeomorph.smul (Units.mk0 eps⁻¹ (inv_ne_zero heps.ne')))
  let g : Euclid d → ℝ := fun x => phi (eps⁻¹ • (x-q))
  have hgc : HasCompactSupport g := hc.comp_homeomorph e
  have hgs : ContDiff ℝ ∞ g := phi.smooth'.comp (by fun_prop)
  refine ⟨hgc.toSchwartzMap hgs, fun _ => rfl, ?_⟩
  change tsupport g ⊆ _
  have ht : tsupport g ⊆ e ⁻¹' tsupport phi :=
    (isClosed_tsupport _).preimage e.continuous_toFun |>.closure_subset_iff.mpr
      (fun x hx => subset_closure hx)
  intro x hx
  have h := hs (ht hx)
  rw [Metric.mem_ball, dist_zero_right] at h
  change ‖eps⁻¹ • (x-q)‖ < 1/4 at h
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr heps.le), ← div_eq_inv_mul] at h
  simpa only [Metric.mem_ball, dist_eq_norm, div_eq_mul_inv, one_mul, mul_comm] using (div_lt_iff₀ heps).mp h

/-- If [the domain has nonempty interior](hyp:hOmega) and a Schwartz profile
[has compact support](hyp:hc) [inside the open ball of radius one quarter about
zero](hyp:hs), then [there is a positive L such that every positive spacing
ε at most L admits at least (L/2)^d times ε raised to minus d translated
dilations of the profile, with pairwise disjoint closed supports contained in
the domain](goal). -/
lemma tiled_physical_grid_family {d : ℕ} (Omega : Set (Euclid d))
    (hOmega : (interior Omega).Nonempty) (phi : SchwartzMap (Euclid d) ℝ)
    (hc : HasCompactSupport (phi : Euclid d → ℝ))
    (hs : tsupport phi ⊆ Metric.ball 0 (1/4)) :
    ∃ L : ℝ, 0 < L ∧ ∀ eps : ℝ, 0 < eps → eps ≤ L →
      ∃ N : ℕ, ∃ centers : Fin N → Euclid d, ∃ F : Fin N → SchwartzMap (Euclid d) ℝ,
        (L/2)^d*eps^(-(d : ℝ)) ≤ (N : ℝ) ∧
        (∀ k x, F k x = phi (eps⁻¹ • (x-centers k))) ∧
        (∀ k, tsupport (F k) ⊆ Omega) ∧
        Pairwise (fun k l => Disjoint (tsupport (F k)) (tsupport (F l))) := by
  classical
  obtain ⟨q, r, hr, hball⟩ := bump_placement d Omega hOmega
  let L : ℝ := r/((d : ℝ)+1)
  have hL : 0 < L := div_pos hr (by positivity)
  have hrad : ((d : ℝ)+1)*L = r := mul_div_cancel₀ _ (by positivity)
  have hbox : {x : Euclid d | ∀ j, q j ≤ x j ∧ x j ≤ q j+L} ⊆ Omega := by
    intro x hx
    have hx' := tiled_box_in_ball q L hL hx
    rw [hrad] at hx'
    exact interior_subset (hball (subset_closure hx'))
  refine ⟨L, hL, ?_⟩
  intro eps heps hepsL
  let G := ⌊L/eps⌋₊
  let I := Fin d → Fin G
  let N := Fintype.card I
  let e : Fin N ≃ I := (Fintype.equivFin I).symm
  let centers : Fin N → Euclid d := fun k => tiledGridCenter q eps (e k)
  choose F hF hsup using fun k : Fin N =>
    tiled_dilated_profile_exists phi hc (centers k) eps heps hs
  obtain ⟨hGpos, hG, hcount⟩ := tiled_grid_count d L eps heps hepsL
  refine ⟨N, centers, F, hcount, hF, ?_, ?_⟩
  · intro k
    exact (hsup k).trans ((tiled_grid_ball_in_box q eps L heps hG (e k)).trans hbox)
  · intro k l hkl
    apply (Metric.ball_disjoint_ball ?_).mono (hsup k) (hsup l)
    have hsep := tiled_grid_separation q eps heps (e k) (e l) (fun h => hkl (e.injective h))
    dsimp only [centers]
    linarith

end
end Papers.CateLrNov22.Prior
