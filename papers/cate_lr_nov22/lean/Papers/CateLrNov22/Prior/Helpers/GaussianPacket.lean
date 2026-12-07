module

public import Papers.CateLrNov22.Prior.Helpers.GaussianPacketSpatial
public import Papers.CateLrNov22.Prior.Helpers.GaussianPolynomialCoercivity
public import Papers.CateLrNov22.Prior.Helpers.GaussianLogScale

/-!
Full actual Gaussian packet assembly for `prop:gaussian-packet` in
sections_jmlr/app_gauss_rkhs.tex:151-207.

The member is the canonical Gaussian realization of the actual tensor polynomial.
All spatial norms use the actual uniform cube measure, with MemLp established
before taking real values. Constants precede every m>=2. All dimensions,
including d=0, are retained. No coefficient-profile or RKHS-norm certificate
is assumed, and every denominator in the ratio conclusions is proved positive.
-/

@[expose] public section

namespace Papers.CateLrNov22.Prior.GaussianPacket

open MeasureTheory
open StatLean.NonparametricStatistics LegendreBounds GaussianPacketSpatial
open GaussianPolynomialCoercivity
open scoped BigOperators ENNReal

noncomputable section

variable (d : ℕ) (σ : ℝ) [hσ : Fact (0 < σ)]

/-- For [dimension $d$](hyp:d), [bandwidth $σ$](hyp:σ) with [positive bandwidth](hyp:hσ),
and [packet order $m$](hyp:m), the [canonical Gaussian RKHS packet](goal) is the Gaussian
realization of the tensor polynomial of order $m$. -/
def packetMember (m : ℕ) : GaussianH d σ :=
  polynomialMember d σ (tensorPolynomial d m)

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a point $x$ in the unit cube](hyp:x),
[the canonical RKHS packet evaluated at $x$ equals the raw weighted tensor packet at $x$](goal). -/
theorem packetMember_apply (m : ℕ) (x : Cube d) :
    packetMember d σ m x = rawPacket d σ m x := by
  rw [packetMember, polynomialMember_apply, rawPacket_eq_weightedEval]

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a point $x$ in the unit cube](hyp:x),
[the canonical Gaussian packet is nonnegative at $x$](goal). -/
theorem packetMember_nonneg (m : ℕ) (x : Cube d) : 0 ≤ packetMember d σ m x := by
  rw [packetMember_apply]
  exact rawPacket_nonneg d σ m x

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a nonnegative extended-real exponent $p$](hyp:p),
[the canonical Gaussian packet belongs to $L^p$ under the uniform cube measure](goal). -/
theorem packet_memLp (m : ℕ) (p : ℝ≥0∞) :
    MemLp (fun x : Cube d => packetMember d σ m x) p (WeightedPolynomial.cubeMeasure d) := by
  simpa only [packetMember_apply] using rawPacket_memLp d σ m p

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a nonnegative extended-real exponent $p$](hyp:p),
[the packet's extended $L^p$ norm under the uniform cube measure is finite](goal). -/
-- keep: Public RKHS/spectral interface retained for standalone checks and reuse.
theorem packet_eLpNorm_ne_top (m : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x : Cube d => packetMember d σ m x) p (WeightedPolynomial.cubeMeasure d) ≠ ∞ :=
  (packet_memLp d σ m p).eLpNorm_ne_top

/-- For [dimension $d$](hyp:d), [bandwidth $σ$](hyp:σ) with [positive bandwidth](hyp:hσ),
[packet order $m$](hyp:m), and [a nonnegative extended-real exponent $p$](hyp:p),
the [real-valued packet norm](goal) is the real value of its extended $L^p$ norm under
the uniform cube measure, including the essential supremum when $p$ is infinite. -/
def packetNorm (m : ℕ) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm (fun x : Cube d => packetMember d σ m x) p (WeightedPolynomial.cubeMeasure d)).toReal

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a nonnegative extended-real exponent $p$](hyp:p),
[the packet norm equals the real value of the raw packet's extended $L^p$ norm under
the uniform cube measure](goal). -/
theorem packetNorm_eq_raw (m : ℕ) (p : ℝ≥0∞) :
    packetNorm d σ m p =
      (eLpNorm (rawPacket d σ m) p (WeightedPolynomial.cubeMeasure d)).toReal := by
  simp only [packetNorm, packetMember_apply]

/-- In dimension $d$, for positive bandwidth $σ$,
[packet order $m$](hyp:m), and [a nonnegative extended-real exponent $p$](hyp:p),
[the real-valued packet norm is nonnegative](goal). -/
theorem packetNorm_nonneg (m : ℕ) (p : ℝ≥0∞) : 0 ≤ packetNorm d σ m p :=
  ENNReal.toReal_nonneg

/-- In dimension $d$, for positive bandwidth $σ$
and [packet order $m$](hyp:m) with [$m ≥ 2$](hyp:hm),
[the squared RKHS norm of the packet is at most
$7^{4dm}\max(1,σ)^{4dm}(2m)^{2dm}$](goal). -/
theorem packetMember_norm_sq_le (m : ℕ) (hm : 2 ≤ m) :
    ‖packetMember d σ m‖ ^ 2 ≤
      (7 : ℝ) ^ (4 * d * m) * (max 1 σ) ^ (4 * d * m) *
        (2 * (m : ℝ)) ^ (2 * d * m) := by
  have hreal := polynomialMember_norm_sq_le_degree d σ (tensorPolynomial d m) (2 * (m - 1))
    (tensorPolynomial_support_degree d m)
  have hcoef := tensorPolynomial_coeff_sum_le d m hm
  have hcoefs := pow_le_pow_left₀
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hcoef 2
  have h7exp : (2 * d * (m - 1)) * 2 ≤ 4 * d * m := by
    nlinarith [Nat.mul_le_mul_left (4 * d) (Nat.sub_le m 1)]
  have hBexp : 2 * d * (2 * (m - 1)) ≤ 4 * d * m := by
    nlinarith [Nat.mul_le_mul_left (4 * d) (Nat.sub_le m 1)]
  have h7 : (∑ α ∈ (tensorPolynomial d m).support, |(tensorPolynomial d m).coeff α|) ^ 2 ≤
      (7 : ℝ) ^ (4 * d * m) := by
    apply hcoefs.trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) h7exp
  have hB : (max 1 σ) ^ (2 * d * (2 * (m - 1))) ≤ (max 1 σ) ^ (4 * d * m) :=
    pow_le_pow_right₀ (le_max_left _ _) hBexp
  have hfacNat : (2 * (m - 1)).factorial ≤ (2 * m) ^ (2 * m) :=
    (Nat.factorial_le (Nat.mul_le_mul_left 2 (Nat.sub_le m 1))).trans
      (Nat.factorial_le_pow (2 * m))
  have hfacReal : ((2 * (m - 1)).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ (2 * m) := by
    exact_mod_cast hfacNat
  have hfac : ((2 * (m - 1)).factorial : ℝ) ^ d ≤ (2 * (m : ℝ)) ^ (2 * d * m) := by
    calc
      _ ≤ ((2 * (m : ℝ)) ^ (2 * m)) ^ d :=
        pow_le_pow_left₀ (by positivity) hfacReal d
      _ = _ := by rw [← pow_mul]; congr 1; ring
  change ‖polynomialMember d σ (tensorPolynomial d m)‖ ^ 2 ≤ _
  apply hreal.trans
  exact mul_le_mul
    (mul_le_mul h7 hB (by positivity) (by positivity)) hfac (by positivity) (by positivity)

/-- For [dimension $d$](hyp:d) and [bandwidth $σ$](hyp:σ), the [RKHS growth constant](goal)
is $1 + 2d(\log 7 + \log\max(1,σ) + 1)$. -/
def rkhsConstant : ℝ := 1 + 2 * (d : ℝ) * (Real.log 7 + Real.log (max 1 σ) + 1)

omit hσ in
/-- For dimension $d$ and any real bandwidth $σ$,
[the RKHS growth constant is strictly positive](goal), including when the dimension is zero. -/
theorem rkhsConstant_pos : 0 < rkhsConstant d σ := by
  have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ Real.log (max 1 σ) := Real.log_nonneg (le_max_left _ _)
  unfold rkhsConstant
  positivity

omit hσ in
/-- For [a natural number $m$](hyp:m) with [$m ≥ 2$](hyp:hm),
[$\log(2m) ≤ 2\log(e+m)$](goal). -/
theorem log_two_mul_le (m : ℕ) (hm : 2 ≤ m) :
    Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (Real.exp 1 + (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hL := GaussianLogScale.one_le_log_input (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogm : Real.log (m : ℝ) ≤ Real.log (Real.exp 1 + (m : ℝ)) :=
    Real.log_le_log hmpos (by linarith [Real.exp_pos 1])
  rw [Real.log_mul (by norm_num) hmpos.ne']
  linarith

omit hσ in
/-- For dimension $d$, any real bandwidth $σ$, and
[a natural number $m$](hyp:m) with [$m ≥ 2$](hyp:hm),
[$7^{4dm}\max(1,σ)^{4dm}(2m)^{2dm}$ is at most $\exp(2Cm\log(e+m))$,
where $C$ is the RKHS growth constant for $d$ and $σ$](goal). -/
theorem coefficient_envelope_le_exp (m : ℕ) (hm : 2 ≤ m) :
    (7 : ℝ) ^ (4 * d * m) * (max 1 σ) ^ (4 * d * m) *
        (2 * (m : ℝ)) ^ (2 * d * m) ≤
      Real.exp (2 * rkhsConstant d σ * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hBpos : 0 < max 1 σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let L : ℝ := Real.log (Real.exp 1 + (m : ℝ))
  have hL : 1 ≤ L := GaussianLogScale.one_le_log_input hmpos.le
  have h7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ Real.log (max 1 σ) := Real.log_nonneg (le_max_left _ _)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  have h7L := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 4 * (d : ℝ) * (m : ℝ) * Real.log 7 by positivity)
  have hBL := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 4 * (d : ℝ) * (m : ℝ) * Real.log (max 1 σ) by positivity)
  have hmL := mul_le_mul_of_nonneg_left (log_two_mul_le m hm)
    (show 0 ≤ 2 * (d : ℝ) * (m : ℝ) by positivity)
  have hML : 0 ≤ (m : ℝ) * L := mul_nonneg hmpos.le (by linarith)
  change _ ≤ 2 * rkhsConstant d σ * (m : ℝ) * L
  unfold rkhsConstant
  dsimp only [L] at hL h7L hBL hML ⊢
  nlinarith

/-- In dimension $d$, for positive bandwidth $σ$
and [packet order $m$](hyp:m) with [$m ≥ 2$](hyp:hm),
[the packet's RKHS norm is at most $\exp(Cm\log(e+m))$, where $C$ is the RKHS growth
constant for $d$ and $σ$](goal). -/
theorem packetMember_norm_le_exp (m : ℕ) (hm : 2 ≤ m) :
    ‖packetMember d σ m‖ ≤
      Real.exp (rkhsConstant d σ * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  have h := (packetMember_norm_sq_le d σ m hm).trans (coefficient_envelope_le_exp d σ m hm)
  have he : Real.exp (2 * rkhsConstant d σ * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) =
      Real.exp (rkhsConstant d σ * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rwa [he] at h

/-- In dimension $d$, for positive bandwidth $σ$,
[there are positive constants $a$ and $b$ such that, for every packet order $m ≥ 2$,
the $L^1$ norm lies between $a/m^{2d}$ and $b/m^{2d}$, the $L^2$ norm lies between
$\sqrt a/m^d$ and $\sqrt b/m^d$, and the essential supremum lies between the Gaussian
weight's lower bound on the cube and one](goal). -/
theorem packet_spatial_scales :
    ∃ a > 0, ∃ b > 0, ∀ m : ℕ, 2 ≤ m →
      a / (m : ℝ) ^ (2 * d) ≤ packetNorm d σ m 1 ∧
      packetNorm d σ m 1 ≤ b / (m : ℝ) ^ (2 * d) ∧
      Real.sqrt a / (m : ℝ) ^ d ≤ packetNorm d σ m 2 ∧
      packetNorm d σ m 2 ≤ Real.sqrt b / (m : ℝ) ^ d ∧
      weightLower d σ ≤ packetNorm d σ m ∞ ∧ packetNorm d σ m ∞ ≤ 1 := by
  simpa only [packetNorm_eq_raw] using spatial_norm_scales d σ hσ.out

/-- In dimension $d$, for positive bandwidth $σ$
and [packet order $m$](hyp:m) with [$m ≥ 2$](hyp:hm),
[the packet's $L^1$ norm is strictly positive](goal). -/
theorem packetNorm_one_pos (m : ℕ) (hm : 2 ≤ m) : 0 < packetNorm d σ m 1 := by
  obtain ⟨a, ha, b, hb, h⟩ := packet_spatial_scales d σ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (div_pos ha (pow_pos hmpos _)).trans_le (h m hm).1

omit hσ in
/-- Suppose [$a$ is positive](hyp:ha), [$b$ is positive](hyp:hb), and [$t$ is positive](hyp:ht),
with [$u ≥ a/t^2$](hyp:hu0), [$u ≤ b/t^2$](hyp:hu1), [$v ≥ \sqrt a/t$](hyp:hv0),
[$v ≤ \sqrt b/t$](hyp:hv1), and [$w ≤ 1$](hyp:hw).
Then [$u$ is positive, $(\sqrt a/b)t ≤ v/u ≤ (\sqrt b/a)t$, and $w/u ≤ t^2/a$](goal). -/
theorem ratio_bounds {a b t u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hu0 : a / t ^ 2 ≤ u) (hu1 : u ≤ b / t ^ 2)
    (hv0 : Real.sqrt a / t ≤ v) (hv1 : v ≤ Real.sqrt b / t) (hw : w ≤ 1) :
    0 < u ∧ (Real.sqrt a / b) * t ≤ v / u ∧
      v / u ≤ (Real.sqrt b / a) * t ∧ w / u ≤ (1 / a) * t ^ 2 := by
  have hu : 0 < u := (div_pos ha (sq_pos_of_pos ht)).trans_le hu0
  refine ⟨hu, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hu).mpr
    calc
      (Real.sqrt a / b * t) * u ≤ (Real.sqrt a / b * t) * (b / t ^ 2) :=
        mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = Real.sqrt a / t := by field_simp [hb.ne', ht.ne']
      _ ≤ v := hv0
  · apply (div_le_iff₀ hu).mpr
    calc
      v ≤ Real.sqrt b / t := hv1
      _ = (Real.sqrt b / a * t) * (a / t ^ 2) := by field_simp [ha.ne', ht.ne']
      _ ≤ (Real.sqrt b / a * t) * u := mul_le_mul_of_nonneg_left hu0 (by positivity)
  · apply (div_le_iff₀ hu).mpr
    calc
      w ≤ 1 := hw
      _ = (1 / a * t ^ 2) * (a / t ^ 2) := by field_simp [ha.ne', ht.ne']
      _ ≤ (1 / a * t ^ 2) * u := mul_le_mul_of_nonneg_left hu0 (by positivity)

/-- In dimension $d$, for positive bandwidth $σ$,
[there are positive constants $a$, $b$, $c_\infty$, and $C$, independent of packet order,
such that every packet of order $m ≥ 2$ is nonnegative everywhere and belongs to every
$L^p$ space under the uniform cube measure; its $L^1$ norm lies between $a/m^{2d}$ and
$b/m^{2d}$, its $L^2$ norm lies between $\sqrt a/m^d$ and $\sqrt b/m^d$, its essential
supremum lies between $c_\infty$ and one, and its RKHS norm is at most
$\exp(Cm\log(e+m))$; moreover, its $L^1$ norm is positive, its $L^2$-to-$L^1$ norm
ratio lies between $(\sqrt a/b)m^d$ and $(\sqrt b/a)m^d$, and its essential-supremum-to-$L^1$
norm ratio is at most $m^{2d}/a$](goal). -/
theorem gaussian_packet :
    ∃ a > 0, ∃ b > 0, ∃ cInf > 0, ∃ C > 0, ∀ m : ℕ, 2 ≤ m →
      (∀ x : Cube d, 0 ≤ packetMember d σ m x) ∧
      (∀ p : ℝ≥0∞, MemLp (fun x : Cube d => packetMember d σ m x) p
        (WeightedPolynomial.cubeMeasure d)) ∧
      a / (m : ℝ) ^ (2 * d) ≤ packetNorm d σ m 1 ∧
      packetNorm d σ m 1 ≤ b / (m : ℝ) ^ (2 * d) ∧
      Real.sqrt a / (m : ℝ) ^ d ≤ packetNorm d σ m 2 ∧
      packetNorm d σ m 2 ≤ Real.sqrt b / (m : ℝ) ^ d ∧
      cInf ≤ packetNorm d σ m ∞ ∧ packetNorm d σ m ∞ ≤ 1 ∧
      ‖packetMember d σ m‖ ≤ Real.exp (C * (m : ℝ) * Real.log (Real.exp 1 + (m : ℝ))) ∧
      0 < packetNorm d σ m 1 ∧
      (Real.sqrt a / b) * (m : ℝ) ^ d ≤ packetNorm d σ m 2 / packetNorm d σ m 1 ∧
      packetNorm d σ m 2 / packetNorm d σ m 1 ≤ (Real.sqrt b / a) * (m : ℝ) ^ d ∧
      packetNorm d σ m ∞ / packetNorm d σ m 1 ≤ (1 / a) * (m : ℝ) ^ (2 * d) := by
  obtain ⟨a, ha, b, hb, hs⟩ := packet_spatial_scales d σ
  refine ⟨a, ha, b, hb, weightLower d σ, weightLower_pos d σ,
    rkhsConstant d σ, rkhsConstant_pos d σ, ?_⟩
  intro m hm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs m hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow : ((m : ℝ) ^ d) ^ 2 = (m : ℝ) ^ (2 * d) := by
    rw [← pow_mul]
    congr 1
    omega
  have hr := ratio_bounds ha hb (pow_pos hmpos d)
    (by simpa only [hpow] using h1) (by simpa only [hpow] using h2) h3 h4 h6
  refine ⟨packetMember_nonneg d σ m, packet_memLp d σ m,
    h1, h2, h3, h4, h5, h6, packetMember_norm_le_exp d σ m hm,
    hr.1, hr.2.1, hr.2.2.1, ?_⟩
  simpa only [hpow] using hr.2.2.2

end

end Papers.CateLrNov22.Prior.GaussianPacket
