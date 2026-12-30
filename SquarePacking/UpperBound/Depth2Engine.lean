module

public import SquarePacking.UpperBound.Depth1Oracle
public import SquarePacking.UpperBound.SingleVerticalBlock

/-!
# Depth-2 ODE-Glide and Single-Block Engines (`SquarePacking.UpperBound.Depth2Engine`)

Exports two self-contained integer-width trapezoid packers consumed by `SquarePacking.UpperBound`:
1. `packTrapezoidInt_svb_depth0`: wraps `exists_vertical_T`, `packTrapezoidSingleBlock_vert`, and
   `wallOracleLin_depth0` into an explicit algebraic waste bound in `u = (z / 2)^(1/3)` valid for
   all `0 < z ≤ 1 / 500`;
2. `packTrapezoidInt_depth2_ode`: uniform Depth-2 instantiation of `OdeCfg.packTrapezoidInt_ode`
   (`nm = 2`, `r = 4/5`, backed by `wallOracleLin_depth1`) valid across all `0 < T0 ≤ 1 / 2500`,
   `0 < z ≤ T0^2 / 9`, `T0^3 ≤ z / 10`, giving:
   `waste ≤ (23 / 10 + (31 / 10) * (z / T0^2)) * T0 * W_int + 62 / (T0 * √T0)`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-! ## Section 1: Single Vertical-Cut Block with Depth-0 Walls (`packTrapezoidInt_svb_depth0`) -/

/-- Closed-form integer-width trapezoid packer combining `exists_vertical_T`,
`packTrapezoidSingleBlock_vert`, and `wallOracleLin_depth0` for all `0 < z ≤ 1 / 500`. -/
theorem packTrapezoidInt_svb_depth0 {z χ : ℝ} (W_int : ℕ)
    (hz0 : 0 < z) (hz_le : z ≤ 1 / 500)
    (hRoom :
      let u : ℝ := (z / 2) ^ ((1 : ℝ) / 3)
      (1 / 25 : ℝ) * (W_int : ℝ) + 2 / u + 8 ≤ (W_int : ℝ))
    (hχ :
      let u : ℝ := (z / 2) ^ ((1 : ℝ) / 3)
      (105 / 100 : ℝ) * (W_int : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16 ≤ χ) :
    let u : ℝ := (z / 2) ^ ((1 : ℝ) / 3)
    ∃ P : RegionPacking (rightTrapezoid χ z (W_int : ℝ)),
      rightTrapezoidArea χ z (W_int : ℝ) - (P.card : ℝ) ≤
        ((258 / 100 : ℝ) + 10 * u) * (W_int : ℝ) * u +
          (51 / 100 : ℝ) / u ^ 2 + 4 / u + 70 * (W_int : ℝ) ^ 2 * u ^ 11 + 30 := by
  intro u
  rcases exists_vertical_T hz0 hz_le with
    ⟨v, T, hT0, hT1, hv_gt, hv_lt, hv_le9, hT_eq, hlam_eq, hq_eq, hT'_zero, hκ_eq, _⟩
  let B := mkBentCutParams hT0 hT1 hz0 (by linarith only [hz_le])
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith only [hz0]) _
  have hu_cube : u ^ 3 = z / 2 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hz0] : 0 ≤ z / 2)]
    norm_num
  have hz_eq : z = 2 * u ^ 3 := by linarith only [hu_cube]
  have hu_le : u ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    have : (1 / 10 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith only [this, hu_cube, hz_le]
  have hu2_le : u ^ 2 ≤ 1 / 100 := by nlinarith only [hu_pos, hu_le]
  have hv_pos : 0 < v := lt_trans hu_pos hv_gt
  have hv_le_u : v ≤ (102 / 100 : ℝ) * u := by
    have h1 : z ≤ (2 / 100 : ℝ) * u := by rw [hz_eq]; nlinarith only [hu_pos, hu2_le]
    linarith only [hv_lt, h1]
  have hv2_le : v ^ 2 ≤ (10404 / 10000 : ℝ) * u ^ 2 := by
    have h1 : v ^ 2 ≤ ((102 / 100 : ℝ) * u) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le_u 2
    linarith only [h1, show ((102 / 100 : ℝ) * u) ^ 2 = (10404 / 10000 : ℝ) * u ^ 2 by ring]
  have hv2_le81 : v ^ 2 ≤ 1 / 81 := by
    have h1 : v ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_le9 2
    linarith only [h1]
  have h1mv2_ge : (80 / 81 : ℝ) ≤ 1 - v ^ 2 := by linarith only [hv2_le81]
  have h1mv2_pos : 0 < 1 - v ^ 2 := by linarith only [h1mv2_ge]
  have h1pv2_le : 1 + v ^ 2 ≤ 82 / 81 := by linarith only [hv2_le81]
  have h1pv2_pos : 0 < 1 + v ^ 2 := by positivity
  -- Bounds on `T`, `B.lam`, `B.q`, `B.d`, `B.Z`, `B.c0`
  have hT_ge : 2 * u ≤ T := by
    rw [hT_eq, le_div_iff₀ h1mv2_pos]; nlinarith only [hv_gt, hv_pos, sq_nonneg v, hu_pos]
  have hT_le : T ≤ (207 / 100 : ℝ) * u := by
    rw [hT_eq, div_le_iff₀ h1mv2_pos]; nlinarith only [hv_le_u, h1mv2_ge, hu_pos]
  have hT_le_c : T ≤ 207 / 1000 := by linarith only [hT_le, hu_le]
  have hlam_ge1 : 1 ≤ B.lam := by rw [hlam_eq, one_le_div h1mv2_pos]; nlinarith only [sq_nonneg v]
  have hlam_le : B.lam ≤ 1 + (212 / 100 : ℝ) * u ^ 2 := by
    rw [hlam_eq, div_le_iff₀ h1mv2_pos]
    have h2 : 2 * v ^ 2 ≤ (212 / 100 : ℝ) * u ^ 2 * (80 / 81 : ℝ) := by
      nlinarith only [hv2_le, sq_nonneg u]
    nlinarith only [h2, h1mv2_ge, sq_nonneg u, sq_nonneg v]
  have hq_ge : (1975 / 1000 : ℝ) * u ^ 2 ≤ B.q := by
    rw [hq_eq, le_div_iff₀ h1pv2_pos]
    have hu2v2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu_pos.le hv_gt.le 2
    nlinarith only [hu2v2, h1pv2_le, sq_nonneg u]
  have hq_pos : 0 < B.q := by linarith only [hq_ge, sq_pos_of_pos hu_pos]
  have hq_le : B.q ≤ (209 / 100 : ℝ) * u ^ 2 := by
    rw [hq_eq, div_le_iff₀ h1pv2_pos]; nlinarith only [hv2_le, sq_nonneg v, sq_nonneg u]
  have hq_inv_51 : 1 / B.q ≤ (507 / 1000 : ℝ) / u ^ 2 := by
    rw [div_le_div_iff₀ hq_pos (sq_pos_of_pos hu_pos)]
    nlinarith only [hq_ge, sq_nonneg u]
  have hd_ge1 : 1 ≤ B.d := by change 1 ≤ 1 + z * T; nlinarith only [hz0, hT0]
  have hd_pos : 0 < B.d := by linarith only [hd_ge1]
  have hd_le : B.d ≤ 10005 / 10000 := by
    change 1 + z * T ≤ 10005 / 10000; nlinarith only [hz0, hz_le, hT_le_c]
  have hZ_pos : 0 < B.Z := by change 0 < B.q * B.d / (z * B.lam); positivity
  have hZ_inv_sharp : 1 / B.Z ≤ (1 + (35 / 10 : ℝ) * u ^ 2) * u := by
    change 1 / (B.q * B.d / (z * B.lam)) ≤ _
    rw [one_div_div, div_le_iff₀ (mul_pos hq_pos hd_pos)]
    have hzl : z * B.lam = 2 * u ^ 3 * B.lam := congrArg (· * B.lam) hz_eq
    have hden_pos : 0 < 1 + (105 / 100 : ℝ) * u ^ 2 := by positivity
    have hq_d : 2 * u ^ 2 / (1 + (105 / 100 : ℝ) * u ^ 2) ≤ B.q * B.d := by
      have hq1 : 2 * u ^ 2 / (1 + (105 / 100 : ℝ) * u ^ 2) ≤ B.q := by
        rw [hq_eq, div_le_div_iff₀ hden_pos h1pv2_pos]
        have hu2v2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu_pos.le hv_gt.le 2
        have hv2_105 : v ^ 2 ≤ (105 / 100 : ℝ) * u ^ 2 := by nlinarith only [hv2_le, sq_nonneg u]
        nlinarith only [hu2v2, hv2_105, sq_nonneg u]
      exact hq1.trans (le_mul_of_one_le_right hq_pos.le hd_ge1)
    have h1 : 2 * u ^ 3 * B.lam ≤ 2 * u ^ 3 * (1 + (212 / 100 : ℝ) * u ^ 2) :=
      mul_le_mul_of_nonneg_left hlam_le (by positivity)
    have h2 : 2 * u ^ 3 * (1 + (212 / 100 : ℝ) * u ^ 2) ≤
        (1 + (35 / 10 : ℝ) * u ^ 2) * u * (2 * u ^ 2 / (1 + (105 / 100 : ℝ) * u ^ 2)) := by
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      have hc : (1 + (212 / 100 : ℝ) * u ^ 2) * (1 + (105 / 100 : ℝ) * u ^ 2) ≤ 1 + (35 / 10 : ℝ) * u ^ 2 := by
        nlinarith only [hu2_le, sq_nonneg u]
      have h3' := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * u ^ 3)
      linarith only [h3',
        show (1 + (35 / 10 : ℝ) * u ^ 2) * u * (2 * u ^ 2) = 2 * u ^ 3 * (1 + (35 / 10 : ℝ) * u ^ 2) by ring,
        show 2 * u ^ 3 * (1 + (212 / 100 : ℝ) * u ^ 2) * (1 + (105 / 100 : ℝ) * u ^ 2) =
          2 * u ^ 3 * ((1 + (212 / 100 : ℝ) * u ^ 2) * (1 + (105 / 100 : ℝ) * u ^ 2)) by ring]
    have h3 : (1 + (35 / 10 : ℝ) * u ^ 2) * u * (2 * u ^ 2 / (1 + (105 / 100 : ℝ) * u ^ 2)) ≤
        (1 + (35 / 10 : ℝ) * u ^ 2) * u * (B.q * B.d) :=
      mul_le_mul_of_nonneg_left hq_d (by positivity)
    linarith only [hzl, h1, h2, h3]
  have hZ_inv_le : 1 / B.Z ≤ (1042 / 1000 : ℝ) * u := by
    nlinarith only [hZ_inv_sharp, hu2_le, hu_pos]
  have hc0_le : B.c0 ≤ (436 / 100 : ℝ) * u := by
    change T + (B.lam - 1) + B.κ ≤ (436 / 100 : ℝ) * u
    rw [hκ_eq]; nlinarith only [hT_le, hlam_le, hu_pos, hu_le]
  have hc0_le_c : B.c0 ≤ 436 / 1000 := by linarith only [hc0_le, hu_le]
  have hW_nn : 0 ≤ (W_int : ℝ) := Nat.cast_nonneg _
  -- Check `hRoom` and `hχ_ge` of `packTrapezoidSingleBlock_vert`
  let M_hi : ℝ := (W_int : ℝ) / B.Z + 1 / B.q + 7
  have hWZ_sharp : (W_int : ℝ) / B.Z ≤ (1 + (35 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hZ_inv_sharp hW_nn).trans_eq (by ring)
  have hWZ_le : (W_int : ℝ) / B.Z ≤ (1042 / 1000 : ℝ) * (W_int : ℝ) * u := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hZ_inv_le hW_nn).trans_eq (by ring)
  have hMhi_le : M_hi ≤ (1042 / 1000 : ℝ) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 7 := by
    dsimp only [M_hi]; linarith only [hWZ_le, hq_inv_51]
  have hTMhi_le : T * M_hi ≤ (216 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 + (105 / 100 : ℝ) / u + 15 * u := by
    have h1 : T * M_hi ≤ ((207 / 100 : ℝ) * u) * ((1042 / 1000 : ℝ) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 7) :=
      mul_le_mul hT_le hMhi_le (by dsimp only [M_hi]; positivity) (by positivity)
    have heq : ((207 / 100 : ℝ) * u) * ((1042 / 1000 : ℝ) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 7) =
        (207 / 100 : ℝ) * (1042 / 1000 : ℝ) * (W_int : ℝ) * u ^ 2 +
        (207 / 100 : ℝ) * (507 / 1000 : ℝ) / u + (207 / 100 : ℝ) * 7 * u := by
      field_simp [hu_pos.ne']
    rw [heq] at h1
    have h2 : (207 / 100 : ℝ) * (507 / 1000 : ℝ) / u ≤ (105 / 100 : ℝ) / u :=
      div_le_div_of_nonneg_right (by norm_num) hu_pos.le
    nlinarith only [h1, h2, hW_nn, sq_nonneg u, hu_pos]
  have hRoom_vert : 2 * 0 + T * M_hi + B.c0 + 5 ≤ (W_int : ℝ) := by
    have h1 : (216 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 ≤ (1 / 25 : ℝ) * (W_int : ℝ) := by nlinarith only [hu2_le, hW_nn]
    have h2 : (105 / 100 : ℝ) / u ≤ 2 / u := div_le_div_of_nonneg_right (by norm_num) hu_pos.le
    have h3 : 15 * u + B.c0 + 5 ≤ 8 := by linarith only [hc0_le_c, hu_le]
    linarith only [hTMhi_le, h1, h2, h3, hRoom]
  have hχ_vert : (M_hi + 4) * B.d + z * (0 + 2) + 4 ≤ χ := by
    have h1 : (M_hi + 4) * B.d ≤ ((1042 / 1000 : ℝ) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 11) * (10005 / 10000 : ℝ) :=
      mul_le_mul (by linarith only [hMhi_le]) hd_le hd_pos.le (by positivity)
    have h2 : (507 / 1000 : ℝ) * (10005 / 10000 : ℝ) / u ^ 2 ≤ (52 / 100 : ℝ) / u ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg u)
    have h3 : ((1042 / 1000 : ℝ) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 11) * (10005 / 10000 : ℝ) =
        (1042 / 1000 : ℝ) * (10005 / 10000 : ℝ) * (W_int : ℝ) * u +
        (507 / 1000 : ℝ) * (10005 / 10000 : ℝ) / u ^ 2 + 11 * (10005 / 10000 : ℝ) := by ring
    have h4 : (1042 / 1000 : ℝ) * (10005 / 10000 : ℝ) * (W_int : ℝ) * u ≤ (105 / 100 : ℝ) * (W_int : ℝ) * u := by
      nlinarith only [hW_nn, hu_pos]
    linarith only [h1, h2, h3, h4, hz_le, hχ]
  -- Invoke `packTrapezoidSingleBlock_vert` with `wallOracleLin_depth0`
  have hO0 : WallOracleLin T T 0 (1 / 2 + T) (1 + 1 / (8 * T)) :=
    wallOracleLin_depth0 hT0 (by linarith only [hT1])
  rcases packTrapezoidSingleBlock_vert W_int hT0 hT1 hz0 (by linarith only [hz_le]) hT'_zero
    le_rfl (by positivity) (by positivity) hO0 hRoom_vert hχ_vert with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  -- Bound each term of the SVB waste formula in terms of `(W_int, u)`
  let buf : ℝ := 2 * 0 + T * M_hi + B.c0 + 5
  let Hr_hi : ℝ := 1 / B.q + buf / B.Z + 10
  let wLc : ℝ := 0 + 2
  let wRc : ℝ := 0 + 2 + B.c0 + T * Hr_hi
  have hbuf_le : buf ≤ (216 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 + (105 / 100 : ℝ) / u + 7 := by
    dsimp only [buf]; linarith only [hTMhi_le, hc0_le_c, hu_le]
  have hHr_le : Hr_hi ≤ (226 / 100 : ℝ) * (W_int : ℝ) * u ^ 3 + (507 / 1000 : ℝ) / u ^ 2 + 12 := by
    dsimp only [Hr_hi]
    have hbuf_nn : 0 ≤ buf := by
      dsimp only [buf]
      have hM_nn : 0 ≤ M_hi := by dsimp only [M_hi]; positivity
      change 0 ≤ 2 * 0 + T * M_hi + (T + (B.lam - 1) + B.κ) + 5
      rw [hκ_eq]; nlinarith only [hT0, hM_nn, hlam_ge1]
    have h1 : buf / B.Z ≤ ((216 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 + (105 / 100 : ℝ) / u + 7) * ((1042 / 1000 : ℝ) * u) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul hbuf_le hZ_inv_le (by positivity) (by positivity)
    have heq : ((216 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 + (105 / 100 : ℝ) / u + 7) * ((1042 / 1000 : ℝ) * u) =
        (216 / 100 : ℝ) * (1042 / 1000 : ℝ) * (W_int : ℝ) * u ^ 3 +
        (105 / 100 : ℝ) * (1042 / 1000 : ℝ) + 7 * (1042 / 1000 : ℝ) * u := by
      field_simp [hu_pos.ne']
    rw [heq] at h1
    nlinarith only [h1, hq_inv_51, hW_nn, pow_pos hu_pos 3, hu_le]
  have hwRc_le : wRc ≤ (468 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 + (105 / 100 : ℝ) / u + 5 := by
    dsimp only [wRc]
    have hHr_nn : 0 ≤ Hr_hi := by
      dsimp only [Hr_hi, buf]
      have hM_nn : 0 ≤ M_hi := by dsimp only [M_hi]; positivity
      have hc0_nn : 0 ≤ B.c0 := by change 0 ≤ T + (B.lam - 1) + B.κ; rw [hκ_eq]; linarith only [hT0, hlam_ge1]
      positivity
    have h1 : T * Hr_hi ≤ ((207 / 100 : ℝ) * u) * ((226 / 100 : ℝ) * (W_int : ℝ) * u ^ 3 + (507 / 1000 : ℝ) / u ^ 2 + 12) :=
      mul_le_mul hT_le hHr_le hHr_nn (by positivity)
    have heq : ((207 / 100 : ℝ) * u) * ((226 / 100 : ℝ) * (W_int : ℝ) * u ^ 3 + (507 / 1000 : ℝ) / u ^ 2 + 12) =
        (207 / 100 : ℝ) * (226 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 +
        (207 / 100 : ℝ) * (507 / 1000 : ℝ) / u + (207 / 100 : ℝ) * 12 * u := by
      field_simp [hu_pos.ne']
    rw [heq] at h1
    have h2 : (207 / 100 : ℝ) * (507 / 1000 : ℝ) / u ≤ (105 / 100 : ℝ) / u :=
      div_le_div_of_nonneg_right (by norm_num) hu_pos.le
    nlinarith only [h1, h2, hc0_le_c, hu_le, hW_nn, pow_pos hu_pos 4]
  -- Term 1: `W_int * (B.lam * (B.w + B.q * B.d + z) / B.d)`
  have ht1 : (W_int : ℝ) * (B.lam * (B.w + B.q * B.d + z) / B.d) ≤
      ((207 / 100 : ℝ) + (235 / 100 : ℝ) * u) * (W_int : ℝ) * u := by
    have hlam_pos : 0 < B.lam := by linarith only [hlam_ge1]
    have hlam_c : B.lam ≤ 1022 / 1000 := by nlinarith only [hlam_le, hu2_le]
    have hlamw : B.lam * B.w ≤ T := by
      change B.lam * max (T / B.lam - z / B.lam) 0 ≤ T
      rw [mul_max_of_nonneg _ _ hlam_pos.le]
      refine max_le ?_ (by rw [mul_zero]; exact hT0.le)
      have heq : B.lam * (T / B.lam - z / B.lam) = T - z := by field_simp [hlam_pos.ne']
      linarith only [heq, hz0]
    have hlamz : B.lam * z ≤ (21 / 100 : ℝ) * u ^ 2 := by
      have hz_u2 : z ≤ (2 / 10 : ℝ) * u ^ 2 := by rw [hz_eq]; nlinarith only [hu_pos, hu_le, sq_nonneg u]
      have h1 := mul_le_mul hlam_c hz_u2 hz0.le (by norm_num)
      nlinarith only [h1, sq_nonneg u]
    have hlamq : B.lam * B.q ≤ (214 / 100 : ℝ) * u ^ 2 := by
      have h1 := mul_le_mul hlam_c hq_le hq_pos.le (by norm_num)
      nlinarith only [h1, sq_nonneg u]
    have hdiv : B.lam * (B.w + B.q * B.d + z) / B.d ≤ ((207 / 100 : ℝ) + (235 / 100 : ℝ) * u) * u := by
      have heq : B.lam * (B.w + B.q * B.d + z) / B.d = (B.lam * B.w + B.lam * z) / B.d + B.lam * B.q := by
        field_simp [hd_pos.ne']; ring
      rw [heq]
      have hw_nn : 0 ≤ B.w := le_max_right _ _
      have h1 : (B.lam * B.w + B.lam * z) / B.d ≤ B.lam * B.w + B.lam * z :=
        div_le_self (by positivity) hd_ge1
      nlinarith only [h1, hlamw, hT_le, hlamz, hlamq, hu_pos, sq_nonneg u]
    have h2 := mul_le_mul_of_nonneg_left hdiv hW_nn
    linarith only [h2, show (W_int : ℝ) * (((207 / 100 : ℝ) + (235 / 100 : ℝ) * u) * u) =
      ((207 / 100 : ℝ) + (235 / 100 : ℝ) * u) * (W_int : ℝ) * u by ring]
  -- Term 2: `(W_int / B.Z) * B.c0`
  have ht2 : (W_int : ℝ) / B.Z * B.c0 ≤ (455 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 := by
    have h1 := mul_le_mul hWZ_le hc0_le (by change 0 ≤ T + (B.lam - 1) + B.κ; rw [hκ_eq]; linarith only [hT0, hlam_ge1]) (by positivity)
    nlinarith only [h1, hW_nn, sq_nonneg u]
  -- Term 3: `(1 / 2 + T) * (M_hi + Hr_hi)`
  have ht3 : (1 / 2 + T) * (M_hi + Hr_hi) ≤
      (1 / 2 + (25 / 10 : ℝ) * u) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + (210 / 100 : ℝ) / u + 135 / 10 := by
    have hsum : M_hi + Hr_hi ≤ (1 + (58 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u + (1014 / 1000 : ℝ) / u ^ 2 + 19 := by
      have hM : M_hi ≤ (1 + (35 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u + (507 / 1000 : ℝ) / u ^ 2 + 7 := by
        dsimp only [M_hi]; linarith only [hWZ_sharp, hq_inv_51]
      have hdiff : (1 + (58 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u -
          ((1 + (35 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u + (226 / 100 : ℝ) * (W_int : ℝ) * u ^ 3) =
          (4 / 100 : ℝ) * (W_int : ℝ) * u ^ 3 := by ring
      have hnn : 0 ≤ (4 / 100 : ℝ) * (W_int : ℝ) * u ^ 3 := by positivity
      linarith only [hM, hHr_le, hdiff, hnn,
        show (507 / 1000 : ℝ) / u ^ 2 + (507 / 1000 : ℝ) / u ^ 2 = (1014 / 1000 : ℝ) / u ^ 2 by ring]
    have hsum_nn : 0 ≤ M_hi + Hr_hi := by
      dsimp only [M_hi, Hr_hi, buf]
      have hc0_nn : 0 ≤ B.c0 := by change 0 ≤ T + (B.lam - 1) + B.κ; rw [hκ_eq]; linarith only [hT0, hlam_ge1]
      positivity
    have h1 := mul_le_mul (by linarith only [hT_le] : 1 / 2 + T ≤ 1 / 2 + (207 / 100 : ℝ) * u) hsum hsum_nn (by positivity)
    have heq : (1 / 2 + (207 / 100 : ℝ) * u) * ((1 + (58 / 10 : ℝ) * u ^ 2) * (W_int : ℝ) * u + (1014 / 1000 : ℝ) / u ^ 2 + 19) =
        ((1 / 2 + (207 / 100 : ℝ) * u) * (1 + (58 / 10 : ℝ) * u ^ 2)) * (W_int : ℝ) * u +
        (507 / 1000 : ℝ) / u ^ 2 + ((207 / 100 : ℝ) * (1014 / 1000 : ℝ)) / u + (1 / 2 + (207 / 100 : ℝ) * u) * 19 := by
      field_simp [hu_pos.ne']; ring
    rw [heq] at h1
    have hW_c : (1 / 2 + (207 / 100 : ℝ) * u) * (1 + (58 / 10 : ℝ) * u ^ 2) ≤ 1 / 2 + (25 / 10 : ℝ) * u := by
      nlinarith only [hu_pos, hu_le, hu2_le]
    have hWu : ((1 / 2 + (207 / 100 : ℝ) * u) * (1 + (58 / 10 : ℝ) * u ^ 2)) * (W_int : ℝ) * u ≤
        (1 / 2 + (25 / 10 : ℝ) * u) * (W_int : ℝ) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW_c hW_nn) hu_pos.le
    have hu_c : (207 / 100 : ℝ) * (1014 / 1000 : ℝ) / u ≤ (210 / 100 : ℝ) / u :=
      div_le_div_of_nonneg_right (by norm_num) hu_pos.le
    have hcon : (1 / 2 + (207 / 100 : ℝ) * u) * 19 ≤ 135 / 10 := by linarith only [hu_le]
    linarith only [h1, hWu, hu_c, hcon]
  -- Term 4: `3 * T + 2 * (1 + 1 / (8 * T)) + wLc * (1 + z * wLc)`
  have ht4 : 3 * T + 2 * (1 + 1 / (8 * T)) + wLc * (1 + z * wLc) ≤ (1 / 8 : ℝ) / u + 5 := by
    have hinv : 2 * (1 / (8 * T)) ≤ (1 / 8 : ℝ) / u := by
      rw [show 2 * (1 / (8 * T)) = (1 / 4 : ℝ) / T by ring, div_le_div_iff₀ hT0 hu_pos]
      linarith only [hT_ge]
    dsimp only [wLc]; nlinarith only [hT_le_c, hinv, hz_le]
  -- Term 5: `wRc * (B.d + (1 / 2) * z * wRc)`
  have ht5 : wRc * (B.d + (1 / 2 : ℝ) * z * wRc) ≤
      (469 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 + (106 / 100 : ℝ) / u + 70 * (W_int : ℝ) ^ 2 * u ^ 11 + 6 := by
    have hwRc_nn : 0 ≤ wRc := by
      dsimp only [wRc, Hr_hi, buf]
      have hM_nn : 0 ≤ M_hi := by dsimp only [M_hi]; positivity
      have hc0_nn : 0 ≤ B.c0 := by change 0 ≤ T + (B.lam - 1) + B.κ; rw [hκ_eq]; linarith only [hT0, hlam_ge1]
      positivity
    have ha : wRc * B.d ≤ (469 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 + (106 / 100 : ℝ) / u + 51 / 10 := by
      have h1 := mul_le_mul hwRc_le hd_le hd_pos.le (by positivity)
      have heq : ((468 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 + (105 / 100 : ℝ) / u + 5) * (10005 / 10000 : ℝ) =
          (468 / 100 : ℝ) * (10005 / 10000 : ℝ) * (W_int : ℝ) * u ^ 4 +
          (105 / 100 : ℝ) * (10005 / 10000 : ℝ) / u + 5 * (10005 / 10000 : ℝ) := by ring
      rw [heq] at h1
      have h2 : (105 / 100 : ℝ) * (10005 / 10000 : ℝ) / u ≤ (106 / 100 : ℝ) / u :=
        div_le_div_of_nonneg_right (by norm_num) hu_pos.le
      nlinarith only [h1, h2, hW_nn, pow_pos hu_pos 4]
    have hb : (1 / 2 : ℝ) * z * wRc ^ 2 ≤ 70 * (W_int : ℝ) ^ 2 * u ^ 11 + 9 / 10 := by
      rw [hz_eq, show (1 / 2 : ℝ) * (2 * u ^ 3) * wRc ^ 2 = u ^ 3 * wRc ^ 2 by ring]
      have hsq1 : wRc ^ 2 ≤ ((468 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 + (105 / 100 : ℝ) / u + 5) ^ 2 :=
        pow_le_pow_left₀ hwRc_nn hwRc_le 2
      have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hsq2 := hsq1.trans (hsq3 _ _ _)
      have hmul := mul_le_mul_of_nonneg_left hsq2 (pow_nonneg hu_pos.le 3)
      have heq : u ^ 3 * (3 * (((468 / 100 : ℝ) * (W_int : ℝ) * u ^ 4) ^ 2 + ((105 / 100 : ℝ) / u) ^ 2 + 5 ^ 2)) =
          (3 * (468 / 100 : ℝ) ^ 2) * (W_int : ℝ) ^ 2 * u ^ 11 + (3 * (105 / 100 : ℝ) ^ 2) * u + 75 * u ^ 3 := by
        field_simp [hu_pos.ne']; ring
      rw [heq] at hmul
      have hu3_le : u ^ 3 ≤ 1 / 1000 := by nlinarith only [hu_pos, hu_le, hu2_le]
      nlinarith only [hmul, hu_le, hu3_le, sq_nonneg (W_int : ℝ), pow_pos hu_pos 11]
    linarith only [ha, hb, show wRc * (B.d + (1 / 2 : ℝ) * z * wRc) = wRc * B.d + (1 / 2 : ℝ) * z * wRc ^ 2 by ring]
  -- Combine all 5 terms
  have hWu4 : (469 / 100 : ℝ) * (W_int : ℝ) * u ^ 4 ≤ (1 / 20 : ℝ) * (W_int : ℝ) * u ^ 2 := by
    have h1 : u ^ 4 ≤ (1 / 100 : ℝ) * u ^ 2 := by nlinarith only [hu2_le, sq_nonneg u]
    nlinarith only [h1, hW_nn]
  have h51 : (507 / 1000 : ℝ) / u ^ 2 ≤ (51 / 100 : ℝ) / u ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg u)
  have h4u : (210 / 100 : ℝ) / u + (1 / 8 : ℝ) / u + (106 / 100 : ℝ) / u ≤ 4 / u := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hu_pos.le
  have hWu_comb : ((207 / 100 : ℝ) + (235 / 100 : ℝ) * u) * (W_int : ℝ) * u +
      (455 / 100 : ℝ) * (W_int : ℝ) * u ^ 2 +
      (1 / 2 + (25 / 10 : ℝ) * u) * (W_int : ℝ) * u +
      (1 / 20 : ℝ) * (W_int : ℝ) * u ^ 2 ≤
      ((258 / 100 : ℝ) + 10 * u) * (W_int : ℝ) * u := by
    nlinarith only [hW_nn, hu_pos, sq_nonneg u]
  show (W_int : ℝ) * (B.lam * (B.w + B.q * B.d + z) / B.d) +
    ((W_int : ℝ) / B.Z) * B.c0 + 3 * T +
    (1 / 2 + T) * (M_hi + Hr_hi) + 2 * (1 + 1 / (8 * T)) +
    wLc * (1 + z * wLc) + wRc * (B.d + (1 / 2 : ℝ) * z * wRc) ≤ _
  linarith only [ht1, ht2, ht3, ht4, ht5, hWu4, h51, h4u, hWu_comb]

/-! ## Section 2: Uniform Depth-2 ODE-Glide Engine (`packTrapezoidInt_depth2_ode`) -/

/-- Depth-2 ODE configuration (`nm = 2`, `r = 4/5`) backed by `wallOracleLin_depth1`. -/
private def d2Cfg (T0 z : ℝ) : OdeCfg :=
  { T0 := T0
    r := 4 / 5
    nm := 2
    z := z
    χ_w := 16 / ((789 / 1000 : ℝ) * T0)
    c_w := (56 / 10 : ℝ) * Real.sqrt T0
    ov_w := 11 / ((789 / 1000 : ℝ) * T0) }

private structure D2Core (T0 z : ℝ) : Prop where
  hV : (d2Cfg T0 z).Valid
  hlam_ge1 : 1 < (d2Cfg T0 z).lam0
  hlam_le : (d2Cfg T0 z).lam0 ≤ 1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2
  hqLoC_ge : 49999 / 100000 ≤ (d2Cfg T0 z).qLoC
  hd0_ge1 : 1 ≤ (d2Cfg T0 z).d0
  hd0_le : (d2Cfg T0 z).d0 ≤ 1000001 / 1000000
  hsMin_ge : 9749 / 10000 ≤ (d2Cfg T0 z).sMin
  hTend_ge : (789 / 1000 : ℝ) * T0 ≤ (d2Cfg T0 z).TendLo
  hbeta_le : (d2Cfg T0 z).betaT ≤ 1026 / 1000
  herr_le : (d2Cfg T0 z).errHi ≤ 1 / 10000
  herr_nn : 0 ≤ (d2Cfg T0 z).errHi
  hnmHi_eq : (d2Cfg T0 z).nmHi = 2 + z
  hnmHi_le : (d2Cfg T0 z).nmHi ≤ 20001 / 10000
  hPz_ge : 1999 / 1000 ≤ (d2Cfg T0 z).PzLo
  hM0_T2 : (d2Cfg T0 z).M0Hi * T0 ^ 2 ≤ 3001 / 1000
  hchi_le : (d2Cfg T0 z).chiNeed ≤ 7 / T0 ^ 2
  hwEta_le : (d2Cfg T0 z).wEtaT ≤ 10003 / 10000
  hwEta_nn : 0 ≤ (d2Cfg T0 z).wEtaT
  heRT_le : (d2Cfg T0 z).eRT ≤ 1001 / 1000
  heRT_nn : 0 ≤ (d2Cfg T0 z).eRT
  hwTerm_T2 : (d2Cfg T0 z).wTerm * T0 ^ 2 ≤ 1 / 100000
  hwWall_T15 : (d2Cfg T0 z).wWall * (T0 * Real.sqrt T0) ≤ 608 / 10
  hwCap_T : (d2Cfg T0 z).wCap * T0 ≤ 48
  hcFull_le : (d2Cfg T0 z).cFull ≤ ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (z / T0 ^ 2)) * T0

private theorem d2Cfg_core {T0 z : ℝ} (hT0_pos : 0 < T0) (hT0_le : T0 ≤ 1 / 2500)
    (hz_pos : 0 < z) (hz_le : z ≤ T0 ^ 2 / 9) (hT3_le : T0 ^ 3 ≤ z / 10) :
    D2Core T0 z := by
  let cfg : OdeCfg := d2Cfg T0 z
  have hT0_def : cfg.T0 = T0 := rfl
  have hr_def : cfg.r = 4 / 5 := rfl
  have hz_def : cfg.z = z := rfl
  have hsqT0_pos : 0 < Real.sqrt T0 := Real.sqrt_pos.mpr hT0_pos
  have hsqT0_sq : Real.sqrt T0 ^ 2 = T0 := Real.sq_sqrt hT0_pos.le
  have hsqT0_le : Real.sqrt T0 ≤ 1 / 50 := by
    calc Real.sqrt T0 ≤ Real.sqrt ((1 / 50 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hT0_le])
      _ = 1 / 50 := Real.sqrt_sq (by norm_num)
  have hT02_le : T0 ^ 2 ≤ (1 / 2500 : ℝ) ^ 2 := pow_le_pow_left₀ hT0_pos.le hT0_le 2
  have hT03_le : T0 ^ 3 ≤ (1 / 2500 : ℝ) ^ 3 := pow_le_pow_left₀ hT0_pos.le hT0_le 3
  have hz_le_c : z ≤ (1 / 2500 : ℝ) ^ 2 / 9 := by linarith only [hz_le, hT02_le]
  have hlam_ge1 : 1 < cfg.lam0 := by
    unfold OdeCfg.lam0; rw [hT0_def]
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (1 + T0 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith only [hT0_pos])
  have hlam_pos : 0 < cfg.lam0 := by linarith only [hlam_ge1]
  have hlam_le : cfg.lam0 ≤ 1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2 := by
    unfold OdeCfg.lam0; rw [hT0_def]
    have hsq : 1 + T0 ^ 2 ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2 := by nlinarith only [hT02_le]
    calc Real.sqrt (1 + T0 ^ 2) ≤ Real.sqrt ((1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2 := Real.sqrt_sq (by norm_num)
  have hqLoC_ge : (49999 / 100000 : ℝ) ≤ cfg.qLoC := by
    unfold OdeCfg.qLoC
    have h1 : (49999 / 100000 : ℝ) ≤ 1 / ((1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) * (2 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2)) := by norm_num
    refine h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    nlinarith only [hlam_ge1, hlam_le]
  have hqLoC_pos : 0 < cfg.qLoC := by linarith only [hqLoC_ge]
  have hd0_ge1 : 1 ≤ cfg.d0 := by unfold OdeCfg.d0; rw [hT0_def, hz_def]; linarith only [mul_nonneg hz_pos.le hT0_pos.le]
  have hd0_le : cfg.d0 ≤ 1000001 / 1000000 := by
    unfold OdeCfg.d0; rw [hT0_def, hz_def]; nlinarith only [hz_le, hT03_le, hT0_pos]
  have hkap_le : cfg.kap0Max ≤ (251 / 10000 : ℝ) * T0 := by
    unfold OdeCfg.kap0Max; rw [hT0_def, hz_def, div_le_iff₀ hz_pos]
    have h1 : (1 / 4 : ℝ) * T0 ^ 4 * cfg.d0 ≤ (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hd0_le (by positivity)
    have h2 : (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) = ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 := by ring
    have h3 : ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 ≤
        ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * (z / 10) :=
      mul_le_mul_of_nonneg_left hT3_le (by positivity)
    have h4 : ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * (z / 10) ≤ (251 / 10000 : ℝ) * T0 * z := by
      nlinarith only [hT0_pos, hz_pos]
    linarith only [h1, h2, h3, h4]
  have hrho_le : cfg.rhoMax ≤ 251 / 10000 := by
    unfold OdeCfg.rhoMax; rw [hT0_def, div_le_iff₀ hT0_pos]; exact hkap_le
  have hrho_nn : 0 ≤ cfg.rhoMax := by
    unfold OdeCfg.rhoMax OdeCfg.kap0Max; rw [hT0_def, hz_def]
    have : 0 ≤ cfg.d0 := by linarith only [hd0_ge1]
    positivity
  have hsMin_ge : (9749 / 10000 : ℝ) ≤ cfg.sMin := by unfold OdeCfg.sMin; linarith only [hrho_le]
  have hT1_ge : (9749 / 10000 : ℝ) * T0 ≤ cfg.T1Lo := by
    unfold OdeCfg.T1Lo; rw [hT0_def]; linarith only [hkap_le]
  have hTend_ge : (789 / 1000 : ℝ) * T0 ≤ cfg.TendLo := by
    unfold OdeCfg.TendLo OdeCfg.Tlo; rw [hr_def, hT0_def, hz_def]
    have h1 : (1 / 4 : ℝ) * ((4 / 5 : ℝ) * T0) ^ 4 * cfg.d0 / z = (256 / 625 : ℝ) * cfg.kap0Max := by
      unfold OdeCfg.kap0Max; rw [hT0_def, hz_def]; ring
    rw [h1]; linarith only [hkap_le, hT0_pos]
  have hTend_pos : 0 < cfg.TendLo := lt_of_lt_of_le (by positivity) hTend_ge
  have hbeta_le : cfg.betaT ≤ 1026 / 1000 := by
    unfold OdeCfg.betaT; rw [hT0_def]; linarith only [hT0_le, hrho_le]
  have hbeta_nn : 0 ≤ cfg.betaT := by unfold OdeCfg.betaT; rw [hT0_def]; linarith only [hT0_pos, hrho_nn]
  have herr_le : cfg.errHi ≤ 1 / 10000 := by
    unfold OdeCfg.errHi; rw [hT0_def, hz_def]
    have h1 : (1 / 2 : ℝ) * T0 ^ 2 * cfg.d0 ≤ 1 / 1000000 := by nlinarith only [hT02_le, hd0_le]
    have h2 : z * cfg.betaT * T0 ≤ 1 / 1000000 := by
      calc z * cfg.betaT * T0
          ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1026 / 1000 : ℝ) * (1 / 2500 : ℝ) :=
            mul_le_mul (mul_le_mul hz_le_c hbeta_le hbeta_nn (by positivity)) hT0_le hT0_pos.le (by positivity)
        _ ≤ 1 / 1000000 := by norm_num
    have h3 : 2 * cfg.kap0Max ≤ 251 / 5000 * (1 / 2500 : ℝ) := by linarith only [hkap_le, hT0_le]
    linarith only [h1, h2, h3]
  have hnmLo_ge : (19999 / 10000 : ℝ) ≤ cfg.nmLo := by
    unfold OdeCfg.nmLo; have : (cfg.nm : ℝ) = 2 := by norm_num [cfg, d2Cfg]
    linarith only [this, herr_le]
  have hnmHi_eq : cfg.nmHi = 2 + z := by unfold OdeCfg.nmHi; norm_num [cfg, d2Cfg]
  have hnmHi_le : cfg.nmHi ≤ 20001 / 10000 := by rw [hnmHi_eq]; linarith only [hz_le_c]
  have hMZ_ge : (1000000 : ℝ) ≤ cfg.MZMin := by
    unfold OdeCfg.MZMin; rw [hz_def, le_div_iff₀ (mul_pos hz_pos hlam_pos)]
    have h1 : z * cfg.lam0 ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) :=
      mul_le_mul hz_le_c hlam_le hlam_pos.le (by positivity)
    linarith only [hnmLo_ge, h1]
  have hPz_ge : (1999 / 1000 : ℝ) ≤ cfg.PzLo := by
    unfold OdeCfg.PzLo OdeCfg.PFracLo
    have h1 : 1 - 1 / (1000000 : ℝ) ≤ 1 - 1 / cfg.MZMin := by
      have := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 1000000) hMZ_ge
      linarith only [this]
    have h2 : (1 - 1 / (1000000 : ℝ)) * (19999 / 10000 : ℝ) ≤ (1 - 1 / cfg.MZMin) * cfg.nmLo :=
      mul_le_mul h1 hnmLo_ge (by norm_num) (by linarith only [h1])
    have h3 : (1999 / 1000 : ℝ) ≤ (1 - 1 / (1000000 : ℝ)) * (19999 / 10000 : ℝ) / (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) := by norm_num
    exact h3.trans (div_le_div₀ (by linarith only [h2]) h2 hlam_pos hlam_le)
  have hPzAdv_ge : (1998 / 1000 : ℝ) ≤ cfg.PzAdvLo := by
    unfold OdeCfg.PzAdvLo; rw [hT0_def, hz_def]
    have hnm : (cfg.nm : ℝ) = 2 := by norm_num [cfg, d2Cfg]
    rw [hnm]; nlinarith only [hPz_ge, hz_le_c, hT0_le, hz_pos, hT0_pos]
  -- Prove `cfg.Valid`
  have hV : cfg.Valid := by
    refine
      { hT0_pos := hT0_pos
        hT0_le := by rw [hT0_def]; linarith only [hT0_le]
        hr_pos := by rw [hr_def]; norm_num
        hr_lt1 := by rw [hr_def]; norm_num
        hnm_ge2 := by norm_num [cfg, d2Cfg]
        hz_pos := hz_pos
        hz_lt_Tlo := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def, hz_def]; nlinarith only [hz_le, hT0_pos, hT0_le]
        hχw_nn := by dsimp only [cfg, d2Cfg]; positivity
        hcw_nn := by dsimp only [cfg, d2Cfg]; positivity
        hovw_nn := by dsimp only [cfg, d2Cfg]; positivity
        hrho_lt := by linarith only [hrho_le]
        hnmLo_pos := by linarith only [hnmLo_ge]
        hT1_gt := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def]; linarith only [hT1_ge, hT0_pos]
        hTend_pos := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def]; linarith only [hTend_ge, hT0_pos]
        hMZ_ge := by linarith only [hMZ_ge]
        hPzAdv_pos := by linarith only [hPzAdv_ge]
        hDrop0 := by
          have hnm : (cfg.nm : ℝ) = 2 := by norm_num [cfg, d2Cfg]
          rw [hnm, hT0_def, le_div_iff₀ (by positivity)]; nlinarith only [hnmLo_ge, hT0_pos, hT0_le]
        hDropStep := ?_
        hP0_gt := ?_
        hDropY0 := ?_
        hLSeg_pos := ?_ }
    · -- `hDropStep`
      have hnm : (cfg.nm : ℝ) = 2 := by norm_num [cfg, d2Cfg]
      rw [hnm, hT0_def, hz_def]
      have ht1 : cfg.d0 / (2 * cfg.qLoC) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hd0_le, hqLoC_ge]
      have ht2 : z * cfg.betaT / (cfg.qLoC * cfg.TendLo) ≤ 1 := by
        rw [div_le_iff₀ (mul_pos hqLoC_pos hTend_pos)]
        have h1 : z * cfg.betaT ≤ (T0 ^ 2 / 9) * (1026 / 1000 : ℝ) :=
          mul_le_mul hz_le hbeta_le hbeta_nn (by positivity)
        have h2 : (49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ≤ cfg.qLoC * cfg.TendLo :=
          mul_le_mul hqLoC_ge hTend_ge (by positivity) hqLoC_pos.le
        nlinarith only [h1, h2, hT0_pos, hT0_le]
      have ht3 : T0 ^ 2 * cfg.d0 / z ≤ (1000001 / 1000000 : ℝ) * (T0 ^ 2 / z) := by
        rw [show (1000001 / 1000000 : ℝ) * (T0 ^ 2 / z) = T0 ^ 2 * (1000001 / 1000000 : ℝ) / z by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_le (sq_nonneg T0)) hz_pos.le
      have ht4 : z / (cfg.qLoC * cfg.TendLo ^ 2) ≤ 1 := by
        rw [div_le_iff₀ (mul_pos hqLoC_pos (sq_pos_of_pos hTend_pos))]
        have h1 : (49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ^ 2 ≤ cfg.qLoC * cfg.TendLo ^ 2 :=
          mul_le_mul hqLoC_ge (pow_le_pow_left₀ (by positivity) hTend_ge 2) (by positivity) hqLoC_pos.le
        nlinarith only [hz_le, h1, sq_nonneg T0]
      have hrhs : (15 / 10 : ℝ) * (T0 / z) ≤ cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * z) := by
        have hnum : (19999 / 10000 : ℝ) * (9749 / 10000 : ℝ) * ((789 / 1000 : ℝ) * T0) ≤ cfg.nmLo * cfg.sMin * cfg.TendLo :=
          mul_le_mul (mul_le_mul hnmLo_ge hsMin_ge (by norm_num) (by linarith only [hnmLo_ge]))
            hTend_ge (by positivity) (mul_nonneg (by linarith only [hnmLo_ge]) (by linarith only [hsMin_ge]))
        have hden : cfg.lam0 ^ 3 * z ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 3 * z :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le hlam_le 3) hz_pos.le
        have hrat : (15 / 10 : ℝ) ≤ (19999 / 10000 : ℝ) * (9749 / 10000 : ℝ) * (789 / 1000 : ℝ) / (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 3 := by norm_num
        calc (15 / 10 : ℝ) * (T0 / z)
            ≤ ((19999 / 10000 : ℝ) * (9749 / 10000 : ℝ) * (789 / 1000 : ℝ) / (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 3) * (T0 / z) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = (19999 / 10000 : ℝ) * (9749 / 10000 : ℝ) * ((789 / 1000 : ℝ) * T0) / ((1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 3 * z) := by ring
          _ ≤ cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * z) :=
              div_le_div₀ (mul_nonneg (mul_nonneg (by linarith only [hnmLo_ge]) (by linarith only [hsMin_ge])) hTend_pos.le)
                hnum (mul_pos (pow_pos hlam_pos 3) hz_pos) hden
      have hT_z : (9 : ℝ) / T0 ≤ T0 / z := by
        rw [div_le_div_iff₀ hT0_pos hz_pos]; linarith only [hz_le]
      have h1T : (2500 : ℝ) ≤ 1 / T0 := by rw [le_div_iff₀ hT0_pos]; linarith only [hT0_le]
      have hTz_ge : (22500 : ℝ) ≤ T0 / z := by
        have : 9 / T0 = 9 * (1 / T0) := by ring
        linarith only [hT_z, h1T, this]
      have hT2z : T0 ^ 2 / z ≤ (1 / 2500 : ℝ) * (T0 / z) := by
        rw [show T0 ^ 2 / z = T0 * (T0 / z) by ring]; exact mul_le_mul_of_nonneg_right hT0_le (by positivity)
      linarith only [ht1, ht2, ht3, ht4, hrhs, hTz_ge, hT2z]
    · -- `hP0_gt`
      unfold OdeCfg.M0Hi; rw [hT0_def, hz_def]
      have h1 : T0 * ((3 / 2 : ℝ) / (cfg.qLoC * T0 ^ 2) + 1) ≤ (31 / 10 : ℝ) / T0 + T0 := by
        have hq : (3 / 2 : ℝ) / cfg.qLoC ≤ 31 / 10 := by rw [div_le_iff₀ hqLoC_pos]; linarith only [hqLoC_ge]
        have heq : T0 * ((3 / 2 : ℝ) / (cfg.qLoC * T0 ^ 2) + 1) = ((3 / 2 : ℝ) / cfg.qLoC) / T0 + T0 := by
          field_simp [hT0_pos.ne']
        rw [heq]; linarith only [div_le_div_of_nonneg_right hq hT0_pos.le]
      have h2 : (4 / T0 : ℝ) ≤ (1 / 2 : ℝ) / (z * cfg.lam0) := by
        rw [div_le_div_iff₀ hT0_pos (mul_pos hz_pos hlam_pos)]
        have hzl : z * cfg.lam0 ≤ (T0 ^ 2 / 9) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) :=
          mul_le_mul hz_le hlam_le hlam_pos.le (by positivity)
        nlinarith only [hzl, hT0_pos, hT0_le]
      have h1T : (2500 : ℝ) ≤ 1 / T0 := by rw [le_div_iff₀ hT0_pos]; linarith only [hT0_le]
      have h_rhs : (31 / 10 : ℝ) / T0 + T0 + 3 ≤ 4 / T0 := by
        have : (9 / 10 : ℝ) / T0 = (9 / 10 : ℝ) * (1 / T0) := by ring
        have : 4 / T0 - (31 / 10 : ℝ) / T0 = (9 / 10 : ℝ) / T0 := by ring
        linarith only [h1T, hT0_le, this, show (9 / 10 : ℝ) / T0 = (9 / 10 : ℝ) * (1 / T0) by ring]
      linarith only [h1, h2, h_rhs]
    · -- `hDropY0`
      change (3 : ℝ) + z * (16 / ((789 / 1000 : ℝ) * T0) + 1) ≤ 1 / T0 ^ 2
      have h1 : z * (16 / ((789 / 1000 : ℝ) * T0) + 1) ≤ (T0 ^ 2 / 9) * (16 / ((789 / 1000 : ℝ) * T0) + 1) :=
        mul_le_mul_of_nonneg_right hz_le (by positivity)
      have h2 : (T0 ^ 2 / 9) * (16 / ((789 / 1000 : ℝ) * T0) + 1) = (16 / (9 * (789 / 1000 : ℝ))) * T0 + T0 ^ 2 / 9 := by
        field_simp [hT0_pos.ne']
      have h3 : (1000 : ℝ) ≤ 1 / T0 ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hT0_pos)]; nlinarith only [hT02_le]
      linarith only [h1, h2, h3, hT0_le, hT02_le]
    · -- `hLSeg_pos`
      unfold OdeCfg.LSegLo OdeCfg.cPAdv OdeCfg.odeLoFac OdeCfg.Tlo
      have hPzA : 0 < cfg.PzAdvLo := by linarith only [hPzAdv_ge]
      have hsM : 0 < cfg.sMin := by linarith only [hsMin_ge]
      have hTlo_pos : 0 < cfg.r * cfg.T0 := by rw [hr_def, hT0_def]; positivity
      have hTlo_lt : cfg.r * cfg.T0 < cfg.T1Lo := by rw [hr_def, hT0_def]; linarith only [hT1_ge, hT0_pos]
      have hdiff : 0 < 1 / (cfg.r * cfg.T0) ^ 3 - 1 / cfg.T1Lo ^ 3 := by
        have := one_div_lt_one_div_of_lt (pow_pos hTlo_pos 3) (pow_lt_pow_left₀ hTlo_lt hTlo_pos.le (by norm_num))
        linarith only [this]
      positivity
  -- Quantitative bounds on `M`, `chiNeed`, `I3..I5`, `wEtaT`, `eRT`, `wSlab`, `LSegLo`, `cFull`
  have hTend_le_T0 : cfg.TendLo ≤ cfg.T0 := by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]
  have hbeta_pos : 0 < cfg.betaT := by unfold OdeCfg.betaT; rw [hT0_def]; linarith only [hT0_pos, hrho_nn]
  have hnmHi_pos : 0 < cfg.nmHi := by rw [hnmHi_eq]; positivity
  have herr_nn : 0 ≤ cfg.errHi := by
    unfold OdeCfg.errHi; rw [hT0_def, hz_def]
    linarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * T0 ^ 2) (by linarith only [hd0_ge1] : 0 ≤ cfg.d0),
      mul_nonneg (mul_nonneg hz_pos.le hbeta_pos.le) hT0_pos.le, hV.basics.2.2.1.1]
  have hM0_T2 : cfg.M0Hi * T0 ^ 2 ≤ 3001 / 1000 := by
    unfold OdeCfg.M0Hi; rw [hT0_def, add_mul, one_mul]
    have h1 : (3 / 2 : ℝ) / (cfg.qLoC * T0 ^ 2) * T0 ^ 2 = (3 / 2 : ℝ) / cfg.qLoC := by field_simp [hT0_pos.ne']
    have h2 : (3 / 2 : ℝ) / cfg.qLoC ≤ (3 / 2 : ℝ) / (49999 / 100000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqLoC_ge
    rw [h1]; linarith only [h2, hT02_le]
  have hM1Lo_T2 : (3999 / 1000 : ℝ) ≤ cfg.M1Lo * T0 ^ 2 := by
    unfold OdeCfg.M1Lo; rw [hT0_def, sub_mul, one_mul]
    have h1 : cfg.nmLo / ((1 / 2 : ℝ) * T0 ^ 2) * T0 ^ 2 = 2 * cfg.nmLo := by field_simp [hT0_pos.ne']
    rw [h1]; linarith only [hnmLo_ge, hT02_le]
  have hM1Hi_T2 : cfg.M1Hi * T0 ^ 2 ≤ 421 / 100 := by
    unfold OdeCfg.M1Hi; rw [add_mul, one_mul]
    have hden : (49999 / 100000 : ℝ) * ((9749 / 10000 : ℝ) * T0) ^ 2 ≤ cfg.qLoC * cfg.T1Lo ^ 2 :=
      mul_le_mul hqLoC_ge (pow_le_pow_left₀ (by positivity) hT1_ge 2) (by positivity) hqLoC_pos.le
    have h1 : cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) * T0 ^ 2 ≤ (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * (9749 / 10000 : ℝ) ^ 2) := by
      calc cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) * T0 ^ 2
          ≤ (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * ((9749 / 10000 : ℝ) * T0) ^ 2) * T0 ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div₀ (by norm_num) hnmHi_le (by positivity) hden) (sq_nonneg T0)
        _ = (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * (9749 / 10000 : ℝ) ^ 2) := by field_simp [hT0_pos.ne']
    linarith only [h1, hT02_le]
  have hMKHi_T2 : cfg.MKHi * T0 ^ 2 ≤ 643 / 100 := by
    unfold OdeCfg.MKHi; rw [add_mul, one_mul]
    have hden : (49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ^ 2 ≤ cfg.qLoC * cfg.TendLo ^ 2 :=
      mul_le_mul hqLoC_ge (pow_le_pow_left₀ (by positivity) hTend_ge 2) (by positivity) hqLoC_pos.le
    have h1 : cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) * T0 ^ 2 ≤ (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * (789 / 1000 : ℝ) ^ 2) := by
      calc cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) * T0 ^ 2
          ≤ (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ^ 2) * T0 ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div₀ (by norm_num) hnmHi_le (by positivity) hden) (sq_nonneg T0)
        _ = (20001 / 10000 : ℝ) / ((49999 / 100000 : ℝ) * (789 / 1000 : ℝ) ^ 2) := by field_simp [hT0_pos.ne']
    linarith only [h1, hT02_le]
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold OdeCfg.MKHi; positivity
  have hchi_le : cfg.chiNeed ≤ 7 / T0 ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hT0_pos)]; unfold OdeCfg.chiNeed
    change (cfg.d0 * (cfg.MKHi + 4) + z * (16 / ((789 / 1000 : ℝ) * T0) + 2) + 4) * T0 ^ 2 ≤ 7
    have ha : cfg.d0 * (cfg.MKHi + 4) * T0 ^ 2 ≤ (1000001 / 1000000 : ℝ) * (643 / 100 + 4 * (1 / 2500 : ℝ) ^ 2) := by
      rw [show cfg.d0 * (cfg.MKHi + 4) * T0 ^ 2 = cfg.d0 * (cfg.MKHi * T0 ^ 2 + 4 * T0 ^ 2) by ring]
      exact mul_le_mul hd0_le (by linarith only [hMKHi_T2, hT02_le]) (by positivity) (by norm_num)
    have hb : z * (16 / ((789 / 1000 : ℝ) * T0) + 2) * T0 ^ 2 ≤ 1 / 10000 := by
      have h1 : z * (16 / ((789 / 1000 : ℝ) * T0) + 2) * T0 ^ 2 ≤ (T0 ^ 2 / 9) * (16 / ((789 / 1000 : ℝ) * T0) + 2) * T0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz_le (by positivity)) (sq_nonneg T0)
      have h2 : (T0 ^ 2 / 9) * (16 / ((789 / 1000 : ℝ) * T0) + 2) * T0 ^ 2 =
          (16 / (9 * (789 / 1000 : ℝ))) * T0 ^ 3 + (2 / 9 : ℝ) * T0 ^ 2 * T0 ^ 2 := by
        field_simp [hT0_pos.ne']
      nlinarith only [h1, h2, hT02_le, hT03_le]
    linarith only [ha, hb, hT02_le]
  have hI3_T2 : cfg.I3 * T0 ^ 2 ≤ 304 / 1000 := by
    unfold OdeCfg.I3; rw [hT0_def]
    have h1 : 1 / cfg.TendLo ^ 2 ≤ 1 / ((789 / 1000 : ℝ) * T0) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 2)
    have h2 : (1 / ((789 / 1000 : ℝ) * T0) ^ 2 - 1 / T0 ^ 2) / 2 * T0 ^ 2 = (1 / (789 / 1000 : ℝ) ^ 2 - 1) / 2 := by
      field_simp [hT0_pos.ne']
    nlinarith only [h1, h2, sq_nonneg T0]
  have hI4_T3 : cfg.I4 * T0 ^ 3 ≤ 346 / 1000 := by
    unfold OdeCfg.I4; rw [hT0_def]
    have h1 : 1 / cfg.TendLo ^ 3 ≤ 1 / ((789 / 1000 : ℝ) * T0) ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 3)
    have h2 : (1 / ((789 / 1000 : ℝ) * T0) ^ 3 - 1 / T0 ^ 3) / 3 * T0 ^ 3 = (1 / (789 / 1000 : ℝ) ^ 3 - 1) / 3 := by
      field_simp [hT0_pos.ne']
    nlinarith only [h1, h2, pow_pos hT0_pos 3]
  have hI5_T4 : cfg.I5 * T0 ^ 4 ≤ 396 / 1000 := by
    unfold OdeCfg.I5; rw [hT0_def]
    have h1 : 1 / cfg.TendLo ^ 4 ≤ 1 / ((789 / 1000 : ℝ) * T0) ^ 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 4)
    have h2 : (1 / ((789 / 1000 : ℝ) * T0) ^ 4 - 1 / T0 ^ 4) / 4 * T0 ^ 4 = (1 / (789 / 1000 : ℝ) ^ 4 - 1) / 4 := by
      field_simp [hT0_pos.ne']
    nlinarith only [h1, h2, pow_pos hT0_pos 4]
  have hwEta_le : cfg.wEtaT ≤ 10003 / 10000 := by
    unfold OdeCfg.wEtaT; rw [hT0_def]; nlinarith only [hT0_le, hd0_le, hT0_pos]
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold OdeCfg.wEtaT; rw [hT0_def]; linarith only [mul_nonneg hT0_pos.le (by linarith only [hd0_ge1] : 0 ≤ cfg.d0)]
  have heRT_le : cfg.eRT ≤ 1001 / 1000 := by
    unfold OdeCfg.eRT; rw [hz_def]
    refine max_le ?_ ?_
    · calc z / cfg.TendLo ≤ (T0 ^ 2 / 9) / ((789 / 1000 : ℝ) * T0) := div_le_div₀ (by positivity) hz_le (by positivity) hTend_ge
        _ = T0 / (9 * (789 / 1000 : ℝ)) := by field_simp [hT0_pos.ne']
        _ ≤ (1 / 2500 : ℝ) / (9 * (789 / 1000 : ℝ)) := div_le_div_of_nonneg_right hT0_le (by norm_num)
        _ ≤ 1001 / 1000 := by norm_num
    · have h1 : z * cfg.betaT ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1026 / 1000 : ℝ) :=
        mul_le_mul hz_le_c hbeta_le hbeta_pos.le (by positivity)
      linarith only [hwEta_le, h1]
  have heRT_nn : 0 ≤ cfg.eRT := le_trans (div_nonneg (by rw [hz_def]; exact hz_pos.le) hTend_pos.le) (le_max_left _ _)
  -- Bound `wBlk0`, `cI3`, `cI5`, `wSeam`, `wTerm`, `wWall`, `wCap`, `wSlab`, `LSegLo`, `cFull`
  have hwBlk0_T2 : cfg.wBlk0 * T0 ^ 2 ≤ 153 / 1000 := by
    unfold OdeCfg.wBlk0; rw [hT0_def, hz_def]
    have ht1 : cfg.M0Hi * cfg.betaT * T0 * T0 ^ 2 ≤ (3001 / 1000 : ℝ) * (1026 / 1000 : ℝ) * (1 / 2500 : ℝ) := by
      rw [show cfg.M0Hi * cfg.betaT * T0 * T0 ^ 2 = (cfg.M0Hi * T0 ^ 2) * (cfg.betaT * T0) by ring]
      have hMnn : 0 ≤ cfg.M0Hi * T0 ^ 2 := by unfold OdeCfg.M0Hi; positivity
      exact (mul_le_mul hM0_T2 (mul_le_mul hbeta_le hT0_le hT0_pos.le (by norm_num)) (by positivity) (by norm_num)).trans_eq (by ring)
    have hT3z : T0 ^ 3 / z ≤ 1 / 10 := (div_le_iff₀ hz_pos).mpr (by linarith only [hT3_le])
    have ht2 : ((3 / 2 : ℝ) + (1 / 2 : ℝ) * T0 ^ 2) / z * (T0 * cfg.wEtaT) * T0 ^ 2 ≤
        ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) * (1 / 10 : ℝ) * (10003 / 10000 : ℝ) := by
      rw [show ((3 / 2 : ℝ) + (1 / 2 : ℝ) * T0 ^ 2) / z * (T0 * cfg.wEtaT) * T0 ^ 2 =
        (((3 / 2 : ℝ) + (1 / 2 : ℝ) * T0 ^ 2) * (T0 ^ 3 / z)) * cfg.wEtaT by ring]
      exact mul_le_mul (mul_le_mul (by linarith only [hT02_le]) hT3z (by positivity) (by norm_num)) hwEta_le hwEta_nn (by norm_num)
    have ht3 : (cfg.eRT * T0) ^ 2 / (2 * z) * T0 ^ 2 ≤ (1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 10 : ℝ) * (1 / 2500 : ℝ) := by
      rw [show (cfg.eRT * T0) ^ 2 / (2 * z) * T0 ^ 2 = (1 / 2 : ℝ) * cfg.eRT ^ 2 * (T0 ^ 3 / z) * T0 by ring]
      have h1 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * (T0 ^ 3 / z) ≤ (1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 10 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heRT_nn heRT_le 2) (by norm_num)) hT3z (by positivity) (by norm_num)
      exact mul_le_mul h1 hT0_le hT0_pos.le (by norm_num)
    linarith only [ht1, ht2, ht3, show (cfg.M0Hi * cfg.betaT * T0 +
      ((3 / 2 : ℝ) + (1 / 2 : ℝ) * T0 ^ 2) / z * (T0 * cfg.wEtaT) + (cfg.eRT * T0) ^ 2 / (2 * z)) * T0 ^ 2 =
      cfg.M0Hi * cfg.betaT * T0 * T0 ^ 2 + ((3 / 2 : ℝ) + (1 / 2 : ℝ) * T0 ^ 2) / z * (T0 * cfg.wEtaT) * T0 ^ 2 +
      (cfg.eRT * T0) ^ 2 / (2 * z) * T0 ^ 2 by ring]
  have hcI3_le : cfg.cI3 ≤ 801 / 100 := by
    unfold OdeCfg.cI3; rw [hT0_def, hz_def]
    have h1 : (cfg.nmHi + (1 / 2 : ℝ) * T0 ^ 2) * cfg.wEtaT ≤ (20001 / 10000 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) * (10003 / 10000 : ℝ) :=
      mul_le_mul (by linarith only [hnmHi_le, hT02_le]) hwEta_le hwEta_nn (by norm_num)
    have h2 : cfg.betaT * z ≤ (1026 / 1000 : ℝ) * ((1 / 2500 : ℝ) ^ 2 / 9) := mul_le_mul hbeta_le hz_le_c hz_pos.le (by norm_num)
    have h3 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * T0 ≤ (1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 2500 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heRT_nn heRT_le 2) (by norm_num)) hT0_le hT0_pos.le (by norm_num)
    have hnum : (cfg.nmHi + (1 / 2 : ℝ) * T0 ^ 2) * cfg.wEtaT + cfg.betaT * z + (1 / 2 : ℝ) * cfg.eRT ^ 2 * T0 ≤ 2002 / 1000 := by
      linarith only [h1, h2, h3]
    calc _ ≤ (2002 / 1000 : ℝ) / (49999 / 100000 : ℝ) ^ 2 :=
          div_le_div₀ (by norm_num) hnum (by norm_num) (pow_le_pow_left₀ (by norm_num) hqLoC_ge 2)
      _ ≤ 801 / 100 := by norm_num
  have hcI5_T2 : cfg.cI5 * cfg.I5 * T0 ^ 2 ≤ (652 / 100 : ℝ) * (z / T0 ^ 2) := by
    unfold OdeCfg.cI5; rw [hz_def]
    have h1 : cfg.nmHi * cfg.betaT / cfg.qLoC ^ 3 ≤ (20001 / 10000 : ℝ) * (1026 / 1000 : ℝ) / (49999 / 100000 : ℝ) ^ 3 :=
      div_le_div₀ (by norm_num) (mul_le_mul hnmHi_le hbeta_le hbeta_pos.le (by norm_num)) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hqLoC_ge 3)
    have hI5_nn : 0 ≤ cfg.I5 * T0 ^ 4 := by
      unfold OdeCfg.I5
      have := div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
        (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 4)
      exact mul_nonneg (by linarith only [this]) (pow_nonneg hT0_pos.le 4)
    have heq : cfg.nmHi * cfg.betaT * z / cfg.qLoC ^ 3 * cfg.I5 * T0 ^ 2 =
        (cfg.nmHi * cfg.betaT / cfg.qLoC ^ 3) * (cfg.I5 * T0 ^ 4) * (z / T0 ^ 2) := by
      field_simp [hT0_pos.ne', hqLoC_pos.ne']
    rw [heq]
    have hprod : (cfg.nmHi * cfg.betaT / cfg.qLoC ^ 3) * (cfg.I5 * T0 ^ 4) ≤ 652 / 100 := by
      calc _ ≤ ((20001 / 10000 : ℝ) * (1026 / 1000 : ℝ) / (49999 / 100000 : ℝ) ^ 3) * (396 / 1000 : ℝ) :=
            mul_le_mul h1 hI5_T4 hI5_nn (by positivity)
        _ ≤ 652 / 100 := by norm_num
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have hwSeam_T2 : cfg.wSeam * T0 ^ 2 ≤ 122 / 100 + (22 / 100 : ℝ) * (z / T0 ^ 2) := by
    unfold OdeCfg.wSeam; rw [hT0_def, hz_def]
    have hdiff_nn : 0 ≤ cfg.MKHi * T0 ^ 2 - cfg.M1Lo * T0 ^ 2 := by
      have h1 : cfg.M1Lo ≤ cfg.MKHi := by
        unfold OdeCfg.M1Lo OdeCfg.MKHi
        have hq : cfg.qLoC * cfg.TendLo ^ 2 ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
          mul_le_mul hV.basics.1.2.2.2 (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 2)
            (sq_nonneg _) (by norm_num)
        have hnm : cfg.nmLo ≤ cfg.nmHi := by unfold OdeCfg.nmLo OdeCfg.nmHi; rw [hz_def]; linarith only [herr_nn, hz_pos]
        linarith only [div_le_div₀ hnmHi_pos.le hnm (mul_pos hqLoC_pos (sq_pos_of_pos hTend_pos)) hq]
      nlinarith only [h1, sq_nonneg T0]
    have ht1 : (1 / 2 + T0) * (cfg.MKHi - cfg.M1Lo) * T0 ^ 2 ≤ 122 / 100 := by
      rw [show (1 / 2 + T0) * (cfg.MKHi - cfg.M1Lo) * T0 ^ 2 = (1 / 2 + T0) * (cfg.MKHi * T0 ^ 2 - cfg.M1Lo * T0 ^ 2) by ring]
      calc _ ≤ (1 / 2 + 1 / 2500 : ℝ) * (643 / 100 - 3999 / 1000) :=
            mul_le_mul (by linarith only [hT0_le]) (by linarith only [hMKHi_T2, hM1Lo_T2]) hdiff_nn (by norm_num)
        _ ≤ 122 / 100 := by norm_num
    have ht2 : z / cfg.qLoC ^ 2 * cfg.I4 * T0 ^ 2 ≤ (1 / 100 : ℝ) * (z / T0 ^ 2) := by
      have heq : z / cfg.qLoC ^ 2 * cfg.I4 * T0 ^ 2 = (1 / cfg.qLoC ^ 2) * (cfg.I4 * T0 ^ 3) * T0 * (z / T0 ^ 2) := by
        field_simp [hT0_pos.ne', hqLoC_pos.ne']
      rw [heq]
      have hI4_nn : 0 ≤ cfg.I4 * T0 ^ 3 := by
        unfold OdeCfg.I4
        have := div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 3)
          (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 3)
        exact mul_nonneg (by linarith only [this]) (pow_nonneg hT0_pos.le 3)
      have h1 : (1 / cfg.qLoC ^ 2) * (cfg.I4 * T0 ^ 3) * T0 ≤ 1 / 100 := by
        calc _ ≤ (1 / (49999 / 100000 : ℝ) ^ 2) * (346 / 1000 : ℝ) * (1 / 2500 : ℝ) :=
              mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) (pow_le_pow_left₀ (by norm_num) hqLoC_ge 2))
                hI4_T3 hI4_nn (by positivity)) hT0_le hT0_pos.le (by positivity)
          _ ≤ 1 / 100 := by norm_num
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have ht3 : z / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * T0 ^ 2 ≤ (21 / 100 : ℝ) * (z / T0 ^ 2) := by
      have heq : z / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * T0 ^ 2 =
          (1 / (8 * cfg.sMin * cfg.qLoC ^ 2)) * (cfg.I5 * T0 ^ 4) * (z / T0 ^ 2) := by
        field_simp [hT0_pos.ne', hqLoC_pos.ne', (show cfg.sMin ≠ 0 by linarith only [hsMin_ge])]
      rw [heq]
      have hI5_nn : 0 ≤ cfg.I5 * T0 ^ 4 := by
        unfold OdeCfg.I5
        have := div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
          (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 4)
        exact mul_nonneg (by linarith only [this]) (pow_nonneg hT0_pos.le 4)
      have hden : 8 * (9749 / 10000 : ℝ) * (49999 / 100000 : ℝ) ^ 2 ≤ 8 * cfg.sMin * cfg.qLoC ^ 2 :=
        mul_le_mul (by linarith only [hsMin_ge]) (pow_le_pow_left₀ (by norm_num) hqLoC_ge 2) (by norm_num) (by linarith only [hsMin_ge])
      have h1 : (1 / (8 * cfg.sMin * cfg.qLoC ^ 2)) * (cfg.I5 * T0 ^ 4) ≤ 21 / 100 := by
        calc _ ≤ (1 / (8 * (9749 / 10000 : ℝ) * (49999 / 100000 : ℝ) ^ 2)) * (396 / 1000 : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) hden) hI5_T4 hI5_nn (by positivity)
          _ ≤ 21 / 100 := by norm_num
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith only [ht1, ht2, ht3, show ((1 / 2 + T0) * (cfg.MKHi - cfg.M1Lo) +
      z / cfg.qLoC ^ 2 * cfg.I4 + z / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5) * T0 ^ 2 =
      (1 / 2 + T0) * (cfg.MKHi - cfg.M1Lo) * T0 ^ 2 +
      z / cfg.qLoC ^ 2 * cfg.I4 * T0 ^ 2 + z / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * T0 ^ 2 by ring]
  have hwTerm_T2 : cfg.wTerm * T0 ^ 2 ≤ 1 / 100000 := by
    unfold OdeCfg.wTerm; rw [hT0_def, hz_def]
    have hlam2 : cfg.lam0 ^ 2 ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_le 2
    have h1 : (1 / 2 : ℝ) * cfg.kap0Max + T0 ^ 2 / 2 + z * cfg.lam0 ^ 2 / 2 ≤ 1 / 100 := by
      have hzlam : z * cfg.lam0 ^ 2 ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2 :=
        mul_le_mul hz_le_c hlam2 (sq_nonneg _) (by positivity)
      linarith only [hkap_le, hT0_le, hT02_le, hzlam]
    nlinarith only [h1, hT02_le]
  have hwWall_T15 : cfg.wWall * (T0 * Real.sqrt T0) ≤ 608 / 10 := by
    unfold OdeCfg.wWall OdeCfg.hRMax
    change ((56 / 10 : ℝ) * Real.sqrt T0 * (cfg.M1Hi + 2 + (cfg.MKHi + 2)) + 4 * (11 / ((789 / 1000 : ℝ) * T0))) * (T0 * Real.sqrt T0) ≤ _
    have ht1 : (56 / 10 : ℝ) * Real.sqrt T0 * (cfg.M1Hi + 2 + (cfg.MKHi + 2)) * (T0 * Real.sqrt T0) ≤ 5959 / 100 := by
      have heq : (56 / 10 : ℝ) * Real.sqrt T0 * (cfg.M1Hi + 2 + (cfg.MKHi + 2)) * (T0 * Real.sqrt T0) =
          (56 / 10 : ℝ) * (cfg.M1Hi * T0 ^ 2 + cfg.MKHi * T0 ^ 2 + 4 * T0 ^ 2) := by
        calc (56 / 10 : ℝ) * Real.sqrt T0 * (cfg.M1Hi + 2 + (cfg.MKHi + 2)) * (T0 * Real.sqrt T0)
            = (56 / 10 : ℝ) * (cfg.M1Hi + 2 + (cfg.MKHi + 2)) * (T0 * Real.sqrt T0 ^ 2) := by ring
          _ = (56 / 10 : ℝ) * (cfg.M1Hi * T0 ^ 2 + cfg.MKHi * T0 ^ 2 + 4 * T0 ^ 2) := by rw [hsqT0_sq]; ring
      rw [heq]; linarith only [hM1Hi_T2, hMKHi_T2, hT02_le]
    have ht2 : 4 * (11 / ((789 / 1000 : ℝ) * T0)) * (T0 * Real.sqrt T0) ≤ 112 / 100 := by
      have heq : 4 * (11 / ((789 / 1000 : ℝ) * T0)) * (T0 * Real.sqrt T0) = (44 / (789 / 1000 : ℝ)) * Real.sqrt T0 := by
        field_simp [hT0_pos.ne']; ring
      rw [heq]
      have h1 : (44 / (789 / 1000 : ℝ)) * Real.sqrt T0 ≤ (44 / (789 / 1000 : ℝ)) * (1 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_left hsqT0_le (by norm_num)
      linarith only [h1]
    linarith only [ht1, ht2]
  have hwCap_T : cfg.wCap * T0 ≤ 48 := by
    unfold OdeCfg.wCap OdeCfg.wLCap OdeCfg.wRCap OdeCfg.hRMax; rw [hT0_def, hz_def]
    change ((16 / ((789 / 1000 : ℝ) * T0) + 1) * (1 + z * (16 / ((789 / 1000 : ℝ) * T0) + 1)) +
      (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) *
        (cfg.d0 + (1 / 2 : ℝ) * z * (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2))) + T0) * T0 ≤ 48
    have hL : (16 / ((789 / 1000 : ℝ) * T0) + 1) * T0 ≤ 203 / 10 := by
      have heq : (16 / ((789 / 1000 : ℝ) * T0) + 1) * T0 = 16 / (789 / 1000 : ℝ) + T0 := by field_simp [hT0_pos.ne']
      rw [heq]; linarith only [hT0_le]
    have hL_term : (16 / ((789 / 1000 : ℝ) * T0) + 1) * (1 + z * (16 / ((789 / 1000 : ℝ) * T0) + 1)) * T0 ≤ 204 / 10 := by
      have heq : (16 / ((789 / 1000 : ℝ) * T0) + 1) * (1 + z * (16 / ((789 / 1000 : ℝ) * T0) + 1)) * T0 =
          ((16 / ((789 / 1000 : ℝ) * T0) + 1) * T0) * (1 + (z / T0) * ((16 / ((789 / 1000 : ℝ) * T0) + 1) * T0)) := by
        field_simp [hT0_pos.ne']
      rw [heq]
      have hzT : z / T0 ≤ (1 / 2500 : ℝ) / 9 := by rw [div_le_iff₀ hT0_pos]; nlinarith only [hz_le, hT0_le, hT0_pos]
      have hfac : 1 + (z / T0) * ((16 / ((789 / 1000 : ℝ) * T0) + 1) * T0) ≤ 1 + ((1 / 2500 : ℝ) / 9) * (203 / 10 : ℝ) := by
        linarith only [mul_le_mul hzT hL (by positivity) (by positivity)]
      calc _ ≤ (203 / 10 : ℝ) * (1 + ((1 / 2500 : ℝ) / 9) * (203 / 10 : ℝ)) :=
            mul_le_mul hL hfac (by positivity) (by norm_num)
        _ ≤ 204 / 10 := by norm_num
    have hR : (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0 ≤ 268 / 10 := by
      have heq : (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0 =
          16 / (789 / 1000 : ℝ) + 2 * T0 + cfg.betaT * T0 ^ 2 + cfg.MKHi * T0 ^ 2 + 2 * T0 ^ 2 := by
        field_simp [hT0_pos.ne']; ring
      rw [heq]
      have hbT2 : cfg.betaT * T0 ^ 2 ≤ (1026 / 1000 : ℝ) * (1 / 2500 : ℝ) ^ 2 := mul_le_mul hbeta_le hT02_le (sq_nonneg T0) (by norm_num)
      linarith only [hT0_le, hbT2, hMKHi_T2, hT02_le]
    have hR_term : (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) *
        (cfg.d0 + (1 / 2 : ℝ) * z * (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2))) * T0 ≤ 27 := by
      have heq : (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) *
          (cfg.d0 + (1 / 2 : ℝ) * z * (16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2))) * T0 =
          ((16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0) *
            (cfg.d0 + (1 / 2 : ℝ) * (z / T0) * ((16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0)) := by
        field_simp [hT0_pos.ne']
      rw [heq]
      have hzT : z / T0 ≤ (1 / 2500 : ℝ) / 9 := by rw [div_le_iff₀ hT0_pos]; nlinarith only [hz_le, hT0_le, hT0_pos]
      have hfac : cfg.d0 + (1 / 2 : ℝ) * (z / T0) * ((16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0) ≤
          1000001 / 1000000 + (1 / 2 : ℝ) * ((1 / 2500 : ℝ) / 9) * (268 / 10 : ℝ) := by
        have hm := mul_le_mul hzT hR (by positivity) (by positivity)
        linarith only [hd0_le, hm]
      calc _ ≤ (268 / 10 : ℝ) * (1000001 / 1000000 + (1 / 2 : ℝ) * ((1 / 2500 : ℝ) / 9) * (268 / 10 : ℝ)) :=
            mul_le_mul hR hfac (by linarith only [hd0_ge1, show 0 ≤ (1 / 2 : ℝ) * (z / T0) * ((16 / ((789 / 1000 : ℝ) * T0) + 2 + cfg.betaT * T0 + T0 * (cfg.MKHi + 2)) * T0) by positivity]) (by norm_num)
        _ ≤ 27 := by norm_num
    linarith only [hL_term, hR_term, hT02_le]
  have hwSlab_T2 : cfg.wSlab * T0 ^ 2 ≤ 506 / 100 + (674 / 100 : ℝ) * (z / T0 ^ 2) := by
    unfold OdeCfg.wSlab
    have hc3_mul : cfg.cI3 * cfg.I3 * T0 ^ 2 ≤ (801 / 100 : ℝ) * (304 / 1000 : ℝ) := by
      have hI3_nn : 0 ≤ cfg.I3 * T0 ^ 2 := by
        unfold OdeCfg.I3
        have := div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 2)
          (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 2)
        exact mul_nonneg (by linarith only [this]) (sq_nonneg T0)
      rw [mul_assoc]; exact mul_le_mul hcI3_le hI3_T2 hI3_nn (by norm_num)
    have hwW2 : cfg.wWall * T0 ^ 2 ≤ (608 / 10 : ℝ) * (1 / 50 : ℝ) := by
      have heq : cfg.wWall * T0 ^ 2 = (cfg.wWall * (T0 * Real.sqrt T0)) * Real.sqrt T0 := by
        calc cfg.wWall * T0 ^ 2 = cfg.wWall * (T0 * Real.sqrt T0 ^ 2) := by rw [hsqT0_sq]; ring
          _ = (cfg.wWall * (T0 * Real.sqrt T0)) * Real.sqrt T0 := by ring
      rw [heq]
      have hWnn : 0 ≤ cfg.wWall * (T0 * Real.sqrt T0) := by
        unfold OdeCfg.wWall OdeCfg.hRMax OdeCfg.M1Hi
        have : 0 ≤ cfg.c_w := hV.hcw_nn; have : 0 ≤ cfg.ov_w := hV.hovw_nn; positivity
      exact mul_le_mul hwWall_T15 hsqT0_le hsqT0_pos.le (by norm_num)
    have hwC2 : cfg.wCap * T0 ^ 2 ≤ 48 * (1 / 2500 : ℝ) := by
      rw [show cfg.wCap * T0 ^ 2 = (cfg.wCap * T0) * T0 by ring]
      have hCnn : 0 ≤ cfg.wCap * T0 := by
        unfold OdeCfg.wCap OdeCfg.wLCap OdeCfg.wRCap OdeCfg.hRMax
        rw [hT0_def, hz_def]
        have : 0 ≤ cfg.χ_w := hV.hχw_nn
        have : 0 ≤ cfg.d0 := by linarith only [hd0_ge1]
        positivity
      exact mul_le_mul hwCap_T hT0_le hT0_pos.le (by norm_num)
    linarith only [hwBlk0_T2, hc3_mul, hcI5_T2, hwSeam_T2, hwTerm_T2, hwW2, hwC2]
  have hLSeg_T3 : (221 / 100 : ℝ) ≤ cfg.LSegLo * T0 ^ 3 := by
    unfold OdeCfg.LSegLo OdeCfg.cPAdv OdeCfg.odeLoFac OdeCfg.Tlo
    have h1 : (1998 / 1000 : ℝ) / ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ)) ≤ cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0) :=
      div_le_div₀ (by linarith only [hPzAdv_ge]) hPzAdv_ge (by positivity) (by linarith only [hd0_le])
    have h2 : 3 * (9749 / 10000 : ℝ) ^ 3 / (1 + 9749 / 10000 + (9749 / 10000 : ℝ) ^ 2) ≤
        3 * cfg.sMin ^ 3 / (1 + cfg.sMin + cfg.sMin ^ 2) := by
      have hsM_pos : 0 < cfg.sMin := by linarith only [hsMin_ge]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hdiff : 3 * cfg.sMin ^ 3 * (1 + 9749 / 10000 + (9749 / 10000 : ℝ) ^ 2) -
          3 * (9749 / 10000 : ℝ) ^ 3 * (1 + cfg.sMin + cfg.sMin ^ 2) =
          3 * (cfg.sMin - 9749 / 10000) * (cfg.sMin ^ 2 + cfg.sMin * (9749 / 10000) + (9749 / 10000 : ℝ) ^ 2 +
            cfg.sMin * (9749 / 10000) * (cfg.sMin + 9749 / 10000) + cfg.sMin ^ 2 * (9749 / 10000 : ℝ) ^ 2) := by ring
      have hnn : 0 ≤ 3 * (cfg.sMin - 9749 / 10000) * (cfg.sMin ^ 2 + cfg.sMin * (9749 / 10000) + (9749 / 10000 : ℝ) ^ 2 +
            cfg.sMin * (9749 / 10000) * (cfg.sMin + 9749 / 10000) + cfg.sMin ^ 2 * (9749 / 10000 : ℝ) ^ 2) :=
        mul_nonneg (by linarith only [hsMin_ge]) (by positivity)
      linarith only [hdiff, hnn]
    have h3 : (1 / (4 / 5 : ℝ) ^ 3 - 1 / (9749 / 10000 : ℝ) ^ 3) / 3 ≤
        (1 / (cfg.r * cfg.T0) ^ 3 - 1 / cfg.T1Lo ^ 3) / 3 * T0 ^ 3 := by
      rw [hr_def, hT0_def]
      have hT1_inv : 1 / cfg.T1Lo ^ 3 ≤ 1 / ((9749 / 10000 : ℝ) * T0) ^ 3 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hT1_ge 3)
      have heq : (1 / ((4 / 5 : ℝ) * T0) ^ 3 - 1 / ((9749 / 10000 : ℝ) * T0) ^ 3) / 3 * T0 ^ 3 =
          (1 / (4 / 5 : ℝ) ^ 3 - 1 / (9749 / 10000 : ℝ) ^ 3) / 3 := by field_simp [hT0_pos.ne']
      nlinarith only [hT1_inv, heq, pow_pos hT0_pos 3]
    have hprod : (221 / 100 : ℝ) ≤ (1998 / 1000 : ℝ) / ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ)) *
        (3 * (9749 / 10000 : ℝ) ^ 3 / (1 + 9749 / 10000 + (9749 / 10000 : ℝ) ^ 2)) *
        ((1 / (4 / 5 : ℝ) ^ 3 - 1 / (9749 / 10000 : ℝ) ^ 3) / 3) := by norm_num
    rw [mul_assoc]
    have hPzA_nn : 0 ≤ cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0) := div_nonneg (by linarith only [hPzAdv_ge]) (by positivity)
    have hsM_pos : 0 < cfg.sMin := by linarith only [hsMin_ge]
    exact hprod.trans (mul_le_mul (mul_le_mul h1 h2 (by norm_num) hPzA_nn) h3 (by norm_num) (mul_nonneg hPzA_nn (by positivity)))
  have hcFull_le : cfg.cFull ≤ ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (z / T0 ^ 2)) * T0 := by
    unfold OdeCfg.cFull
    have h1 : cfg.wSlab / cfg.LSegLo = (cfg.wSlab * T0 ^ 2) / (cfg.LSegLo * T0 ^ 3) * T0 := by
      field_simp [hT0_pos.ne', hV.hLSeg_pos.ne']
    rw [h1]
    have hdiv : (cfg.wSlab * T0 ^ 2) / (cfg.LSegLo * T0 ^ 3) ≤ (506 / 100 + (674 / 100 : ℝ) * (z / T0 ^ 2)) / (221 / 100 : ℝ) :=
      div_le_div₀ (by positivity) hwSlab_T2 (by norm_num) hLSeg_T3
    have hrat : (506 / 100 + (674 / 100 : ℝ) * (z / T0 ^ 2)) / (221 / 100 : ℝ) ≤ (23 / 10 : ℝ) + (31 / 10 : ℝ) * (z / T0 ^ 2) := by
      have hnn : 0 ≤ z / T0 ^ 2 := by positivity
      linarith only [hnn]
    exact mul_le_mul_of_nonneg_right (hdiv.trans hrat) hT0_pos.le
  exact ⟨hV, hlam_ge1, hlam_le, hqLoC_ge, hd0_ge1, hd0_le, hsMin_ge, hTend_ge, hbeta_le, herr_le,
    herr_nn, hnmHi_eq, hnmHi_le, hPz_ge, hM0_T2, hchi_le, hwEta_le, hwEta_nn, heRT_le, heRT_nn,
    hwTerm_T2, hwWall_T15, hwCap_T, hcFull_le⟩

/-- Uniform Depth-2 ODE-glide integer trapezoid packer (`nm = 2`, `r = 4/5`, backed by
`wallOracleLin_depth1`), valid for all `0 < T0 ≤ 1 / 2500`, `0 < z ≤ T0^2 / 9`,
`T0^3 ≤ z / 10`, and `7 / T0^2 ≤ χ`. -/
theorem packTrapezoidInt_depth2_ode {T0 z χ : ℝ} (W_int : ℕ)
    (hT0_pos : 0 < T0) (hT0_le : T0 ≤ 1 / 2500)
    (hz_pos : 0 < z) (hz_le : z ≤ T0 ^ 2 / 9) (hT3_le : T0 ^ 3 ≤ z / 10)
    (hχ : 7 / T0 ^ 2 ≤ χ) :
    ∃ P : RegionPacking (rightTrapezoid χ z (W_int : ℝ)),
      rightTrapezoidArea χ z (W_int : ℝ) - (P.card : ℝ) ≤
        ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (z / T0 ^ 2)) * T0 * (W_int : ℝ) +
          62 / (T0 * Real.sqrt T0) := by
  have c := d2Cfg_core hT0_pos hT0_le hz_pos hz_le hT3_le
  let cfg : OdeCfg := d2Cfg T0 z
  have hT0_def : cfg.T0 = T0 := rfl
  have hz_def : cfg.z = z := rfl
  have hsqT0_pos : 0 < Real.sqrt T0 := Real.sqrt_pos.mpr hT0_pos
  have hsqT0_sq : Real.sqrt T0 ^ 2 = T0 := Real.sq_sqrt hT0_pos.le
  have hsqT0_le : Real.sqrt T0 ≤ 1 / 50 := by
    calc Real.sqrt T0 ≤ Real.sqrt ((1 / 50 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hT0_le])
      _ = 1 / 50 := Real.sqrt_sq (by norm_num)
  have hT02_le : T0 ^ 2 ≤ (1 / 2500 : ℝ) ^ 2 := pow_le_pow_left₀ hT0_pos.le hT0_le 2
  have hlam_pos : 0 < cfg.lam0 := by linarith only [c.hlam_ge1]
  have hqLoC_pos : 0 < cfg.qLoC := by linarith only [c.hqLoC_ge]
  have hTend_pos : 0 < cfg.TendLo := lt_of_lt_of_le (by positivity) c.hTend_ge
  have hbeta_pos : 0 < cfg.betaT := by
    unfold OdeCfg.betaT; rw [hT0_def]
    have hrho_nn : 0 ≤ cfg.rhoMax := by
      unfold OdeCfg.rhoMax OdeCfg.kap0Max; rw [hT0_def, hz_def]
      have : 0 ≤ cfg.d0 := by linarith only [c.hd0_ge1]
      positivity
    linarith only [hT0_pos, hrho_nn]
  have hPz_pos : 0 < cfg.PzLo := by linarith only [c.hPz_ge]
  -- Bound `cfg.cPart ≤ (23 / 10) * T0`
  have hcPart_le : cfg.cPart ≤ (23 / 10 : ℝ) * T0 := by
    unfold OdeCfg.cPart; rw [hT0_def, hz_def]
    have ht1 : cfg.lam0 * cfg.wEtaT * T0 ≤ (10004 / 10000 : ℝ) * T0 := by
      have h : cfg.lam0 * cfg.wEtaT ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) * (10003 / 10000 : ℝ) :=
        mul_le_mul c.hlam_le c.hwEta_le c.hwEta_nn (by norm_num)
      nlinarith only [h, hT0_pos]
    have ht2 : cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * z ≤ (29 / 100 : ℝ) * T0 := by
      have hnum : cfg.betaT * cfg.lam0 ≤ (1026 / 1000 : ℝ) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) :=
        mul_le_mul c.hbeta_le c.hlam_le hlam_pos.le (by norm_num)
      have hden : (49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ≤ cfg.qLoC * cfg.TendLo :=
        mul_le_mul c.hqLoC_ge c.hTend_ge (by positivity) hqLoC_pos.le
      calc cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * z
          ≤ ((1026 / 1000 : ℝ) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2)) / ((49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0)) * (T0 ^ 2 / 9) :=
            mul_le_mul (div_le_div₀ (by norm_num) hnum (by positivity) hden) hz_le hz_pos.le (by positivity)
        _ = ((1026 / 1000 : ℝ) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) / (9 * (49999 / 100000 : ℝ) * (789 / 1000 : ℝ))) * T0 := by
            field_simp [hT0_pos.ne']
        _ ≤ (29 / 100 : ℝ) * T0 := mul_le_mul_of_nonneg_right (by norm_num) hT0_pos.le
    have ht3 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * T0 ^ 2 / cfg.PzLo ≤ (1 / 100 : ℝ) * T0 := by
      have hnum : (1 / 2 : ℝ) * cfg.eRT ^ 2 * T0 ^ 2 ≤ ((1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 2500 : ℝ)) * T0 := by
        have h1 : cfg.eRT ^ 2 * T0 ≤ (1001 / 1000 : ℝ) ^ 2 * (1 / 2500 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ c.heRT_nn c.heRT_le 2) hT0_le hT0_pos.le (by norm_num)
        nlinarith only [h1, hT0_pos]
      calc _ ≤ ((1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 2500 : ℝ)) * T0 / (1999 / 1000 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) c.hPz_ge
        _ ≤ (1 / 100 : ℝ) * T0 := by linarith only [hT0_pos]
    have ht4 : (cfg.lam0 * cfg.wEtaT * T0 + cfg.betaT * cfg.lam0 * z / (cfg.qLoC * cfg.TendLo) + 1 + 1 / (8 * cfg.TendLo)) * (z / cfg.PzLo) ≤
        (1 / 100 : ℝ) * T0 := by
      have ha : cfg.lam0 * cfg.wEtaT * T0 + cfg.betaT * cfg.lam0 * z / (cfg.qLoC * cfg.TendLo) + 1 ≤ 2 := by
        rw [show cfg.betaT * cfg.lam0 * z / (cfg.qLoC * cfg.TendLo) = cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * z by ring]
        linarith only [ht1, ht2, hT0_le]
      have hb : 1 / (8 * cfg.TendLo) ≤ (1 / (8 * (789 / 1000 : ℝ))) / T0 := by
        rw [show (1 / (8 * (789 / 1000 : ℝ))) / T0 = 1 / (8 * ((789 / 1000 : ℝ) * T0)) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [c.hTend_ge])
      have hfac : cfg.lam0 * cfg.wEtaT * T0 + cfg.betaT * cfg.lam0 * z / (cfg.qLoC * cfg.TendLo) + 1 + 1 / (8 * cfg.TendLo) ≤
          2 + (1 / (8 * (789 / 1000 : ℝ))) / T0 := by linarith only [ha, hb]
      have hzP : z / cfg.PzLo ≤ (T0 ^ 2 / 9) / (1999 / 1000 : ℝ) := div_le_div₀ (by positivity) hz_le (by norm_num) c.hPz_ge
      have hc4 : 2 * T0 / (9 * (1999 / 1000 : ℝ)) + 1 / (72 * (789 / 1000 : ℝ) * (1999 / 1000 : ℝ)) ≤ 1 / 100 := by
        have h2t : 2 * T0 / (9 * (1999 / 1000 : ℝ)) ≤ 2 * (1 / 2500 : ℝ) / (9 * (1999 / 1000 : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hT0_le]) (by norm_num)
        linarith only [h2t]
      calc _ ≤ (2 + (1 / (8 * (789 / 1000 : ℝ))) / T0) * ((T0 ^ 2 / 9) / (1999 / 1000 : ℝ)) :=
            mul_le_mul hfac hzP (by positivity) (by positivity)
        _ = (2 * T0 / (9 * (1999 / 1000 : ℝ)) + 1 / (72 * (789 / 1000 : ℝ) * (1999 / 1000 : ℝ))) * T0 := by
            field_simp [hT0_pos.ne']; ring
        _ ≤ (1 / 100 : ℝ) * T0 := mul_le_mul_of_nonneg_right hc4 hT0_pos.le
    have ht5 : (1 / 2 + T0) * (cfg.nmHi * T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
        (cfg.errHi + z) * z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + z / cfg.PzLo) ≤ (55 / 100 : ℝ) * T0 := by
      have ha : cfg.nmHi * T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) ≤ (106 / 100 : ℝ) * T0 := by
        have hnum : cfg.nmHi * cfg.d0 ≤ (20001 / 10000 : ℝ) * (1000001 / 1000000 : ℝ) :=
          mul_le_mul c.hnmHi_le c.hd0_le (by linarith only [c.hd0_ge1]) (by norm_num)
        have hden : (9749 / 10000 : ℝ) ^ 2 * (1999 / 1000 : ℝ) ≤ cfg.sMin ^ 2 * cfg.PzLo :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) c.hsMin_ge 2) c.hPz_ge (by norm_num) (by positivity)
        rw [show cfg.nmHi * T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) = (cfg.nmHi * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo)) * T0 by ring]
        exact mul_le_mul_of_nonneg_right ((div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)) hT0_pos.le
      have hb : (cfg.errHi + z) * z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) ≤ (15 / 1000 : ℝ) * T0 := by
        have hden : (49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ^ 2 * (1999 / 1000 : ℝ) ≤ cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo :=
          mul_le_mul (mul_le_mul c.hqLoC_ge (pow_le_pow_left₀ (by positivity) c.hTend_ge 2) (by positivity) hqLoC_pos.le)
            c.hPz_ge (by norm_num) (by positivity)
        have herr_T : cfg.errHi ≤ (6 / 100 : ℝ) * T0 := by
          unfold OdeCfg.errHi; rw [hT0_def, hz_def]
          have h1' : (1 / 2 : ℝ) * T0 ^ 2 * cfg.d0 ≤ (1 / 2 : ℝ) * (1 / 2500 : ℝ) * (1000001 / 1000000 : ℝ) * T0 := by
            nlinarith only [hT0_le, c.hd0_le, hT0_pos]
          have h2' : z * cfg.betaT * T0 ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1026 / 1000 : ℝ) * T0 := by
            have hz_c : z ≤ (1 / 2500 : ℝ) ^ 2 / 9 := by linarith only [hz_le, hT02_le]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hz_c c.hbeta_le hbeta_pos.le (by positivity)) hT0_pos.le
          have hkap' : cfg.kap0Max ≤ (251 / 10000 : ℝ) * T0 := by
            unfold OdeCfg.kap0Max; rw [hT0_def, hz_def, div_le_iff₀ hz_pos]
            have h1 : (1 / 4 : ℝ) * T0 ^ 4 * cfg.d0 ≤ (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) :=
              mul_le_mul_of_nonneg_left c.hd0_le (by positivity)
            have h2 : (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) = ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 := by ring
            have h3 : ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 ≤
                ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * (z / 10) :=
              mul_le_mul_of_nonneg_left hT3_le (by positivity)
            nlinarith only [h1, h2, h3, hT0_pos, hz_pos]
          linarith only [h1', h2', hkap', hT0_pos]
        have hnum' : (cfg.errHi + z) * z ≤ ((6 / 100 + (1 / 2500 : ℝ) / 9) * T0) * (T0 ^ 2 / 9) :=
          mul_le_mul (by nlinarith only [herr_T, hz_le, hT0_le, hT0_pos]) hz_le hz_pos.le (by positivity)
        calc _ ≤ (((6 / 100 + (1 / 2500 : ℝ) / 9) * T0) * (T0 ^ 2 / 9)) /
              ((49999 / 100000 : ℝ) * ((789 / 1000 : ℝ) * T0) ^ 2 * (1999 / 1000 : ℝ)) :=
              div_le_div₀ (by positivity) hnum' (by positivity) hden
          _ = ((6 / 100 + (1 / 2500 : ℝ) / 9) / (9 * (49999 / 100000 : ℝ) * (789 / 1000 : ℝ) ^ 2 * (1999 / 1000 : ℝ))) * T0 := by
              field_simp [hT0_pos.ne']
          _ ≤ (15 / 1000 : ℝ) * T0 := mul_le_mul_of_nonneg_right (by norm_num) hT0_pos.le
      have hc : z / cfg.PzLo ≤ (1 / 1000 : ℝ) * T0 := by
        have hrat : T0 / (9 * (1999 / 1000 : ℝ)) ≤ 1 / 1000 :=
          (div_le_div_of_nonneg_right hT0_le (by norm_num)).trans (by norm_num)
        calc z / cfg.PzLo ≤ (T0 ^ 2 / 9) / (1999 / 1000 : ℝ) := div_le_div₀ (by positivity) hz_le (by norm_num) c.hPz_ge
          _ = (T0 / (9 * (1999 / 1000 : ℝ))) * T0 := by ring
          _ ≤ (1 / 1000 : ℝ) * T0 := mul_le_mul_of_nonneg_right hrat hT0_pos.le
      have hsum_nn : 0 ≤ cfg.nmHi * T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
          (cfg.errHi + z) * z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + z / cfg.PzLo := by
        have : 0 < cfg.nmHi := by rw [c.hnmHi_eq]; positivity
        have : 0 < cfg.d0 := by linarith only [c.hd0_ge1]
        have : 0 < cfg.sMin := by linarith only [c.hsMin_ge]
        have : 0 ≤ cfg.errHi := c.herr_nn
        positivity
      calc _ ≤ (1 / 2 + 1 / 2500 : ℝ) * ((106 / 100 + 15 / 1000 + 1 / 1000 : ℝ) * T0) :=
            mul_le_mul (by linarith only [hT0_le]) (by linarith only [ha, hb, hc]) hsum_nn (by norm_num)
        _ ≤ (55 / 100 : ℝ) * T0 := by linarith only [hT0_pos]
    linarith only [ht1, ht2, ht3, ht4, ht5, hT0_pos]
  -- Bound `cfg.wFix ≤ 62 / (T0 * Real.sqrt T0)`
  have hwFix_le : cfg.wFix ≤ 62 / (T0 * Real.sqrt T0) := by
    rw [le_div_iff₀ (mul_pos hT0_pos hsqT0_pos)]; unfold OdeCfg.wFix
    rw [max_mul_of_nonneg _ _ (mul_nonneg hT0_pos.le hsqT0_pos.le)]
    refine max_le ?_ ?_
    · have hwB0F : cfg.wBlk0Fix * (T0 * Real.sqrt T0) ≤ 1 / 50 := by
        unfold OdeCfg.wBlk0Fix; rw [hT0_def, hz_def]
        have ha : cfg.lam0 * cfg.wEtaT * T0 * (T0 * Real.sqrt T0) ≤ 1 / 1000 := by
          have h1 : cfg.lam0 * cfg.wEtaT ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) * (10003 / 10000 : ℝ) :=
            mul_le_mul c.hlam_le c.hwEta_le c.hwEta_nn (by norm_num)
          have h2 : T0 * (T0 * Real.sqrt T0) ≤ (1 / 2500 : ℝ) ^ 2 * (1 / 50 : ℝ) := by
            rw [show T0 * (T0 * Real.sqrt T0) = T0 ^ 2 * Real.sqrt T0 by ring]
            exact mul_le_mul hT02_le hsqT0_le hsqT0_pos.le (by positivity)
          rw [show cfg.lam0 * cfg.wEtaT * T0 * (T0 * Real.sqrt T0) = (cfg.lam0 * cfg.wEtaT) * (T0 * (T0 * Real.sqrt T0)) by ring]
          exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
        have hb : cfg.betaT * cfg.lam0 * z / (cfg.qLoC * T0) * (T0 * Real.sqrt T0) ≤ 1 / 1000 := by
          have heq : cfg.betaT * cfg.lam0 * z / (cfg.qLoC * T0) * (T0 * Real.sqrt T0) =
              (cfg.betaT * cfg.lam0 / cfg.qLoC) * (z * Real.sqrt T0) := by field_simp [hT0_pos.ne', hqLoC_pos.ne']
          rw [heq]
          have h1 : cfg.betaT * cfg.lam0 / cfg.qLoC ≤ (1026 / 1000 : ℝ) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) / (49999 / 100000 : ℝ) :=
            div_le_div₀ (by norm_num) (mul_le_mul c.hbeta_le c.hlam_le hlam_pos.le (by norm_num)) (by norm_num) c.hqLoC_ge
          have h2 : z * Real.sqrt T0 ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1 / 50 : ℝ) :=
            mul_le_mul (by linarith only [hz_le, hT02_le]) hsqT0_le hsqT0_pos.le (by positivity)
          exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
        have hc : (cfg.eRT * T0) ^ 2 / (2 * z) * (T0 * Real.sqrt T0) ≤ 1 / 100 := by
          have hT3z : T0 ^ 3 / z ≤ 1 / 10 := (div_le_iff₀ hz_pos).mpr (by linarith only [hT3_le])
          have heq : (cfg.eRT * T0) ^ 2 / (2 * z) * (T0 * Real.sqrt T0) = (1 / 2 : ℝ) * cfg.eRT ^ 2 * (T0 ^ 3 / z) * Real.sqrt T0 := by ring
          rw [heq]
          have h1 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * (T0 ^ 3 / z) ≤ (1 / 2 : ℝ) * (1001 / 1000 : ℝ) ^ 2 * (1 / 10 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.heRT_nn c.heRT_le 2) (by norm_num)) hT3z (by positivity) (by norm_num)
          exact (mul_le_mul h1 hsqT0_le hsqT0_pos.le (by norm_num)).trans (by norm_num)
        have hd : cfg.wTerm * (T0 * Real.sqrt T0) ≤ 1 / 1000 := by
          unfold OdeCfg.wTerm; rw [hT0_def, hz_def]
          have hkap' : cfg.kap0Max ≤ (251 / 10000 : ℝ) * T0 := by
            unfold OdeCfg.kap0Max; rw [hT0_def, hz_def, div_le_iff₀ hz_pos]
            have h1 : (1 / 4 : ℝ) * T0 ^ 4 * cfg.d0 ≤ (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) :=
              mul_le_mul_of_nonneg_left c.hd0_le (by positivity)
            have h2 : (1 / 4 : ℝ) * T0 ^ 4 * (1000001 / 1000000 : ℝ) = ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 := by ring
            have h3 : ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * T0 ^ 3 ≤
                ((1 / 4 : ℝ) * (1000001 / 1000000 : ℝ) * T0) * (z / 10) :=
              mul_le_mul_of_nonneg_left hT3_le (by positivity)
            nlinarith only [h1, h2, h3, hT0_pos, hz_pos]
          have hlam2 : cfg.lam0 ^ 2 ≤ (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hlam_pos.le c.hlam_le 2
          have h1 : (1 / 2 : ℝ) * cfg.kap0Max + T0 ^ 2 / 2 + z * cfg.lam0 ^ 2 / 2 ≤ 1 / 100 := by
            have hzlam : z * cfg.lam0 ^ 2 ≤ ((1 / 2500 : ℝ) ^ 2 / 9) * (1 + (1 / 2 : ℝ) * (1 / 2500 : ℝ) ^ 2) ^ 2 :=
              mul_le_mul (by linarith only [hz_le, hT02_le]) hlam2 (sq_nonneg _) (by positivity)
            linarith only [hkap', hT0_le, hT02_le, hzlam]
          have h2 : T0 * Real.sqrt T0 ≤ (1 / 2500 : ℝ) * (1 / 50 : ℝ) := mul_le_mul hT0_le hsqT0_le hsqT0_pos.le (by norm_num)
          have hnn : 0 ≤ (1 / 2 : ℝ) * cfg.kap0Max + T0 ^ 2 / 2 + z * cfg.lam0 ^ 2 / 2 := by
            have : 0 ≤ cfg.kap0Max := by
              unfold OdeCfg.kap0Max; rw [hT0_def, hz_def]
              have : 0 ≤ cfg.d0 := by linarith only [c.hd0_ge1]
              positivity
            positivity
          exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
        linarith only [ha, hb, hc, hd, show (cfg.lam0 * cfg.wEtaT * T0 + cfg.betaT * cfg.lam0 * z / (cfg.qLoC * T0) +
          (cfg.eRT * T0) ^ 2 / (2 * z) + cfg.wTerm) * (T0 * Real.sqrt T0) =
          cfg.lam0 * cfg.wEtaT * T0 * (T0 * Real.sqrt T0) +
          cfg.betaT * cfg.lam0 * z / (cfg.qLoC * T0) * (T0 * Real.sqrt T0) +
          (cfg.eRT * T0) ^ 2 / (2 * z) * (T0 * Real.sqrt T0) + cfg.wTerm * (T0 * Real.sqrt T0) by ring]
      have hwCap15 : cfg.wCap * (T0 * Real.sqrt T0) ≤ 48 * (1 / 50 : ℝ) := by
        rw [show cfg.wCap * (T0 * Real.sqrt T0) = (cfg.wCap * T0) * Real.sqrt T0 by ring]
        have hCnn : 0 ≤ cfg.wCap * T0 := by
          unfold OdeCfg.wCap OdeCfg.wLCap OdeCfg.wRCap OdeCfg.hRMax
          rw [hT0_def, hz_def]
          have : 0 ≤ cfg.χ_w := c.hV.hχw_nn
          have : 0 ≤ cfg.d0 := by linarith only [c.hd0_ge1]
          have : 0 ≤ cfg.MKHi := by
            unfold OdeCfg.MKHi
            have : 0 ≤ cfg.nmHi := by rw [c.hnmHi_eq]; positivity
            positivity
          positivity
        exact mul_le_mul c.hwCap_T hsqT0_le hsqT0_pos.le (by norm_num)
      have hwW := c.hwWall_T15
      linarith only [hwB0F, hwW, hwCap15]
    · have hwSm : cfg.wSmallThresh * (T0 * Real.sqrt T0) ≤ 1 := by
        unfold OdeCfg.wSmallThresh; rw [hT0_def]
        change (2 * (16 / ((789 / 1000 : ℝ) * T0)) + T0 * (cfg.M0Hi + 2) + cfg.betaT * T0 + 8) * (T0 * Real.sqrt T0) ≤ 1
        have heq : (2 * (16 / ((789 / 1000 : ℝ) * T0)) + T0 * (cfg.M0Hi + 2) + cfg.betaT * T0 + 8) * (T0 * Real.sqrt T0) =
            (32 / (789 / 1000 : ℝ) + cfg.M0Hi * T0 ^ 2 + 2 * T0 ^ 2 + cfg.betaT * T0 ^ 2 + 8 * T0) * Real.sqrt T0 := by
          field_simp [hT0_pos.ne']; ring
        rw [heq]
        have hbT2 : cfg.betaT * T0 ^ 2 ≤ (1026 / 1000 : ℝ) * (1 / 2500 : ℝ) ^ 2 := mul_le_mul c.hbeta_le hT02_le (sq_nonneg T0) (by norm_num)
        have h1 : 32 / (789 / 1000 : ℝ) + cfg.M0Hi * T0 ^ 2 + 2 * T0 ^ 2 + cfg.betaT * T0 ^ 2 + 8 * T0 ≤ 44 := by
          linarith only [c.hM0_T2, hT02_le, hbT2, hT0_le]
        exact (mul_le_mul h1 hsqT0_le hsqT0_pos.le (by norm_num)).trans (by norm_num)
      rw [mul_assoc, hz_def]
      have h1z : 1 + z / 2 ≤ 2 := by linarith only [hz_le, hT02_le]
      have hnn : 0 ≤ cfg.wSmallThresh * (T0 * Real.sqrt T0) := by
        have hwt : 0 ≤ cfg.wSmallThresh := by
          unfold OdeCfg.wSmallThresh
          have h1 : 0 ≤ cfg.χ_w := c.hV.hχw_nn
          have h2 : 0 ≤ cfg.M0Hi := by unfold OdeCfg.M0Hi; positivity
          have h3 : 0 ≤ cfg.T0 * (cfg.M0Hi + 2) := by rw [hT0_def]; positivity
          have h4 : 0 ≤ cfg.betaT * cfg.T0 := by rw [hT0_def]; positivity
          linarith only [h1, h3, h4]
        exact mul_nonneg hwt (mul_nonneg hT0_pos.le hsqT0_pos.le)
      exact (mul_le_mul h1z hwSm hnn (by norm_num)).trans (by norm_num)
  -- Invoke `packTrapezoidInt_ode` with `wallOracleLin_depth1` on `[TendLo, T0]`
  have hO1 : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w := by
    have h1 := wallOracleLin_depth1 (s_lo := (789 / 1000 : ℝ) * T0) (s_hi := T0) (by positivity) hT0_le
    intro χ' z' L' hχ' hχm hz1' hz2'
    exact h1 χ' z' L' hχ' hχm (c.hTend_ge.trans hz1') hz2'
  have hχ_need : cfg.chiNeed ≤ χ := c.hchi_le.trans hχ
  rcases cfg.packTrapezoidInt_ode c.hV hO1 hχ_need W_int with ⟨P, hP⟩
  refine ⟨P, (hP.trans (min_le_right _ _)).trans ?_⟩
  have hmax_le : max cfg.cFull cfg.cPart ≤ ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (z / T0 ^ 2)) * T0 := by
    refine max_le c.hcFull_le (hcPart_le.trans ?_)
    have hnn : 0 ≤ (31 / 10 : ℝ) * (z / T0 ^ 2) * T0 := by positivity
    linarith only [hnn]
  have hmul := mul_le_mul_of_nonneg_right hmax_le (Nat.cast_nonneg (α := ℝ) W_int)
  linarith only [hmul, hwFix_le]

end SquarePacking.UpperBound
