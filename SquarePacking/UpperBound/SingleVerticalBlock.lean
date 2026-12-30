module

public import SquarePacking.UpperBound.TrapezoidChain
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Vertical-Cut Single-Block Trapezoid Engine (`SquarePacking.UpperBound.SingleVerticalBlock`)

Self-contained single-block trapezoid packer exploiting the exact verticality cubic
`2 * v^3 - 3 * z * v^2 - z = 0`, `T = 2 * v / (1 - v^2)` where the bent right slope vanishes
identically (`B.T' = T - B.κ = 0`, `B.d' = 1`):
1. `exists_vertical_T`: proves existence of the exact verticality slope `T ∈ (0, 1/4]` with
   tight root localization `v ∈ ((z / 2)^(1/3), (z / 2)^(1/3) + z)` via the Intermediate Value Theorem;
2. `packTrapezoidSingleBlock_vert`: packs any integer-width trapezoid `rightTrapezoid χ z W_int`
   using a single partial bent-cut block, a `Δ`-aligned zero-waste lower-right integer rectangle,
   a zero-waste bottom integer rectangle, and two slope-`T` walls served by `WallOracleLin T T`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-- Existence of the exact verticality tangent `T = 2 * v / (1 - v^2)` solving `B.T' = 0`
for every `0 < z ≤ 1 / 500`, with tight root localization `v ∈ ((z / 2)^(1/3), (z / 2)^(1/3) + z)`. -/
theorem exists_vertical_T {z : ℝ} (hz0 : 0 < z) (hz_le : z ≤ 1 / 500) :
    ∃ (v T : ℝ) (hT0 : 0 < T) (hT1 : T ≤ 1 / 4),
      let B := mkBentCutParams hT0 hT1 hz0 (by linarith)
      let u : ℝ := (z / 2) ^ ((1 : ℝ) / 3)
      u < v ∧ v < u + z ∧ v ≤ 1 / 9 ∧
      T = 2 * v / (1 - v ^ 2) ∧
      B.lam = (1 + v ^ 2) / (1 - v ^ 2) ∧
      B.q = 2 * v ^ 2 / (1 + v ^ 2) ∧
      B.T' = 0 ∧ B.κ = T ∧ B.d' = 1 := by
  let u : ℝ := (z / 2) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu_cube : u ^ 3 = z / 2 := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ z / 2)]
    norm_num
  have hu_le : u ≤ 1 / 9 - z := by
    have h1 : z / 2 ≤ (1 / 9 - z) ^ 3 := by
      have hge : (109 / 1000 : ℝ) ≤ 1 / 9 - z := by linarith
      have hpow : (109 / 1000 : ℝ) ^ 3 ≤ (1 / 9 - z) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith [show z / 2 ≤ (109 / 1000 : ℝ) ^ 3 by linarith]
    have h2 : u ^ 3 ≤ (1 / 9 - z) ^ 3 := by linarith
    by_contra hgt; push Not at hgt
    have hnn : 0 ≤ 1 / 9 - z := by linarith
    have : (1 / 9 - z) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hgt hnn (by norm_num)
    linarith
  let f : ℝ → ℝ := fun x => 2 * x ^ 3 - 3 * z * x ^ 2 - z
  have hf_cont : ContinuousOn f (Set.Icc u (u + z)) := by
    dsimp only [f]; fun_prop
  have hfu_neg : f u < 0 := by
    dsimp only [f]; nlinarith [hu_cube, sq_pos_of_pos hu_pos]
  have hfuz_pos : 0 < f (u + z) := by
    dsimp only [f]
    have hexp : 2 * (u + z) ^ 3 - 3 * z * (u + z) ^ 2 - z =
        (2 * u ^ 3 - z) + 3 * z * u ^ 2 - z ^ 3 := by ring
    rw [hexp, hu_cube]
    have hu_gt_z : z < u := by
      have h1 : z ^ 3 < u ^ 3 := by rw [hu_cube]; nlinarith [sq_pos_of_pos hz0]
      by_contra hle; push Not at hle
      have : u ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hu_pos.le hle 3
      linarith
    have hsq : z ^ 2 < u ^ 2 := by nlinarith
    nlinarith [hz0]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f u) (f (u + z)) := ⟨hfu_neg.le, hfuz_pos.le⟩
  rcases intermediate_value_Icc (by linarith : u ≤ u + z) hf_cont h0_mem with ⟨v, hv_mem, hfv⟩
  have hv_gt : u < v := lt_of_le_of_ne hv_mem.1 fun heq => by rw [← heq] at hfv; linarith
  have hv_lt : v < u + z := lt_of_le_of_ne hv_mem.2 fun heq => by rw [heq] at hfv; linarith
  have hv_pos : 0 < v := lt_trans hu_pos hv_gt
  have hv_le9 : v ≤ 1 / 9 := by linarith [hv_lt, hu_le]
  have h1mv2_pos : 0 < 1 - v ^ 2 := by nlinarith
  have h1pv2_pos : 0 < 1 + v ^ 2 := by positivity
  let T : ℝ := 2 * v / (1 - v ^ 2)
  have hT0 : 0 < T := div_pos (by linarith) h1mv2_pos
  have hT1 : T ≤ 1 / 4 := by
    dsimp only [T]; rw [div_le_iff₀ h1mv2_pos]; nlinarith
  let B := mkBentCutParams hT0 hT1 hz0 (by linarith)
  have hlam_eq : B.lam = (1 + v ^ 2) / (1 - v ^ 2) := by
    change Real.sqrt (1 + T ^ 2) = (1 + v ^ 2) / (1 - v ^ 2)
    have hsq : 1 + T ^ 2 = ((1 + v ^ 2) / (1 - v ^ 2)) ^ 2 := by
      dsimp only [T]; field_simp [h1mv2_pos.ne']; ring
    rw [hsq, Real.sqrt_sq (div_nonneg h1pv2_pos.le h1mv2_pos.le)]
  have hq_eq : B.q = 2 * v ^ 2 / (1 + v ^ 2) := by
    change 1 - 1 / B.lam = 2 * v ^ 2 / (1 + v ^ 2)
    rw [hlam_eq]; field_simp [h1mv2_pos.ne', h1pv2_pos.ne']; ring
  have hκ_eq_T : B.κ = T := by
    have hid := bentCutParams_identities hT0 hT1 hz0 (by linarith)
    have hκ := hid.2.2.2.2.2.1
    change B.κ = B.q ^ 2 * B.d / z at hκ
    rw [hκ, hq_eq]
    change (2 * v ^ 2 / (1 + v ^ 2)) ^ 2 * (1 + z * T) / z = T
    dsimp only [T]
    field_simp [h1mv2_pos.ne', h1pv2_pos.ne', hz0.ne']
    have hpoly : 2 * v ^ 3 * (1 - v ^ 2 + 2 * v * z) - (1 + v ^ 2) ^ 2 * z =
        (1 - v ^ 2) * (2 * v ^ 3 - 3 * z * v ^ 2 - z) := by ring
    have hzero : 2 * v ^ 3 - 3 * z * v ^ 2 - z = 0 := hfv
    have h1 : 2 * v ^ 3 * (1 - v ^ 2 + 2 * v * z) = (1 + v ^ 2) ^ 2 * z := by
      rw [hzero, mul_zero] at hpoly; linarith
    nlinarith [h1]
  have hT'_eq : B.T' = 0 := by change T - B.κ = 0; linarith
  have hd'_eq : B.d' = 1 := by change 1 + z * B.T' = 1; rw [hT'_eq]; ring
  exact ⟨v, T, hT0, hT1, hv_gt, hv_lt, hv_le9, rfl, hlam_eq, hq_eq, hT'_eq, hκ_eq_T, hd'_eq⟩

/-- Single exact-vertical-cut bent block packer for integer-width right trapezoids.
Given `T` solving `B.T' = 0` (`B.κ = T`, `B.d' = 1`) and a slope-`T` affine wall oracle
`WallOracleLin T T χ_w c_w ov_w`, packs `rightTrapezoid χ z W_int` with a zero-waste bottom
rectangle, a `Δ`-aligned zero-waste lower-right vertical rectangle, one bent-cut block, and
two slope-`T` walls (left + upper-right). -/
theorem packTrapezoidSingleBlock_vert {T z χ χ_w c_w ov_w : ℝ} (W_int : ℕ)
    (hT0 : 0 < T) (hT1 : T ≤ 1 / 4) (hz0 : 0 < z) (hz_le : z ≤ 1 / 400)
    (hT'_zero : (mkBentCutParams hT0 hT1 hz0 (by linarith)).T' = 0)
    (hχw_nn : 0 ≤ χ_w) (hcw_nn : 0 ≤ c_w) (_hovw_nn : 0 ≤ ov_w)
    (hO : WallOracleLin T T χ_w c_w ov_w)
    (hRoom :
      let B := mkBentCutParams hT0 hT1 hz0 (by linarith)
      let M_hi : ℝ := (W_int : ℝ) / B.Z + 1 / B.q + 7
      2 * χ_w + T * M_hi + B.c0 + 5 ≤ (W_int : ℝ))
    (hχ_ge :
      let B := mkBentCutParams hT0 hT1 hz0 (by linarith)
      let M_hi : ℝ := (W_int : ℝ) / B.Z + 1 / B.q + 7
      (M_hi + 4) * B.d + z * (χ_w + 2) + 4 ≤ χ) :
    let B := mkBentCutParams hT0 hT1 hz0 (by linarith)
    let M_hi : ℝ := (W_int : ℝ) / B.Z + 1 / B.q + 7
    let buf : ℝ := 2 * χ_w + T * M_hi + B.c0 + 5
    let Hr_hi : ℝ := 1 / B.q + buf / B.Z + 10
    let wLc : ℝ := χ_w + 2
    let wRc : ℝ := χ_w + 2 + B.c0 + T * Hr_hi
    ∃ P : RegionPacking (rightTrapezoid χ z (W_int : ℝ)),
      rightTrapezoidArea χ z (W_int : ℝ) - (P.card : ℝ) ≤
        (W_int : ℝ) * (B.lam * (B.w + B.q * B.d + z) / B.d) +
          ((W_int : ℝ) / B.Z) * B.c0 + 3 * T +
          c_w * (M_hi + Hr_hi) + 2 * ov_w +
          wLc * (1 + z * wLc) + wRc * (B.d + (1 / 2 : ℝ) * z * wRc) := by
  intro B M_hi buf Hr_hi wLc wRc
  have hz1 : z ≤ 1 / 4 := by linarith
  have hid := bentCutParams_identities hT0 hT1 hz0 hz1
  have hlam_gt1 := hid.1.1
  have hlam_le := hid.1.2.1
  have hlam_pos : 0 < B.lam := by linarith
  have ha_pos := hid.2.1.1
  have haq := hid.2.1.2.2.2.2.2
  have hq_lo := hid.2.2.1.1
  have hq_hi := hid.2.2.1.2
  have hq_pos : 0 < B.q := by nlinarith
  have hd_ge1 := hid.2.2.2.1.1
  have hd_le := hid.2.2.2.1.2.1
  have hd_pos : 0 < B.d := by linarith
  have hw_nn := hid.2.2.2.1.2.2.1
  have hw_le := hid.2.2.2.1.2.2.2
  have hZ_pos := hid.2.2.2.2.1
  have hκ_eq := hid.2.2.2.2.2.1
  have hd_diff := hid.2.2.2.2.2.2.1
  have hqad := hid.2.2.2.2.2.2.2.1
  have hκ_eq_T : B.κ = T := by
    have : B.T' = T - B.κ := rfl; linarith
  have hd'_eq1 : B.d' = 1 := by
    change 1 + z * B.T' = 1; rw [hT'_zero]; ring
  have hMhi_pos : 0 < M_hi := by dsimp only [M_hi]; positivity
  have hc0_pos : 0 < B.c0 := by change 0 < T + (B.lam - 1) + B.κ; linarith
  have hzT_eq : z * T = B.q ^ 2 * B.d := by
    calc z * T = z * B.κ := by rw [hκ_eq_T]
      _ = B.q ^ 2 * B.d := by rw [hκ_eq, mul_div_cancel₀ _ hz0.ne']
  have hz_lt_T : z < T := by
    have hq2 : B.q ^ 2 ≤ (1 / 4 : ℝ) * T ^ 4 := by nlinarith only [hq_hi, hq_pos]
    have hT2 : T ^ 2 ≤ 1 / 16 := by nlinarith only [hT0, hT1]
    have hT4 : T ^ 4 ≤ T ^ 2 / 16 := by nlinarith only [hT2, sq_nonneg T]
    nlinarith only [hzT_eq, hq2, hT4, hd_le, hT0, hT1]
  have hZ_gt1 : 1 < B.Z := by
    have hZeq : B.Z = T / (B.q * B.lam) := by
      change B.q * B.d / (z * B.lam) = T / (B.q * B.lam)
      field_simp [hz0.ne', hlam_pos.ne', hq_pos.ne']; linarith only [hzT_eq]
    rw [hZeq, one_lt_div (mul_pos hq_pos hlam_pos)]
    have hlam2 : B.lam ≤ 2 := by nlinarith only [hlam_le, hT0, hT1]
    nlinarith only [hq_hi, hlam2, hT0, hT1, hq_pos]
  -- Peel off exact zero-waste integer bottom rectangle so `χ' ∈ [χ_need, χ_need + 1]`
  let χ_need : ℝ := (M_hi + 4) * B.d + z * (χ_w + 2) + 4
  have hχneed_nn : 0 ≤ χ_need := by
    dsimp only [χ_need]; nlinarith only [hMhi_pos, hd_pos, hz0, hχw_nn]
  let H_peel : ℕ := Nat.floor (χ - χ_need)
  let χ' : ℝ := χ - (H_peel : ℝ)
  have hHpeel_le : (H_peel : ℝ) ≤ χ - χ_need := Nat.floor_le (by linarith only [hχ_ge])
  have hχ'_lo : χ_need ≤ χ' := by dsimp only [χ']; linarith only [hHpeel_le]
  have hχ'_nn : 0 ≤ χ' := by linarith only [hχneed_nn, hχ'_lo]
  suffices hTop : ∃ P : RegionPacking (rightTrapezoid χ' z (W_int : ℝ)),
      rightTrapezoidArea χ' z (W_int : ℝ) - (P.card : ℝ) ≤
        (W_int : ℝ) * (B.lam * (B.w + B.q * B.d + z) / B.d) +
          ((W_int : ℝ) / B.Z) * B.c0 + 3 * T +
          c_w * (M_hi + Hr_hi) + 2 * ov_w +
          wLc * (1 + z * wLc) + wRc * (B.d + (1 / 2 : ℝ) * z * wRc) by
    rcases hTop with ⟨Ptop, hPtop⟩
    let Pbot := (axisGrid2D W_int H_peel).1
    let Ptop_sh := Ptop.translate (vec2 0 (H_peel : ℝ))
    let Pcomb : RegionPacking (rightTrapezoid χ z (W_int : ℝ)) :=
      Pbot.appendHalfspace Ptop_sh
        (fun x hx => by
          have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
          simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
          exact ⟨h0.1, h0.2, h1.1, by nlinarith only [h1.2, hHpeel_le, hχ'_nn, h0.1, hz0]⟩)
        (fun x hx => by
          rcases hx with ⟨h0, h1, h2, h3⟩
          simp only [Pi.sub_apply, vec2_0, vec2_1, sub_zero] at h0 h1 h2 h3
          exact ⟨h0, h1, by linarith only [h2, Nat.cast_nonneg (α := ℝ) H_peel],
            by dsimp only [χ'] at h3; linarith only [h3]⟩)
        (u := vec2 0 1) (Or.inr one_ne_zero) (H_peel : ℝ)
        (fun x hx => by
          have h1 := hx 1 (Set.mem_univ 1)
          simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
          simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.2)
        (fun x hx => by
          have h2 := hx.2.2.1
          simp only [Pi.sub_apply, vec2_1] at h2
          simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact sub_nonneg.mp h2)
    refine ⟨Pcomb, ?_⟩
    have hcard : (Pcomb.card : ℝ) = (W_int : ℝ) * (H_peel : ℝ) + (Ptop.card : ℝ) := by
      change ((Pbot.card + Ptop.card : ℕ) : ℝ) = _
      dsimp only [Pbot]; rw [(axisGrid2D W_int H_peel).2]; push_cast; ring
    have harea : rightTrapezoidArea χ z (W_int : ℝ) =
        (W_int : ℝ) * (H_peel : ℝ) + rightTrapezoidArea χ' z (W_int : ℝ) := by
      unfold rightTrapezoidArea; dsimp only [χ']; ring
    rw [harea, hcard]; linarith only [hPtop]
  -- Construct the single vertical-cut block on `rightTrapezoid χ' z W_int`
  let H_left : ℕ := Nat.floor χ'
  have hHleft_le : (H_left : ℝ) ≤ χ' := Nat.floor_le hχ'_nn
  have hHleft_gt : χ' - 1 < (H_left : ℝ) := by
    dsimp only [H_left]; linarith only [Nat.lt_floor_add_one χ']
  let C0_init : ℝ := T * (H_left : ℝ) + χ_w + 1
  let r0 : ℝ := (χ' + z * C0_init - B.w) / B.d
  let M_min : ℕ := Nat.ceil ((W_int : ℝ) / B.Z) + 4
  have hMmin_ge_WZ : (W_int : ℝ) / B.Z + 4 ≤ (M_min : ℝ) := by
    dsimp only [M_min]; push_cast; linarith only [Nat.le_ceil ((W_int : ℝ) / B.Z)]
  have hMmin_lt : (M_min : ℝ) < (W_int : ℝ) / B.Z + 5 := by
    dsimp only [M_min]; push_cast; linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (W_int : ℝ) / B.Z)]
  have hr0_ge : (M_hi + 2 : ℝ) ≤ r0 := by
    dsimp only [r0, C0_init]
    rw [le_div_iff₀ hd_pos]
    have h1 : (M_hi + 2) * B.d ≤ χ' - B.w := by
      dsimp only [χ_need] at hχ'_lo
      have hzw : 0 ≤ z * (χ_w + 2) := by positivity
      nlinarith only [hχ'_lo, hzw, hw_le, hd_ge1, hT1]
    have h2 : 0 ≤ z * (T * (H_left : ℝ) + χ_w + 1) := by positivity
    linarith only [h1, h2]
  have hr0_nn : 0 ≤ r0 := by linarith only [hr0_ge, hMhi_pos]
  let N0 : ℕ := Nat.ceil (r0 + (M_min : ℝ) * B.q)
  have hN0_ge : r0 + (M_min : ℝ) * B.q ≤ (N0 : ℝ) := Nat.le_ceil _
  have hN0_lt : (N0 : ℝ) < r0 + (M_min : ℝ) * B.q + 1 :=
    Nat.ceil_lt_add_one (add_nonneg hr0_nn (mul_nonneg (Nat.cast_nonneg _) hq_pos.le))
  let M : ℕ := Nat.ceil (((N0 : ℝ) - r0) / B.q)
  have hM_ge_div : ((N0 : ℝ) - r0) / B.q ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt_div : (M : ℝ) < ((N0 : ℝ) - r0) / B.q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hN0_ge, mul_nonneg (Nat.cast_nonneg (α := ℝ) M_min) hq_pos.le]) hq_pos.le)
  have hM_ge_min : M_min ≤ M := by
    have : (M_min : ℝ) ≤ (M : ℝ) := by
      calc (M_min : ℝ) = ((M_min : ℝ) * B.q) / B.q := by field_simp [hq_pos.ne']
        _ ≤ ((N0 : ℝ) - r0) / B.q := div_le_div_of_nonneg_right (by linarith only [hN0_ge]) hq_pos.le
        _ ≤ (M : ℝ) := hM_ge_div
    exact_mod_cast this
  have hM_lt_m1 : (M : ℝ) < M_hi - 1 := by
    have h1 : ((N0 : ℝ) - r0) / B.q < (M_min : ℝ) + 1 / B.q := by
      rw [div_lt_iff₀ hq_pos]
      have : ((M_min : ℝ) + 1 / B.q) * B.q = (M_min : ℝ) * B.q + 1 := by field_simp [hq_pos.ne']
      linarith only [hN0_lt, this]
    dsimp only [M_hi]; linarith only [hM_lt_div, h1, hMmin_lt]
  have hM_le_hi : (M : ℝ) ≤ M_hi := by linarith only [hM_lt_m1]
  have hMN : M ≤ N0 := by
    have : (M : ℝ) ≤ (N0 : ℝ) := by
      have : 0 ≤ (M_min : ℝ) * B.q := by positivity
      linarith only [hM_le_hi, hr0_ge, hN0_ge, this]
    exact_mod_cast this
  let Y0 : ℕ := N0 - M
  have hY0_cast : (Y0 : ℝ) = (N0 : ℝ) - (M : ℝ) := Nat.cast_sub hMN
  have hHleft_sub_Y0_le : (H_left : ℝ) - (Y0 : ℝ) ≤ M_hi := by
    have hr0_ge_H : (H_left : ℝ) - 1 ≤ r0 := by
      dsimp only [r0, C0_init]
      rw [le_div_iff₀ hd_pos]
      have h1 : (H_left : ℝ) * B.d = (H_left : ℝ) + z * (T * (H_left : ℝ)) := by
        change (H_left : ℝ) * (1 + z * T) = _; ring
      have h2 : 0 ≤ z * (χ_w + 1) := by positivity
      linarith only [h1, h2, hHleft_le, hw_le, hd_ge1, hT1]
    have : 0 ≤ (M_min : ℝ) * B.q := by positivity
    linarith only [hY0_cast, hN0_ge, hr0_ge_H, hM_lt_m1, this]
  have hY0_le_Hleft : Y0 ≤ H_left := by
    have hr0_le_H : r0 ≤ (H_left : ℝ) + 1 + z * (χ_w + 1) := by
      dsimp only [r0, C0_init]
      rw [div_le_iff₀ hd_pos]
      have h1 : (H_left : ℝ) * B.d = (H_left : ℝ) + z * (T * (H_left : ℝ)) := by
        change (H_left : ℝ) * (1 + z * T) = _; ring
      have h2 : 1 + z * (χ_w + 1) ≤ (1 + z * (χ_w + 1)) * B.d := by
        nlinarith only [hd_ge1, show 0 ≤ z * (χ_w + 1) by positivity]
      linarith only [h1, h2, hHleft_gt, hw_nn]
    have hM_big : 2 + z * (χ_w + 1) ≤ (M : ℝ) * (1 - B.q) := by
      have hW_ge : 2 * χ_w + 5 ≤ (W_int : ℝ) := by
        have : 0 ≤ T * M_hi + B.c0 := by positivity
        linarith only [hRoom, this]
      have hZ_eq : (W_int : ℝ) / B.Z = (W_int : ℝ) * z * B.lam / (B.q * B.d) := by
        change (W_int : ℝ) / (B.q * B.d / (z * B.lam)) = _
        field_simp [hq_pos.ne', hd_pos.ne', hz0.ne', hlam_pos.ne']
      have hqd_le : B.q * B.d ≤ 1 / 16 := by nlinarith only [hq_hi, hd_le, hT0, hT1, hq_pos]
      have hM_ge_Wz : 16 * ((W_int : ℝ) * z) + 4 ≤ (M : ℝ) := by
        have hM1 : (W_int : ℝ) / B.Z + 4 ≤ (M : ℝ) := hMmin_ge_WZ.trans (by exact_mod_cast hM_ge_min)
        rw [hZ_eq] at hM1
        have h1 : 16 * ((W_int : ℝ) * z) ≤ (W_int : ℝ) * z * B.lam / (B.q * B.d) := by
          rw [le_div_iff₀ (mul_pos hq_pos hd_pos)]
          have hnn : 0 ≤ (W_int : ℝ) * z := by positivity
          nlinarith only [hnn, hlam_gt1, hqd_le]
        linarith only [hM1, h1]
      have hq_le32 : B.q ≤ 1 / 32 := by nlinarith only [hq_hi, hT0, hT1]
      nlinarith only [hW_ge, hM_ge_Wz, hq_le32, hz0, hχw_nn]
    have hMmin_le_M : (M_min : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_min
    have hY0_R : (Y0 : ℝ) ≤ (H_left : ℝ) := by
      have : (M_min : ℝ) * B.q ≤ (M : ℝ) * B.q := mul_le_mul_of_nonneg_right hMmin_le_M hq_pos.le
      linarith only [hY0_cast, hN0_lt, hr0_le_H, hM_big, this]
    exact_mod_cast hY0_R
  -- Initial phase `η0 ∈ [0, q * d)` and `Δ`-alignment to make `s + P + c0 = xR ∈ ℕ`
  let s0 : ℝ := C0_init - T * (Y0 : ℝ)
  let η0 : ℝ := (χ' - (Y0 : ℝ)) + z * s0 - (M : ℝ) * B.a * B.d - B.w
  have hη0_eq : η0 = B.d * (r0 - (N0 : ℝ) + (M : ℝ) * B.q) := by
    have h1 : χ' + z * C0_init - B.w = r0 * B.d := (div_eq_iff hd_pos.ne').mp rfl
    dsimp only [η0, s0]
    have h2 : (χ' - (Y0 : ℝ)) + z * (C0_init - T * (Y0 : ℝ)) - (M : ℝ) * B.a * B.d - B.w =
        (χ' + z * C0_init - B.w) - (Y0 : ℝ) * B.d - (M : ℝ) * B.a * B.d := by
      change _ = _ - (Y0 : ℝ) * (1 + z * T) - _; ring
    rw [h2, h1, hY0_cast, show B.a = 1 - B.q by linarith only [haq]]; ring
  have hη0_nn : 0 ≤ η0 := by
    rw [hη0_eq]; exact mul_nonneg hd_pos.le (by linarith only [(div_le_iff₀ hq_pos).mp hM_ge_div])
  have hη0_lt : η0 < B.q * B.d := by
    rw [hη0_eq]
    have h1 : r0 - (N0 : ℝ) + (M : ℝ) * B.q < B.q := by
      have := (lt_div_iff₀ hq_pos).mp (by linarith only [hM_lt_div] : (M : ℝ) - 1 < ((N0 : ℝ) - r0) / B.q)
      linarith only [this]
    nlinarith only [h1, hd_pos]
  have hs0_le : s0 ≤ χ_w + 1 + T * M_hi := by
    dsimp only [s0, C0_init]
    have h1 : T * (H_left : ℝ) - T * (Y0 : ℝ) = T * ((H_left : ℝ) - (Y0 : ℝ)) := by ring
    nlinarith only [h1, hHleft_sub_Y0_le, hT0]
  have hs0_ge : χ_w + 1 ≤ s0 := by
    dsimp only [s0, C0_init]
    have h1 : (Y0 : ℝ) ≤ (H_left : ℝ) := by exact_mod_cast hY0_le_Hleft
    nlinarith only [h1, hT0]
  let P_avail : ℝ := (W_int : ℝ) - s0 - B.c0 - χ_w - 1
  have hPavail_ge : 3 ≤ P_avail := by dsimp only [P_avail]; linarith only [hRoom, hs0_le]
  let P : ℕ := Nat.floor P_avail
  have hP_le_avail : (P : ℝ) ≤ P_avail := Nat.floor_le (by linarith only [hPavail_ge])
  have hP_gt_avail : P_avail - 1 < (P : ℝ) := by dsimp only [P]; linarith only [Nat.lt_floor_add_one P_avail]
  have hP_ge1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by linarith only [hPavail_ge, hP_gt_avail]
    exact_mod_cast this
  have hP_le_W : (P : ℝ) ≤ (W_int : ℝ) := by
    dsimp only [P_avail] at hP_le_avail; linarith only [hP_le_avail, hs0_ge, hc0_pos, hχw_nn]
  have hP_le_MZ_sub : (P : ℝ) ≤ ((M : ℝ) - 4) * B.Z := by
    have h1 : (W_int : ℝ) / B.Z ≤ (M : ℝ) - 4 := by
      have : (M_min : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_min
      linarith only [hMmin_ge_WZ, this]
    have h2 : (W_int : ℝ) ≤ ((M : ℝ) - 4) * B.Z := (div_le_iff₀ hZ_pos).mp h1
    linarith only [hP_le_W, h2]
  have hP_le_MZ : (P : ℝ) ≤ (M : ℝ) * B.Z := by linarith only [hP_le_MZ_sub, hZ_pos]
  let xR : ℕ := Nat.ceil (s0 + (P : ℝ) + B.c0)
  have hxR_ge : s0 + (P : ℝ) + B.c0 ≤ (xR : ℝ) := Nat.le_ceil _
  have hxR_lt : (xR : ℝ) < s0 + (P : ℝ) + B.c0 + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hs0_ge, hχw_nn, hc0_pos, Nat.cast_nonneg (α := ℝ) P])
  have hxR_le_W : (xR : ℝ) + χ_w ≤ (W_int : ℝ) := by
    dsimp only [P_avail] at hP_le_avail; linarith only [hxR_lt, hP_le_avail]
  have hxR_le_WN : xR ≤ W_int := by exact_mod_cast (by linarith only [hxR_le_W, hχw_nn] : (xR : ℝ) ≤ (W_int : ℝ))
  let Δ : ℝ := (xR : ℝ) - (s0 + (P : ℝ) + B.c0)
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hxR_ge]
  have hΔ_lt1 : Δ < 1 := by dsimp only [Δ]; linarith only [hxR_lt]
  let s : ℝ := s0 + Δ
  let C0 : ℝ := C0_init + Δ
  have hs_eq : s = C0 - T * (Y0 : ℝ) := by dsimp only [s, C0, s0]; ring
  have hxR_eq : s + (P : ℝ) + B.c0 = (xR : ℝ) := by dsimp only [s, Δ]; ring
  let η : ℝ := (χ' - (Y0 : ℝ)) + z * s - (M : ℝ) * B.a * B.d - B.w
  have hη_eq : η = η0 + z * Δ := by dsimp only [η, η0, s]; ring
  have hη_nn : 0 ≤ η := by rw [hη_eq]; linarith only [hη0_nn, mul_nonneg hz0.le hΔ_nn]
  have hη_lt : η < B.q * B.d + z := by rw [hη_eq]; nlinarith only [hη0_lt, hΔ_lt1, hz0]
  -- Upper right cut line `C_hi` and its exact roof intersection `y_top_R`
  let J_s : ℕ := Nat.floor (((P : ℝ) - 1) / B.Z)
  have hJs_le_div : (J_s : ℝ) ≤ ((P : ℝ) - 1) / B.Z := by
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge1
    exact Nat.floor_le (div_nonneg (by linarith only [hP1]) hZ_pos.le)
  have hJs_gt_div : ((P : ℝ) - 1) / B.Z - 1 < (J_s : ℝ) := by
    dsimp only [J_s]; linarith only [Nat.lt_floor_add_one (((P : ℝ) - 1) / B.Z)]
  have hJs_le_M4 : (J_s : ℝ) ≤ (M : ℝ) - 4 := by
    have h1 : ((P : ℝ) - 1) / B.Z ≤ (M : ℝ) - 4 := (div_le_iff₀ hZ_pos).mpr (by linarith only [hP_le_MZ_sub])
    linarith only [hJs_le_div, h1]
  let C_hi : ℝ := s + (P : ℝ) * B.lam + T * (Y0 : ℝ)
  let y_top_R : ℝ := (χ' + z * C_hi) / B.d
  have hytop_eq : y_top_R = (Y0 : ℝ) + (M : ℝ) - B.q * ((M : ℝ) - (P : ℝ) / B.Z) + (η + B.w) / B.d := by
    have hzlam : z * B.lam / B.d = B.q / B.Z := by
      change z * B.lam / B.d = B.q / (B.q * B.d / (z * B.lam))
      field_simp [hq_pos.ne', hd_pos.ne', hz0.ne', hlam_pos.ne']
    have hnum : χ' + z * C_hi = (Y0 : ℝ) * B.d + (M : ℝ) * B.a * B.d + (η + B.w) + z * ((P : ℝ) * B.lam) := by
      have hd_def : B.d = 1 + z * T := rfl
      dsimp only [C_hi, η]; rw [hd_def]; ring
    dsimp only [y_top_R]
    rw [hnum]
    have h1 : ((Y0 : ℝ) * B.d + (M : ℝ) * B.a * B.d + (η + B.w) + z * ((P : ℝ) * B.lam)) / B.d =
        (Y0 : ℝ) + (M : ℝ) * B.a + (η + B.w) / B.d + (P : ℝ) * (z * B.lam / B.d) := by
      field_simp [hd_pos.ne']
    rw [h1, hzlam, show B.a = 1 - B.q by linarith only [haq]]
    ring
  have hytop_nn : 0 ≤ y_top_R := by
    rw [hytop_eq]
    have hMP : 0 ≤ (M : ℝ) - (P : ℝ) / B.Z := by linarith only [(div_le_iff₀ hZ_pos).mpr hP_le_MZ]
    have hMq : B.q * ((M : ℝ) - (P : ℝ) / B.Z) ≤ (M : ℝ) := by
      have hq1 : B.q ≤ 1 := by nlinarith only [hq_hi, hT0, hT1]
      nlinarith only [hq1, hMP, show 0 ≤ (P : ℝ) / B.Z by positivity]
    have hηw_nn : 0 ≤ (η + B.w) / B.d := by positivity
    linarith only [Nat.cast_nonneg (α := ℝ) Y0, hMq, hηw_nn]
  let H_R : ℕ := Nat.floor y_top_R
  have hHR_le_ytop : (H_R : ℝ) ≤ y_top_R := Nat.floor_le hytop_nn
  have hHR_gt_ytop : y_top_R - 1 < (H_R : ℝ) := by
    dsimp only [H_R]; linarith only [Nat.lt_floor_add_one y_top_R]
  have hY0Js_le_HR : Y0 + J_s ≤ H_R := by
    have h1 : (Y0 : ℝ) + (J_s : ℝ) + 1 ≤ y_top_R := by
      rw [hytop_eq]
      have h1' : (M : ℝ) - (P : ℝ) / B.Z ≤ (M : ℝ) - (J_s : ℝ) := by
        have : (J_s : ℝ) ≤ (P : ℝ) / B.Z :=
          hJs_le_div.trans (div_le_div_of_nonneg_right (by linarith only []) hZ_pos.le)
        linarith only [this]
      have hq_le32 : B.q ≤ 1 / 32 := by nlinarith only [hq_hi, hT0, hT1]
      have hnn : 0 ≤ (η + B.w) / B.d := by positivity
      nlinarith only [h1', hJs_le_M4, hq_pos, hq_le32, hnn]
    have : ((Y0 + J_s : ℕ) : ℝ) ≤ (H_R : ℝ) := by push_cast; linarith only [h1, hHR_gt_ytop]
    exact_mod_cast this
  have hHR_sub_le : ((H_R - (Y0 + J_s) : ℕ) : ℝ) ≤ Hr_hi := by
    rw [Nat.cast_sub hY0Js_le_HR, Nat.cast_add]
    have hytop_le : y_top_R ≤ (Y0 : ℝ) + (M : ℝ) + 1 := by
      rw [hytop_eq]
      have hMP : 0 ≤ (M : ℝ) - (P : ℝ) / B.Z := by linarith only [(div_le_iff₀ hZ_pos).mpr hP_le_MZ]
      have hηw : (η + B.w) / B.d ≤ 1 := by
        rw [div_le_one hd_pos]
        have hqd : B.q * B.d ≤ 1 / 16 := by nlinarith only [hq_hi, hd_le, hT0, hT1, hq_pos]
        linarith only [hη_lt, hqd, hw_le, hd_ge1, hT1, hz_le]
      nlinarith only [hMP, hηw, hq_pos]
    have hP_ge_Wbuf : (W_int : ℝ) - buf ≤ (P : ℝ) := by
      dsimp only [buf, P_avail] at *; linarith only [hP_gt_avail, hs0_le]
    have hJs_ge : ((W_int : ℝ) - buf - 1) / B.Z - 1 ≤ (J_s : ℝ) := by
      have : ((W_int : ℝ) - buf - 1) / B.Z ≤ ((P : ℝ) - 1) / B.Z :=
        div_le_div_of_nonneg_right (by linarith only [hP_ge_Wbuf]) hZ_pos.le
      linarith only [this, hJs_gt_div]
    have hsplit : ((W_int : ℝ) - buf - 1) / B.Z = (W_int : ℝ) / B.Z - buf / B.Z - 1 / B.Z := by ring
    have h1Z : 1 / B.Z ≤ 1 := (div_le_one hZ_pos).mpr hZ_gt1.le
    dsimp only [Hr_hi, M_hi] at *; linarith only [hHR_le_ytop, hytop_le, hM_le_hi, hJs_ge, hsplit, h1Z]
  -- Assemble the 5 pairwise interior-disjoint region packings!
  let P_bot := (axisGrid2D W_int Y0).1
  have hLwall_base : χ_w ≤ C0 - T * (H_left : ℝ) := by dsimp only [C0, C0_init]; linarith only [hΔ_nn]
  rcases packLeftWall_of_oracleLin hO Y0 H_left hY0_le_Hleft (by linarith only [hLwall_base, hχw_nn]) hLwall_base le_rfl le_rfl
    with ⟨P_lwall, hPlwall⟩
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by
      have h1 : (M_min : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_min
      linarith only [h1, hMmin_ge_WZ, show 0 ≤ (W_int : ℝ) / B.Z by positivity]
    exact_mod_cast this
  rcases bentCutBlock_pack hT0 hT1 hz0 hz1 Y0 M P hM_ge1 hP_ge1 hP_le_MZ hη_nn with ⟨P_blk, hPblk_card⟩
  let P_rlo0 := (axisGrid2D (W_int - xR) J_s).1
  let Ω_rlo : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | (xR : ℝ) ≤ x 0 ∧ x 0 ≤ (W_int : ℝ) ∧ (Y0 : ℝ) ≤ x 1 ∧ x 1 ≤ ((Y0 + J_s : ℕ) : ℝ)}
  let P_rlo : RegionPacking Ω_rlo := (P_rlo0.translate (vec2 (xR : ℝ) (Y0 : ℝ))).mono (fun x hx => by
    have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
    simp only [Pi.sub_apply, vec2_0, vec2_1, Set.mem_Icc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [Nat.cast_sub hxR_le_WN] at h0
    dsimp only [Ω_rlo]; rw [Nat.cast_add]
    exact ⟨by linarith only [h0.1], by linarith only [h0.2], by linarith only [h1.1], by linarith only [h1.2]⟩)
  have hChi_at_Js : C_hi - T * ((Y0 + J_s : ℕ) : ℝ) ≤ (xR : ℝ) := by
    have hfl : ((P : ℝ) - 1) / B.Z < (J_s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hPlt : (P : ℝ) - 1 < ((J_s : ℝ) + 1) * B.Z := (div_lt_iff₀ hZ_pos).mp hfl
    have hPlam : (P : ℝ) * (B.lam - 1) ≤ ((J_s : ℝ) + 1) * B.κ + (B.lam - 1) := by
      have h1 : (P : ℝ) ≤ ((J_s : ℝ) + 1) * B.Z + 1 := by linarith only [hPlt]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hlam_gt1] : 0 ≤ B.lam - 1)
      have hκd : B.κ = (B.lam - 1) * B.Z := rfl
      rw [hκd]; linarith only [h2]
    rw [← hxR_eq]; dsimp only [C_hi]; rw [Nat.cast_add]
    have hc0d : B.c0 = T + (B.lam - 1) + B.κ := rfl
    have hPexp : (P : ℝ) * (B.lam - 1) = (P : ℝ) * B.lam - (P : ℝ) := by ring
    have hTexp : T * ((Y0 : ℝ) + (J_s : ℝ)) = T * (Y0 : ℝ) + T * (J_s : ℝ) := by ring
    have hκexp : ((J_s : ℝ) + 1) * B.κ = T * (J_s : ℝ) + T := by rw [hκ_eq_T]; ring
    linarith only [hPlam, hc0d, hκ_eq_T, hPexp, hTexp, hκexp, hT0]
  have hRhi_base : χ_w ≤ (W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ)) := by linarith only [hxR_le_W, hChi_at_Js]
  rcases packRightWall_of_oracleLin hO (Y0 + J_s) H_R hY0Js_le_HR (by linarith only [hRhi_base, hχw_nn]) hRhi_base le_rfl le_rfl
    with ⟨P_rhi, hPrhi⟩
  -- Containment and disjointness inside `{y ≥ Y0} ∩ rightTrapezoid χ' z W_int`
  let Ω_top : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (W_int : ℝ) ∧ (Y0 : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + z * x 0}
  let Ω_lb : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x ∈ Ω_top ∧ x 0 ≤ (xR : ℝ) ∧ (((Y0 + J_s : ℕ) : ℝ) < x 1 → x 0 + T * x 1 ≤ C_hi)}
  let P_lb : RegionPacking Ω_lb :=
    P_lwall.appendHalfspace P_blk
      (fun x hx => by
        have hx0_le : x 0 ≤ (xR : ℝ) := by
          have h1 : x 0 ≤ C0 - T * (Y0 : ℝ) := by nlinarith only [hx.2.1, hx.2.2.1, hT0]
          linarith only [h1, hs_eq, hxR_eq, hc0_pos, Nat.cast_nonneg (α := ℝ) P]
        refine ⟨⟨hx.1, hx0_le.trans (by exact_mod_cast hxR_le_WN), hx.2.2.1,
          by linarith only [hx.2.2.2, hHleft_le, mul_nonneg hz0.le hx.1]⟩, hx0_le, fun _ => ?_⟩
        dsimp only [C_hi]; linarith only [hx.2.1, hs_eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) P) hlam_pos.le])
      (fun x hx => by
        have hx0_ge : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_lt : x 1 ≤ χ' := by nlinarith only [hx.2.1, hz0, hneg]
          have h1 : T * (x 1 - (Y0 : ℝ)) ≤ T * ((H_left : ℝ) - (Y0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_lt, hHleft_gt]) hT0.le
          have hC0 : C0 - T * (H_left : ℝ) = χ_w + 1 + Δ := by dsimp only [C0, C0_init]; ring
          have hTexp : T * ((H_left : ℝ) - (Y0 : ℝ) + 1) = T * (H_left : ℝ) - T * (Y0 : ℝ) + T := by ring
          linarith only [hs_eq, hx.2.2.1, h1, hC0, hTexp, hneg, hχw_nn, hΔ_nn, hT1]
        have hx0_le : x 0 ≤ (xR : ℝ) := by
          have h := hx.2.2.2.1
          rw [hT'_zero, zero_mul, add_zero, hxR_eq] at h; exact h
        refine ⟨⟨hx0_ge, hx0_le.trans (by exact_mod_cast hxR_le_WN), hx.1, hx.2.1⟩, hx0_le, fun hgt => ?_⟩
        rw [Nat.cast_add] at hgt
        have h : x 0 + T * (x 1 - (Y0 : ℝ)) ≤ s + (P : ℝ) * B.lam :=
          hx.2.2.2.2 (show (J_s : ℝ) < x 1 - (Y0 : ℝ) by linarith only [hgt])
        have hTexp : T * (x 1 - (Y0 : ℝ)) = T * x 1 - T * (Y0 : ℝ) := by ring
        dsimp only [C_hi]; linarith only [h, hTexp])
      (u := vec2 1 T) (Or.inl one_ne_zero) C0
      (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; linarith only [hx.2.1])
      (fun x hx => by
        simp only [dot2, vec2_0, vec2_1, one_mul]
        have h1 : T * (x 1 - (Y0 : ℝ)) = T * x 1 - T * (Y0 : ℝ) := by ring
        change C0 ≤ x 0 + T * x 1
        linarith only [hx.2.2.1, hs_eq, h1])
  have hYJs_le_roof_xR : ((Y0 + J_s : ℕ) : ℝ) ≤ χ' + z * (xR : ℝ) := by
    have hZJs : B.Z * (J_s : ℝ) ≤ (P : ℝ) - 1 := by
      have := (le_div_iff₀ hZ_pos).mp hJs_le_div; linarith only [this]
    have hcancel : B.a * B.d + z * B.Z = 1 := by
      have ha1 : B.a = 1 - B.q := by linarith only [haq]
      have hzκ : z * B.κ = B.q ^ 2 * B.d := by rw [hκ_eq, mul_div_cancel₀ _ hz0.ne']
      have h1' : B.a * B.d + z * B.Z = (1 - B.q ^ 2) * B.d := by rw [← hqad, ha1]; ring
      have h2' : (1 - B.q ^ 2) * B.d = B.d' := by linarith only [hd_diff, hzκ]
      linarith only [h1', h2', hd'_eq1]
    have hMJ : (0 : ℝ) ≤ (M : ℝ) - (J_s : ℝ) := by linarith only [hJs_le_M4]
    have hdiff : (χ' + z * (xR : ℝ)) - ((Y0 : ℝ) + (J_s : ℝ)) =
        η + ((M : ℝ) - (J_s : ℝ)) * (B.a * B.d) + B.w +
          (J_s : ℝ) * (B.a * B.d + z * B.Z - 1) + z * ((xR : ℝ) - s - B.Z * (J_s : ℝ)) := by
      dsimp only [η]; ring
    rw [hcancel, sub_self, mul_zero, add_zero] at hdiff
    have hxR_sub : 0 ≤ (xR : ℝ) - s - B.Z * (J_s : ℝ) := by linarith only [hxR_eq, hZJs, hc0_pos]
    rw [Nat.cast_add]
    have hterm_ad : 0 ≤ ((M : ℝ) - (J_s : ℝ)) * (B.a * B.d) := mul_nonneg hMJ (mul_nonneg ha_pos.le hd_pos.le)
    have hterm_z : 0 ≤ z * ((xR : ℝ) - s - B.Z * (J_s : ℝ)) := mul_nonneg hz0.le hxR_sub
    linarith only [hdiff, hη_nn, hterm_ad, hw_nn, hterm_z]
  -- Glue `P_lb` with `P_rlo` across vertical line `x = xR`
  let Ω_mid : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x ∈ Ω_top ∧ (((Y0 + J_s : ℕ) : ℝ) < x 1 → x 0 + T * x 1 ≤ C_hi)}
  let P_mid : RegionPacking Ω_mid :=
    P_lb.appendHalfspace P_rlo
      (fun x hx => ⟨hx.1, hx.2.2⟩)
      (fun x hx => ⟨⟨(Nat.cast_nonneg xR).trans hx.1, hx.2.1, hx.2.2.1,
        by nlinarith only [hYJs_le_roof_xR, hx.1, hx.2.2.2, hz0]⟩, fun hgt => by linarith only [hx.2.2.2, hgt]⟩)
      (u := vec2 1 0) (Or.inl one_ne_zero) (xR : ℝ)
      (fun x hx => by simp only [dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]; exact hx.2.1)
      (fun x hx => by simp only [dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]; exact hx.1)
  -- Glue `P_mid` with `P_rhi` into `Ω_top` (separated because `P_rhi` open squares have `y > Y0 + J_s` AND `x + T y > C_hi`)
  let P_upper : RegionPacking Ω_top :=
    P_mid.append P_rhi
      (fun x hx => hx.1)
      (fun x hx => by
        have hx1_le_roof : x 1 ≤ χ' + z * x 0 := by
          have h1 : x 1 ≤ y_top_R := hx.2.2.2.trans hHR_le_ytop
          have h2 : y_top_R * B.d = χ' + z * C_hi := div_mul_cancel₀ _ hd_pos.ne'
          have h3 : (1 + z * T) * x 1 ≤ χ' + z * C_hi := by
            change B.d * x 1 ≤ χ' + z * C_hi; nlinarith only [h1, h2, hd_pos]
          nlinarith only [h3, hx.1, hz0]
        have hx0_ge0 : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_le_χ : x 1 ≤ χ' := by nlinarith only [hx1_le_roof, hz0, hneg]
          have hC0_le_Chi : C0 ≤ C_hi := by
            dsimp only [C_hi]; linarith only [hs_eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) P) hlam_pos.le]
          have hC0 : C0 - T * (H_left : ℝ) = χ_w + 1 + Δ := by dsimp only [C0, C0_init]; ring
          have hTx : T * x 1 ≤ T * ((H_left : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_le_χ, hHleft_gt]) hT0.le
          have hTexp : T * ((H_left : ℝ) + 1) = T * (H_left : ℝ) + T := by ring
          linarith only [hx.1, hC0_le_Chi, hC0, hTx, hTexp, hneg, hχw_nn, hΔ_nn, hT1]
        exact ⟨hx0_ge0, hx.2.1,
          by have : (Y0 : ℝ) ≤ ((Y0 + J_s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right Y0 J_s
             linarith only [this, hx.2.2.1],
          hx1_le_roof⟩)
      (fun i j => by
        rw [Set.disjoint_left]; intro x hxi hxj
        have hy_gt : ((Y0 + J_s : ℕ) : ℝ) < x 1 := by
          have h := openRegion_strict_halfspace_ge (P_rhi.squares j) (u := vec2 0 1) (Or.inr one_ne_zero)
            (fun y hy => by simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact (P_rhi.hIn j hy).2.2.1) hxj
          simpa [dot2] using h
        have hline_gt : C_hi < x 0 + T * x 1 := by
          have h := openRegion_strict_halfspace_ge (P_rhi.squares j) (u := vec2 1 T) (Or.inl one_ne_zero) (c := C_hi)
            (fun y hy => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; linarith only [(P_rhi.hIn j hy).1]) hxj
          simpa [dot2] using h
        have hline_le : x 0 + T * x 1 ≤ C_hi :=
          (P_mid.hIn i ((P_mid.squares i).openRegion_subset_closedRegion hxi)).2 hy_gt
        linarith only [hline_gt, hline_le])
  -- Finally glue `P_bot` and `P_upper` across `y = Y0` into `rightTrapezoid χ' z W_int`
  let P_all : RegionPacking (rightTrapezoid χ' z (W_int : ℝ)) :=
    P_bot.appendHalfspace P_upper
      (fun x hx => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        have hY0_le : (Y0 : ℝ) ≤ χ' := (by exact_mod_cast hY0_le_Hleft : (Y0 : ℝ) ≤ (H_left : ℝ)).trans hHleft_le
        exact ⟨h0.1, h0.2, h1.1, by nlinarith only [h1.2, hY0_le, h0.1, hz0]⟩)
      (fun x hx => ⟨hx.1, hx.2.1, (Nat.cast_nonneg Y0).trans hx.2.2.1, hx.2.2.2⟩)
      (u := vec2 0 1) (Or.inr one_ne_zero) (Y0 : ℝ)
      (fun x hx => by
        have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.2)
      (fun x hx => by
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact hx.2.2.1)
  refine ⟨P_all, ?_⟩
  -- Exact area accounting via the four identities in `TrapezoidChain`!
  have hcard : (P_all.card : ℝ) =
      (W_int : ℝ) * (Y0 : ℝ) + (P_lwall.card : ℝ) + (M : ℝ) * (P : ℝ) +
        ((W_int : ℝ) - (xR : ℝ)) * (J_s : ℝ) + (P_rhi.card : ℝ) := by
    have hbot_c : (P_bot.card : ℝ) = (W_int : ℝ) * (Y0 : ℝ) := by
      dsimp only [P_bot]; rw [(axisGrid2D W_int Y0).2]; push_cast; ring
    have hrlo_c : (P_rlo.card : ℝ) = ((W_int : ℝ) - (xR : ℝ)) * (J_s : ℝ) := by
      change ((P_rlo0.card : ℕ) : ℝ) = _
      dsimp only [P_rlo0]; rw [(axisGrid2D (W_int - xR) J_s).2, Nat.cast_mul, Nat.cast_sub hxR_le_WN]
    change (((P_bot.card + (((P_lwall.card + P_blk.card) + P_rlo.card) + P_rhi.card) : ℕ) : ℝ)) = _
    rw [hPblk_card]; push_cast; linarith only [hbot_c, hrlo_c]
  -- 1. Left wall identity
  have hL_id := trapCutArea_left_wall_le (C := C0) hT0.le hz0.le Y0 H_left hY0_le_Hleft hHleft_le (by linarith only [hLwall_base, hχw_nn])
  -- 2. Partial block exact identity (with zero corner-cap term!)
  have hB_id := trapCutArea_partial_block_identity hT0 hT1 hz0 hz1 Y0 M P J_s (χ := χ') (C := C0)
  dsimp only at hB_id
  rw [← hs_eq] at hB_id
  -- 3. Right wall identity + piecewise split identity
  have hY0_le_HR : Y0 ≤ H_R := le_trans (Nat.le_add_right Y0 J_s) hY0Js_le_HR
  have hR_id := trapCutArea_right_wall_identity hT0.le hz0.le Y0 H_R hY0_le_HR
    (χ := χ') (W := (W_int : ℝ)) (C := C_hi)
  have hR_split := right_wall_piecewise_split_identity hT0 hT1 hz0 hz1 Y0 P J_s H_R hY0Js_le_HR
    (W := (W_int : ℝ)) (s := s)
  dsimp only at hR_split
  -- Simplify lower right wall area when `B.T' = 0` and `s + P + B.c0 = xR`
  have hwall_lo_eq : rightTrapezoidArea ((W_int : ℝ) - (s + (P : ℝ) + B.c0)) B.T' (J_s : ℝ) =
      ((W_int : ℝ) - (xR : ℝ)) * (J_s : ℝ) := by
    rw [hxR_eq, hT'_zero]; unfold rightTrapezoidArea; ring
  have hChi_eq_split : s + (P : ℝ) * B.lam + T * (Y0 : ℝ) = C_hi := rfl
  -- Combine all four identities to decompose `rightTrapezoidArea χ' z W_int - P_all.card`
  have hbot_sum : (Y0 : ℝ) * (C0 - (1 / 2 : ℝ) * T * (Y0 : ℝ)) +
      (P : ℝ) * B.lam * (Y0 : ℝ) +
      (Y0 : ℝ) * (((W_int : ℝ) - C_hi) + (1 / 2 : ℝ) * T * (Y0 : ℝ)) =
      (W_int : ℝ) * (Y0 : ℝ) := by
    dsimp only [C_hi]; rw [hs_eq]; ring
  have hArea_total : rightTrapezoidArea χ' z (W_int : ℝ) = trapCutArea χ' z (W_int : ℝ) 0 :=
    (trapCutArea_vertical χ' z (W_int : ℝ)).symm
  -- Individual piece bounds:
  -- (a) Left cap
  have hL_base_le : C0 - T * (H_left : ℝ) ≤ wLc := by dsimp only [C0, C0_init, wLc]; linarith only [hΔ_lt1]
  have hL_cap : (C0 - T * (H_left : ℝ)) * ((χ' - (H_left : ℝ)) + z * (C0 - T * (H_left : ℝ))) ≤
      wLc * (1 + z * wLc) := by
    have hnn : 0 ≤ C0 - T * (H_left : ℝ) := by linarith only [hLwall_base, hχw_nn]
    have h1 : (χ' - (H_left : ℝ)) + z * (C0 - T * (H_left : ℝ)) ≤ 1 + z * wLc := by
      nlinarith only [hHleft_gt, hL_base_le, hz0]
    exact mul_le_mul hL_base_le h1 (by linarith only [hHleft_le, mul_nonneg hz0.le hnn]) (by dsimp only [wLc]; positivity)
  -- (b) Partial block waste
  have hBlk_tilt : (P : ℝ) * B.lam * (B.w + η) / B.d ≤
      (W_int : ℝ) * (B.lam * (B.w + B.q * B.d + z) / B.d) := by
    have h1 : (P : ℝ) * B.lam * (B.w + η) / B.d = (P : ℝ) * (B.lam * (B.w + η) / B.d) := by ring
    rw [h1]
    exact mul_le_mul hP_le_W
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hη_lt]) hlam_pos.le) hd_pos.le)
      (by positivity) (Nat.cast_nonneg _)
  have hBlk_beta : (J_s : ℝ) * B.c0 ≤ ((W_int : ℝ) / B.Z) * B.c0 := by
    have hJs_le_W : (J_s : ℝ) ≤ (W_int : ℝ) / B.Z :=
      hJs_le_div.trans (div_le_div_of_nonneg_right (by linarith only [hP_le_W]) hZ_pos.le)
    exact mul_le_mul_of_nonneg_right hJs_le_W hc0_pos.le
  have hBlk_quad : (B.κ / (2 * B.Z ^ 2)) * ((P : ℝ) - B.Z * (J_s : ℝ)) ^ 2 ≤ 2 * T := by
    have hdiff_nn : 0 ≤ (P : ℝ) - B.Z * (J_s : ℝ) := by
      have := (le_div_iff₀ hZ_pos).mp hJs_le_div; linarith only [this]
    have hdiff_le : (P : ℝ) - B.Z * (J_s : ℝ) ≤ B.Z + 1 := by
      have := (div_lt_iff₀ hZ_pos).mp (Nat.lt_floor_add_one (((P : ℝ) - 1) / B.Z))
      linarith only [this]
    have hsq : ((P : ℝ) - B.Z * (J_s : ℝ)) ^ 2 ≤ 4 * B.Z ^ 2 := by
      have h1 : (P : ℝ) - B.Z * (J_s : ℝ) ≤ 2 * B.Z := by linarith only [hdiff_le, hZ_gt1]
      have h2 := pow_le_pow_left₀ hdiff_nn h1 2
      linarith only [h2, show (2 * B.Z) ^ 2 = 4 * B.Z ^ 2 by ring]
    calc (B.κ / (2 * B.Z ^ 2)) * ((P : ℝ) - B.Z * (J_s : ℝ)) ^ 2
        ≤ (B.κ / (2 * B.Z ^ 2)) * (4 * B.Z ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by rw [hκ_eq_T]; positivity)
      _ = 2 * B.κ := by field_simp [hZ_pos.ne']; ring
      _ = 2 * T := by rw [hκ_eq_T]
  -- (c) Right roof cap
  let x_top : ℝ := C_hi - T * (H_R : ℝ)
  have hW_sub_xtop_nn : 0 ≤ (W_int : ℝ) - x_top := by
    have h1 : (W_int : ℝ) - x_top = ((W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ))) +
        T * ((H_R - (Y0 + J_s) : ℕ) : ℝ) := by
      dsimp only [x_top]; rw [Nat.cast_sub hY0Js_le_HR]; ring
    rw [h1]; linarith only [hRhi_base, hχw_nn, mul_nonneg hT0.le (Nat.cast_nonneg (α := ℝ) (H_R - (Y0 + J_s)))]
  have hW_sub_xtop_le : (W_int : ℝ) - x_top ≤ wRc := by
    have h1 : (W_int : ℝ) - x_top = ((W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ))) +
        T * ((H_R - (Y0 + J_s) : ℕ) : ℝ) := by
      dsimp only [x_top]; rw [Nat.cast_sub hY0Js_le_HR]; ring
    have hbase_le : (W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ)) ≤ χ_w + 2 + B.c0 := by
      have hPlam_ge : T * (J_s : ℝ) ≤ (P : ℝ) * (B.lam - 1) := by
        have h1' : B.Z * (J_s : ℝ) ≤ (P : ℝ) := by
          have := (le_div_iff₀ hZ_pos).mp hJs_le_div; linarith only [this]
        have hκd : B.κ = (B.lam - 1) * B.Z := rfl
        have hT_eq_lZ : T = (B.lam - 1) * B.Z := by linarith only [hκ_eq_T, hκd]
        nlinarith only [hT_eq_lZ, h1', hlam_gt1]
      have hChi_ge : s + (P : ℝ) ≤ C_hi - T * ((Y0 + J_s : ℕ) : ℝ) := by
        dsimp only [C_hi]; rw [Nat.cast_add]
        have hPexp : (P : ℝ) * (B.lam - 1) = (P : ℝ) * B.lam - (P : ℝ) := by ring
        have hTexp : T * ((Y0 : ℝ) + (J_s : ℝ)) = T * (Y0 : ℝ) + T * (J_s : ℝ) := by ring
        linarith only [hPlam_ge, hPexp, hTexp]
      have hxR_ge_W : (W_int : ℝ) - χ_w - 2 ≤ (xR : ℝ) := by
        dsimp only [P_avail] at hP_gt_avail; linarith only [hxR_ge, hP_gt_avail]
      linarith only [hxR_eq, hChi_ge, hxR_ge_W]
    have hTmul : T * ((H_R - (Y0 + J_s) : ℕ) : ℝ) ≤ T * Hr_hi :=
      mul_le_mul_of_nonneg_left hHR_sub_le hT0.le
    dsimp only [wRc]; linarith only [h1, hbase_le, hTmul]
  have hR_cap : ((W_int : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * z * ((W_int : ℝ) + x_top)) +
      T * (χ' - (H_R : ℝ) + z * x_top) ^ 2 / (2 * (1 + z * T)) ≤
      wRc * (B.d + (1 / 2 : ℝ) * z * wRc) + T := by
    have hres_eq : χ' - (H_R : ℝ) + z * x_top = B.d * (y_top_R - (H_R : ℝ)) := by
      have h1 : y_top_R * B.d = χ' + z * C_hi := div_mul_cancel₀ _ hd_pos.ne'
      dsimp only [x_top]; change _ = (1 + z * T) * (y_top_R - (H_R : ℝ))
      have h2 : (1 + z * T) * y_top_R = χ' + z * C_hi := by change B.d * y_top_R = _; linarith only [h1]
      linarith only [h2]
    have hres_nn : 0 ≤ χ' - (H_R : ℝ) + z * x_top := by rw [hres_eq]; nlinarith only [hHR_le_ytop, hd_pos]
    have hres_le : χ' - (H_R : ℝ) + z * x_top ≤ B.d := by rw [hres_eq]; nlinarith only [hHR_gt_ytop, hd_pos]
    have ht1 : ((W_int : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * z * ((W_int : ℝ) + x_top)) ≤
        wRc * (B.d + (1 / 2 : ℝ) * z * wRc) := by
      have hfac_eq : (χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * z * ((W_int : ℝ) + x_top) =
          (χ' - (H_R : ℝ) + z * x_top) + (1 / 2 : ℝ) * z * ((W_int : ℝ) - x_top) := by ring
      rw [hfac_eq]
      have hfac_le : (χ' - (H_R : ℝ) + z * x_top) + (1 / 2 : ℝ) * z * ((W_int : ℝ) - x_top) ≤
          B.d + (1 / 2 : ℝ) * z * wRc := by nlinarith only [hres_le, hW_sub_xtop_le, hz0]
      exact mul_le_mul hW_sub_xtop_le hfac_le (by positivity) (by linarith only [hW_sub_xtop_nn, hW_sub_xtop_le])
    have ht2 : T * (χ' - (H_R : ℝ) + z * x_top) ^ 2 / (2 * (1 + z * T)) ≤ T := by
      change T * (χ' - (H_R : ℝ) + z * x_top) ^ 2 / (2 * B.d) ≤ T
      rw [div_le_iff₀ (by positivity)]
      have hsq : (χ' - (H_R : ℝ) + z * x_top) ^ 2 ≤ B.d ^ 2 := pow_le_pow_left₀ hres_nn hres_le 2
      have hd_le2 : B.d ≤ 2 := by linarith only [hd_le]
      have hd2 : B.d ^ 2 ≤ 2 * B.d := by nlinarith only [hd_pos, hd_le2]
      nlinarith only [hT0, hsq, hd2]
    linarith only [ht1, ht2]
  -- (d) Combined wall waste
  have hWall_sum :
      (rightTrapezoidArea (C0 - T * (H_left : ℝ)) T ((H_left - Y0 : ℕ) : ℝ) - (P_lwall.card : ℝ)) +
      (rightTrapezoidArea ((W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ))) T ((H_R - (Y0 + J_s) : ℕ) : ℝ) - (P_rhi.card : ℝ)) ≤
      c_w * (M_hi + Hr_hi) + 2 * ov_w := by
    have hL_h : ((H_left - Y0 : ℕ) : ℝ) ≤ M_hi := by rw [Nat.cast_sub hY0_le_Hleft]; exact hHleft_sub_Y0_le
    have h1 := mul_le_mul_of_nonneg_left hL_h hcw_nn
    have h2 := mul_le_mul_of_nonneg_left hHR_sub_le hcw_nn
    linarith only [hPlwall, hPrhi, h1, h2]
  -- Final assembly
  dsimp only at hL_id hR_id
  have hB_id' : trapCutArea χ' z C_hi T - trapCutArea χ' z C0 T +
      ((J_s : ℝ) * B.c0 + (1 / 2 : ℝ) * B.κ * (J_s : ℝ) ^ 2 - (J_s : ℝ) * (P : ℝ) * (B.lam - 1)) =
      (P : ℝ) * B.lam * (Y0 : ℝ) + (M : ℝ) * (P : ℝ) + (P : ℝ) * B.lam * (B.w + η) / B.d +
        (J_s : ℝ) * B.c0 + (B.κ / (2 * B.Z ^ 2)) * ((P : ℝ) - B.Z * (J_s : ℝ)) ^ 2 := hB_id
  have hR_split' : rightTrapezoidArea ((W_int : ℝ) - (C_hi - T * (Y0 : ℝ))) T ((H_R - Y0 : ℕ) : ℝ) =
      rightTrapezoidArea ((W_int : ℝ) - (s + (P : ℝ) + B.c0)) B.T' (J_s : ℝ) +
      rightTrapezoidArea ((W_int : ℝ) - (C_hi - T * ((Y0 + J_s : ℕ) : ℝ))) T ((H_R - (Y0 + J_s) : ℕ) : ℝ) +
      ((J_s : ℝ) * B.c0 + (1 / 2 : ℝ) * B.κ * (J_s : ℝ) ^ 2 - (J_s : ℝ) * (P : ℝ) * (B.lam - 1)) := hR_split
  rw [hArea_total, hcard]
  linarith only [hL_id, hB_id', hR_id, hR_split', hwall_lo_eq, hbot_sum, hL_cap, hBlk_tilt, hBlk_beta, hBlk_quad, hR_cap, hWall_sum]

end SquarePacking.UpperBound
