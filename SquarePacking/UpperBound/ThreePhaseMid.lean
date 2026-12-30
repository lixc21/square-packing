module

public import SquarePacking.UpperBound.Depth2Engine
public import SquarePacking.UpperBound.ThreeFifths

/-!
# Small- and Intermediate-Scale Three-Phase Upper Bound (`SquarePacking.UpperBound.ThreePhaseMid`)

Proves `wastedArea P ≤ 52 * threePhaseEnvelope k δ` for all `2 ≤ k < 2^64` and `δ ∈ (0, 1/2]`
with `k * δ^5 < 22 * 10^6`:
1. `three_phase_grid_small`: axis-aligned `(k - 1) × (k - 1)` grid for `2 ≤ k ≤ 128`;
2. `bernoulli_large_delta_core`: universal `12 * k^(2/3) * δ^(1/3)` Bernoulli packer for
   `129 ≤ k` and `2 * k^(-1/2) < δ ≤ 1/2`;
3. `three_phase_bernoulli_mid`: Bernoulli + empty-sliver bound for `129 ≤ k ≤ 2^20`;
4. `packSquare_svb_peel`: single vertical-cut block + right-strip peel wrapper;
5. `three_phase_svb_small` and `three_phase_svb_large`: intermediate regime `2^20 ≤ k ≤ 2^64`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-! ## Section 1: Small Grid (`2 ≤ k ≤ 128`) and Bernoulli Regimes (`129 ≤ k ≤ 2^20`) -/

/-- Axis-aligned `(k - 1) × (k - 1)` grid bound for `2 ≤ k ≤ 128`, `δ ∈ (0, 1/2]`. -/
theorem three_phase_grid_small {k : ℕ} (hk2 : 2 ≤ k) (hk128 : k ≤ 128)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk128R : (k : ℝ) ≤ 128 := by exact_mod_cast hk128
  have hL : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - δ := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith only [hδ1]
  refine ⟨axisAlignedGridPacking (k - 1) hL, ?_⟩
  rw [wastedArea_axisAlignedGridPacking, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hw : ((k : ℝ) - δ) ^ 2 - ((k : ℝ) - 1) ^ 2 ≤ 2 * (k : ℝ) := by nlinarith only [hk_pos, hδ0, hδ1]
  have hk58 : (k : ℝ) ^ ((5 : ℝ) / 8) ≤ 26 := by
    have hpow : (k : ℝ) ^ (5 : ℕ) ≤ 26 ^ (8 : ℕ) :=
      (pow_le_pow_left₀ hk_pos.le hk128R 5).trans (by norm_num)
    exact rpow_div_le_of_le_pow 5 8 (by norm_num) hk_pos.le (by norm_num) hpow
  have h2k : 2 * (k : ℝ) ≤ 52 * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have hsplit : (k : ℝ) = (k : ℝ) ^ ((5 : ℝ) / 8) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h1 := mul_le_mul_of_nonneg_right hk58 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 8))
    linarith only [hsplit, h1]
  have henv : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ threePhaseEnvelope k δ := le_max_left _ _
  linarith only [hw, h2k, henv]

/-- Universal Bernoulli + empty-sliver bound `wastedArea P ≤ 12 * k^(2/3) * δ^(1/3)` valid for
all `129 ≤ k` and `2 * k^(-1/2) < δ ≤ 1/2`. Shared by `129 ≤ k ≤ 2^20` and the steep-slope
fallback of `three_phase_svb_large`. -/
theorem bernoulli_large_delta_core {k : ℕ} (hk : 129 ≤ k) {δ : ℝ}
    (hδ_gt : 2 * (k : ℝ) ^ (-(1 : ℝ) / 2) < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤ 12 * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
  have hk129 : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk129]
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_gt
  have hδ_lt1 : δ < 1 := by linarith only [hδ1]
  let M : ℝ := (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  let Q : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hM_ge14 : (14 : ℝ) ≤ M := by
    have hk32 : (1465 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 2) :=
      (le_rpow_div_of_pow_le 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (1465 : ℝ) ^ 2 ≤ 129 ^ 3)).trans
        (Real.rpow_le_rpow (by norm_num) hk129 (by norm_num))
    have hk2d : (2930 : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) * δ := by
      have h1 := mul_le_mul_of_nonneg_left hδ_gt.le (sq_nonneg (k : ℝ))
      have h2 : (k : ℝ) ^ (2 : ℕ) * (2 * (k : ℝ) ^ (-(1 : ℝ) / 2)) = 2 * (k : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (k : ℝ) 2]
        have hm : (k : ℝ) ^ ((2 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [hm, show (k : ℝ) ^ ((2 : ℕ) : ℝ) * (2 * (k : ℝ) ^ (-(1 : ℝ) / 2)) =
          2 * ((k : ℝ) ^ ((2 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2)) by ring]
      linarith only [h1, h2, hk32]
    have hM3 : M = ((k : ℝ) ^ (2 : ℕ) * δ) ^ ((1 : ℝ) / 3) := by
      dsimp only [M]
      rw [Real.mul_rpow (sq_nonneg _) hδ0.le, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le]
      norm_num
    rw [hM3]
    exact (le_rpow_div_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (14 : ℝ) ^ 3 ≤ 2930 ^ 1)).trans
      (Real.rpow_le_rpow (by norm_num) hk2d (by norm_num))
  let b0 : ℝ := (4 / 5 : ℝ) * M
  have hb0_ge : (56 / 5 : ℝ) ≤ b0 := by dsimp only [b0]; linarith only [hM_ge14]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hQ_le : Q ≤ 4 / 25 := by
    have hk_m13 : (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 5 := by
      have hk13 : (5 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) :=
        (le_rpow_div_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (5 : ℝ) ^ 3 ≤ 129 ^ 1)).trans
          (Real.rpow_le_rpow (by norm_num) hk129 (by norm_num))
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk13
    have hδ13 : δ ^ ((1 : ℝ) / 3) ≤ 4 / 5 :=
      (Real.rpow_le_rpow hδ0.le hδ1 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    dsimp only [Q]
    calc (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ (1 / 5 : ℝ) * (4 / 5 : ℝ) :=
          mul_le_mul hk_m13 hδ13 (by positivity) (by norm_num)
      _ = 4 / 25 := by norm_num
  have hb0_le_k : b0 ≤ (4 / 25 : ℝ) * (k : ℝ) := by
    have h1 : M = (k : ℝ) * Q := by
      dsimp only [M, Q]
      have hm : (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_rpow_self hk_pos]; norm_num
      rw [← hm]; ring
    dsimp only [b0]; rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hQ_le hk_pos.le
    linarith only [h2, hk_pos]
  have hbk : b ≤ k / 2 := by
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le_k, hk_pos]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ_lt1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ_lt1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (177 / 100 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ1]
  have hD_pos : 0 < D := htb.1.1
  have hu_ge : (355 / 100 : ℝ) ≤ δ * D := by
    have h1 : (2 * (k : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((4 : ℝ) / 3) ≤ δ ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk_pos.le] at h1
    have h2 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3) := by
      have ha := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 3))
      have hm : (k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 2 * ((4 : ℝ) / 3)) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      rw [show (k : ℝ) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ ((4 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 2 * ((4 : ℝ) / 3))) =
        (2 : ℝ) ^ ((4 : ℝ) / 3) * ((k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 2 * ((4 : ℝ) / 3))) by ring,
        hm, mul_one] at ha
      exact ha
    have h243 : (2519 / 1000 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
      le_rpow_div_of_pow_le 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hdb0 : δ * b0 = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) := by
      dsimp only [b0, M]
      have hd : δ * δ ^ ((1 : ℝ) / 3) = δ ^ ((4 : ℝ) / 3) := by rw [mul_rpow_self hδ0]; norm_num
      rw [← hd]; ring
    calc (355 / 100 : ℝ) ≤ (177 / 100 : ℝ) * (4 / 5 : ℝ) * (2519 / 1000 : ℝ) := by norm_num
      _ ≤ (177 / 100 : ℝ) * (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (h243.trans h2) (by norm_num)
      _ = δ * ((177 / 100 : ℝ) * b0) := by rw [mul_assoc, ← hdb0]; ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
  have hsu_ge : (188 / 100 : ℝ) ≤ Real.sqrt (δ * D) := by
    calc (188 / 100 : ℝ) = Real.sqrt ((188 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (δ * D) := Real.sqrt_le_sqrt (by linarith only [hu_ge])
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0 : δ / b0 = (5 / 4 : ℝ) * Q ^ 2 := by
    dsimp only [b0, M]; rw [hQ2, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hdd : δ / δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by rw [div_rpow_self hδ0]; norm_num
    rw [← hdd]; ring
  have hsq_uD : Real.sqrt (δ * D) / D ≤ (85 / 100 : ℝ) * Q := by
    have hsq_eq : (Real.sqrt (δ * D) / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((85 / 100 : ℝ) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / ((177 / 100 : ℝ) * b0) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / ((177 / 100 : ℝ) * b0) = (1 / (177 / 100 : ℝ)) * (δ / b0) := by ring
      rw [h2, hδ_b0] at h1
      have hc : (1 / (177 / 100 : ℝ)) * (5 / 4 : ℝ) ≤ (85 / 100 : ℝ) ^ 2 := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc Real.sqrt (δ * D) / D = Real.sqrt ((Real.sqrt (δ * D) / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((85 / 100 : ℝ) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (85 / 100 : ℝ) * Q := Real.sqrt_sq (by positivity)
  have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤ (143 / 100 : ℝ) * Q := by
    have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (168 / 100 : ℝ) * Real.sqrt (δ * D) := by
      have h1 : 1 ≤ (100 / 188 : ℝ) * Real.sqrt (δ * D) := by linarith only [hsu_ge]
      have h2 : 1 / (2 * Real.sqrt (δ * D)) ≤ (100 / 710 : ℝ) * Real.sqrt (δ * D) := by
        rw [div_le_iff₀ (by linarith only [hsu_ge])]
        have heq : (100 / 710 : ℝ) * Real.sqrt (δ * D) * (2 * Real.sqrt (δ * D)) =
            (200 / 710 : ℝ) * Real.sqrt (δ * D) ^ 2 := by ring
        rw [heq, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; linarith only [hu_ge]
      linarith only [htb.2.1.2, h1, h2, hsu_ge]
    calc (1 + Real.sqrt (1 + δ * D)) / D
        ≤ ((168 / 100 : ℝ) * Real.sqrt (δ * D)) / D := div_le_div_of_nonneg_right h1R hD_pos.le
      _ = (168 / 100 : ℝ) * (Real.sqrt (δ * D) / D) := by ring
      _ ≤ (168 / 100 : ℝ) * ((85 / 100 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (143 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 4 :=
    ht_le.trans ((mul_le_mul_of_nonneg_left hQ_le (by norm_num)).trans (by norm_num))
  have hz_le_Q : A.z ≤ (306 / 100 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    have hden : (15 / 16 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
      nlinarith only [htb.1.2.2.1, ht_c]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((143 / 100 : ℝ) * Q)) / (15 / 16 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
      _ ≤ (306 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hz_lt1 : A.z < 1 :=
    lt_of_le_of_lt (hz_le_Q.trans (mul_le_mul_of_nonneg_left hQ_le (by norm_num))) (by norm_num)
  have hH_ge : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hz_half : A.z ≤ 1 / 2 :=
      hz_le_Q.trans ((mul_le_mul_of_nonneg_left hQ_le (by norm_num)).trans (by norm_num))
    have hb_nn : 0 ≤ (b : ℝ) - δ := by
      have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
      linarith only [this, hδ_lt1]
    have h1 : A.z * ((b : ℝ) - δ) ≤ (1 / 2 : ℝ) * ((b : ℝ) - δ) := mul_le_mul_of_nonneg_right hz_half hb_nn
    linarith only [h1, hb_le, hb0_le_k, hδ0, hk_pos]
  rcases packSquare_bernoulli_sliver hb_ge6 hbk hδ0 hδ_lt1 hz_lt1 hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤
    12 * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hkQ : (k : ℝ) * Q = M := by
    dsimp only [Q, M]
    have hm : (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [mul_rpow_self hk_pos]; norm_num
    rw [← hm]; ring
  have h1 : 2 * (k : ℝ) * A.s ≤ (572 / 100 : ℝ) * M := by
    have hs : A.s ≤ (286 / 100 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le]
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    linarith only [ha, hkQ, show 2 * (k : ℝ) * ((286 / 100 : ℝ) * Q) = (572 / 100 : ℝ) * ((k : ℝ) * Q) by ring]
  have h2 : 2 * (b : ℝ) ≤ (8 / 5 : ℝ) * M := by dsimp only [b0] at hb_le; linarith only [hb_le]
  have h3 : 1 / (2 * A.z) ≤ (2 / 9 : ℝ) * M := by
    have hz_ge : (3 / 2 : ℝ) * Q ≤ A.z := by
      have hbd : ((3 / 2 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
        have ha : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
        have hb' : 2 * δ / b0 = 2 * (δ / b0) := by ring
        rw [hb', hδ_b0] at ha
        nlinarith only [ha, sq_nonneg Q]
      calc (3 / 2 : ℝ) * Q = Real.sqrt (((3 / 2 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
        _ ≤ A.z := htb.2.2.2.2
    have hQinv : 1 / Q ≤ (2 / 3 : ℝ) * M := by
      have ha : (2 : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ δ ^ ((2 : ℝ) / 3) := by
        have h1' : (2 * (k : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ δ ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk_pos.le] at h1'
        convert h1' using 2; norm_num
      have h223 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) :=
        le_rpow_div_of_pow_le 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb' : (3 / 2 : ℝ) ≤ Q * M := by
        have hQM : Q * M = (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
          dsimp only [Q, M]
          have hk1 : (k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have hδ1' : δ ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hδ0]; norm_num
          rw [← hk1, ← hδ1']; ring
        rw [hQM]
        have hc := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3))
        have hm : (k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have heq : (k : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 3)) =
            (2 : ℝ) ^ ((2 : ℝ) / 3) := by rw [← mul_assoc, mul_comm ((k : ℝ) ^ _), mul_assoc, hm, mul_one]
        linarith only [hc, heq, h223]
      rw [div_le_iff₀ hQ_pos]; linarith only [hb', show (2 / 3 : ℝ) * M * Q = (2 / 3 : ℝ) * (Q * M) by ring]
    calc 1 / (2 * A.z) ≤ 1 / (2 * ((3 / 2 : ℝ) * Q)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hz_ge])
      _ = (1 / 3 : ℝ) * (1 / Q) := by ring
      _ ≤ (1 / 3 : ℝ) * ((2 / 3 : ℝ) * M) := mul_le_mul_of_nonneg_left hQinv (by norm_num)
      _ = (2 / 9 : ℝ) * M := by ring
  have h4 : 8 * A.z * (b : ℝ) ≤ (33 / 10 : ℝ) * M := by
    have hdk13 : (δ / (k : ℝ)) ^ ((1 : ℝ) / 3) ≤ 1 / 6 := by
      have h1 : δ / (k : ℝ) ≤ 1 / 216 := by
        rw [div_le_iff₀ hk_pos]; linarith only [hδ1, hk129]
      exact (Real.rpow_le_rpow (by positivity) h1 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hQb0 : Q * b0 = (4 / 5 : ℝ) * (δ / (k : ℝ)) ^ ((1 : ℝ) / 3) * M := by
      dsimp only [Q, b0, M]
      rw [Real.div_rpow hδ0.le hk_pos.le, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      ring
    calc 8 * A.z * (b : ℝ) ≤ 8 * ((306 / 100 : ℝ) * Q) * b0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_le_Q (by norm_num)) hb_le (Nat.cast_nonneg b) (by positivity)
      _ = 8 * (306 / 100 : ℝ) * (Q * b0) := by ring
      _ = 8 * (306 / 100 : ℝ) * (4 / 5 : ℝ) * (δ / (k : ℝ)) ^ ((1 : ℝ) / 3) * M := by rw [hQb0]; ring
      _ ≤ 8 * (306 / 100 : ℝ) * (4 / 5 : ℝ) * (1 / 6 : ℝ) * M := by
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdk13 (by norm_num : (0 : ℝ) ≤ 8 * (306 / 100 : ℝ) * (4 / 5 : ℝ))) hM_pos.le
          exact ha
      _ ≤ (33 / 10 : ℝ) * M := by linarith only [hM_pos]
  have h5 : (12 : ℝ) ≤ (6 / 7 : ℝ) * M := by linarith only [hM_ge14]
  have h12M : 12 * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) = 12 * M := by dsimp only [M]; ring
  linarith only [h1, h2, h3, h4, h5, hM_pos, h12M]

/-- Complete Bernoulli + empty-sliver three-phase bound on `129 ≤ k ≤ 2^20`, `δ ∈ (0, 1/2]`. -/
theorem three_phase_bernoulli_mid {k : ℕ} (hk129 : 129 ≤ k) (hk20 : (k : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk129R : (129 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk129
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk129R]
  have hδ_lt1 : δ < 1 := by linarith only [hδ1]
  by_cases hbig : 2 * (k : ℝ) ^ (-(1 : ℝ) / 2) < δ
  · rcases bernoulli_large_delta_core hk129 hbig hδ1 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    by_cases hph : δ ≤ (k : ℝ) ^ (-(3 : ℝ) / 7)
    · have hscale : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤
          4 * ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        have hd : δ ^ ((2 : ℝ) / 33) ≤ (k : ℝ) ^ (-(2 : ℝ) / 77) := by
          calc δ ^ ((2 : ℝ) / 33) ≤ ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((2 : ℝ) / 33) :=
                Real.rpow_le_rpow hδ0.le hph (by norm_num)
            _ = (k : ℝ) ^ (-(2 : ℝ) / 77) := by rw [← Real.rpow_mul hk_pos.le]; norm_num
        have hfac : (k : ℝ) ^ ((4 : ℝ) / 33) * δ ^ ((2 : ℝ) / 33) ≤ 4 := by
          have h1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((4 : ℝ) / 33))
          have hm : (k : ℝ) ^ ((4 : ℝ) / 33) * (k : ℝ) ^ (-(2 : ℝ) / 77) = (k : ℝ) ^ ((2 : ℝ) / 21) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have h3 : (k : ℝ) ^ ((2 : ℝ) / 21) ≤ 4 :=
            (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
              (rpow_div_le_of_le_pow 2 21 (by norm_num) (by positivity) (by norm_num) (by norm_num))
          linarith only [h1, hm, h3]
        have heq : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
            ((k : ℝ) ^ ((4 : ℝ) / 33) * δ ^ ((2 : ℝ) / 33)) *
              ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
          have hk1 : (k : ℝ) ^ ((4 : ℝ) / 33) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have hδ1' : δ ^ ((2 : ℝ) / 33) * δ ^ ((3 : ℝ) / 11) = δ ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hδ0]; norm_num
          rw [← hk1, ← hδ1']; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
      have henv : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ threePhaseEnvelope k δ :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith only [hscale, henv, show (0 : ℝ) ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) by positivity]
    · push Not at hph
      have hscale : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤
          4 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
        have hd : δ ^ (-(1 : ℝ) / 15) ≤ (k : ℝ) ^ ((1 : ℝ) / 35) := by
          rw [neg_div, Real.rpow_neg hδ0.le]
          have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 15) ≤ δ ^ ((1 : ℝ) / 15) :=
            Real.rpow_le_rpow (by positivity) hph.le (by norm_num)
          have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 15) = (k : ℝ) ^ (-(1 : ℝ) / 35) := by
            rw [← Real.rpow_mul hk_pos.le]; norm_num
          rw [h2] at h1
          have h3 := inv_anti₀ (by positivity) h1
          rwa [neg_div, Real.rpow_neg hk_pos.le, inv_inv] at h3
        have hfac : (k : ℝ) ^ ((1 : ℝ) / 15) * δ ^ (-(1 : ℝ) / 15) ≤ 4 := by
          have h1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 15))
          have hm : (k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((1 : ℝ) / 35) = (k : ℝ) ^ ((2 : ℝ) / 21) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have h2 : (k : ℝ) ^ ((2 : ℝ) / 21) ≤ 4 :=
            (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
              (rpow_div_le_of_le_pow 2 21 (by norm_num) (by positivity) (by norm_num) (by norm_num))
          linarith only [h1, hm, h2]
        have heq : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
            ((k : ℝ) ^ ((1 : ℝ) / 15) * δ ^ (-(1 : ℝ) / 15)) *
              ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
          have hk1 : (k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have hδ1' : δ ^ (-(1 : ℝ) / 15) * δ ^ ((2 : ℝ) / 5) = δ ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hδ0]; norm_num
          rw [← hk1, ← hδ1']; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
      have henv : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ threePhaseEnvelope k δ :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith only [hscale, henv, show (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) by positivity]
  push Not at hbig
  -- Small-shortfall subregime: `δ ≤ 2 * k^(-1/2)`, choose `b = ⌊√k⌋`
  let sk : ℝ := Real.sqrt (k : ℝ)
  have hsk_ge : (11 : ℝ) ≤ sk := by
    dsimp only [sk]
    calc (11 : ℝ) = Real.sqrt (11 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith only [hk129R])
  have hsk_pos : 0 < sk := by linarith only [hsk_ge]
  have hsk_sq : sk ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hsk_rpow : sk = (k : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  let b : ℕ := Nat.floor sk
  have hb_le : (b : ℝ) ≤ sk := Nat.floor_le hsk_pos.le
  have hb_gt : sk - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one sk]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hsk_ge]
    exact_mod_cast this
  have hsk_le_k11 : sk ≤ (k : ℝ) / 11 := by nlinarith only [hsk_ge, hsk_sq]
  have hbk : b ≤ k / 2 := by
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hsk_le_k11, hk_pos]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ_lt1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ_lt1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (7 / 4 : ℝ) * sk ≤ D := by dsimp only [D]; linarith only [hb_gt, hsk_ge, hδ1]
  have hD_le : D ≤ 2 * sk := by dsimp only [D]; linarith only [hb_le, hδ0]
  have hD_pos : 0 < D := htb.1.1
  have hu_le : δ * D ≤ 4 := by
    have h1 := mul_le_mul hbig hD_le hD_pos.le (by positivity)
    have h2 : 2 * (k : ℝ) ^ (-(1 : ℝ) / 2) * (2 * sk) = 4 := by
      rw [hsk_rpow]
      have hm : (k : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      linarith only [hm, show 2 * (k : ℝ) ^ (-(1 : ℝ) / 2) * (2 * (k : ℝ) ^ ((1 : ℝ) / 2)) =
        4 * ((k : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2)) by ring]
    linarith only [h1, h2]
  have h1R_le : 1 + Real.sqrt (1 + δ * D) ≤ 325 / 100 := by
    have hsq : Real.sqrt (1 + δ * D) ≤ 225 / 100 := by
      calc Real.sqrt (1 + δ * D) ≤ Real.sqrt ((225 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hu_le])
        _ = 225 / 100 := Real.sqrt_sq (by norm_num)
    linarith only [hsq]
  have ht_le_sk : (1 + Real.sqrt (1 + δ * D)) / D ≤ (13 / 7 : ℝ) / sk := by
    calc (1 + Real.sqrt (1 + δ * D)) / D ≤ (325 / 100 : ℝ) / ((7 / 4 : ℝ) * sk) :=
          div_le_div₀ (by norm_num) h1R_le (by positivity) hD_ge
      _ = (13 / 7 : ℝ) / sk := by ring
  have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 5 := by
    calc _ ≤ (13 / 7 : ℝ) / 11 := ht_le_sk.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsk_ge)
      _ ≤ 1 / 5 := by norm_num
  have hz_le_sk : A.z ≤ 4 / sk := by
    rw [htb.2.2.1.2.1]
    have hden : (24 / 25 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
      nlinarith only [htb.1.2.2.1, ht_c]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((13 / 7 : ℝ) / sk)) / (24 / 25 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_sk]) (by norm_num) hden
      _ = (325 / 84 : ℝ) / sk := by ring
      _ ≤ 4 / sk := div_le_div_of_nonneg_right (by norm_num) hsk_pos.le
  have hz_lt1 : A.z < 1 := lt_of_le_of_lt (hz_le_sk.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsk_ge)) (by norm_num)
  have hH_ge : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hb_nn : 0 ≤ (b : ℝ) - δ := by
      have h6 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
      linarith only [h6, hδ_lt1]
    have h1 : A.z * ((b : ℝ) - δ) ≤ (4 / sk) * sk :=
      mul_le_mul hz_le_sk (by linarith only [hb_le, hδ0]) hb_nn (by positivity)
    have h2 : (4 / sk) * sk = 4 := div_mul_cancel₀ 4 hsk_pos.ne'
    linarith only [h1, h2, hb_le, hsk_le_k11, hk129R]
  rcases packSquare_bernoulli_sliver hb_ge6 hbk hδ0 hδ_lt1 hz_lt1 hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  have hcore : 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤
      2 * (k : ℝ) * A.s + (9 / 4 : ℝ) * sk + 44 := by
    have hinvz : 1 / (2 * A.z) ≤ (1 / 4 : ℝ) * sk := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have h1 : 1 / (2 * A.z) ≤ 1 / (2 * (2 / (b : ℝ))) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [htb.2.2.2.1])
      have h2 : 1 / (2 * (2 / (b : ℝ))) = (1 / 4 : ℝ) * (b : ℝ) := by field_simp [hb_pos.ne']; norm_num
      linarith only [h1, h2, hb_le]
    have h8zb : 8 * A.z * (b : ℝ) ≤ 32 := by
      have h1 : 8 * A.z * (b : ℝ) ≤ 8 * (4 / sk) * sk :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz_le_sk (by norm_num)) hb_le (Nat.cast_nonneg b) (by positivity)
      have h2 : 8 * (4 / sk) * sk = 32 := by field_simp [hsk_pos.ne']; ring
      linarith only [h1, h2]
    linarith only [hb_le, hinvz, h8zb]
  -- Useful power bounds on `129 ≤ k ≤ 2^20`
  have hk38_ge6 : (6 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (6 : ℝ) ^ 8 ≤ 129 ^ 3)).trans
      (Real.rpow_le_rpow (by norm_num) hk129R (by norm_num))
  have hk18_le : (k : ℝ) ^ ((1 : ℝ) / 8) ≤ 283 / 50 :=
    (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
      (rpow_div_le_of_le_pow 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  have hk19_le : (k : ℝ) ^ ((1 : ℝ) / 9) ≤ 47 / 10 :=
    (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
      (rpow_div_le_of_le_pow 1 9 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  have hk111_le : (k : ℝ) ^ ((1 : ℝ) / 11) ≤ 18 / 5 :=
    (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
      (rpow_div_le_of_le_pow 1 11 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  have hk122_le : (k : ℝ) ^ ((1 : ℝ) / 22) ≤ 2 :=
    (Real.rpow_le_rpow hk_pos.le hk20 (by norm_num)).trans
      (rpow_div_le_of_le_pow 1 22 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  have hband_quad : 2 * (k : ℝ) * A.s ≤ (32 / 7 : ℝ) * sk + 2 * (k : ℝ) * δ := by
    have ht_q : (1 + Real.sqrt (1 + δ * D)) / D ≤ 2 / D + δ / 2 := by
      have h1 : 1 + Real.sqrt (1 + δ * D) ≤ 2 + (δ * D) / 2 := by linarith only [htb.2.1.1]
      calc (1 + Real.sqrt (1 + δ * D)) / D ≤ (2 + (δ * D) / 2) / D := div_le_div_of_nonneg_right h1 hD_pos.le
        _ = 2 / D + δ / 2 := by field_simp [hD_pos.ne']
    have h2D : 2 / D ≤ (8 / 7 : ℝ) / sk := by
      calc 2 / D ≤ 2 / ((7 / 4 : ℝ) * sk) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_ge
        _ = (8 / 7 : ℝ) / sk := by ring
    have hs_q : A.s ≤ (16 / 7 : ℝ) / sk + δ := by
      linarith only [htb.2.2.1.1, ht_q, h2D, show 2 * ((8 / 7 : ℝ) / sk + δ / 2) = (16 / 7 : ℝ) / sk + δ by ring]
    have ha := mul_le_mul_of_nonneg_left hs_q (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have heq : 2 * (k : ℝ) * ((16 / 7 : ℝ) / sk + δ) = (32 / 7 : ℝ) * sk + 2 * (k : ℝ) * δ := by
      field_simp [hsk_pos.ne']; nlinarith only [hsk_sq]
    linarith only [ha, heq]
  have hsk_k38 : sk ≤ (283 / 50 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have h1 : sk = (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [hsk_rpow, ← Real.rpow_add hk_pos]; norm_num
    rw [h1]; exact mul_le_mul_of_nonneg_right hk18_le (by positivity)
  have h44_k38 : (44 : ℝ) ≤ (22 / 3 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by linarith only [hk38_ge6]
  show 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤ _
  by_cases h1 : δ ≤ (k : ℝ) ^ (-(5 : ℝ) / 8)
  · have hkd : (k : ℝ) * δ ≤ (k : ℝ) ^ ((3 : ℝ) / 8) := by
      have ha := mul_le_mul_of_nonneg_left h1 hk_pos.le
      have hm : (k : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) = (k : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [mul_rpow_self hk_pos]; norm_num
      linarith only [ha, hm]
    have henv : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ threePhaseEnvelope k δ := le_max_left _ _
    linarith only [hcore, hband_quad, hsk_k38, hkd, h44_k38, henv, show (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) by positivity]
  push Not at h1
  let E2 : ℝ := (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
  have hE2_pos : 0 < E2 := by dsimp only [E2]; positivity
  have hE2_ge_k38 : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ E2 := by
    have ha : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((3 : ℝ) / 11) ≤ δ ^ ((3 : ℝ) / 11) :=
      Real.rpow_le_rpow (by positivity) h1.le (by norm_num)
    rw [← Real.rpow_mul hk_pos.le] at ha
    have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((6 : ℝ) / 11))
    have hm : (k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ (-(5 : ℝ) / 8 * ((3 : ℝ) / 11)) = (k : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [E2]; linarith only [hb, hm]
  have henv : E2 ≤ threePhaseEnvelope k δ := (le_max_left _ _).trans (le_max_right _ _)
  by_cases h2 : δ ≤ (k : ℝ) ^ (-(9 : ℝ) / 16)
  · have hkd : (k : ℝ) * δ ≤ 2 * E2 := by
      have ha : δ ^ ((8 : ℝ) / 11) ≤ (k : ℝ) ^ (-(9 : ℝ) / 22) := by
        calc δ ^ ((8 : ℝ) / 11) ≤ ((k : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((8 : ℝ) / 11) :=
              Real.rpow_le_rpow hδ0.le h2 (by norm_num)
          _ = (k : ℝ) ^ (-(9 : ℝ) / 22) := by rw [← Real.rpow_mul hk_pos.le]; norm_num
      have hb : (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11) ≤ 2 := by
        have h1' := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 11))
        have hm : (k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ (-(9 : ℝ) / 22) = (k : ℝ) ^ ((1 : ℝ) / 22) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [h1', hm, hk122_le]
      have heq : (k : ℝ) * δ = ((k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11)) * E2 := by
        dsimp only [E2]
        have hk1 : (k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ ((8 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) = δ := by
          rw [← Real.rpow_add hδ0]; norm_num
        calc (k : ℝ) * δ = ((k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ ((6 : ℝ) / 11)) * (δ ^ ((8 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by rw [hk1, hδ1']
          _ = _ := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hb hE2_pos.le
    linarith only [hcore, hband_quad, hsk_k38, h44_k38, hE2_ge_k38, hkd, henv, hE2_pos]
  push Not at h2
  by_cases h3 : δ ≤ (k : ℝ) ^ (-(1 : ℝ) / 2)
  · have hsk_E2 : sk ≤ (47 / 10 : ℝ) * E2 := by
      have ha : δ ^ (-(3 : ℝ) / 11) ≤ (k : ℝ) ^ ((27 : ℝ) / 176) := by
        rw [neg_div, Real.rpow_neg hδ0.le]
        have h1' : ((k : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((3 : ℝ) / 11) ≤ δ ^ ((3 : ℝ) / 11) :=
          Real.rpow_le_rpow (by positivity) h2.le (by norm_num)
        have h2' : ((k : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((3 : ℝ) / 11) = (k : ℝ) ^ (-(27 : ℝ) / 176) := by
          rw [← Real.rpow_mul hk_pos.le]; norm_num
        rw [h2'] at h1'
        have h3' := inv_anti₀ (by positivity) h1'
        rwa [neg_div, Real.rpow_neg hk_pos.le, inv_inv] at h3'
      have hb : (k : ℝ) ^ (-(1 : ℝ) / 22) * δ ^ (-(3 : ℝ) / 11) ≤ 47 / 10 := by
        have h1' := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 : ℝ) / 22))
        have hm : (k : ℝ) ^ (-(1 : ℝ) / 22) * (k : ℝ) ^ ((27 : ℝ) / 176) = (k : ℝ) ^ ((19 : ℝ) / 176) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hle : (k : ℝ) ^ ((19 : ℝ) / 176) ≤ (k : ℝ) ^ ((1 : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hk129R]) (by norm_num)
        linarith only [h1', hm, hle, hk19_le]
      have heq : sk = ((k : ℝ) ^ (-(1 : ℝ) / 22) * δ ^ (-(3 : ℝ) / 11)) * E2 := by
        rw [hsk_rpow]; dsimp only [E2]
        have hk1 : (k : ℝ) ^ (-(1 : ℝ) / 22) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ (-(3 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) = 1 := by
          rw [← Real.rpow_add hδ0]; norm_num
        calc (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((1 : ℝ) / 2) * 1 := (mul_one _).symm
          _ = ((k : ℝ) ^ (-(1 : ℝ) / 22) * (k : ℝ) ^ ((6 : ℝ) / 11)) * (δ ^ (-(3 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
              rw [hk1, hδ1']
          _ = _ := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hb hE2_pos.le
    have hkd : (k : ℝ) * δ ≤ (18 / 5 : ℝ) * E2 := by
      have ha : δ ^ ((8 : ℝ) / 11) ≤ (k : ℝ) ^ (-(4 : ℝ) / 11) := by
        calc δ ^ ((8 : ℝ) / 11) ≤ ((k : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((8 : ℝ) / 11) :=
              Real.rpow_le_rpow hδ0.le h3 (by norm_num)
          _ = (k : ℝ) ^ (-(4 : ℝ) / 11) := by rw [← Real.rpow_mul hk_pos.le]; norm_num
      have hb : (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11) ≤ 18 / 5 := by
        have h1' := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 11))
        have hm : (k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ (-(4 : ℝ) / 11) = (k : ℝ) ^ ((1 : ℝ) / 11) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [h1', hm, hk111_le]
      have heq : (k : ℝ) * δ = ((k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11)) * E2 := by
        dsimp only [E2]
        have hk1 : (k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ ((8 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) = δ := by
          rw [← Real.rpow_add hδ0]; norm_num
        calc (k : ℝ) * δ = ((k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ ((6 : ℝ) / 11)) * (δ ^ ((8 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by rw [hk1, hδ1']
          _ = _ := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hb hE2_pos.le
    linarith only [hcore, hband_quad, hsk_E2, hkd, h44_k38, hE2_ge_k38, henv, hE2_pos]
  push Not at h3
  have hband_c : 2 * (k : ℝ) * A.s ≤ (52 / 7 : ℝ) * sk := by
    have hs : A.s ≤ (26 / 7 : ℝ) / sk := by
      linarith only [htb.2.2.1.1, ht_le_sk, show 2 * ((13 / 7 : ℝ) / sk) = (26 / 7 : ℝ) / sk by ring]
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have heq : 2 * (k : ℝ) * ((26 / 7 : ℝ) / sk) = (52 / 7 : ℝ) * sk := by
      field_simp [hsk_pos.ne']; nlinarith only [hsk_sq]
    linarith only [ha, heq]
  have hsk_E2 : sk ≤ (18 / 5 : ℝ) * E2 := by
    have hE2_ge : (k : ℝ) ^ ((9 : ℝ) / 22) ≤ E2 := by
      have ha : ((k : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((3 : ℝ) / 11) ≤ δ ^ ((3 : ℝ) / 11) :=
        Real.rpow_le_rpow (by positivity) h3.le (by norm_num)
      rw [← Real.rpow_mul hk_pos.le] at ha
      have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((6 : ℝ) / 11))
      have hm : (k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ (-(1 : ℝ) / 2 * ((3 : ℝ) / 11)) = (k : ℝ) ^ ((9 : ℝ) / 22) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      dsimp only [E2]; linarith only [hb, hm]
    have heq : sk = (k : ℝ) ^ ((1 : ℝ) / 11) * (k : ℝ) ^ ((9 : ℝ) / 22) := by
      rw [hsk_rpow, ← Real.rpow_add hk_pos]; norm_num
    rw [heq]
    exact mul_le_mul hk111_le hE2_ge (by positivity) (by norm_num)
  linarith only [hcore, hband_c, hsk_E2, h44_k38, hE2_ge_k38, henv, hE2_pos]

/-! ## Section 2: Single Vertical-Cut Block + Peel Wrapper (`packSquare_svb_peel`) -/

/-- General square packer combining `packTrapezoidInt_svb_depth0` with right-strip peeling
(`packTrapezoidReal_peel`), valid for all `6 ≤ b ≤ k / 2`, `δ ∈ (0, 1/2]`, and `A.z ≤ 1 / 500`. -/
theorem packSquare_svb_peel {k b : ℕ} (hb : 6 ≤ b) (hbk : b ≤ k / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hz_le : (mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ1])).z ≤ 1 / 500)
    (hRoom_b :
      let u : ℝ := ((mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ1])).z / 2) ^ ((1 : ℝ) / 3)
      4 / u + 10 ≤ (b : ℝ))
    (hH_ge :
      let A := mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ1])
      let u : ℝ := (A.z / 2) ^ ((1 : ℝ) / 3)
      2 * ((105 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16) + A.z * ((b : ℝ) - δ) ≤
        (k : ℝ) - (b : ℝ)) :
    let A := mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ1])
    let u : ℝ := (A.z / 2) ^ ((1 : ℝ) / 3)
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤
        2 * (k : ℝ) * A.s +
          ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u +
          (204 / 100 : ℝ) / u ^ 2 + 34 / u + 280 * (b : ℝ) ^ 2 * u ^ 11 + 168 := by
  have hδ_lt1 : δ < 1 := by linarith only [hδ1]
  intro A u
  have htb := tiltedRowAngle_bounds hb hδ0 hδ_lt1
  have hz0 : 0 < A.z := A.hz_pos
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith only [hz0]) _
  have hu_cube : u ^ 3 = A.z / 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hz0] : 0 ≤ A.z / 2)]; norm_num
  have hz_eq : A.z = 2 * u ^ 3 := by linarith only [hu_cube]
  have hu_le : u ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    have : (1 / 10 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith only [this, hu_cube, hz_le]
  have hu2_le : u ^ 2 ≤ 1 / 100 := by nlinarith only [hu_pos, hu_le]
  have h1u_ge10 : (10 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ hu_pos]; linarith only [hu_le]
  let m_s : ℕ := Nat.floor (1 / u)
  have hm_le : (m_s : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
  have hm_gt : 1 / u - 1 < (m_s : ℝ) := by dsimp only [m_s]; linarith only [Nat.lt_floor_add_one (1 / u)]
  have hm_ge6 : 6 ≤ m_s := by
    have : (6 : ℝ) ≤ (m_s : ℝ) := by linarith only [hm_gt, h1u_ge10]
    exact_mod_cast this
  have hmb : m_s ≤ b := by
    have hu_inv : 0 < 1 / u := by positivity
    have h1 : 1 / u ≤ 4 / u + 10 := by linarith only [hu_inv, show 4 / u = 4 * (1 / u) by ring]
    have : (m_s : ℝ) ≤ (b : ℝ) := hm_le.trans (h1.trans hRoom_b)
    exact_mod_cast this
  have hRoom_int : (1 / 25 : ℝ) * ((b - m_s : ℕ) : ℝ) + 2 / u + 8 ≤ ((b - m_s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmb]
    have h1 : (24 / 25 : ℝ) * ((b : ℝ) - (m_s : ℝ)) ≥ (24 / 25 : ℝ) * (4 / u + 10 - 1 / u) := by
      linarith only [hRoom_b, hm_le]
    have h2 : (24 / 25 : ℝ) * (4 / u + 10 - 1 / u) = (72 / 25 : ℝ) / u + 240 / 25 := by ring
    have hu_inv : 0 < 1 / u := by positivity
    linarith only [h1, h2, hu_inv, show (72 / 25 : ℝ) / u = (72 / 25 : ℝ) * (1 / u) by ring,
      show 2 / u = 2 * (1 / u) by ring]
  let A_p := mkTiltedRowAngle_all hm_ge6 hδ0 hδ_lt1
  have htb_p := tiltedRowAngle_bounds hm_ge6 hδ0 hδ_lt1
  let D_p : ℝ := 2 * (m_s : ℝ) - δ
  have hDp_ge : (7 / 4 : ℝ) / u ≤ D_p := by
    have h1 : (5 / 2 : ℝ) ≤ (1 / 4 : ℝ) / u := by rw [le_div_iff₀ hu_pos]; linarith only [hu_le]
    have heq : 2 * (1 / u - 1) - 1 / 2 = 2 / u - 5 / 2 := by ring
    have heq2 : 2 / u - (1 / 4 : ℝ) / u = (7 / 4 : ℝ) / u := by ring
    dsimp only [D_p]; linarith only [hm_gt, hδ1, h1, heq, heq2]
  have hDp_le : D_p ≤ 2 / u := by
    dsimp only [D_p]; linarith only [hm_le, hδ0, show 2 * (1 / u) = 2 / u by ring]
  have hAp_s_le : A_p.s ≤ (23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u) := by
    have hup_le : δ * D_p ≤ 2 * δ / u := by
      calc δ * D_p ≤ δ * (2 / u) := mul_le_mul_of_nonneg_left hDp_le hδ0.le
        _ = 2 * δ / u := by ring
    have hRp_le : Real.sqrt (1 + δ * D_p) ≤ 1 + Real.sqrt (2 * δ / u) := by
      have h1 : 1 + δ * D_p ≤ (1 + Real.sqrt (2 * δ / u)) ^ 2 := by
        have hsq : Real.sqrt (2 * δ / u) ^ 2 = 2 * δ / u := Real.sq_sqrt (by positivity)
        have hnn : 0 ≤ Real.sqrt (2 * δ / u) := Real.sqrt_nonneg _
        nlinarith only [hup_le, hsq, hnn]
      calc Real.sqrt (1 + δ * D_p) ≤ Real.sqrt ((1 + Real.sqrt (2 * δ / u)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 1 + Real.sqrt (2 * δ / u) := Real.sqrt_sq (by positivity)
    have h1 : A_p.s ≤ 2 * ((2 + Real.sqrt (2 * δ / u)) / ((7 / 4 : ℝ) / u)) := by
      have ht : (1 + Real.sqrt (1 + δ * D_p)) / D_p ≤ (2 + Real.sqrt (2 * δ / u)) / ((7 / 4 : ℝ) / u) :=
        div_le_div₀ (by positivity) (by linarith only [hRp_le]) (by positivity) hDp_ge
      linarith only [htb_p.2.2.1.1, ht]
    have hsq_eq : Real.sqrt (2 * δ / u) * u = Real.sqrt 2 * Real.sqrt (δ * u) := by
      have hsq : (Real.sqrt (2 * δ / u) * u) ^ 2 = (Real.sqrt 2 * Real.sqrt (δ * u)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by positivity)]
        field_simp [hu_pos.ne']
      have hnn1 : 0 ≤ Real.sqrt (2 * δ / u) * u := by positivity
      have hnn2 : 0 ≤ Real.sqrt 2 * Real.sqrt (δ * u) := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    have heq : 2 * ((2 + Real.sqrt (2 * δ / u)) / ((7 / 4 : ℝ) / u)) =
        (16 / 7 : ℝ) * u + (8 / 7 : ℝ) * Real.sqrt 2 * Real.sqrt (δ * u) := by
      calc 2 * ((2 + Real.sqrt (2 * δ / u)) / ((7 / 4 : ℝ) / u))
          = (16 / 7 : ℝ) * u + (8 / 7 : ℝ) * (Real.sqrt (2 * δ / u) * u) := by field_simp [hu_pos.ne']; ring
        _ = (16 / 7 : ℝ) * u + (8 / 7 : ℝ) * Real.sqrt 2 * Real.sqrt (δ * u) := by rw [hsq_eq]; ring
    have h87 : (8 / 7 : ℝ) * Real.sqrt 2 ≤ 162 / 100 := by
      have hsq : ((8 / 7 : ℝ) * Real.sqrt 2) ^ 2 ≤ (162 / 100 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg (2 : ℝ)]
    rw [heq] at h1
    have h2 := mul_le_mul_of_nonneg_right h87 (Real.sqrt_nonneg (δ * u))
    linarith only [h1, h2, hu_pos]
  -- Key peel-corner elimination: `√(δ * u) / u^2 ≤ (1/2) * b * u^2 + u`
  have hsq_du_u2 : Real.sqrt (δ * u) / u ^ 2 ≤ (1 / 2 : ℝ) * (b : ℝ) * u ^ 2 + u := by
    have hδ_le_bu6 : δ ≤ 2 * (b : ℝ) * u ^ 6 := by
      have h1 : 2 * δ / (b : ℝ) ≤ A.z ^ 2 := by
        have ha := pow_le_pow_left₀ (Real.sqrt_nonneg _) htb.2.2.2.2 2
        rwa [Real.sq_sqrt (by positivity)] at ha
      rw [hz_eq, div_le_iff₀ (by exact_mod_cast (by omega : 0 < b))] at h1
      linarith only [h1, show (2 * u ^ 3) ^ 2 * (b : ℝ) = 4 * (b : ℝ) * u ^ 6 by ring]
    have hsq_bd : (Real.sqrt (δ * u) / u ^ 2) ^ 2 ≤ ((1 / 2 : ℝ) * (b : ℝ) * u ^ 2 + u) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_pos hδ0 hu_pos).le]
      have h1 : δ * u / (u ^ 2) ^ 2 ≤ 2 * (b : ℝ) * u ^ 3 := by
        rw [div_le_iff₀ (pow_pos (sq_pos_of_pos hu_pos) 2)]
        have heq : 2 * (b : ℝ) * u ^ 3 * (u ^ 2) ^ 2 = (2 * (b : ℝ) * u ^ 6) * u := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hδ_le_bu6 hu_pos.le
      have h2 : 2 * (b : ℝ) * u ^ 3 ≤ ((1 / 2 : ℝ) * (b : ℝ) * u ^ 2 + u) ^ 2 := by
        nlinarith only [sq_nonneg ((1 / 2 : ℝ) * (b : ℝ) * u ^ 2 - u)]
      linarith only [h1, h2]
    have hnn1 : 0 ≤ Real.sqrt (δ * u) / u ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * (b : ℝ) * u ^ 2 + u := by positivity
    nlinarith only [hsq_bd, hnn1, hnn2]
  have hsq_du_le : Real.sqrt (δ * u) ≤ 23 / 100 := by
    calc Real.sqrt (δ * u) ≤ Real.sqrt ((23 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hδ0, hδ1, hu_pos, hu_le])
      _ = 23 / 100 := Real.sqrt_sq (by norm_num)
  let χ_min : ℝ := (105 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16
  have hχ_min_nn : 0 ≤ χ_min := by dsimp only [χ_min]; positivity
  have hTrap : ∀ χ : ℝ, χ_min ≤ χ → χ ≤ χ_min + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ A.z ((b : ℝ) - δ)),
        rightTrapezoidArea χ A.z ((b : ℝ) - δ) - (P.card : ℝ) ≤
          ((258 / 100 : ℝ) + 14 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u +
            (51 / 100 : ℝ) / u ^ 2 + (85 / 10 : ℝ) / u + 70 * (b : ℝ) ^ 2 * u ^ 11 + 42 := by
    intro χ hχ_lo hχ_hi
    have hχ_nn : 0 ≤ χ := hχ_min_nn.trans hχ_lo
    have hWint_le : ((b - m_s : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b m_s
    have hχ_int : (105 / 100 : ℝ) * ((b - m_s : ℕ) : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16 ≤ χ := by
      have h1 : (105 / 100 : ℝ) * ((b - m_s : ℕ) : ℝ) * u ≤ (105 / 100 : ℝ) * (b : ℝ) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWint_le (by norm_num)) hu_pos.le
      dsimp only [χ_min] at hχ_lo; linarith only [h1, hχ_lo]
    rcases packTrapezoidInt_svb_depth0 (b - m_s) hz0 hz_le hRoom_int hχ_int with ⟨P_L, hPL⟩
    rcases packTrapezoidReal_peel hχ_nn hz0.le hδ0 hδ_lt1 hm_ge6 hmb P_L with ⟨Q, hQ⟩
    refine ⟨Q, hQ.trans ?_⟩
    have hPL' : rightTrapezoidArea χ A.z ((b - m_s : ℕ) : ℝ) - (P_L.card : ℝ) ≤
        ((258 / 100 : ℝ) + 10 * u) * (b : ℝ) * u + (51 / 100 : ℝ) / u ^ 2 + 4 / u +
          70 * (b : ℝ) ^ 2 * u ^ 11 + 30 := by
      have ha : ((258 / 100 : ℝ) + 10 * u) * ((b - m_s : ℕ) : ℝ) * u ≤
          ((258 / 100 : ℝ) + 10 * u) * (b : ℝ) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWint_le (by positivity)) hu_pos.le
      have hb' : 70 * ((b - m_s : ℕ) : ℝ) ^ 2 * u ^ 11 ≤ 70 * (b : ℝ) ^ 2 * u ^ 11 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hWint_le 2) (by norm_num)) (by positivity)
      linarith only [hPL, ha, hb']
    have hHs_le : χ + A.z * ((b - m_s : ℕ) : ℝ) ≤ (107 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 18 := by
      have h1 : A.z * ((b - m_s : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * (b : ℝ) * u := by
        have ha : A.z * ((b - m_s : ℕ) : ℝ) ≤ (2 * u ^ 3) * (b : ℝ) := by
          rw [hz_eq]; exact mul_le_mul_of_nonneg_left hWint_le (by positivity)
        have hb' : 2 * u ^ 3 * (b : ℝ) = (2 * u ^ 2) * ((b : ℝ) * u) := by ring
        have hc : 2 * u ^ 2 ≤ 2 / 100 := by linarith only [hu2_le]
        have hd := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg b) hu_pos.le)
        linarith only [ha, hb', hd]
      dsimp only [χ_min] at hχ_hi; linarith only [hχ_hi, h1]
    have hWs_le : (m_s : ℝ) - δ ≤ 1 / u := by linarith only [hm_le, hδ0]
    have hWs_nn : 0 ≤ (m_s : ℝ) - δ := by
      have : (6 : ℝ) ≤ (m_s : ℝ) := by exact_mod_cast hm_ge6
      linarith only [this, hδ_lt1]
    have hpeel1 : (χ + A.z * ((b - m_s : ℕ) : ℝ)) * A_p.s + (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) ≤
        ((107 / 100 : ℝ) * (b : ℝ) * u + (152 / 100 : ℝ) / u ^ 2 + 18) *
          ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) + 1 / u := by
      have ha : (χ + A.z * ((b - m_s : ℕ) : ℝ)) * A_p.s ≤
          ((107 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 18) *
            ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) :=
        mul_le_mul hHs_le hAp_s_le A_p.hs_pos.le (by positivity)
      have hb' : (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) ≤
          (1 / u ^ 2) * ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) := by
        have h1 := mul_le_mul hm_le hWs_le hWs_nn (by positivity)
        have h2 := mul_le_mul h1 hAp_s_le A_p.hs_pos.le (by positivity)
        rw [show (1 / u) * (1 / u) = 1 / u ^ 2 by ring] at h2
        linarith only [h2,
          show (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) = (m_s : ℝ) * ((m_s : ℝ) - δ) * A_p.s by ring]
      linarith only [ha, hb', hm_le,
        show (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) = (m_s : ℝ) + (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) by ring,
        show ((107 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 18) *
            ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) +
            (1 / u ^ 2) * ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) =
            ((107 / 100 : ℝ) * (b : ℝ) * u + (152 / 100 : ℝ) / u ^ 2 + 18) *
              ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) by ring]
    have hpeel2 : ((107 / 100 : ℝ) * (b : ℝ) * u + (152 / 100 : ℝ) / u ^ 2 + 18) *
        ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) + 1 / u ≤
        (4 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u + (45 / 10 : ℝ) / u + 119 / 10 := by
      have hexp : ((107 / 100 : ℝ) * (b : ℝ) * u + (152 / 100 : ℝ) / u ^ 2 + 18) *
            ((23 / 10 : ℝ) * u + (162 / 100 : ℝ) * Real.sqrt (δ * u)) + 1 / u =
          (2461 / 1000 : ℝ) * (b : ℝ) * u ^ 2 + (17334 / 10000 : ℝ) * Real.sqrt (δ * u) * (b : ℝ) * u +
            (4496 / 1000 : ℝ) / u + (24624 / 10000 : ℝ) * (Real.sqrt (δ * u) / u ^ 2) +
            (414 / 10 : ℝ) * u + (2916 / 100 : ℝ) * Real.sqrt (δ * u) := by
        field_simp [hu_pos.ne']; ring
      rw [hexp]
      have ht_inv : (4496 / 1000 : ℝ) / u ≤ (45 / 10 : ℝ) / u :=
        div_le_div_of_nonneg_right (by norm_num) hu_pos.le
      have ht_sq : (24624 / 10000 : ℝ) * (Real.sqrt (δ * u) / u ^ 2) ≤
          (124 / 100 : ℝ) * (b : ℝ) * u ^ 2 + 25 / 100 := by
        have h1 := mul_le_mul_of_nonneg_left hsq_du_u2 (by norm_num : (0 : ℝ) ≤ 24624 / 10000)
        nlinarith only [h1, Nat.cast_nonneg (α := ℝ) b, sq_nonneg u, hu_le]
      have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
      have hsq_nn : 0 ≤ Real.sqrt (δ * u) := Real.sqrt_nonneg _
      have ht_bu2 : (2461 / 1000 : ℝ) * (b : ℝ) * u ^ 2 + (124 / 100 : ℝ) * (b : ℝ) * u ^ 2 ≤
          4 * u * (b : ℝ) * u := by nlinarith only [hb_nn, sq_nonneg u]
      have ht_bdu : (17334 / 10000 : ℝ) * Real.sqrt (δ * u) * (b : ℝ) * u ≤
          (175 / 100 : ℝ) * Real.sqrt (δ * u) * (b : ℝ) * u := by
        have h1 : (17334 / 10000 : ℝ) ≤ 175 / 100 := by norm_num
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hsq_nn hb_nn) hu_pos.le)
        linarith only [h2]
      have ht_c : (414 / 10 : ℝ) * u + (2916 / 100 : ℝ) * Real.sqrt (δ * u) + 25 / 100 ≤ 119 / 10 := by
        linarith only [hu_le, hsq_du_le]
      linarith only [ht_inv, ht_sq, ht_bu2, ht_bdu, ht_c,
        show (4 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u =
          4 * u * (b : ℝ) * u + (175 / 100 : ℝ) * Real.sqrt (δ * u) * (b : ℝ) * u by ring]
    have htri : (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ 1 / 10 := by
      have h1 : (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ (1 / 2 : ℝ) * (2 * u ^ 3) * (1 / u) ^ 2 := by
        rw [hz_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWs_nn hWs_le 2) (by positivity)
      have h2 : (1 / 2 : ℝ) * (2 * u ^ 3) * (1 / u) ^ 2 = u := by field_simp [hu_pos.ne']
      linarith only [h1, h2, hu_le]
    show (rightTrapezoidArea χ A.z ((b - m_s : ℕ) : ℝ) - (P_L.card : ℝ)) +
      (χ + A.z * ((b - m_s : ℕ) : ℝ)) * A_p.s +
      (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) + (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ _
    have hsum_u : 4 / u + (45 / 10 : ℝ) / u = (85 / 10 : ℝ) / u := by ring
    linarith only [hPL', hpeel1, hpeel2, htri, hsum_u,
      show ((258 / 100 : ℝ) + 10 * u) * (b : ℝ) * u + (4 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u =
        ((258 / 100 : ℝ) + 14 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u by ring]
  rcases packSquare_of_trapezoid hb hbk hδ0 hδ_lt1 hχ_min_nn hH_ge hTrap with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show (2 * (k : ℝ) - (b : ℝ) - δ) * A.s +
    4 * (((258 / 100 : ℝ) + 14 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u +
      (51 / 100 : ℝ) / u ^ 2 + (85 / 10 : ℝ) / u + 70 * (b : ℝ) ^ 2 * u ^ 11 + 42) ≤ _
  have hdrop : (2 * (k : ℝ) - (b : ℝ) - δ) * A.s ≤ 2 * (k : ℝ) * A.s := by
    have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith only [hbR, hδ0, A.hs_pos]
  have h4mul : 4 * (((258 / 100 : ℝ) + 14 * u + (175 / 100 : ℝ) * Real.sqrt (δ * u)) * (b : ℝ) * u +
      (51 / 100 : ℝ) / u ^ 2 + (85 / 10 : ℝ) / u + 70 * (b : ℝ) ^ 2 * u ^ 11 + 42) =
      ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u +
        (204 / 100 : ℝ) / u ^ 2 + 34 / u + 280 * (b : ℝ) ^ 2 * u ^ 11 + 168 := by ring
  linarith only [hdrop, h4mul]

/-! ## Section 3: Intermediate SVB Regimes (`2^20 ≤ k ≤ 2^64`) -/

/-- Parameterized single-block bound for `2^20 ≤ k ≤ 2^64`, `δ ≤ s_hi * k^(-3/5)` (`s_hi ≤ 10`),
expressing total waste as an explicit rational multiple of `k^(2/5)`. -/
private theorem svb_small_core {k : ℕ} {δ s_hi R_hi u_fac k15_min : ℝ}
    (hk20 : (2 : ℝ) ^ (20 : ℕ) ≤ (k : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hs_pos : 0 < s_hi) (hs_le10 : s_hi ≤ 10)
    (hδ_le : δ ≤ s_hi * (k : ℝ) ^ (-(3 : ℝ) / 5))
    (hk15_ge : k15_min ≤ (k : ℝ) ^ ((1 : ℝ) / 5)) (hk15_min_ge : 16 ≤ k15_min)
    (hR_ok : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * s_hi) ≤ R_hi)
    (hu_ok : (1001 / 1000 : ℝ) * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) ≤ u_fac ^ (3 : ℕ))
    (hu_fac_pos : 0 < u_fac) :
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤
        ((4 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
          (1032 / 100 : ℝ) * (65 / 100 : ℝ) * u_fac +
          (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
          (56 * (65 / 100 : ℝ) * u_fac ^ 2 + 34 / (115 / 100 : ℝ)) / k15_min +
          (7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) + 168) / k15_min ^ 2 +
          1 / 100) * (k : ℝ) ^ ((2 : ℝ) / 5)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk20
  have hδ_lt1 : δ < 1 := by linarith only [hδ1]
  have hk15_pos : 0 < k15_min := by linarith only [hk15_min_ge]
  have hk15_16 : (16 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) := hk15_min_ge.trans hk15_ge
  have hk25_ge : k15_min ^ 2 ≤ (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 := pow_le_pow_left₀ hk15_pos.le hk15_ge 2
    rwa [← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      show (1 : ℝ) / 5 * (2 : ℕ) = (2 : ℝ) / 5 by norm_num] at h1
  have hk35_ge : (4096 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 3 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (4096 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 3)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  let b0 : ℝ := (65 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)
  have hb0_ge : (2662 : ℝ) ≤ b0 := by dsimp only [b0]; linarith only [hk35_ge]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have h256 : (256 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) :=
    (show (256 : ℝ) ≤ k15_min ^ 2 by nlinarith only [hk15_min_ge]).trans hk25_ge
  have hbk : b ≤ k / 2 := by
    have hk35_le : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (k : ℝ) / 256 := by
      have hm : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left h256 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5))
      linarith only [hm, h1]
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; dsimp only [b0] at hb_le; linarith only [hb_le, hk35_le]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ_lt1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ_lt1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (1999 / 1000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ1]
  have hD_le : D ≤ 2 * b0 := by dsimp only [D]; linarith only [hb_le, hδ0]
  have hD_pos : 0 < D := htb.1.1
  have hu_ang_le : δ * D ≤ (13 / 10 : ℝ) * s_hi := by
    have h1 := mul_le_mul hδ_le hD_le hD_pos.le (by positivity)
    have heq : s_hi * (k : ℝ) ^ (-(3 : ℝ) / 5) * (2 * b0) = (13 / 10 : ℝ) * s_hi := by
      dsimp only [b0]
      have hm : (k : ℝ) ^ (-(3 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc s_hi * (k : ℝ) ^ (-(3 : ℝ) / 5) * (2 * ((65 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)))
          = (13 / 10 : ℝ) * s_hi * ((k : ℝ) ^ (-(3 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by ring
        _ = (13 / 10 : ℝ) * s_hi := by rw [hm, mul_one]
    linarith only [h1, heq]
  have h1R_le : 1 + Real.sqrt (1 + δ * D) ≤ R_hi := by
    have h0 : 1 + Real.sqrt (1 + δ * D) ≤ 1 + Real.sqrt (1 + (13 / 10 : ℝ) * s_hi) := by
      linarith only [Real.sqrt_le_sqrt (by linarith only [hu_ang_le] : 1 + δ * D ≤ 1 + (13 / 10 : ℝ) * s_hi)]
    exact h0.trans hR_ok
  have hR_pos : 0 < R_hi := lt_of_lt_of_le (by positivity) h1R_le
  have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤
      (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
    have hinv : (k : ℝ) ^ (-(3 : ℝ) / 5) = 1 / (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    calc (1 + Real.sqrt (1 + δ * D)) / D
        ≤ R_hi / ((1999 / 1000 : ℝ) * b0) := div_le_div₀ hR_pos.le h1R_le (by positivity) hD_ge
      _ = (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
          dsimp only [b0]; rw [hinv]; field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
  have ht_le_10 : (1 + Real.sqrt (1 + δ * D)) / D ≤ 91 / 100000 := by
    have h1R_10 : 1 + Real.sqrt (1 + δ * D) ≤ 48 / 10 := by
      have hsq : Real.sqrt (1 + δ * D) ≤ 38 / 10 := by
        calc Real.sqrt (1 + δ * D) ≤ Real.sqrt ((38 / 10 : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith only [hu_ang_le, hs_le10])
          _ = 38 / 10 := Real.sqrt_sq (by norm_num)
      linarith only [hsq]
    calc (1 + Real.sqrt (1 + δ * D)) / D ≤ (48 / 10 : ℝ) / ((1999 / 1000 : ℝ) * 2662) :=
          div_le_div₀ (by norm_num) h1R_10 (by norm_num) (by linarith only [hD_ge, hb0_ge])
      _ ≤ 91 / 100000 := by norm_num
  have hden : (99999 / 100000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
    nlinarith only [htb.1.2.2.1, ht_le_10]
  have hz_le_500 : A.z ≤ 1 / 500 := by
    rw [htb.2.2.1.2.1]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * (91 / 100000 : ℝ)) / (99999 / 100000 : ℝ) :=
          div_le_div₀ (by norm_num) (by linarith only [ht_le_10]) (by norm_num) hden
      _ ≤ 1 / 500 := by norm_num
  have hz_le_R : A.z ≤ (2002 / 1000 : ℝ) * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) *
      (k : ℝ) ^ (-(3 : ℝ) / 5) := by
    rw [htb.2.2.1.2.1]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5))) /
            (99999 / 100000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
      _ ≤ (2002 / 1000 : ℝ) * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) *
            (k : ℝ) ^ (-(3 : ℝ) / 5) := by
          have hnn : 0 ≤ (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by positivity
          nlinarith only [hnn]
  let u : ℝ := (A.z / 2) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by have := A.hz_pos; positivity) _
  have hu_cube : u ^ 3 = A.z / 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := A.hz_pos; positivity)]; norm_num
  have hu_le_10 : u ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    have : (1 / 10 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith only [this, hu_cube, hz_le_500]
  have hu_le_fac : u ≤ u_fac * (k : ℝ) ^ (-(1 : ℝ) / 5) := by
    have hcube : u ^ (3 : ℕ) ≤ (u_fac * (k : ℝ) ^ (-(1 : ℝ) / 5)) ^ (3 : ℕ) := by
      rw [hu_cube, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
      have heq : -((1 : ℝ) / 5) * (3 : ℕ) = -(3 : ℝ) / 5 := by norm_num
      rw [neg_div, heq]
      have h1 := mul_le_mul_of_nonneg_right hu_ok (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(3 : ℝ) / 5))
      linarith only [hz_le_R, h1]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
    linarith only [this, hcube]
  have hu_ge : (115 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 5) ≤ u := by
    have hz_ge : (40 / 13 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 5) ≤ A.z := by
      have h1 : 2 / b0 ≤ 2 / (b : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < b)) hb_le
      have h2 : 2 / b0 = (40 / 13 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
        dsimp only [b0]; rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
        field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']; ring
      linarith only [h1, h2, htb.2.2.2.1]
    have hcube : ((115 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 5)) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := by
      rw [hu_cube, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
      have heq : -((1 : ℝ) / 5) * (3 : ℕ) = -(3 : ℝ) / 5 := by norm_num
      rw [neg_div, heq]
      have hnn : 0 ≤ (k : ℝ) ^ (-(3 : ℝ) / 5) := by positivity
      nlinarith only [hz_ge, hnn]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 3 ≠ 0)
    linarith only [this, hcube]
  have h1u_le : 1 / u ≤ (1 / (115 / 100 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
    calc 1 / u ≤ 1 / ((115 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 5)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hu_ge
      _ = (1 / (115 / 100 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
          field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
  have hRoom_b : 4 / u + 10 ≤ (b : ℝ) := by
    have hk15_35 : (k : ℝ) ^ ((1 : ℝ) / 5) ≤ (1 / 256 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hm : (k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left h256 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5))
      linarith only [hm, h1]
    have h4u : 4 / u ≤ 4 * (1 / (115 / 100 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [show 4 / u = 4 * (1 / u) by ring]; linarith only [h1u_le]
    dsimp only [b0] at hb_gt hb0_ge
    linarith only [h4u, hk15_35, hb_gt, hb0_ge, hk35_ge]
  have hH_ge : 2 * ((105 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16) +
      A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have h1u2 : 1 / u ^ 2 ≤ (k : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ (by positivity) h1u_le 2
      rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le] at h1
      have heq : (1 : ℝ) / 5 * (2 : ℕ) = (2 : ℝ) / 5 := by norm_num
      rw [heq] at h1
      nlinarith only [h1, Real.rpow_pos_of_pos hk_pos ((2 : ℝ) / 5)]
    have hk25_le_k : (k : ℝ) ^ ((2 : ℝ) / 5) ≤ (k : ℝ) / 4096 := by
      have hm : (k : ℝ) ^ ((2 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk35_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5))
      linarith only [hm, h1]
    have hb_k : (b : ℝ) ≤ (1 / 256 : ℝ) * (k : ℝ) := by
      have hm : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left h256 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5))
      dsimp only [b0] at hb_le; linarith only [hb_le, hm, h1]
    have hbu : (b : ℝ) * u ≤ (b : ℝ) * (1 / 10) := mul_le_mul_of_nonneg_left hu_le_10 (Nat.cast_nonneg b)
    have hzb : A.z * ((b : ℝ) - δ) ≤ (1 / 500 : ℝ) * (b : ℝ) := by
      have hb_nn : 0 ≤ (b : ℝ) - δ := by
        have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
        linarith only [this, hδ_lt1]
      exact (mul_le_mul hz_le_500 (by linarith only [hδ0] : (b : ℝ) - δ ≤ (b : ℝ)) hb_nn (by norm_num))
    linarith only [hbu, h1u2, hk25_le_k, hb_k, hzb, hk20,
      show (52 / 100 : ℝ) / u ^ 2 = (52 / 100 : ℝ) * (1 / u ^ 2) by ring]
  rcases packSquare_svb_peel hb_ge6 hbk hδ0 hδ1 hz_le_500 hRoom_b hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u +
    (204 / 100 : ℝ) / u ^ 2 + 34 / u + 280 * (b : ℝ) ^ 2 * u ^ 11 + 168 ≤ _
  have hbu_le : (b : ℝ) * u ≤ (65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have ha := mul_le_mul hb_le hu_le_fac hu_pos.le (by linarith only [hb0_ge])
    have heq : b0 * (u_fac * (k : ℝ) ^ (-(1 : ℝ) / 5)) = (65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5) := by
      dsimp only [b0]
      have hm : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ (-(1 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      rw [← hm]; ring
    linarith only [ha, heq]
  have ht1 : 2 * (k : ℝ) * A.s ≤ 4 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have ha := mul_le_mul_of_nonneg_left (by linarith only [htb.2.2.1.1, ht_le] : A.s ≤ 2 * ((R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5))) (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hm : (k : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [mul_rpow_self hk_pos]; norm_num
    rw [show 2 * (k : ℝ) * (2 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ)) * (k : ℝ) ^ (-(3 : ℝ) / 5))) =
      4 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * ((k : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 5)) by ring, hm] at ha
    exact ha
  have ht2 : (1032 / 100 : ℝ) * (b : ℝ) * u ≤ (1032 / 100 : ℝ) * (65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    linarith only [hbu_le,
      show (1032 / 100 : ℝ) * (b : ℝ) * u = (1032 / 100 : ℝ) * ((b : ℝ) * u) by ring,
      show (1032 / 100 : ℝ) * (65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5) =
        (1032 / 100 : ℝ) * ((65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5)) by ring]
  have ht3 : 56 * u * (b : ℝ) * u ≤ 56 * (65 / 100 : ℝ) * u_fac ^ 2 / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have ha := mul_le_mul hu_le_fac hbu_le (by positivity) (by positivity)
    have hinv : (k : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 / k15_min := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one hk15_pos hk15_ge
    calc 56 * u * (b : ℝ) * u = 56 * (u * ((b : ℝ) * u)) := by ring
      _ ≤ 56 * ((u_fac * (k : ℝ) ^ (-(1 : ℝ) / 5)) * ((65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5))) :=
          mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = 56 * (65 / 100 : ℝ) * u_fac ^ 2 * (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) := by ring
      _ ≤ 56 * (65 / 100 : ℝ) * u_fac ^ 2 * (1 / k15_min) * (k : ℝ) ^ ((2 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
      _ = 56 * (65 / 100 : ℝ) * u_fac ^ 2 / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) := by ring
  have ht4 : 7 * Real.sqrt (δ * u) * (b : ℝ) * u ≤
      7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) / k15_min ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have hdu : δ * u ≤ s_hi * u_fac * (k : ℝ) ^ (-(4 : ℝ) / 5) := by
      have ha := mul_le_mul hδ_le hu_le_fac hu_pos.le (by positivity)
      have hm : (k : ℝ) ^ (-(3 : ℝ) / 5) * (k : ℝ) ^ (-(1 : ℝ) / 5) = (k : ℝ) ^ (-(4 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      rw [show s_hi * (k : ℝ) ^ (-(3 : ℝ) / 5) * (u_fac * (k : ℝ) ^ (-(1 : ℝ) / 5)) =
        s_hi * u_fac * ((k : ℝ) ^ (-(3 : ℝ) / 5) * (k : ℝ) ^ (-(1 : ℝ) / 5)) by ring, hm] at ha
      exact ha
    have hsq_du : Real.sqrt (δ * u) ≤ Real.sqrt (s_hi * u_fac) * (k : ℝ) ^ (-(2 : ℝ) / 5) := by
      calc Real.sqrt (δ * u) ≤ Real.sqrt (s_hi * u_fac * (k : ℝ) ^ (-(4 : ℝ) / 5)) := Real.sqrt_le_sqrt hdu
        _ = Real.sqrt (s_hi * u_fac) * ((k : ℝ) ^ (-(4 : ℝ) / 5)) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ s_hi * u_fac), Real.sqrt_eq_rpow ((k : ℝ) ^ _)]
        _ = Real.sqrt (s_hi * u_fac) * (k : ℝ) ^ (-(2 : ℝ) / 5) := by
            rw [← Real.rpow_mul hk_pos.le]; norm_num
    have ha := mul_le_mul hsq_du hbu_le (by positivity) (by positivity)
    have hcancel : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hconst : 7 * Real.sqrt (δ * u) * (b : ℝ) * u ≤ 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) := by
      calc 7 * Real.sqrt (δ * u) * (b : ℝ) * u = 7 * (Real.sqrt (δ * u) * ((b : ℝ) * u)) := by ring
        _ ≤ 7 * ((Real.sqrt (s_hi * u_fac) * (k : ℝ) ^ (-(2 : ℝ) / 5)) *
              ((65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5))) := mul_le_mul_of_nonneg_left ha (by norm_num)
        _ = 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) *
              ((k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5)) := by ring
        _ = 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) := by rw [hcancel, mul_one]
    have h1 : 1 ≤ (k : ℝ) ^ ((2 : ℝ) / 5) / k15_min ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hk15_pos)]; exact hk25_ge
    calc 7 * Real.sqrt (δ * u) * (b : ℝ) * u
        ≤ 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) * 1 := by linarith only [hconst]
      _ ≤ 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) * ((k : ℝ) ^ ((2 : ℝ) / 5) / k15_min ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) / k15_min ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) := by ring
  have ht5 : (204 / 100 : ℝ) / u ^ 2 ≤ (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 := pow_le_pow_left₀ (by positivity) h1u_le 2
    rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le] at h1
    have heq : (1 : ℝ) / 5 * (2 : ℕ) = (2 : ℝ) / 5 := by norm_num
    rw [heq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 204 / 100)
    linarith only [h2,
      show (204 / 100 : ℝ) / u ^ 2 = (204 / 100 : ℝ) * (1 / u ^ 2) by ring,
      show (204 / 100 : ℝ) * ((1 / (115 / 100 : ℝ)) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5)) =
        (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) by ring]
  have ht6 : 34 / u ≤ 34 / (115 / 100 : ℝ) / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have hk15_div : (k : ℝ) ^ ((1 : ℝ) / 5) ≤ (1 / k15_min) * (k : ℝ) ^ ((2 : ℝ) / 5) := by
      have hm : (k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk15_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5))
      rw [one_div_mul_eq_div, le_div_iff₀ hk15_pos]; linarith only [hm, h1]
    calc 34 / u = 34 * (1 / u) := by ring
      _ ≤ 34 * ((1 / (115 / 100 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 5)) := mul_le_mul_of_nonneg_left h1u_le (by norm_num)
      _ ≤ 34 * ((1 / (115 / 100 : ℝ)) * ((1 / k15_min) * (k : ℝ) ^ ((2 : ℝ) / 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk15_div (by norm_num)) (by norm_num)
      _ = 34 / (115 / 100 : ℝ) / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) := by ring
  have ht7 : 280 * (b : ℝ) ^ 2 * u ^ 11 ≤ (1 / 100 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    have hbu2 : (b : ℝ) ^ 2 * u ^ 11 = ((b : ℝ) * u ^ 3) ^ 2 * u ^ 5 := by ring
    have hbu3 : (b : ℝ) * u ^ 3 ≤ 4 := by
      have h1 : (b : ℝ) * u ^ 3 = (b : ℝ) * (A.z / 2) := by rw [hu_cube]
      have h2 : (b : ℝ) * A.z ≤ b0 * ((2002 / 1000 : ℝ) * (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5)) := by
        have hz48 : A.z ≤ (2002 / 1000 : ℝ) * (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
          rw [htb.2.2.1.2.1]
          have h1R_48 : 1 + Real.sqrt (1 + δ * D) ≤ 48 / 10 := by
            have hsq : Real.sqrt (1 + δ * D) ≤ 38 / 10 := by
              calc Real.sqrt (1 + δ * D) ≤ Real.sqrt ((38 / 10 : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (by linarith only [hu_ang_le, hs_le10])
                _ = 38 / 10 := Real.sqrt_sq (by norm_num)
            linarith only [hsq]
          have ht48 : (1 + Real.sqrt (1 + δ * D)) / D ≤ (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
            have hinv : (k : ℝ) ^ (-(3 : ℝ) / 5) = 1 / (k : ℝ) ^ ((3 : ℝ) / 5) := by
              rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
            calc (1 + Real.sqrt (1 + δ * D)) / D ≤ (48 / 10 : ℝ) / ((1999 / 1000 : ℝ) * b0) :=
                  div_le_div₀ (by norm_num) h1R_48 (by positivity) hD_ge
              _ = (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
                  dsimp only [b0]; rw [hinv]; field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
          calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
              ≤ (2 * ((48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5))) /
                  (99999 / 100000 : ℝ) :=
                div_le_div₀ (by positivity) (by linarith only [ht48]) (by norm_num) hden
            _ ≤ _ := by
                have hnn : 0 ≤ (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5) := by positivity
                nlinarith only [hnn]
        exact mul_le_mul hb_le hz48 A.hz_pos.le (by linarith only [hb0_ge])
      have hcancel : b0 * (k : ℝ) ^ (-(3 : ℝ) / 5) = 65 / 100 := by
        dsimp only [b0]
        have hm : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ (-(3 : ℝ) / 5) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        rw [mul_assoc, hm, mul_one]
      have h3 : b0 * ((2002 / 1000 : ℝ) * (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ (-(3 : ℝ) / 5)) =
          (2002 / 1000 : ℝ) * (48 / 10 / (1999 / 1000 : ℝ)) := by
        calc _ = (2002 / 1000 : ℝ) * (48 / 10 / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (b0 * (k : ℝ) ^ (-(3 : ℝ) / 5)) := by ring
          _ = _ := by rw [hcancel]; ring
      linarith only [h1, h2, h3]
    have hu5 : u ^ 5 ≤ (1 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hu_pos.le hu_le_10 5
    have hconst : 280 * (b : ℝ) ^ 2 * u ^ 11 ≤ 1 := by
      rw [show 280 * (b : ℝ) ^ 2 * u ^ 11 = 280 * (((b : ℝ) * u ^ 3) ^ 2 * u ^ 5) by ring]
      have hsq : ((b : ℝ) * u ^ 3) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (by positivity) hbu3 2
      have hprod := mul_le_mul hsq hu5 (by positivity) (by norm_num)
      linarith only [hprod]
    linarith only [hconst, h256]
  have ht8 : (168 : ℝ) ≤ 168 / k15_min ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk15_pos)]; linarith only [hk25_ge]
  have hcomb : ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u =
      (1032 / 100 : ℝ) * (b : ℝ) * u + 56 * u * (b : ℝ) * u + 7 * Real.sqrt (δ * u) * (b : ℝ) * u := by ring
  have hrhs : (4 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
      (1032 / 100 : ℝ) * (65 / 100 : ℝ) * u_fac +
      (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
      (56 * (65 / 100 : ℝ) * u_fac ^ 2 + 34 / (115 / 100 : ℝ)) / k15_min +
      (7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) + 168) / k15_min ^ 2 +
      1 / 100) * (k : ℝ) ^ ((2 : ℝ) / 5) =
      4 * (R_hi / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) * (k : ℝ) ^ ((2 : ℝ) / 5) +
      (1032 / 100 : ℝ) * (65 / 100 : ℝ) * u_fac * (k : ℝ) ^ ((2 : ℝ) / 5) +
      56 * (65 / 100 : ℝ) * u_fac ^ 2 / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) +
      7 * (65 / 100 : ℝ) * u_fac * Real.sqrt (s_hi * u_fac) / k15_min ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) +
      (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) +
      34 / (115 / 100 : ℝ) / k15_min * (k : ℝ) ^ ((2 : ℝ) / 5) +
      (1 / 100 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 5) +
      168 / k15_min ^ 2 * (k : ℝ) ^ ((2 : ℝ) / 5) := by ring
  linarith only [hcomb, hrhs, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

/-- Intermediate small-shortfall regime (`2^20 ≤ k ≤ 2^64`, `δ ≤ 10 * k^(-3/5)`). -/
theorem three_phase_svb_small {k : ℕ} {δ : ℝ}
    (hk20 : (2 : ℝ) ^ (20 : ℕ) ≤ (k : ℝ)) (hk64 : (k : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_le : δ ≤ 10 * (k : ℝ) ^ (-(3 : ℝ) / 5)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk20
  have hk15_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (16 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  -- Helper: bound `k^(2/5) ≤ (c_s^(-3/11)) * k^(1/55) * E2` whenever `c_s * k^(-3/5) ≤ δ`
  have hscale_E2 : ∀ (c_s c_s_m311 k155_hi : ℝ), 0 < c_s →
      c_s * (k : ℝ) ^ (-(3 : ℝ) / 5) ≤ δ →
      c_s ^ (-(3 : ℝ) / 11) ≤ c_s_m311 →
      (k : ℝ) ^ ((1 : ℝ) / 55) ≤ k155_hi →
      (k : ℝ) ^ ((2 : ℝ) / 5) ≤ (c_s_m311 * k155_hi) * threePhaseEnvelope k δ := by
    intro c_s c_s_m311 k155_hi hcs_pos hcs_le hcm hk55
    have hd : δ ^ (-(3 : ℝ) / 11) ≤ c_s_m311 * (k : ℝ) ^ ((9 : ℝ) / 55) := by
      rw [neg_div, Real.rpow_neg hδ0.le]
      have h1 : (c_s * (k : ℝ) ^ (-(3 : ℝ) / 5)) ^ ((3 : ℝ) / 11) ≤ δ ^ ((3 : ℝ) / 11) :=
        Real.rpow_le_rpow (by positivity) hcs_le (by norm_num)
      rw [Real.mul_rpow hcs_pos.le (by positivity), ← Real.rpow_mul hk_pos.le] at h1
      have h2 := inv_anti₀ (by positivity) h1
      rw [mul_inv, ← Real.rpow_neg hcs_pos.le, ← neg_div] at h2
      have h3 : ((k : ℝ) ^ (-(3 : ℝ) / 5 * ((3 : ℝ) / 11)))⁻¹ = (k : ℝ) ^ ((9 : ℝ) / 55) := by
        rw [← Real.rpow_neg hk_pos.le]; congr 1; norm_num
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hcm (by positivity))
    have hfac : (k : ℝ) ^ (-(8 : ℝ) / 55) * δ ^ (-(3 : ℝ) / 11) ≤ c_s_m311 * k155_hi := by
      have h1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(8 : ℝ) / 55))
      have hm : (k : ℝ) ^ (-(8 : ℝ) / 55) * (k : ℝ) ^ ((9 : ℝ) / 55) = (k : ℝ) ^ ((1 : ℝ) / 55) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2 : (k : ℝ) ^ (-(8 : ℝ) / 55) * (c_s_m311 * (k : ℝ) ^ ((9 : ℝ) / 55)) =
          c_s_m311 * (k : ℝ) ^ ((1 : ℝ) / 55) := by rw [← hm]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hk55 (le_trans (by positivity) hcm))
    have heq : (k : ℝ) ^ ((2 : ℝ) / 5) =
        ((k : ℝ) ^ (-(8 : ℝ) / 55) * δ ^ (-(3 : ℝ) / 11)) *
          ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
      have hk1 : (k : ℝ) ^ (-(8 : ℝ) / 55) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ (-(3 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) = 1 := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 5) * 1 := (mul_one _).symm
        _ = ((k : ℝ) ^ (-(8 : ℝ) / 55) * (k : ℝ) ^ ((6 : ℝ) / 11)) * (δ ^ (-(3 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
            rw [hk1, hδ1']
        _ = _ := by ring
    have henv : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ threePhaseEnvelope k δ :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans
      (mul_le_mul_of_nonneg_left henv (mul_nonneg (le_trans (by positivity) hcm) (le_trans (by positivity) hk55)))
  have hscale_E1 : ∀ k140_hi : ℝ, (k : ℝ) ^ ((1 : ℝ) / 40) ≤ k140_hi →
      (k : ℝ) ^ ((2 : ℝ) / 5) ≤ k140_hi * threePhaseEnvelope k δ := by
    intro k140_hi hk40
    have heq : (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) ^ ((1 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have henv : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ threePhaseEnvelope k δ := le_max_left _ _
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hk40 (by positivity)).trans
      (mul_le_mul_of_nonneg_left henv (le_trans (by positivity) hk40))
  by_cases hk40 : (k : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ)
  · have hk140 : (k : ℝ) ^ ((1 : ℝ) / 40) ≤ 2 :=
      (Real.rpow_le_rpow hk_pos.le hk40 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 40 (by norm_num) (by positivity) (by norm_num) (by norm_num))
    have hk155 : (k : ℝ) ^ ((1 : ℝ) / 55) ≤ 166 / 100 :=
      (Real.rpow_le_rpow hk_pos.le hk40 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 55 (by norm_num) (by positivity) (by norm_num) (by norm_num))
    by_cases hs1 : δ ≤ 1 * (k : ℝ) ^ (-(3 : ℝ) / 5)
    · have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 1) ≤ 252 / 100 := by
        have : Real.sqrt (1 + (13 / 10 : ℝ) * 1) ≤ 152 / 100 :=
          (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
        linarith only [this]
      rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs1 hk15_ge16 le_rfl hR (by norm_num) (by norm_num : (0 : ℝ) < 125 / 100) with ⟨P, hP⟩
      have hsq : Real.sqrt (1 * (125 / 100 : ℝ)) ≤ 112 / 100 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      have hc : (4 * ((252 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
          (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (125 / 100 : ℝ) +
          (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
          (56 * (65 / 100 : ℝ) * (125 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 16 +
          (7 * (65 / 100 : ℝ) * (125 / 100 : ℝ) * Real.sqrt (1 * (125 / 100 : ℝ)) + 168) / 16 ^ 2 +
          1 / 100) ≤ 25 := by linarith only [hsq]
      refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
      have hs := hscale_E1 2 hk140
      linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
    push Not at hs1
    by_cases hs3 : δ ≤ 3 * (k : ℝ) ^ (-(3 : ℝ) / 5)
    · have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 3) ≤ 322 / 100 := by
        have : Real.sqrt (1 + (13 / 10 : ℝ) * 3) ≤ 222 / 100 :=
          (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
        linarith only [this]
      rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs3 hk15_ge16 le_rfl hR (by norm_num) (by norm_num : (0 : ℝ) < 136 / 100) with ⟨P, hP⟩
      have hsq : Real.sqrt (3 * (136 / 100 : ℝ)) ≤ 203 / 100 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      have hc : (4 * ((322 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
          (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (136 / 100 : ℝ) +
          (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
          (56 * (65 / 100 : ℝ) * (136 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 16 +
          (7 * (65 / 100 : ℝ) * (136 / 100 : ℝ) * Real.sqrt (3 * (136 / 100 : ℝ)) + 168) / 16 ^ 2 +
          1 / 100) ≤ 29 := by linarith only [hsq]
      refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
      have hs := hscale_E2 1 1 (166 / 100) (by norm_num) hs1.le (by norm_num) hk155
      linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
    push Not at hs3
    have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 10) ≤ 475 / 100 := by
      have : Real.sqrt (1 + (13 / 10 : ℝ) * 10) ≤ 375 / 100 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [this]
    rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hδ_le hk15_ge16 le_rfl hR (by norm_num) (by norm_num : (0 : ℝ) < 155 / 100) with ⟨P, hP⟩
    have hsq : Real.sqrt (10 * (155 / 100 : ℝ)) ≤ 4 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have hc : (4 * ((475 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
        (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (155 / 100 : ℝ) +
        (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
        (56 * (65 / 100 : ℝ) * (155 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 16 +
        (7 * (65 / 100 : ℝ) * (155 / 100 : ℝ) * Real.sqrt (10 * (155 / 100 : ℝ)) + 168) / 16 ^ 2 +
        1 / 100) ≤ 36 := by linarith only [hsq]
    refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
    have h3m : (3 : ℝ) ^ (-(3 : ℝ) / 11) ≤ 75 / 100 :=
      rpow_neg_div_le_of_pow_le 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hs := hscale_E2 3 (75 / 100) (166 / 100) (by norm_num) hs3.le h3m hk155
    linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
  push Not at hk40
  have hk15_ge256 : (256 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (256 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk40.le (by norm_num))
  have hk155 : (k : ℝ) ^ ((1 : ℝ) / 55) ≤ 2241 / 1000 :=
    (Real.rpow_le_rpow hk_pos.le hk64 (by norm_num)).trans
      (rpow_div_le_of_le_pow 1 55 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  by_cases hs_half : δ ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 5)
  · have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * (1 / 2)) ≤ 2285 / 1000 := by
      have : Real.sqrt (1 + (13 / 10 : ℝ) * (1 / 2)) ≤ 1285 / 1000 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [this]
    have hsq : Real.sqrt ((1 / 2 : ℝ) * (121 / 100 : ℝ)) ≤ 78 / 100 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    by_cases hk50 : (k : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ)
    · have hk140 : (k : ℝ) ^ ((1 : ℝ) / 40) ≤ 238 / 100 :=
        (Real.rpow_le_rpow hk_pos.le hk50 (by norm_num)).trans
          (rpow_div_le_of_le_pow 1 40 (by norm_num) (by positivity) (by norm_num) (by norm_num))
      rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs_half hk15_ge256 (by norm_num) hR (by norm_num) (by norm_num : (0 : ℝ) < 121 / 100) with ⟨P, hP⟩
      have hc : (4 * ((2285 / 1000 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
          (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (121 / 100 : ℝ) +
          (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
          (56 * (65 / 100 : ℝ) * (121 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 256 +
          (7 * (65 / 100 : ℝ) * (121 / 100 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (121 / 100 : ℝ)) + 168) / 256 ^ 2 +
          1 / 100) ≤ 18 := by linarith only [hsq]
      refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
      have hs := hscale_E1 (238 / 100) hk140
      linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
    · push Not at hk50
      have hk15_ge1024 : (1024 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
        (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (1024 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (50 : ℕ)) ^ 1)).trans
          (Real.rpow_le_rpow (by positivity) hk50.le (by norm_num))
      have hk140 : (k : ℝ) ^ ((1 : ℝ) / 40) ≤ 3032 / 1000 :=
        (Real.rpow_le_rpow hk_pos.le hk64 (by norm_num)).trans
          (rpow_div_le_of_le_pow 1 40 (by norm_num) (by positivity) (by norm_num) (by norm_num))
      rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs_half hk15_ge1024 (by norm_num) hR (by norm_num) (by norm_num : (0 : ℝ) < 121 / 100) with ⟨P, hP⟩
      have hc : (4 * ((2285 / 1000 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
          (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (121 / 100 : ℝ) +
          (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
          (56 * (65 / 100 : ℝ) * (121 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 1024 +
          (7 * (65 / 100 : ℝ) * (121 / 100 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (121 / 100 : ℝ)) + 168) / 1024 ^ 2 +
          1 / 100) ≤ 17 := by linarith only [hsq]
      refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
      have hs := hscale_E1 (3032 / 1000) hk140
      linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
  push Not at hs_half
  by_cases hs1 : δ ≤ 1 * (k : ℝ) ^ (-(3 : ℝ) / 5)
  · have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 1) ≤ 252 / 100 := by
      have : Real.sqrt (1 + (13 / 10 : ℝ) * 1) ≤ 152 / 100 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [this]
    rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs1 hk15_ge256 (by norm_num) hR (by norm_num) (by norm_num : (0 : ℝ) < 125 / 100) with ⟨P, hP⟩
    have hsq : Real.sqrt (1 * (125 / 100 : ℝ)) ≤ 112 / 100 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have hc : (4 * ((252 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
        (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (125 / 100 : ℝ) +
        (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
        (56 * (65 / 100 : ℝ) * (125 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 256 +
        (7 * (65 / 100 : ℝ) * (125 / 100 : ℝ) * Real.sqrt (1 * (125 / 100 : ℝ)) + 168) / 256 ^ 2 +
        1 / 100) ≤ 182 / 10 := by linarith only [hsq]
    refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
    have hhalfm : (1 / 2 : ℝ) ^ (-(3 : ℝ) / 11) ≤ 121 / 100 := by
      have h1 : (1 / 2 : ℝ) ^ (-(3 : ℝ) / 11) = (2 : ℝ) ^ ((3 : ℝ) / 11) := by
        rw [one_div, Real.inv_rpow (by norm_num), neg_div, Real.rpow_neg (by norm_num), inv_inv]
      rw [h1]; exact rpow_div_le_of_le_pow 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hs := hscale_E2 (1 / 2) (121 / 100) (2241 / 1000) (by norm_num) hs_half.le hhalfm hk155
    linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
  push Not at hs1
  by_cases hs2 : δ ≤ 2 * (k : ℝ) ^ (-(3 : ℝ) / 5)
  · have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 2) ≤ 290 / 100 := by
      have : Real.sqrt (1 + (13 / 10 : ℝ) * 2) ≤ 190 / 100 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith only [this]
    rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hs2 hk15_ge256 (by norm_num) hR (by norm_num) (by norm_num : (0 : ℝ) < 131 / 100) with ⟨P, hP⟩
    have hsq : Real.sqrt (2 * (131 / 100 : ℝ)) ≤ 162 / 100 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    have hc : (4 * ((290 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
        (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (131 / 100 : ℝ) +
        (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
        (56 * (65 / 100 : ℝ) * (131 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 256 +
        (7 * (65 / 100 : ℝ) * (131 / 100 : ℝ) * Real.sqrt (2 * (131 / 100 : ℝ)) + 168) / 256 ^ 2 +
        1 / 100) ≤ 20 := by linarith only [hsq]
    refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
    have hs := hscale_E2 1 1 (2241 / 1000) (by norm_num) hs1.le (by norm_num) hk155
    linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]
  push Not at hs2
  have hR : 1 + Real.sqrt (1 + (13 / 10 : ℝ) * 10) ≤ 475 / 100 := by
    have : Real.sqrt (1 + (13 / 10 : ℝ) * 10) ≤ 375 / 100 :=
      (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
    linarith only [this]
  rcases svb_small_core hk20 hδ0 hδ1 (by norm_num) (by norm_num) hδ_le hk15_ge256 (by norm_num) hR (by norm_num) (by norm_num : (0 : ℝ) < 155 / 100) with ⟨P, hP⟩
  have hsq : Real.sqrt (10 * (155 / 100 : ℝ)) ≤ 4 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hc : (4 * ((475 / 100 : ℝ) / ((1999 / 1000 : ℝ) * (65 / 100 : ℝ))) +
      (1032 / 100 : ℝ) * (65 / 100 : ℝ) * (155 / 100 : ℝ) +
      (204 / 100 : ℝ) / (115 / 100 : ℝ) ^ 2 +
      (56 * (65 / 100 : ℝ) * (155 / 100 : ℝ) ^ 2 + 34 / (115 / 100 : ℝ)) / 256 +
      (7 * (65 / 100 : ℝ) * (155 / 100 : ℝ) * Real.sqrt (10 * (155 / 100 : ℝ)) + 168) / 256 ^ 2 +
      1 / 100) ≤ 275 / 10 := by linarith only [hsq]
  refine ⟨P, hP.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)⟩
  have h2m : (2 : ℝ) ^ (-(3 : ℝ) / 11) ≤ 83 / 100 :=
    rpow_neg_div_le_of_pow_le 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := hscale_E2 2 (83 / 100) (2241 / 1000) (by norm_num) hs2.le h2m hk155
  linarith only [hs, show (0 : ℝ) ≤ threePhaseEnvelope k δ from le_trans (by positivity) (le_max_left _ _)]

/-- Intermediate larger-shortfall regime (`2^20 ≤ k ≤ 2^64`, `10 * k^(-3/5) < δ ≤ 1/2`,
`k * δ^5 < 22 * 10^6`). Falls back to `bernoulli_large_delta_core` whenever `A.z > 1 / 500`. -/
theorem three_phase_svb_large {k : ℕ} {δ : ℝ}
    (hk20 : (2 : ℝ) ^ (20 : ℕ) ≤ (k : ℝ)) (hk64 : (k : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ))
    (hδ_gt : 10 * (k : ℝ) ^ (-(3 : ℝ) / 5) < δ) (hδ1 : δ ≤ 1 / 2)
    (hKd : (k : ℝ) * δ ^ (5 : ℕ) < 22 * (10 : ℝ) ^ (6 : ℕ)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk20
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_gt
  have hδ_lt1 : δ < 1 := by linarith only [hδ1]
  have hk129 : 129 ≤ k := by
    have : (129 : ℝ) ≤ (k : ℝ) := le_trans (by norm_num) hk20
    exact_mod_cast this
  have hk15_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (16 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  have hk25_ge256 : (256 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 2 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (256 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 2)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  have hk35_ge4096 : (4096 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
    (le_rpow_div_of_pow_le 3 5 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (4096 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 3)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  have hk14_ge32 : (32 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
    (le_rpow_div_of_pow_le 1 4 (by norm_num) (by positivity) (by norm_num)
      (by norm_num : (32 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
  have hk3_d5_ge : (10 : ℝ) ^ (5 : ℕ) ≤ (k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ) := by
    have h1 : (10 * (k : ℝ) ^ (-(3 : ℝ) / 5)) ^ (5 : ℕ) ≤ δ ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hδ_gt.le 5
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le] at h1
    have h2 : -((3 : ℝ) / 5) * (5 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [neg_div, h2, Real.rpow_neg hk_pos.le, Real.rpow_natCast] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hk_pos.le 3)
    have h4 : (k : ℝ) ^ (3 : ℕ) * ((10 : ℝ) ^ (5 : ℕ) * ((k : ℝ) ^ (3 : ℕ))⁻¹) = (10 : ℝ) ^ (5 : ℕ) := by
      field_simp [(pow_pos hk_pos 3).ne']
    linarith only [h3, h4]
  let M : ℝ := (k : ℝ) ^ ((5 : ℝ) / 8) * δ ^ ((3 : ℝ) / 8)
  let Q : ℝ := (k : ℝ) ^ (-(3 : ℝ) / 8) * δ ^ ((3 : ℝ) / 8)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hM_ge_k25 : (k : ℝ) ^ ((2 : ℝ) / 5) ≤ M := by
    have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 5)) ^ ((3 : ℝ) / 8) ≤ δ ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hδ_gt, Real.rpow_pos_of_pos hk_pos (-(3 : ℝ) / 5)]) (by norm_num)
    rw [← Real.rpow_mul hk_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 8))
    have hm : (k : ℝ) ^ ((5 : ℝ) / 8) * (k : ℝ) ^ (-(3 : ℝ) / 5 * ((3 : ℝ) / 8)) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [M]; linarith only [h2, hm]
  let b0 : ℝ := (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4)
  have hb0_ge_k35 : (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ b0 := by
    have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 5)) ^ ((1 : ℝ) / 4) ≤ δ ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hδ_gt, Real.rpow_pos_of_pos hk_pos (-(3 : ℝ) / 5)]) (by norm_num)
    rw [← Real.rpow_mul hk_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4))
    have hm : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ (-(3 : ℝ) / 5 * ((1 : ℝ) / 4)) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [b0]; linarith only [h2, show (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ (-(3 : ℝ) / 5 * ((1 : ℝ) / 4)) =
      (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) by rw [← hm]; ring]
  have hb0_ge : (1433 : ℝ) ≤ b0 := by linarith only [hb0_ge_k35, hk35_ge4096]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hb0_le_k : b0 ≤ (35 / 3200 : ℝ) * (k : ℝ) := by
    have hδ14 : δ ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one hδ0.le hδ_lt1.le (by norm_num)
    have hk34 : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (1 / 32 : ℝ) * (k : ℝ) := by
      have hm : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk14_ge32 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4))
      linarith only [hm, h1]
    dsimp only [b0]
    calc (35 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4)
        ≤ (35 / 100 : ℝ) * ((1 / 32 : ℝ) * (k : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk34 (by norm_num)) hδ14 (by positivity) (by positivity)
      _ = (35 / 3200 : ℝ) * (k : ℝ) := by ring
  have hbk : b ≤ k / 2 := by
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le_k, hk_pos]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ_lt1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ_lt1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (1998 / 1000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ1]
  have hD_pos : 0 < D := htb.1.1
  have hu_ang_eq : (6993 / 10000 : ℝ) * ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) ≤ δ * D := by
    have h1 : ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) =
        (k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((5 : ℝ) / 4) := by
      rw [Real.mul_rpow (pow_nonneg hk_pos.le 3) (pow_nonneg hδ0.le 5),
        ← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]; norm_num
    have hdb0 : δ * b0 = (35 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((5 : ℝ) / 4)) := by
      dsimp only [b0]
      have hd : δ * δ ^ ((1 : ℝ) / 4) = δ ^ ((5 : ℝ) / 4) := by rw [mul_rpow_self hδ0]; norm_num
      rw [← hd]; ring
    rw [h1]
    calc (6993 / 10000 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((5 : ℝ) / 4))
        = (1998 / 1000 : ℝ) * ((35 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((5 : ℝ) / 4))) := by ring
      _ = δ * ((1998 / 1000 : ℝ) * b0) := by rw [← hdb0]; ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
  have hu_ang_ge : (124 / 10 : ℝ) ≤ δ * D := by
    have h1 : (1774 / 100 : ℝ) ≤ ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) :=
      le_rpow_div_of_pow_le 1 4 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have h2 : ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hk3_d5_ge (by norm_num)
    linarith only [h1, h2, hu_ang_eq]
  have hsu_ge : (352 / 100 : ℝ) ≤ Real.sqrt (δ * D) := by
    calc (352 / 100 : ℝ) = Real.sqrt ((352 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (δ * D) := Real.sqrt_le_sqrt (by linarith only [hu_ang_ge])
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(3 : ℝ) / 4) * δ ^ ((3 : ℝ) / 4) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0 : δ / b0 = (100 / 35 : ℝ) * Q ^ 2 := by
    dsimp only [b0]; rw [hQ2, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hdd : δ / δ ^ ((1 : ℝ) / 4) = δ ^ ((3 : ℝ) / 4) := by rw [div_rpow_self hδ0]; norm_num
    rw [← hdd]; ring
  have hQ_le_200 : Q ≤ 1 / 200 := by
    have hdk : δ / (k : ℝ) ≤ 1 / (2 : ℝ) ^ (21 : ℕ) := by
      rw [div_le_iff₀ hk_pos]; linarith only [hδ1, hk20]
    have hQeq : Q = (δ / (k : ℝ)) ^ ((3 : ℝ) / 8) := by
      dsimp only [Q]; rw [Real.div_rpow hδ0.le hk_pos.le, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]; ring
    rw [hQeq]
    exact (Real.rpow_le_rpow (by positivity) hdk (by norm_num)).trans
      (rpow_div_le_of_le_pow 3 8 (by norm_num) (by positivity) (by norm_num) (by norm_num))
  have hsq_uD : Real.sqrt (δ * D) / D ≤ (120 / 100 : ℝ) * Q := by
    have hsq_eq : (Real.sqrt (δ * D) / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((120 / 100 : ℝ) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / ((1998 / 1000 : ℝ) * b0) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / ((1998 / 1000 : ℝ) * b0) = (1 / (1998 / 1000 : ℝ)) * (δ / b0) := by ring
      rw [h2, hδ_b0] at h1
      have hc : (1 / (1998 / 1000 : ℝ)) * (100 / 35 : ℝ) ≤ (120 / 100 : ℝ) ^ 2 := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc Real.sqrt (δ * D) / D = Real.sqrt ((Real.sqrt (δ * D) / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((120 / 100 : ℝ) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (120 / 100 : ℝ) * Q := Real.sqrt_sq (by positivity)
  have ht_le_160 : (1 + Real.sqrt (1 + δ * D)) / D ≤ (160 / 100 : ℝ) * Q := by
    have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (133 / 100 : ℝ) * Real.sqrt (δ * D) := by
      have h1 : 1 ≤ (100 / 352 : ℝ) * Real.sqrt (δ * D) := by linarith only [hsu_ge]
      have h2 : 1 / (2 * Real.sqrt (δ * D)) ≤ (10 / 248 : ℝ) * Real.sqrt (δ * D) := by
        rw [div_le_iff₀ (by linarith only [hsu_ge])]
        have heq : (10 / 248 : ℝ) * Real.sqrt (δ * D) * (2 * Real.sqrt (δ * D)) =
            (20 / 248 : ℝ) * Real.sqrt (δ * D) ^ 2 := by ring
        rw [heq, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; linarith only [hu_ang_ge]
      linarith only [htb.2.1.2, h1, h2, hsu_ge]
    calc (1 + Real.sqrt (1 + δ * D)) / D
        ≤ ((133 / 100 : ℝ) * Real.sqrt (δ * D)) / D := div_le_div_of_nonneg_right h1R hD_pos.le
      _ = (133 / 100 : ℝ) * (Real.sqrt (δ * D) / D) := by ring
      _ ≤ (133 / 100 : ℝ) * ((120 / 100 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (160 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 100 :=
    ht_le_160.trans ((mul_le_mul_of_nonneg_left hQ_le_200 (by norm_num)).trans (by norm_num))
  have hden : (999 / 1000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
    nlinarith only [htb.1.2.2.1, ht_c]
  have hz_le_321 : A.z ≤ (321 / 100 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((160 / 100 : ℝ) * Q)) / (999 / 1000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_160]) (by norm_num) hden
      _ ≤ (321 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  -- Steep-slope fallback when `1 / 500 < A.z`
  by_cases hz500 : 1 / 500 < A.z
  · have hkd38 : ((k : ℝ) / δ) ^ ((3 : ℝ) / 8) ≤ 1605 := by
      have hQ_gt : 1 / 1605 < Q := by linarith only [hz500, hz_le_321]
      have hQinv : ((k : ℝ) / δ) ^ ((3 : ℝ) / 8) = 1 / Q := by
        dsimp only [Q]
        rw [Real.div_rpow hk_pos.le hδ0.le, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
        field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']
      rw [hQinv, div_le_iff₀ hQ_pos]; linarith only [hQ_gt]
    have hδ_gt2 : 2 * (k : ℝ) ^ (-(1 : ℝ) / 2) < δ := by
      by_contra hle; push Not at hle
      have hkd : (2 : ℝ) ^ (29 : ℕ) ≤ (k : ℝ) / δ := by
        rw [le_div_iff₀ hδ0]
        have h1 : (2 : ℝ) ^ (29 : ℕ) * δ ≤ (2 : ℝ) ^ (30 : ℕ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (29 : ℕ))
          linarith only [this, show (2 : ℝ) ^ (29 : ℕ) * (2 * (k : ℝ) ^ (-(1 : ℝ) / 2)) =
            (2 : ℝ) ^ (30 : ℕ) * (k : ℝ) ^ (-(1 : ℝ) / 2) by ring]
        have hk32 : (2 : ℝ) ^ (30 : ℕ) ≤ (k : ℝ) ^ ((3 : ℝ) / 2) :=
          (le_rpow_div_of_pow_le 3 2 (by positivity) (by positivity) (by norm_num)
            (by norm_num : ((2 : ℝ) ^ (30 : ℕ)) ^ 2 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 3)).trans
            (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
        have h2 : (2 : ℝ) ^ (30 : ℕ) * (k : ℝ) ^ (-(1 : ℝ) / 2) ≤ (k : ℝ) := by
          have hm : (k : ℝ) ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-(1 : ℝ) / 2) = (k : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have ha := mul_le_mul_of_nonneg_right hk32 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 : ℝ) / 2))
          linarith only [ha, hm]
        linarith only [h1, h2]
      have hge1800 : (1800 : ℝ) ≤ ((k : ℝ) / δ) ^ ((3 : ℝ) / 8) :=
        (le_rpow_div_of_pow_le 3 8 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (1800 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (29 : ℕ)) ^ 3)).trans
          (Real.rpow_le_rpow (by positivity) hkd (by norm_num))
      linarith only [hkd38, hge1800]
    have hkd15 : ((k : ℝ) / δ) ^ ((1 : ℝ) / 15) ≤ 4 := by
      have hpow : ((k : ℝ) / δ) ^ (3 : ℕ) ≤ 4 ^ (45 : ℕ) := by
        have h1 : (((k : ℝ) / δ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) = ((k : ℝ) / δ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast (((k : ℝ) / δ) ^ _), ← Real.rpow_mul (by positivity),
            show (3 : ℝ) / 8 * (8 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        rw [← h1]
        exact (pow_le_pow_left₀ (by positivity) hkd38 8).trans (by norm_num)
      exact rpow_div_le_of_le_pow 3 45 (by norm_num) (by positivity) (by norm_num) hpow (by norm_num)
    rcases bernoulli_large_delta_core hk129 hδ_gt2 hδ1 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    have heq : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
        ((k : ℝ) / δ) ^ ((1 : ℝ) / 15) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
      rw [Real.div_rpow hk_pos.le hδ0.le]
      have hk1 : (k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((2 : ℝ) / 5) / δ ^ ((1 : ℝ) / 15) = δ ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_sub hδ0]; norm_num
      calc (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
          = ((k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5)) * (δ ^ ((2 : ℝ) / 5) / δ ^ ((1 : ℝ) / 15)) := by
              rw [hk1, hδ1']
        _ = (k : ℝ) ^ ((1 : ℝ) / 15) / δ ^ ((1 : ℝ) / 15) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by ring
    have hbd : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ 4 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
      rw [heq]; exact mul_le_mul_of_nonneg_right hkd15 (by positivity)
    have henv : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ threePhaseEnvelope k δ :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hbd, henv, show (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) by positivity]
  push Not at hz500
  -- Main SVB branch (`A.z ≤ 1 / 500`)
  let u : ℝ := (A.z / 2) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by have := A.hz_pos; positivity) _
  have hu_cube : u ^ 3 = A.z / 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := A.hz_pos; positivity)]; norm_num
  have hu_le_10 : u ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    have : (1 / 10 : ℝ) ^ 3 < u ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith only [this, hu_cube, hz500]
  have hQ13_eq : Q ^ ((1 : ℝ) / 3) = (k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8) := by
    dsimp only [Q]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_mul hδ0.le]; norm_num
  have hu_ge : (106 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8)) ≤ u := by
    have hz_ge : (239 / 100 : ℝ) * Q ≤ A.z := by
      have hbd : ((239 / 100 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
        have h1 : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
        have h2 : 2 * δ / b0 = 2 * (δ / b0) := by ring
        rw [h2, hδ_b0] at h1
        have hc : (239 / 100 : ℝ) ^ 2 ≤ 2 * (100 / 35 : ℝ) := by norm_num
        nlinarith only [h1, hc, sq_nonneg Q]
      calc (239 / 100 : ℝ) * Q = Real.sqrt (((239 / 100 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
        _ ≤ A.z := htb.2.2.2.2
    have hcube : ((106 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) ^ (3 : ℕ) ≤ u ^ (3 : ℕ) := by
      rw [hu_cube, mul_pow, ← hQ13_eq, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
      have heq : (1 : ℝ) / 3 * (3 : ℕ) = 1 := by norm_num
      rw [heq, Real.rpow_one]
      nlinarith only [hz_ge, hQ_pos]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 3 ≠ 0)
    linarith only [this, hcube]
  have hu_le_118 : u ≤ (118 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8)) := by
    have hcube : u ^ (3 : ℕ) ≤ ((118 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) ^ (3 : ℕ) := by
      rw [hu_cube, mul_pow, ← hQ13_eq, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
      have heq : (1 : ℝ) / 3 * (3 : ℕ) = 1 := by norm_num
      rw [heq, Real.rpow_one]
      nlinarith only [hz_le_321, hQ_pos]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
    linarith only [this, hcube]
  have h1u_le : 1 / u ≤ (1 / (106 / 100 : ℝ)) * ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) := by
    calc 1 / u ≤ 1 / ((106 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hu_ge
      _ = (1 / (106 / 100 : ℝ)) * ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) := by
          rw [neg_div, Real.rpow_neg hk_pos.le, Real.rpow_neg hδ0.le, inv_eq_one_div, inv_eq_one_div]
          field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']
  have hRoom_b : 4 / u + 10 ≤ (b : ℝ) := by
    have hmul : ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) * M = (k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := by
      dsimp only [M]
      have hk1 : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8) = (k : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ (-(1 : ℝ) / 8) * δ ^ ((3 : ℝ) / 8) = δ ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hδ0]; norm_num
      rw [← hk1, ← hδ1']; ring
    have h1 : ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) * 256 ≤ (k : ℝ) ^ ((3 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := by
      rw [← hmul]; exact mul_le_mul_of_nonneg_left (hk25_ge256.trans hM_ge_k25) (by positivity)
    have h4u : 4 / u ≤ 4 * (1 / (106 / 100 : ℝ)) * ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) := by
      rw [show 4 / u = 4 * (1 / u) by ring]; linarith only [h1u_le]
    dsimp only [b0] at hb_gt hb0_ge
    linarith only [h4u, h1, hb_gt, hb0_ge]
  have hH_ge : 2 * ((105 / 100 : ℝ) * (b : ℝ) * u + (52 / 100 : ℝ) / u ^ 2 + 16) +
      A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have h1u2 : 1 / u ^ 2 ≤ (k : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ (by positivity) h1u_le 2
      rw [div_pow, one_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le] at h1
      have hδm14 : δ ^ (-(1 : ℝ) / 8 * (2 : ℕ)) ≤ (k : ℝ) ^ ((3 : ℝ) / 20) := by
        have ha : ((k : ℝ) ^ (-(3 : ℝ) / 5)) ^ ((1 : ℝ) / 4) ≤ δ ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hδ_gt, Real.rpow_pos_of_pos hk_pos (-(3 : ℝ) / 5)]) (by norm_num)
        rw [← Real.rpow_mul hk_pos.le] at ha
        have hb' := inv_anti₀ (by positivity) ha
        rw [← Real.rpow_neg hδ0.le, ← Real.rpow_neg hk_pos.le] at hb'
        convert hb' using 2 <;> norm_num
      have h2 : (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) * δ ^ (-(1 : ℝ) / 8 * (2 : ℕ)) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) := by
        have ha := mul_le_mul_of_nonneg_left hδm14 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)))
        have hm : (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) * (k : ℝ) ^ ((3 : ℝ) / 20) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [ha, hm]
      nlinarith only [h1, h2, Real.rpow_pos_of_pos hk_pos ((2 : ℝ) / 5)]
    have hk25_k : (k : ℝ) ^ ((2 : ℝ) / 5) ≤ (k : ℝ) / 4096 := by
      have hm : (k : ℝ) ^ ((2 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk35_ge4096 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5))
      linarith only [hm, h1]
    have hbu : (b : ℝ) * u ≤ (b : ℝ) * (1 / 10) := mul_le_mul_of_nonneg_left hu_le_10 (Nat.cast_nonneg b)
    have hzb : A.z * ((b : ℝ) - δ) ≤ (1 / 500 : ℝ) * (b : ℝ) := by
      have hb_nn : 0 ≤ (b : ℝ) - δ := by
        have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
        linarith only [this, hδ_lt1]
      exact mul_le_mul hz500 (by linarith only [hδ0]) hb_nn (by norm_num)
    linarith only [hbu, h1u2, hk25_k, hb_le, hb0_le_k, hzb, hk20,
      show (52 / 100 : ℝ) / u ^ 2 = (52 / 100 : ℝ) * (1 / u ^ 2) by ring]
  rcases packSquare_svb_peel hb_ge6 hbk hδ0 hδ1 hz500 hRoom_b hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u +
    (204 / 100 : ℝ) / u ^ 2 + 34 / u + 280 * (b : ℝ) ^ 2 * u ^ 11 + 168 ≤ _
  -- Common identities in `M = k^(5/8) * δ^(3/8)`
  have hkQ : (k : ℝ) * Q = M := by
    dsimp only [Q, M]
    have hm : (k : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 8) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [mul_rpow_self hk_pos]; norm_num
    rw [← hm]; ring
  have hb0_Q13 : b0 * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8)) = (35 / 100 : ℝ) * M := by
    dsimp only [b0, M]
    have hk1 : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ (-(1 : ℝ) / 8) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hδ1' : δ ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 8) = δ ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hδ0]; norm_num
    rw [← hk1, ← hδ1']; ring
  have h280_le : 280 * (b : ℝ) ^ 2 * u ^ 11 ≤ (8 / 100 : ℝ) * M := by
    have ha : (b : ℝ) ^ 2 ≤ b0 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have hb' : u ^ 11 ≤ ((118 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) ^ 11 :=
      pow_le_pow_left₀ hu_pos.le hu_le_118 11
    have hprod := mul_le_mul ha hb' (by positivity) (by positivity)
    have hexp : b0 ^ 2 * ((118 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) ^ 11 =
        (35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11 * ((k : ℝ) ^ (-(1 : ℝ) / 2) * δ ^ ((3 : ℝ) / 2)) * M := by
      dsimp only [b0, M]
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((k : ℝ) ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hδ0.le,
        ← Real.rpow_natCast ((k : ℝ) ^ (-(1 : ℝ) / 8)), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ ((1 : ℝ) / 8)), ← Real.rpow_mul hδ0.le]
      have hk1 : (k : ℝ) ^ ((3 : ℝ) / 4 * (2 : ℕ)) * (k : ℝ) ^ (-(1 : ℝ) / 8 * (11 : ℕ)) =
          (k : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; norm_num
      have hδ1' : δ ^ ((1 : ℝ) / 4 * (2 : ℕ)) * δ ^ ((1 : ℝ) / 8 * (11 : ℕ)) =
          δ ^ ((3 : ℝ) / 2) * δ ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]; congr 1; norm_num
      calc (35 / 100 : ℝ) ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 4 * (2 : ℕ)) * δ ^ ((1 : ℝ) / 4 * (2 : ℕ)) *
            ((118 / 100 : ℝ) ^ 11 * ((k : ℝ) ^ (-(1 : ℝ) / 8 * (11 : ℕ)) * δ ^ ((1 : ℝ) / 8 * (11 : ℕ))))
          = (35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11 *
              ((k : ℝ) ^ ((3 : ℝ) / 4 * (2 : ℕ)) * (k : ℝ) ^ (-(1 : ℝ) / 8 * (11 : ℕ))) *
              (δ ^ ((1 : ℝ) / 4 * (2 : ℕ)) * δ ^ ((1 : ℝ) / 8 * (11 : ℕ))) := by ring
        _ = (35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11 *
              ((k : ℝ) ^ (-(1 : ℝ) / 2) * (k : ℝ) ^ ((5 : ℝ) / 8)) *
              (δ ^ ((3 : ℝ) / 2) * δ ^ ((3 : ℝ) / 8)) := by rw [hk1, hδ1']
        _ = _ := by ring
    have hfac : (k : ℝ) ^ (-(1 : ℝ) / 2) * δ ^ ((3 : ℝ) / 2) ≤ 1 / 2800 := by
      have hk12 : (1024 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
        (le_rpow_div_of_pow_le 1 2 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (1024 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ 1)).trans
          (Real.rpow_le_rpow (by positivity) hk20 (by norm_num))
      have hkm : (k : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / 1024 := by
        rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk12
      have hδ32 : δ ^ ((3 : ℝ) / 2) ≤ 36 / 100 :=
        (Real.rpow_le_rpow hδ0.le hδ1 (by norm_num)).trans
          (rpow_div_le_of_le_pow 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      calc (k : ℝ) ^ (-(1 : ℝ) / 2) * δ ^ ((3 : ℝ) / 2) ≤ (1 / 1024 : ℝ) * (36 / 100 : ℝ) :=
            mul_le_mul hkm hδ32 (by positivity) (by norm_num)
        _ ≤ 1 / 2800 := by norm_num
    rw [hexp] at hprod
    calc 280 * (b : ℝ) ^ 2 * u ^ 11 = 280 * ((b : ℝ) ^ 2 * u ^ 11) := by ring
      _ ≤ 280 * ((35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11 * ((k : ℝ) ^ (-(1 : ℝ) / 2) * δ ^ ((3 : ℝ) / 2)) * M) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ 280 * ((35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11 * (1 / 2800 : ℝ) * M) := by
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ (35 / 100 : ℝ) ^ 2 * (118 / 100 : ℝ) ^ 11)) hM_pos.le
          linarith only [ha]
      _ ≤ (8 / 100 : ℝ) * M := by nlinarith only [hM_pos]
  have h1u2_eq : (204 / 100 : ℝ) / u ^ 2 ≤ (182 / 100 : ℝ) * (((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 8)) * M := by
    have h1 := pow_le_pow_left₀ (by positivity) h1u_le 2
    rw [div_pow, one_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le] at h1
    have heq : (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) * δ ^ (-(1 : ℝ) / 8 * (2 : ℕ)) =
        ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 8) * M := by
      dsimp only [M]
      rw [Real.mul_rpow (pow_nonneg hk_pos.le 3) (pow_nonneg hδ0.le 5),
        ← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]
      have hk1 : (k : ℝ) ^ ((3 : ℕ) * (-(1 : ℝ) / 8)) * (k : ℝ) ^ ((5 : ℝ) / 8) =
          (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) := by rw [← Real.rpow_add hk_pos]; congr 1; norm_num
      have hδ1' : δ ^ ((5 : ℕ) * (-(1 : ℝ) / 8)) * δ ^ ((3 : ℝ) / 8) =
          δ ^ (-(1 : ℝ) / 8 * (2 : ℕ)) := by rw [← Real.rpow_add hδ0]; congr 1; norm_num
      calc (k : ℝ) ^ ((1 : ℝ) / 8 * (2 : ℕ)) * δ ^ (-(1 : ℝ) / 8 * (2 : ℕ))
          = ((k : ℝ) ^ ((3 : ℕ) * (-(1 : ℝ) / 8)) * (k : ℝ) ^ ((5 : ℝ) / 8)) *
              (δ ^ ((5 : ℕ) * (-(1 : ℝ) / 8)) * δ ^ ((3 : ℝ) / 8)) := by rw [hk1, hδ1']
        _ = _ := by ring
    rw [heq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 204 / 100)
    have hnn : 0 ≤ ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 8) * M := by positivity
    have hcoeff : (204 / 100 : ℝ) * (1 / (106 / 100 : ℝ)) ^ 2 ≤ 182 / 100 := by norm_num
    nlinarith only [h2, hnn, hcoeff, show (204 / 100 : ℝ) / u ^ 2 = (204 / 100 : ℝ) * (1 / u ^ 2) by ring]
  have h34u_of : ∀ k15_lo : ℝ, 0 < k15_lo → k15_lo ≤ (k : ℝ) ^ ((1 : ℝ) / 5) →
      34 / u ≤ (33 / k15_lo) * M := by
    intro k15_lo hklo_pos hklo
    have hkd12 : k15_lo ≤ (k : ℝ) ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2) := by
      have ha : ((k : ℝ) ^ (-(3 : ℝ) / 5)) ^ ((1 : ℝ) / 2) ≤ δ ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hδ_gt, Real.rpow_pos_of_pos hk_pos (-(3 : ℝ) / 5)]) (by norm_num)
      rw [← Real.rpow_mul hk_pos.le] at ha
      have hb' := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2))
      have hm : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ (-(3 : ℝ) / 5 * ((1 : ℝ) / 2)) = (k : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      linarith only [hklo, hb', hm]
    have hmul : ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8)) * ((k : ℝ) ^ ((1 : ℝ) / 2) * δ ^ ((1 : ℝ) / 2)) = M := by
      dsimp only [M]
      have hk1 : (k : ℝ) ^ ((1 : ℝ) / 8) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 2) = δ ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_add hδ0]; norm_num
      rw [← hk1, ← hδ1']; ring
    have h1 : (k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8) ≤ (1 / k15_lo) * M := by
      rw [one_div_mul_eq_div, le_div_iff₀ hklo_pos, ← hmul]
      exact mul_le_mul_of_nonneg_left hkd12 (by positivity)
    calc 34 / u = 34 * (1 / u) := by ring
      _ ≤ 34 * ((1 / (106 / 100 : ℝ)) * ((k : ℝ) ^ ((1 : ℝ) / 8) * δ ^ (-(1 : ℝ) / 8))) :=
          mul_le_mul_of_nonneg_left h1u_le (by norm_num)
      _ ≤ 34 * ((1 / (106 / 100 : ℝ)) * ((1 / k15_lo) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
      _ = (34 / (106 / 100 : ℝ)) * (1 / k15_lo * M) := by ring
      _ ≤ 33 * (1 / k15_lo * M) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (33 / k15_lo) * M := by ring
  -- Split on `k^3 * δ^5 ≤ 10^10` vs `10^10 < k^3 * δ^5`
  by_cases hmid : (k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ) ≤ (10 : ℝ) ^ (10 : ℕ)
  · have hM_E2 : ∀ k155_hi : ℝ, (k : ℝ) ^ ((1 : ℝ) / 55) ≤ k155_hi →
        M ≤ (161 / 100 * k155_hi) * threePhaseEnvelope k δ := by
      intro k155_hi hk55
      have h9440 : ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((9 : ℝ) / 440) ≤ 161 / 100 := by
        have h1 : ((10 : ℝ) ^ (10 : ℕ)) ^ ((9 : ℝ) / 440) = (10 : ℝ) ^ ((9 : ℝ) / 44) := by
          rw [← Real.rpow_natCast (10 : ℝ) 10, ← Real.rpow_mul (by norm_num)]; norm_num
        calc ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((9 : ℝ) / 440)
            ≤ ((10 : ℝ) ^ (10 : ℕ)) ^ ((9 : ℝ) / 440) := Real.rpow_le_rpow (by positivity) hmid (by norm_num)
          _ = (10 : ℝ) ^ ((9 : ℝ) / 44) := h1
          _ ≤ 161 / 100 := rpow_div_le_of_le_pow 9 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have heq : M = ((k : ℝ) ^ ((1 : ℝ) / 55) * ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((9 : ℝ) / 440)) *
          ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        dsimp only [M]
        rw [Real.mul_rpow (pow_nonneg hk_pos.le 3) (pow_nonneg hδ0.le 5),
          ← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]
        have hk1 : (k : ℝ) ^ ((1 : ℝ) / 55) * (k : ℝ) ^ ((3 : ℕ) * ((9 : ℝ) / 440)) * (k : ℝ) ^ ((6 : ℝ) / 11) =
            (k : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; norm_num
        have hδ1' : δ ^ ((5 : ℕ) * ((9 : ℝ) / 440)) * δ ^ ((3 : ℝ) / 11) = δ ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hδ0]; congr 1; norm_num
        rw [← hk1, ← hδ1']; ring
      have henv : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ threePhaseEnvelope k δ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hfac := mul_le_mul hk55 h9440 (by positivity) (le_trans (by positivity) hk55)
      rw [heq]
      calc ((k : ℝ) ^ ((1 : ℝ) / 55) * ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((9 : ℝ) / 440)) *
              ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))
          ≤ (k155_hi * (161 / 100 : ℝ)) * threePhaseEnvelope k δ :=
            mul_le_mul hfac henv (by positivity) (mul_nonneg (le_trans (by positivity) hk55) (by norm_num))
        _ = (161 / 100 * k155_hi) * threePhaseEnvelope k δ := by ring
    have ht1 : 2 * (k : ℝ) * A.s ≤ (640 / 100 : ℝ) * M := by
      have hs : A.s ≤ (320 / 100 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le_160]
      have ha := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
      linarith only [ha, hkQ, show 2 * (k : ℝ) * ((320 / 100 : ℝ) * Q) = (640 / 100 : ℝ) * ((k : ℝ) * Q) by ring]
    have hbu_le : (b : ℝ) * u ≤ (413 / 1000 : ℝ) * M := by
      have ha := mul_le_mul hb_le hu_le_118 hu_pos.le (by linarith only [hb0_ge])
      linarith only [ha, hb0_Q13,
        show b0 * ((118 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) =
          (118 / 100 : ℝ) * (b0 * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) by ring]
    have ht_inv2 : (204 / 100 : ℝ) / u ^ 2 ≤ (46 / 100 : ℝ) * M := by
      have h1 : ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 8) ≤ 1 / 4 := by
        have ha : ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) ≤ ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (by positivity) hk3_d5_ge (by norm_num)
        have hb' : (4 : ℝ) ≤ ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) :=
          le_rpow_div_of_pow_le 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num)
        rw [neg_div, Real.rpow_neg (by positivity), inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (hb'.trans ha)
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 182 / 100)) hM_pos.le
      linarith only [h1u2_eq, ha, hM_pos]
    by_cases hk32 : (k : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ)
    · have hk155 : (k : ℝ) ^ ((1 : ℝ) / 55) ≤ 150 / 100 :=
        (Real.rpow_le_rpow hk_pos.le hk32 (by norm_num)).trans
          (rpow_div_le_of_le_pow 1 55 (by norm_num) (by positivity) (by norm_num) (by norm_num))
      have hsq_du : Real.sqrt (δ * u) ≤ 23 / 100 :=
        (Real.sqrt_le_sqrt (by nlinarith only [hδ0, hδ1, hu_pos, hu_le_10])).trans_eq (Real.sqrt_sq (by norm_num))
      have ht_bu : ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u ≤ (730 / 100 : ℝ) * M := by
        have hc : (1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u) ≤ 176 / 10 := by
          linarith only [hu_le_10, hsq_du]
        have ha := mul_le_mul hc hbu_le (mul_nonneg (Nat.cast_nonneg b) hu_pos.le) (by norm_num)
        linarith only [ha, hM_pos,
          show ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u =
            ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * ((b : ℝ) * u) by ring]
      have ht34 := h34u_of 16 (by norm_num) hk15_ge16
      have h168 : (168 : ℝ) ≤ (66 / 100 : ℝ) * M := by linarith only [hk25_ge256, hM_ge_k25]
      have htot := hM_E2 (150 / 100) hk155
      linarith only [ht1, ht_bu, ht_inv2, ht34, h280_le, h168, htot, hM_pos]
    · push Not at hk32
      have hk15_ge84 : (84 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
        (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (84 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ 1)).trans
          (Real.rpow_le_rpow (by positivity) hk32.le (by norm_num))
      have hk155 : (k : ℝ) ^ ((1 : ℝ) / 55) ≤ 2241 / 1000 :=
        (Real.rpow_le_rpow hk_pos.le hk64 (by norm_num)).trans
          (rpow_div_le_of_le_pow 1 55 (by norm_num) (by positivity) (by norm_num) (by norm_num))
      have hδ_le_sm : δ ≤ 100 * (k : ℝ) ^ (-(3 : ℝ) / 5) := by
        have h5 : δ ^ (5 : ℕ) ≤ (100 * (k : ℝ) ^ (-(3 : ℝ) / 5)) ^ (5 : ℕ) := by
          rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
          have heq : -((3 : ℝ) / 5) * (5 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
          rw [neg_div, heq, Real.rpow_neg hk_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hk_pos 3)]
          have hcomm : δ ^ (5 : ℕ) * (k : ℝ) ^ (3 : ℕ) = (k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ) := mul_comm _ _
          linarith only [hmid, hcomm, show (10 : ℝ) ^ (10 : ℕ) = 100 ^ (5 : ℕ) by norm_num]
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
        linarith only [this, h5]
      have hδ_sm_c : δ ≤ 1 / 1000 := by
        have hk35 : (100000 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
          (le_rpow_div_of_pow_le 3 5 (by norm_num) (by positivity) (by norm_num)
            (by norm_num : (100000 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ 3)).trans
            (Real.rpow_le_rpow (by positivity) hk32.le (by norm_num))
        have h1 : (k : ℝ) ^ (-(3 : ℝ) / 5) ≤ 1 / 100000 := by
          rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk35
        linarith only [hδ_le_sm, h1]
      have hu_sm : u ≤ 32 / 1000 := by
        have h1 : (k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8) ≤ 27 / 1000 := by
          have ha : δ / (k : ℝ) ≤ (1 / 1000 : ℝ) / (2 : ℝ) ^ (32 : ℕ) :=
            div_le_div₀ (by norm_num) hδ_sm_c (by positivity) hk32.le
          have heq : (k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8) = (δ / (k : ℝ)) ^ ((1 : ℝ) / 8) := by
            rw [Real.div_rpow hδ0.le hk_pos.le, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]; ring
          rw [heq]
          exact (Real.rpow_le_rpow (by positivity) ha (by norm_num)).trans
            (rpow_div_le_of_le_pow 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num))
        linarith only [hu_le_118, h1]
      have hsq_du : Real.sqrt (δ * u) ≤ 1 / 100 :=
        (Real.sqrt_le_sqrt (by nlinarith only [hδ0, hδ_sm_c, hu_pos, hu_sm])).trans_eq (Real.sqrt_sq (by norm_num))
      have ht_bu : ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u ≤ (505 / 100 : ℝ) * M := by
        have hc : (1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u) ≤ 122 / 10 := by
          linarith only [hu_sm, hsq_du]
        have ha := mul_le_mul hc hbu_le (mul_nonneg (Nat.cast_nonneg b) hu_pos.le) (by norm_num)
        linarith only [ha, hM_pos,
          show ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u =
            ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * ((b : ℝ) * u) by ring]
      have ht34 := h34u_of 84 (by norm_num) hk15_ge84
      have h168 : (168 : ℝ) ≤ (5 / 100 : ℝ) * M := by
        have hk25 : (4096 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) :=
          (le_rpow_div_of_pow_le 2 5 (by norm_num) (by positivity) (by norm_num)
            (by norm_num : (4096 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (32 : ℕ)) ^ 2)).trans
            (Real.rpow_le_rpow (by positivity) hk32.le (by norm_num))
        linarith only [hk25, hM_ge_k25]
      have htot := hM_E2 (2241 / 1000) hk155
      linarith only [ht1, ht_bu, ht_inv2, ht34, h280_le, h168, htot, hM_pos]
  -- Large `k^3 * δ^5 > 10^10` subregime
  push Not at hmid
  have hM_env : ∀ k128_hi : ℝ, (k : ℝ) ^ ((1 : ℝ) / 28) ≤ k128_hi →
      M ≤ k128_hi * threePhaseEnvelope k δ := by
    intro k128_hi hk28
    by_cases hph : δ ≤ (k : ℝ) ^ (-(3 : ℝ) / 7)
    · have hd : δ ^ ((9 : ℝ) / 88) ≤ (k : ℝ) ^ (-(27 : ℝ) / 616) := by
        calc δ ^ ((9 : ℝ) / 88) ≤ ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((9 : ℝ) / 88) :=
              Real.rpow_le_rpow hδ0.le hph (by norm_num)
          _ = (k : ℝ) ^ (-(27 : ℝ) / 616) := by rw [← Real.rpow_mul hk_pos.le]; norm_num
      have hfac : (k : ℝ) ^ ((7 : ℝ) / 88) * δ ^ ((9 : ℝ) / 88) ≤ k128_hi := by
        have h1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((7 : ℝ) / 88))
        have hm : (k : ℝ) ^ ((7 : ℝ) / 88) * (k : ℝ) ^ (-(27 : ℝ) / 616) = (k : ℝ) ^ ((1 : ℝ) / 28) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [h1, hm, hk28]
      have heq : M = ((k : ℝ) ^ ((7 : ℝ) / 88) * δ ^ ((9 : ℝ) / 88)) *
          ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        dsimp only [M]
        have hk1 : (k : ℝ) ^ ((7 : ℝ) / 88) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ ((9 : ℝ) / 88) * δ ^ ((3 : ℝ) / 11) = δ ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hδ0]; norm_num
        rw [← hk1, ← hδ1']; ring
      have henv : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ threePhaseEnvelope k δ :=
        (le_max_left _ _).trans (le_max_right _ _)
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans
        (mul_le_mul_of_nonneg_left henv (le_trans (by positivity) hk28))
    · push Not at hph
      have hd : δ ^ (-(1 : ℝ) / 40) ≤ (k : ℝ) ^ ((3 : ℝ) / 280) := by
        rw [neg_div, Real.rpow_neg hδ0.le]
        have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 40) ≤ δ ^ ((1 : ℝ) / 40) :=
          Real.rpow_le_rpow (by positivity) hph.le (by norm_num)
        have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 40) = (k : ℝ) ^ (-(3 : ℝ) / 280) := by
          rw [← Real.rpow_mul hk_pos.le]; norm_num
        rw [h2] at h1
        have h3 := inv_anti₀ (by positivity) h1
        rwa [neg_div, Real.rpow_neg hk_pos.le, inv_inv] at h3
      have hfac : (k : ℝ) ^ ((1 : ℝ) / 40) * δ ^ (-(1 : ℝ) / 40) ≤ k128_hi := by
        have h1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 40))
        have hm : (k : ℝ) ^ ((1 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 280) = (k : ℝ) ^ ((1 : ℝ) / 28) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [h1, hm, hk28]
      have heq : M = ((k : ℝ) ^ ((1 : ℝ) / 40) * δ ^ (-(1 : ℝ) / 40)) *
          ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
        dsimp only [M]
        have hk1 : (k : ℝ) ^ ((1 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ (-(1 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5) = δ ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hδ0]; norm_num
        rw [← hk1, ← hδ1']; ring
      have henv : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ threePhaseEnvelope k δ :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans
        (mul_le_mul_of_nonneg_left henv (le_trans (by positivity) hk28))
  -- Sharper `t, A.z, u` from `k^3 * δ^5 > 10^10` (`u_ang ≥ 221`)
  have hu_ang_221 : (221 : ℝ) ≤ δ * D := by
    have h1 : (3162 / 10 : ℝ) ≤ ((10 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 4) :=
      le_rpow_div_of_pow_le 1 4 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have h2 : ((10 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hmid.le (by norm_num)
    linarith only [h1, h2, hu_ang_eq]
  have hsu_148 : (1486 / 100 : ℝ) ≤ Real.sqrt (δ * D) := by
    calc (1486 / 100 : ℝ) = Real.sqrt ((1486 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (δ * D) := Real.sqrt_le_sqrt (by linarith only [hu_ang_221])
  have ht_le_129 : (1 + Real.sqrt (1 + δ * D)) / D ≤ (129 / 100 : ℝ) * Q := by
    have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (107 / 100 : ℝ) * Real.sqrt (δ * D) := by
      have h1 : 1 ≤ (100 / 1486 : ℝ) * Real.sqrt (δ * D) := by linarith only [hsu_148]
      have h2 : 1 / (2 * Real.sqrt (δ * D)) ≤ (1 / 442 : ℝ) * Real.sqrt (δ * D) := by
        rw [div_le_iff₀ (by linarith only [hsu_148])]
        have heq : (1 / 442 : ℝ) * Real.sqrt (δ * D) * (2 * Real.sqrt (δ * D)) =
            (1 / 221 : ℝ) * Real.sqrt (δ * D) ^ 2 := by ring
        rw [heq, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; linarith only [hu_ang_221]
      linarith only [htb.2.1.2, h1, h2, hsu_148]
    calc (1 + Real.sqrt (1 + δ * D)) / D
        ≤ ((107 / 100 : ℝ) * Real.sqrt (δ * D)) / D := div_le_div_of_nonneg_right h1R hD_pos.le
      _ = (107 / 100 : ℝ) * (Real.sqrt (δ * D) / D) := by ring
      _ ≤ (107 / 100 : ℝ) * ((120 / 100 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (129 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hz_le_259 : A.z ≤ (259 / 100 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((129 / 100 : ℝ) * Q)) / (999 / 1000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_129]) (by norm_num) hden
      _ ≤ (259 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hu_le_110 : u ≤ (110 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8)) := by
    have hcube : u ^ (3 : ℕ) ≤ ((110 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) ^ (3 : ℕ) := by
      rw [hu_cube, mul_pow, ← hQ13_eq, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]
      have heq : (1 : ℝ) / 3 * (3 : ℕ) = 1 := by norm_num
      rw [heq, Real.rpow_one]
      nlinarith only [hz_le_259, hQ_pos]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
    linarith only [this, hcube]
  have ht1 : 2 * (k : ℝ) * A.s ≤ (516 / 100 : ℝ) * M := by
    have hs : A.s ≤ (258 / 100 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le_129]
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    linarith only [ha, hkQ, show 2 * (k : ℝ) * ((258 / 100 : ℝ) * Q) = (516 / 100 : ℝ) * ((k : ℝ) * Q) by ring]
  have hbu_le : (b : ℝ) * u ≤ (385 / 1000 : ℝ) * M := by
    have ha := mul_le_mul hb_le hu_le_110 hu_pos.le (by linarith only [hb0_ge])
    linarith only [ha, hb0_Q13,
      show b0 * ((110 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) =
        (110 / 100 : ℝ) * (b0 * ((k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8))) by ring]
  have ht_inv2 : (204 / 100 : ℝ) / u ^ 2 ≤ (11 / 100 : ℝ) * M := by
    have h1 : ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 8) ≤ 1 / 17 := by
      have ha : ((10 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 8) ≤ ((k : ℝ) ^ (3 : ℕ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hmid.le (by norm_num)
      have hb' : (17 : ℝ) ≤ ((10 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 8) :=
        le_rpow_div_of_pow_le 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num)
      rw [neg_div, Real.rpow_neg (by positivity), inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (hb'.trans ha)
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 182 / 100)) hM_pos.le
    linarith only [h1u2_eq, ha, hM_pos]
  by_cases hk40 : (k : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ)
  · have hk128 : (k : ℝ) ^ ((1 : ℝ) / 28) ≤ 270 / 100 :=
      (Real.rpow_le_rpow hk_pos.le hk40 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 28 (by norm_num) (by positivity) (by norm_num) (by norm_num))
    have hsq_du : Real.sqrt (δ * u) ≤ 23 / 100 :=
      (Real.sqrt_le_sqrt (by nlinarith only [hδ0, hδ1, hu_pos, hu_le_10])).trans_eq (Real.sqrt_sq (by norm_num))
    have ht_bu : ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u ≤ (678 / 100 : ℝ) * M := by
      have hc : (1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u) ≤ 176 / 10 := by
        linarith only [hu_le_10, hsq_du]
      have ha := mul_le_mul hc hbu_le (mul_nonneg (Nat.cast_nonneg b) hu_pos.le) (by norm_num)
      linarith only [ha, hM_pos,
        show ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u =
          ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * ((b : ℝ) * u) by ring]
    have ht34 := h34u_of 16 (by norm_num) hk15_ge16
    have h168 : (168 : ℝ) ≤ (66 / 100 : ℝ) * M := by linarith only [hk25_ge256, hM_ge_k25]
    have htot := hM_env (270 / 100) hk128
    linarith only [ht1, ht_bu, ht_inv2, ht34, h280_le, h168, htot, hM_pos]
  · push Not at hk40
    have hk15_ge256 : (256 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
      (le_rpow_div_of_pow_le 1 5 (by norm_num) (by positivity) (by norm_num)
        (by norm_num : (256 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ 1)).trans
        (Real.rpow_le_rpow (by positivity) hk40.le (by norm_num))
    have hk25_ge : (65536 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) :=
      (le_rpow_div_of_pow_le 2 5 (by norm_num) (by positivity) (by norm_num)
        (by norm_num : (65536 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ 2)).trans
        (Real.rpow_le_rpow (by positivity) hk40.le (by norm_num))
    have hk128 : (k : ℝ) ^ ((1 : ℝ) / 28) ≤ 488 / 100 :=
      (Real.rpow_le_rpow hk_pos.le hk64 (by norm_num)).trans
        (rpow_div_le_of_le_pow 1 28 (by norm_num) (by positivity) (by norm_num) (by norm_num))
    have hδ_le_12 : δ ≤ 12 / 100 := by
      have h5 : δ ^ (5 : ℕ) ≤ (12 / 100 : ℝ) ^ (5 : ℕ) := by
        have h1 : (2 : ℝ) ^ (40 : ℕ) * δ ^ (5 : ℕ) ≤ (k : ℝ) * δ ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hk40.le (pow_nonneg hδ0.le 5)
        linarith only [h1, hKd, show (22 : ℝ) * (10 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (40 : ℕ) * (12 / 100 : ℝ) ^ (5 : ℕ) by norm_num]
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 5 ≠ 0)
      linarith only [this, h5]
    have hu_le_35 : u ≤ 35 / 1000 := by
      have h1 : (k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8) ≤ 1 / 32 := by
        have ha : δ / (k : ℝ) ≤ (12 / 100 : ℝ) / (2 : ℝ) ^ (40 : ℕ) :=
          div_le_div₀ (by norm_num) hδ_le_12 (by positivity) hk40.le
        have heq : (k : ℝ) ^ (-(1 : ℝ) / 8) * δ ^ ((1 : ℝ) / 8) = (δ / (k : ℝ)) ^ ((1 : ℝ) / 8) := by
          rw [Real.div_rpow hδ0.le hk_pos.le, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]; ring
        rw [heq]
        exact (Real.rpow_le_rpow (by positivity) ha (by norm_num)).trans
          (rpow_div_le_of_le_pow 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num))
      linarith only [hu_le_110, h1]
    have hsq_du : Real.sqrt (δ * u) ≤ 65 / 1000 :=
      (Real.sqrt_le_sqrt (by nlinarith only [hδ0, hδ_le_12, hu_pos, hu_le_35])).trans_eq (Real.sqrt_sq (by norm_num))
    have ht_bu : ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u ≤ (492 / 100 : ℝ) * M := by
      have hc : (1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u) ≤ 1274 / 100 := by
        linarith only [hu_le_35, hsq_du]
      have ha := mul_le_mul hc hbu_le (mul_nonneg (Nat.cast_nonneg b) hu_pos.le) (by norm_num)
      linarith only [ha, hM_pos,
        show ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * (b : ℝ) * u =
          ((1032 / 100 : ℝ) + 56 * u + 7 * Real.sqrt (δ * u)) * ((b : ℝ) * u) by ring]
    have ht34 := h34u_of 256 (by norm_num) hk15_ge256
    have h168 : (168 : ℝ) ≤ (1 / 100 : ℝ) * M := by linarith only [hk25_ge, hM_ge_k25]
    have htot := hM_env (488 / 100) hk128
    linarith only [ht1, ht_bu, ht_inv2, ht34, h280_le, h168, htot, hM_pos]

end SquarePacking.UpperBound
