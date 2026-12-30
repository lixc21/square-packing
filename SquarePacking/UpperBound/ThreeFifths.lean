module

public import SquarePacking.UpperBound.Depth1Oracle

/-!
# Sharp `O(x^{3/5})` Upper Bound for All Real Side Lengths (`SquarePacking.UpperBound.ThreeFifths`)

Provides elementary real-power helper lemmas, the general core-and-band square-packing
reduction, and the sharp all-real `O(x^{3/5})` upper bound with explicit constant `15`:
1. Real-power arithmetic helpers (`mul_rpow_self`, `div_rpow_self`, `le_rpow_div_of_pow_le`,
   `rpow_div_le_of_le_pow`, `rpow_neg_div_le_of_pow_le`);
2. `tiltedRowAngle_bounds`: tight Weierstrass angle bounds for `mkTiltedRowAngle_all`;
3. `packVerticalBand_of_trapezoid` and `packSquare_of_trapezoid`: general core-plus-two-band
   assembly valid for every `6 ≤ b ≤ k / 2` and every `δ ∈ (0, 1)` with exact band waste
   `(2 * k - b - δ) * A.s + 4 * E_trap`;
4. `packSquare_bernoulli_sliver`: depth-0 Bernoulli trapezoid plus empty-sliver packer;
5. `packSquare_depth1_mid`: depth-1 ODE-glide trapezoid plus empty-sliver packer for
   `22 * 10^6 ≤ k * δ^5`, simultaneously supplying both the all-real `O(x^{3/5})` upper bound
   and the large-shortfall regime of the three-phase theorem;
6. `explicit_three_fifths_ub_all_real_core`: proves `∃ P : Packing x, wastedArea P ≤ 15 * x^(3/5)`
   for every real `x ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-! ## Section 0: Elementary Real-Power Helpers -/

theorem mul_rpow_self {x a : ℝ} (hx : 0 < x) : x * x ^ a = x ^ (1 + a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

theorem div_rpow_self {x a : ℝ} (hx : 0 < x) : x / x ^ a = x ^ (1 - a) := by
  rw [Real.rpow_sub hx, Real.rpow_one]

theorem le_rpow_div_of_pow_le {c x r : ℝ} (p q : ℕ) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hq : 0 < q) (h : c ^ q ≤ x ^ p) (hr : (p : ℝ) / (q : ℝ) = r := by norm_num) : c ≤ x ^ r := by
  rw [← hr]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc c = (c ^ q) ^ ((1 : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hq0, Real.rpow_one]
    _ ≤ (x ^ p) ^ ((1 : ℝ) / (q : ℝ)) := Real.rpow_le_rpow (pow_nonneg hc q) h (by positivity)
    _ = x ^ ((p : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div]

theorem rpow_div_le_of_le_pow {c x r : ℝ} (p q : ℕ) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hq : 0 < q) (h : x ^ p ≤ c ^ q) (hr : (p : ℝ) / (q : ℝ) = r := by norm_num) : x ^ r ≤ c := by
  rw [← hr]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc x ^ ((p : ℝ) / (q : ℝ)) = (x ^ p) ^ ((1 : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div]
    _ ≤ (c ^ q) ^ ((1 : ℝ) / (q : ℝ)) := Real.rpow_le_rpow (pow_nonneg hx p) h (by positivity)
    _ = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hq0, Real.rpow_one]

theorem rpow_neg_div_le_of_pow_le {c x r : ℝ} (p q : ℕ) (hc : 0 < c) (hx : 0 < x)
    (hq : 0 < q) (h : (1 / c) ^ q ≤ x ^ p) (hr : -((p : ℝ) / (q : ℝ)) = r := by norm_num) : x ^ r ≤ c := by
  rw [← hr]
  have h1 : 1 / c ≤ x ^ ((p : ℝ) / (q : ℝ)) := le_rpow_div_of_pow_le p q (by positivity) hx.le hq h rfl
  rw [Real.rpow_neg hx.le, inv_eq_one_div]
  have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
  rwa [one_div_one_div] at h2

/-! ## Section 1: Sharp Weierstrass Bounds and Universal Core-Plus-Band Wrapper -/

/-- Tight algebraic bounds on `A := mkTiltedRowAngle_all hb hδ0 hδ1` in terms of `D = 2*b - δ`
and `u = δ * D`. -/
theorem tiltedRowAngle_bounds {b : ℕ} (hb : 6 ≤ b) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let A := mkTiltedRowAngle_all hb hδ0 hδ1
    let D : ℝ := 2 * (b : ℝ) - δ
    let u : ℝ := δ * D
    let R : ℝ := Real.sqrt (1 + u)
    let t : ℝ := (1 + R) / D
    (0 < D ∧ 0 < u ∧ 0 < t ∧ t ≤ 1 / 2) ∧
    (R ≤ 1 + u / 2 ∧ R ≤ Real.sqrt u + 1 / (2 * Real.sqrt u)) ∧
    (A.s ≤ 2 * t ∧ A.z = 2 * t / (1 - t ^ 2) ∧ 1 / A.c ≤ 2) ∧
    (2 / (b : ℝ) ≤ A.z ∧ Real.sqrt (2 * δ / (b : ℝ)) ≤ A.z) := by
  intro A D u R t
  have hex := mkTiltedRowAngle_all_exact hb hδ0 hδ1
  have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hu_pos : 0 < u := mul_pos hδ0 hD_pos
  have ht_pos : 0 < t := hex.1.1
  have ht_half : t ≤ 1 / 2 := hex.1.2
  have hR_quad : R ≤ 1 + u / 2 := by
    dsimp only [R]
    have hsq : 1 + u ≤ (1 + u / 2) ^ 2 := by nlinarith [sq_nonneg u]
    calc Real.sqrt (1 + u) ≤ Real.sqrt ((1 + u / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + u / 2 := Real.sqrt_sq (by positivity)
  have hR_inv : R ≤ Real.sqrt u + 1 / (2 * Real.sqrt u) := by
    dsimp only [R]
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : 1 + u ≤ (Real.sqrt u + 1 / (2 * Real.sqrt u)) ^ 2 := by
      have h1 : (Real.sqrt u + 1 / (2 * Real.sqrt u)) ^ 2 =
          Real.sqrt u ^ 2 + 1 + 1 / (4 * Real.sqrt u ^ 2) := by
        field_simp [hsu_pos.ne']; ring
      rw [h1, Real.sq_sqrt hu_pos.le]
      have : 0 ≤ 1 / (4 * u) := by positivity
      linarith
    calc Real.sqrt (1 + u) ≤ Real.sqrt ((Real.sqrt u + 1 / (2 * Real.sqrt u)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt u + 1 / (2 * Real.sqrt u) := Real.sqrt_sq (by positivity)
  have hc_inv : 1 / A.c ≤ 2 := by
    have hc_eq : A.c = (1 - t ^ 2) / (1 + t ^ 2) := rfl
    rw [div_le_iff₀ A.hc_pos, hc_eq]
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [show (2 : ℝ) * ((1 - t ^ 2) / (1 + t ^ 2)) = (2 * (1 - t ^ 2)) / (1 + t ^ 2) by ring,
      le_div_iff₀ hden, one_mul]
    nlinarith
  exact ⟨⟨hD_pos, hu_pos, ht_pos, ht_half⟩, ⟨hR_quad, hR_inv⟩,
    ⟨hex.2.2.2.2.1, hex.2.2.2.1, hc_inv⟩, ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2⟩⟩

/-- Vertical band packer `[0, b - δ] × [0, H_tot]` sandwiching `packTiltedBand` between a bottom
trapezoid and a `180°`-rotated top trapezoid, achieving sharp band waste `≤ H_tot * A.s + 2 * E_trap`. -/
theorem packVerticalBand_of_trapezoid {b : ℕ} (hb : 6 ≤ b) {δ H_tot χ_min E_trap : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hχ_nn : 0 ≤ χ_min)
    (hH_ge : 2 * χ_min + (mkTiltedRowAngle_all hb hδ0 hδ1).z * ((b : ℝ) - δ) ≤ H_tot)
    (hTrap : ∀ χ : ℝ, χ_min ≤ χ → χ ≤ χ_min + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ (mkTiltedRowAngle_all hb hδ0 hδ1).z ((b : ℝ) - δ)),
        rightTrapezoidArea χ (mkTiltedRowAngle_all hb hδ0 hδ1).z ((b : ℝ) - δ) - (P.card : ℝ) ≤ E_trap) :
    let A := mkTiltedRowAngle_all hb hδ0 hδ1
    let W : ℝ := (b : ℝ) - δ
    ∃ P : RegionPacking (Set.pi Set.univ ![Set.Icc 0 W, Set.Icc 0 H_tot]),
      W * H_tot - (P.card : ℝ) ≤ H_tot * A.s + 2 * E_trap := by
  intro A W
  have htb := tiltedRowAngle_bounds hb hδ0 hδ1
  have hc_pos := A.hc_pos
  have hz_pos := A.hz_pos
  have hc_inv : 1 / A.c ≤ 2 := htb.2.2.1.2.2
  have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hW_pos : 0 < W := by dsimp only [W]; linarith
  have hH_rem_nn : 0 ≤ H_tot - 2 * χ_min - A.z * W := by linarith
  let N : ℕ := Nat.floor ((H_tot - 2 * χ_min - A.z * W) * A.c)
  have hN_le : (N : ℝ) ≤ (H_tot - 2 * χ_min - A.z * W) * A.c := Nat.floor_le (by positivity)
  have hN_gt : (H_tot - 2 * χ_min - A.z * W) * A.c - 1 < (N : ℝ) := by
    dsimp only [N]; linarith [Nat.lt_floor_add_one ((H_tot - 2 * χ_min - A.z * W) * A.c)]
  let χ_top : ℝ := H_tot - χ_min - (N : ℝ) / A.c - A.z * W
  have hχtop_lo : χ_min ≤ χ_top := by
    have hNc : (N : ℝ) / A.c ≤ H_tot - 2 * χ_min - A.z * W := (div_le_iff₀ hc_pos).mpr hN_le
    dsimp only [χ_top]; linarith
  have hχtop_hi : χ_top ≤ χ_min + 2 := by
    have hNc : H_tot - 2 * χ_min - A.z * W - 1 / A.c < (N : ℝ) / A.c := by
      rw [lt_div_iff₀ hc_pos]
      have h1 : (1 / A.c) * A.c = 1 := one_div_mul_cancel hc_pos.ne'
      linarith
    dsimp only [χ_top]; linarith
  rcases hTrap χ_min le_rfl (by linarith) with ⟨P_bot, hPbot⟩
  rcases packTiltedBand A χ_min N with ⟨P_mid, hPmid_card⟩
  rcases hTrap χ_top hχtop_lo hχtop_hi with ⟨P_top0, hPtop0⟩
  let v180 : Fin 2 → ℝ := vec2 W H_tot
  let Ω_top : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ W ∧ χ_min + (N : ℝ) / A.c + A.z * x 0 ≤ x 1 ∧ x 1 ≤ H_tot}
  let P_top : RegionPacking Ω_top :=
    P_top0.rigidMap (-1) 0 (by norm_num) v180 (fun p hp => by
      have h0 : vec2 (v180 0 + (-1) * p 0 - 0 * p 1) (v180 1 + 0 * p 0 + (-1) * p 1) 0 = W - p 0 := by
        simp [v180]; ring
      have h1 : vec2 (v180 0 + (-1) * p 0 - 0 * p 1) (v180 1 + 0 * p 0 + (-1) * p 1) 1 = H_tot - p 1 := by
        simp [v180]; ring
      change 0 ≤ _ ∧ _ ∧ _ ∧ _
      rw [h0, h1]
      exact ⟨by linarith [hp.2.1], by linarith [hp.1],
        by dsimp only [χ_top] at hp; linarith [hp.2.2.2], by linarith [hp.2.2.1]⟩)
  let u_sl : Fin 2 → ℝ := vec2 (-A.z) 1
  have hu_sl : u_sl 0 ≠ 0 ∨ u_sl 1 ≠ 0 := Or.inr one_ne_zero
  have hdot_sl : ∀ x : Fin 2 → ℝ, dot2 u_sl x = x 1 - A.z * x 0 := fun x => by
    simp [dot2, u_sl]; ring
  let Ω_bm : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ W ∧ 0 ≤ x 1 ∧ x 1 ≤ χ_min + A.z * x 0 + (N : ℝ) / A.c}
  let P_bm : RegionPacking Ω_bm :=
    P_bot.appendHalfspace P_mid
      (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2, show 0 ≤ (N : ℝ) / A.c by positivity]⟩)
      (fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2.1, mul_nonneg hz_pos.le hx.1], hx.2.2.2⟩)
      hu_sl χ_min
      (fun x hx => by change dot2 u_sl x ≤ χ_min; rw [hdot_sl]; linarith [hx.2.2.2])
      (fun x hx => by change χ_min ≤ dot2 u_sl x; rw [hdot_sl]; linarith [hx.2.2.1])
  let P_all : RegionPacking (Set.pi Set.univ ![Set.Icc 0 W, Set.Icc 0 H_tot]) :=
    P_bm.appendHalfspace P_top
      (fun x hx j _ => by
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ W; exact ⟨hx.1, hx.2.1⟩
        · change 0 ≤ x 1 ∧ x 1 ≤ H_tot
          have h1 : x 1 ≤ H_tot := by
            have hzx : A.z * x 0 ≤ A.z * W := mul_le_mul_of_nonneg_left hx.2.1 hz_pos.le
            have hNc : (N : ℝ) / A.c ≤ H_tot - 2 * χ_min - A.z * W := (div_le_iff₀ hc_pos).mpr hN_le
            linarith [hx.2.2.2]
          exact ⟨hx.2.2.1, h1⟩)
      (fun x hx j _ => by
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ W; exact ⟨hx.1, hx.2.1⟩
        · change 0 ≤ x 1 ∧ x 1 ≤ H_tot
          have h1 : 0 ≤ x 1 := by
            have : 0 ≤ χ_min + (N : ℝ) / A.c + A.z * x 0 := by
              have : 0 ≤ (N : ℝ) / A.c := by positivity
              have : 0 ≤ A.z * x 0 := mul_nonneg hz_pos.le hx.1
              linarith
            linarith [hx.2.2.1]
          exact ⟨h1, hx.2.2.2⟩)
      hu_sl (χ_min + (N : ℝ) / A.c)
      (fun x hx => by change dot2 u_sl x ≤ χ_min + (N : ℝ) / A.c; rw [hdot_sl]; linarith [hx.2.2.2])
      (fun x hx => by change χ_min + (N : ℝ) / A.c ≤ dot2 u_sl x; rw [hdot_sl]; linarith [hx.2.2.1])
  refine ⟨P_all, ?_⟩
  have hcard : (P_all.card : ℝ) = (P_bot.card : ℝ) + ((N : ℝ) * (b : ℝ)) + (P_top0.card : ℝ) := by
    change (((P_bot.card + P_mid.card) + P_top0.card : ℕ) : ℝ) = _
    rw [hPmid_card]; push_cast; ring
  have harea : W * H_tot =
      rightTrapezoidArea χ_min A.z W + W * ((N : ℝ) / A.c) + rightTrapezoidArea χ_top A.z W := by
    unfold rightTrapezoidArea; dsimp only [χ_top]; ring
  have hmid_waste : W * ((N : ℝ) / A.c) - (N : ℝ) * (b : ℝ) ≤ H_tot * A.s := by
    have h1 : W * ((N : ℝ) / A.c) - (N : ℝ) * (b : ℝ) = (N : ℝ) * A.z := by
      rw [A.hz_eq]
      have hWb : W = (b : ℝ) * A.c + A.s := by dsimp only [W]; linarith [A.hwidth]
      rw [hWb]; field_simp [hc_pos.ne']; ring
    rw [h1]
    have hN_le_Hc : (N : ℝ) ≤ H_tot * A.c := by
      have h0 : 0 ≤ (2 * χ_min + A.z * W) * A.c := by positivity
      linarith [hN_le, show (H_tot - 2 * χ_min - A.z * W) * A.c = H_tot * A.c - (2 * χ_min + A.z * W) * A.c by ring]
    calc (N : ℝ) * A.z ≤ (H_tot * A.c) * A.z := mul_le_mul_of_nonneg_right hN_le_Hc hz_pos.le
      _ = H_tot * A.s := by rw [A.hz_eq]; field_simp [hc_pos.ne']
  rw [harea, hcard]
  linarith [hPbot, hPtop0, hmid_waste]

/-- Universal core-plus-two-band packing of `[0, k - δ]²` (`6 ≤ b ≤ k / 2`, `0 < δ < 1`),
achieving wasted area `≤ (2 * k - b - δ) * A.s + 4 * E_trap`. -/
theorem packSquare_of_trapezoid {k b : ℕ} (hb : 6 ≤ b) (hbk : b ≤ k / 2)
    {δ χ_min E_trap : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hχ_nn : 0 ≤ χ_min)
    (hH_ge : 2 * χ_min + (mkTiltedRowAngle_all hb hδ0 hδ1).z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ))
    (hTrap : ∀ χ : ℝ, χ_min ≤ χ → χ ≤ χ_min + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ (mkTiltedRowAngle_all hb hδ0 hδ1).z ((b : ℝ) - δ)),
        rightTrapezoidArea χ (mkTiltedRowAngle_all hb hδ0 hδ1).z ((b : ℝ) - δ) - (P.card : ℝ) ≤ E_trap) :
    let A := mkTiltedRowAngle_all hb hδ0 hδ1
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤ (2 * (k : ℝ) - (b : ℝ) - δ) * A.s + 4 * E_trap := by
  intro A
  let L : ℝ := (k : ℝ) - δ
  let W : ℝ := (b : ℝ) - δ
  have hkb_R : ((k - b : ℕ) : ℝ) = (k : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
  have hH1 : 2 * χ_min + A.z * W ≤ (k : ℝ) - (b : ℝ) := hH_ge
  have hH2 : 2 * χ_min + A.z * W ≤ L := by
    dsimp only [L]; have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  let P_core := (axisGrid2D (k - b) (k - b)).1
  rcases packVerticalBand_of_trapezoid hb hδ0 hδ1 hχ_nn hH1 hTrap with ⟨P_top0, hPtop0⟩
  let v_top : Fin 2 → ℝ := vec2 ((k : ℝ) - (b : ℝ)) ((k : ℝ) - (b : ℝ))
  let Ω_top : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ ![Set.Icc 0 ((k : ℝ) - (b : ℝ)), Set.Icc ((k : ℝ) - (b : ℝ)) L]
  let P_top : RegionPacking Ω_top :=
    P_top0.rigidMap 0 1 (by norm_num) v_top (fun p hp j _ => by
      have hp0 := hp 0 (Set.mem_univ 0); have hp1 := hp 1 (Set.mem_univ 1)
      simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp0 hp1
      fin_cases j
      · change 0 ≤ v_top 0 + 0 * p 0 - 1 * p 1 ∧ v_top 0 + 0 * p 0 - 1 * p 1 ≤ (k : ℝ) - (b : ℝ)
        simp only [v_top, vec2_0, zero_mul, add_zero, one_mul]
        exact ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
      · change (k : ℝ) - (b : ℝ) ≤ v_top 1 + 1 * p 0 + 0 * p 1 ∧ v_top 1 + 1 * p 0 + 0 * p 1 ≤ L
        simp only [v_top, vec2_1, one_mul, zero_mul, add_zero]
        dsimp only [L, W] at *; exact ⟨by linarith [hp0.1], by linarith [hp0.2]⟩)
  rcases packVerticalBand_of_trapezoid hb hδ0 hδ1 hχ_nn hH2 hTrap with ⟨P_right0, hPright0⟩
  let P_right := P_right0.translate (vec2 ((k : ℝ) - (b : ℝ)) 0)
  let Ω_left : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Set.Icc 0 ((k : ℝ) - (b : ℝ)), Set.Icc 0 L]
  let P_left : RegionPacking Ω_left :=
    P_core.appendHalfspace P_top
      (fun x hx j _ => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hkb_R] at h0 h1
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ (k : ℝ) - (b : ℝ); exact h0
        · change 0 ≤ x 1 ∧ x 1 ≤ L
          have hb1 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          dsimp only [L]; exact ⟨h1.1, by linarith [h1.2]⟩)
      (fun x hx j _ => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ (k : ℝ) - (b : ℝ); exact h0
        · change 0 ≤ x 1 ∧ x 1 ≤ L
          have hkb_nn : 0 ≤ (k : ℝ) - (b : ℝ) := by rw [← hkb_R]; exact Nat.cast_nonneg _
          exact ⟨by linarith [h1.1], h1.2⟩)
      (u := vec2 0 1) (Or.inr one_ne_zero) ((k : ℝ) - (b : ℝ))
      (fun x hx => by
        have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one, hkb_R] at h1
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.2)
      (fun x hx => by
        have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.1)
  let P_box_reg : RegionPacking (box2D L) :=
    P_left.appendHalfspace P_right
      (fun x hx j _ => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ L
          have hb1 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          dsimp only [L]; exact ⟨h0.1, by linarith [h0.2]⟩
        · change 0 ≤ x 1 ∧ x 1 ≤ L; exact h1)
      (fun x hx j _ => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Pi.sub_apply, vec2_0, vec2_1, sub_zero, Set.mem_Icc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        have hkb_nn : 0 ≤ (k : ℝ) - (b : ℝ) := by rw [← hkb_R]; exact Nat.cast_nonneg _
        fin_cases j
        · change 0 ≤ x 0 ∧ x 0 ≤ L; dsimp only [L, W] at *; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
        · change 0 ≤ x 1 ∧ x 1 ≤ L; exact h1)
      (u := vec2 1 0) (Or.inl one_ne_zero) ((k : ℝ) - (b : ℝ))
      (fun x hx => by
        have h0 := hx 0 (Set.mem_univ 0)
        simp only [Set.mem_Icc, Matrix.cons_val_zero] at h0
        simp only [dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]; exact h0.2)
      (fun x hx => by
        have h0 := hx 0 (Set.mem_univ 0)
        simp only [Pi.sub_apply, vec2_0, Set.mem_Icc, Matrix.cons_val_zero] at h0
        change (k : ℝ) - (b : ℝ) ≤ dot2 (vec2 1 0) x
        simp only [dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]; linarith [h0.1])
  refine ⟨P_box_reg.toPacking, ?_⟩
  unfold wastedArea
  rw [P_box_reg.toPacking_card]
  have hcard : (P_box_reg.card : ℝ) = ((k : ℝ) - (b : ℝ)) ^ 2 + (P_top0.card : ℝ) + (P_right0.card : ℝ) := by
    have hcore : (P_core.card : ℝ) = ((k : ℝ) - (b : ℝ)) ^ 2 := by
      dsimp only [P_core]; rw [(axisGrid2D (k - b) (k - b)).2]
      rw [Nat.cast_mul, hkb_R]; ring
    change ((((P_core.card + P_top0.card) + P_right0.card : ℕ) : ℝ)) = _
    push_cast; linarith
  have harea : L ^ (2 : ℕ) = ((k : ℝ) - (b : ℝ)) ^ 2 + W * ((k : ℝ) - (b : ℝ)) + W * L := by
    dsimp only [L, W]; ring
  rw [harea, hcard]
  have hsum_s : ((k : ℝ) - (b : ℝ)) * A.s + L * A.s = (2 * (k : ℝ) - (b : ℝ) - δ) * A.s := by
    dsimp only [L]; ring
  linarith [hPtop0, hPright0, hsum_s]

/-! ## Section 2: Depth-0 Bernoulli Packer and Depth-1 Large-Shortfall Packer -/

/-- Depth-0 Bernoulli + empty-sliver square packer valid for all `6 ≤ b ≤ k / 2`, `δ ∈ (0, 1)`,
with `A.z < 1` and `A.z * (b - δ) ≤ k - b`. -/
theorem packSquare_bernoulli_sliver {k b : ℕ} (hb : 6 ≤ b) (hbk : b ≤ k / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hz_lt1 : (mkTiltedRowAngle_all hb hδ0 hδ1).z < 1)
    (hH_ge : (mkTiltedRowAngle_all hb hδ0 hδ1).z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ)) :
    let A := mkTiltedRowAngle_all hb hδ0 hδ1
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤ 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 := by
  intro A
  have hz0 : 0 < A.z := A.hz_pos
  have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hTrap : ∀ χ : ℝ, 0 ≤ χ → χ ≤ 0 + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ A.z ((b : ℝ) - δ)),
        rightTrapezoidArea χ A.z ((b : ℝ) - δ) - (P.card : ℝ) ≤
          (1 / 2 : ℝ) * (b : ℝ) + 1 / (8 * A.z) + 2 * A.z * (b : ℝ) + 3 := by
    intro χ hχ0 hχ2
    rcases gridRightTrapezoid_pack_bernoulli χ A.z (b - 1) hχ0 hz0 hz_lt1.le with ⟨P0, hP0⟩
    rcases packTrapezoidReal_sliver hχ0 hz0.le hδ0 hδ1 (by omega) P0 with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [hQ]
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hP0' : rightTrapezoidArea χ A.z ((b - 1 : ℕ) : ℝ) - (P0.card : ℝ) ≤
        ((1 / 2 : ℝ) + A.z) * ((b : ℝ) - 1) + 1 + 1 / (8 * A.z) := by
      have h1 := hP0.trans (min_le_right _ _)
      have heq : ((1 / 2 : ℝ) + A.z) * ((b - 1 : ℕ) : ℝ) = ((1 / 2 : ℝ) + A.z) * ((b : ℝ) - 1) :=
        congrArg (((1 / 2 : ℝ) + A.z) * ·) hb1
      linarith only [h1, heq]
    have h1md_le1 : 1 - δ ≤ 1 := by linarith
    have hsliv1 : (1 - δ) * (χ + A.z * ((b : ℝ) - 1)) ≤ 2 + A.z * ((b : ℝ) - 1) := by
      have hnn : 0 ≤ χ + A.z * ((b : ℝ) - 1) := by nlinarith
      calc (1 - δ) * (χ + A.z * ((b : ℝ) - 1))
          ≤ 1 * (χ + A.z * ((b : ℝ) - 1)) := mul_le_mul_of_nonneg_right h1md_le1 hnn
        _ ≤ 2 + A.z * ((b : ℝ) - 1) := by linarith
    have hsliv2 : (1 / 2 : ℝ) * A.z * (1 - δ) ^ 2 ≤ (1 / 2 : ℝ) * A.z := by
      have hsq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith only [hP0', hsliv1, hsliv2, hz0]
  rcases packSquare_of_trapezoid hb hbk hδ0 hδ1 le_rfl (by linarith) hTrap with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show (2 * (k : ℝ) - (b : ℝ) - δ) * A.s +
    4 * ((1 / 2 : ℝ) * (b : ℝ) + 1 / (8 * A.z) + 2 * A.z * (b : ℝ) + 3) ≤ _
  have hdrop : (2 * (k : ℝ) - (b : ℝ) - δ) * A.s ≤ 2 * (k : ℝ) * A.s := by nlinarith [A.hs_pos]
  have hinv : 4 * (1 / (8 * A.z)) = 1 / (2 * A.z) := by ring
  linarith only [hdrop, hinv]

/-- Depth-1 ODE-glide (`wallOracleLin_depth1_mid`) + empty-sliver square packer valid across all
`k ≥ 2`, `δ ∈ (0, 1)` with `22 * 10^6 ≤ k * δ^5`. Shared directly by both the all-real `O(x^{3/5})`
bound (`C_three_fifths = 15`) and the global three-phase upper bound (`C_ub = 52`). -/
theorem packSquare_depth1_mid {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hKd : 22 * (10 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) * δ ^ (5 : ℕ)) :
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤
        (1446 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) +
          ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) *
            (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by
  have hδ5_le1 : δ ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
  have hk_ge : 22 * (10 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) := by
    have : (k : ℝ) * δ ^ (5 : ℕ) ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hδ5_le1 (Nat.cast_nonneg k)
    linarith only [hKd, this]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge]
  let K : ℝ := 22 * (10 : ℝ) ^ (6 : ℕ)
  have hK_pos : 0 < K := by dsimp only [K]; norm_num
  have hK_15_ge : (294 / 10 : ℝ) ≤ K ^ ((1 : ℝ) / 5) :=
    le_rpow_div_of_pow_le 1 5 (by norm_num) hK_pos.le (by norm_num) (by dsimp only [K]; norm_num)
  have hK_25_ge : (864 : ℝ) ≤ K ^ ((2 : ℝ) / 5) :=
    le_rpow_div_of_pow_le 2 5 (by norm_num) hK_pos.le (by norm_num) (by dsimp only [K]; norm_num)
  have hK_45_ge : (746000 : ℝ) ≤ K ^ ((4 : ℝ) / 5) :=
    le_rpow_div_of_pow_le 4 5 (by norm_num) hK_pos.le (by norm_num) (by dsimp only [K]; norm_num)
  let b0 : ℝ := (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)
  have hb0_pos : 0 < b0 := by dsimp only [b0]; positivity
  have hkd_ge_K : K ≤ (k : ℝ) * δ := by
    have hδ4 : δ ^ (4 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have h1 := mul_le_mul_of_nonneg_left hδ4 (mul_nonneg hk_pos.le hδ0.le)
    have h2 : (k : ℝ) * δ ^ (5 : ℕ) = (k : ℝ) * δ * δ ^ (4 : ℕ) := by ring
    linarith only [hKd, h1, h2]
  have hkd_15 : K ^ ((1 : ℝ) / 5) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) := by
    rw [← Real.mul_rpow hk_pos.le hδ0.le]
    exact Real.rpow_le_rpow hK_pos.le hkd_ge_K (by norm_num)
  have hKd_15 : K ^ ((1 : ℝ) / 5) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) * δ := by
    have h1 : (k : ℝ) ^ ((1 : ℝ) / 5) * δ = ((k : ℝ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
      rw [Real.mul_rpow hk_pos.le (pow_nonneg hδ0.le 5), ← Real.rpow_natCast δ 5,
        ← Real.rpow_mul hδ0.le]; norm_num
    rw [h1]; exact Real.rpow_le_rpow hK_pos.le hKd (by norm_num)
  have hb0_ge : (104000 : ℝ) ≤ b0 := by
    have hk45_d15 : K ^ ((4 : ℝ) / 5) ≤ (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) := by
      have h1 : K ^ ((4 : ℝ) / 5) = K ^ ((3 : ℝ) / 5) * K ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hK_pos]; norm_num
      have h2 : K ^ ((3 : ℝ) / 5) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow hK_pos.le hk_ge (by norm_num)
      have h3 : (k : ℝ) ^ ((3 : ℝ) / 5) * ((k : ℝ) ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)) =
          (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) := by
        rw [← mul_assoc, ← Real.rpow_add hk_pos]; norm_num
      rw [h1, ← h3]; exact mul_le_mul h2 hkd_15 (by positivity) (by positivity)
    dsimp only [b0]; linarith only [hk45_d15, hK_45_ge]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le hb0_pos.le
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb_le_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have hδ15 : δ ^ ((1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have hk45 : (k : ℝ) ^ ((4 : ℝ) / 5) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ ((4 : ℝ) / 5) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_ge]) (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      have hb0_le : b0 ≤ (14 / 100 : ℝ) * (k : ℝ) := by
        dsimp only [b0]
        calc (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)
            ≤ (14 / 100 : ℝ) * (k : ℝ) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk45 (by norm_num)) hδ15 (by positivity) (by positivity)
          _ = (14 / 100 : ℝ) * (k : ℝ) := mul_one _
      linarith only [hb_le, hb0_le, hk_pos]
    have hb2 : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le_half]
    have hb2N : 2 * b ≤ k := by exact_mod_cast hb2
    omega
  -- Weierstrass angle bounds
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  let u : ℝ := δ * D
  let R : ℝ := Real.sqrt (1 + u)
  let t : ℝ := (1 + R) / D
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  have hD_pos : 0 < D := htb.1.1
  have hu_pos : 0 < u := htb.1.2.1
  have hD_ge : (19999 / 10000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ1]
  have hu_ge : (19999 / 10000 : ℝ) * (14 / 100 : ℝ) * K ^ ((4 : ℝ) / 5) ≤ u := by
    have hkd65 : K ^ ((4 : ℝ) / 5) ≤ (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5) := by
      have h1 : K ^ ((4 : ℝ) / 5) = (K ^ ((1 : ℝ) / 5)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
      have h2 := pow_le_pow_left₀ (by positivity) hKd_15 4
      have h3 : ((k : ℝ) ^ ((1 : ℝ) / 5) * δ) ^ 4 = (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ (4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast δ]; norm_num
      have h4 : δ ^ (4 : ℝ) ≤ δ ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by norm_num)
      calc K ^ ((4 : ℝ) / 5) ≤ (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ (4 : ℝ) := by rw [h1, ← h3]; exact h2
        _ ≤ (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hdb0 : δ * b0 = (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5)) := by
      dsimp only [b0]
      have h1 : δ * δ ^ ((1 : ℝ) / 5) = δ ^ ((6 : ℝ) / 5) := by
        rw [mul_rpow_self hδ0]; norm_num
      calc δ * ((14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5))
          = (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * (δ * δ ^ ((1 : ℝ) / 5))) := by ring
        _ = (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5)) := by rw [h1]
    dsimp only [u]
    calc (19999 / 10000 : ℝ) * (14 / 100 : ℝ) * K ^ ((4 : ℝ) / 5)
        ≤ (19999 / 10000 : ℝ) * (δ * b0) := by rw [hdb0]; nlinarith only [hkd65]
      _ = δ * ((19999 / 10000 : ℝ) * b0) := by ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
  have hu_ge_c : (208000 : ℝ) ≤ u := by nlinarith only [hu_ge, hK_45_ge]
  have hsu_ge : (456 : ℝ) ≤ Real.sqrt u := by
    calc (456 : ℝ) = Real.sqrt (456 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith only [hu_ge_c])
  have hsu_pos : 0 < Real.sqrt u := by linarith only [hsu_ge]
  -- Upper bound on `t`, `A.s`, `A.z` in terms of `Q := k^(-2/5) * δ^(2/5)`
  let Q : ℝ := (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hQ_le : Q ≤ 1 / 864 := by
    have h1 : Q ≤ 1 / K ^ ((2 : ℝ) / 5) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : K ^ ((2 : ℝ) / 5) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (2 : ℝ) := by
        have h1' : K ^ ((2 : ℝ) / 5) = (K ^ ((1 : ℝ) / 5)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
        have h2' := pow_le_pow_left₀ (by positivity) hKd_15 2
        have h3' : ((k : ℝ) ^ ((1 : ℝ) / 5) * δ) ^ 2 = (k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_natCast δ]; norm_num
        rw [h1', ← h3']; exact h2'
      have hδ2 : δ ^ (2 : ℝ) ≤ δ ^ (-(2 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by norm_num)
      have h2 : Q * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5)) = 1 := by
        dsimp only [Q]
        have hk0 : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ0' : δ ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5) = 1 := by
          rw [← Real.rpow_add hδ0]; norm_num
        calc (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5))
            = ((k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5)) * (δ ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5)) := by ring
          _ = 1 := by rw [hk0, hδ0', mul_one]
      have h3 : K ^ ((2 : ℝ) / 5) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5) :=
        hsq.trans (mul_le_mul_of_nonneg_left hδ2 (by positivity))
      calc Q * K ^ ((2 : ℝ) / 5) ≤ Q * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ (-(2 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left h3 hQ_pos.le
        _ = 1 := h2
    exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hK_25_ge)
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(4 : ℝ) / 5) * δ ^ ((4 : ℝ) / 5) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0_eq : δ / b0 = (1 / (14 / 100 : ℝ)) * Q ^ 2 := by
    dsimp only [b0]; rw [hQ2]
    have hk_inv : (k : ℝ) ^ (-(4 : ℝ) / 5) = 1 / (k : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hδ_div : δ / δ ^ ((1 : ℝ) / 5) = δ ^ ((4 : ℝ) / 5) := by
      rw [div_rpow_self hδ0]; norm_num
    rw [hk_inv, ← hδ_div]; ring
  have hsq_uD : Real.sqrt u / D ≤ (18901 / 10000 : ℝ) * Q := by
    have hsq_eq : (Real.sqrt u / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt hu_pos.le]; dsimp only [u]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((18901 / 10000 : ℝ) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / ((19999 / 10000 : ℝ) * b0) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / ((19999 / 10000 : ℝ) * b0) = (1 / (19999 / 10000 : ℝ)) * (δ / b0) := by ring
      rw [h2, hδ_b0_eq] at h1
      have hc : (1 / (19999 / 10000 : ℝ)) * (1 / (14 / 100 : ℝ)) ≤ (18901 / 10000 : ℝ) ^ 2 := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc Real.sqrt u / D = Real.sqrt ((Real.sqrt u / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((18901 / 10000 : ℝ) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (18901 / 10000 : ℝ) * Q := Real.sqrt_sq (by positivity)
  have ht_le_Q : t ≤ (18944 / 10000 : ℝ) * Q := by
    have hR : 1 + R ≤ (10022 / 10000 : ℝ) * Real.sqrt u := by
      have h1 : 1 ≤ (1 / 456 : ℝ) * Real.sqrt u := by linarith only [hsu_ge]
      have h2 : 1 / (2 * Real.sqrt u) ≤ (1 / 416000 : ℝ) * Real.sqrt u := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 416000 : ℝ) * Real.sqrt u * (2 * Real.sqrt u) = (1 / 208000 : ℝ) * Real.sqrt u ^ 2 := by ring
        rw [this, Real.sq_sqrt hu_pos.le]; linarith only [hu_ge_c]
      linarith only [htb.2.1.2, h1, h2, hsu_pos]
    calc t = (1 + R) / D := rfl
      _ ≤ ((10022 / 10000 : ℝ) * Real.sqrt u) / D := div_le_div_of_nonneg_right hR hD_pos.le
      _ = (10022 / 10000 : ℝ) * (Real.sqrt u / D) := by ring
      _ ≤ (10022 / 10000 : ℝ) * ((18901 / 10000 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (18944 / 10000 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hs_le_Q : A.s ≤ (37888 / 10000 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le_Q]
  have ht_le_c : t ≤ 22 / 10000 := by
    calc t ≤ (18944 / 10000 : ℝ) * (1 / 864 : ℝ) := ht_le_Q.trans (mul_le_mul_of_nonneg_left hQ_le (by norm_num))
      _ ≤ 22 / 10000 := by norm_num
  have hz_le_Q : A.z ≤ (37890 / 10000 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    have hden : (99999 / 100000 : ℝ) ≤ 1 - t ^ 2 := by nlinarith only [htb.1.2.2.1, ht_le_c]
    calc 2 * t / (1 - t ^ 2) ≤ (2 * ((18944 / 10000 : ℝ) * Q)) / (99999 / 100000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_Q]) (by norm_num) hden
      _ ≤ (37890 / 10000 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hz_le_mid : A.z ≤ 1 / 225 := by
    calc A.z ≤ (37890 / 10000 : ℝ) * (1 / 864 : ℝ) := hz_le_Q.trans (mul_le_mul_of_nonneg_left hQ_le (by norm_num))
      _ ≤ 1 / 225 := by norm_num
  have hz_ge_Q : (37796 / 10000 : ℝ) * Q ≤ A.z := by
    have hbd : ((37796 / 10000 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
      have h1 : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
      have h2 : 2 * δ / b0 = 2 * (δ / b0) := by ring
      rw [h2, hδ_b0_eq] at h1
      have hc : (37796 / 10000 : ℝ) ^ 2 ≤ 2 * (1 / (14 / 100 : ℝ)) := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc (37796 / 10000 : ℝ) * Q = Real.sqrt (((37796 / 10000 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
      _ ≤ A.z := htb.2.2.2.2
  -- Key inverse-`Q` bound: `1 / Q ≤ (1 / 29.4) * k^(3/5) * δ^(3/5)`
  have hQinv_bd : 1 / Q ≤ (1 / (294 / 10 : ℝ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
    rw [div_le_iff₀ hQ_pos]
    have h1 : Q * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) = (k : ℝ) ^ ((1 : ℝ) / 5) * δ := by
      dsimp only [Q]
      have hk1 : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) = δ := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))
          = ((k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5)) * (δ ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by ring
        _ = (k : ℝ) ^ ((1 : ℝ) / 5) * δ := by rw [hk1, hδ1']
    calc (1 : ℝ) = (1 / (294 / 10 : ℝ)) * (294 / 10 : ℝ) := by ring
      _ ≤ (1 / (294 / 10 : ℝ)) * ((k : ℝ) ^ ((1 : ℝ) / 5) * δ) :=
          mul_le_mul_of_nonneg_left (hK_15_ge.trans hKd_15) (by norm_num)
      _ = (1 / (294 / 10 : ℝ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) * Q := by rw [← h1]; ring
  -- Verify height room for `χ_min = 16 / A.z`
  let χ_min : ℝ := 16 / A.z
  have hH_ge : 2 * χ_min + A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hk35_le : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (k : ℝ) / 864 := by
      have hk25 : (864 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) :=
        hK_25_ge.trans (Real.rpow_le_rpow hK_pos.le hk_ge (by norm_num))
      have heq : (k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk25 (by positivity : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5))
      linarith only [h1, heq]
    have hδ35 : δ ^ ((3 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
    have h12 : 2 * χ_min ≤ (k : ℝ) / 4 := by
      dsimp only [χ_min]
      have hinv : 1 / A.z ≤ (1 / (37796 / 10000 : ℝ)) * (1 / Q) := by
        rw [show (1 / (37796 / 10000 : ℝ)) * (1 / Q) = 1 / ((37796 / 10000 : ℝ) * Q) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hz_ge_Q
      have hQ1 : 1 / Q ≤ (1 / (294 / 10 : ℝ)) * ((k : ℝ) / 864) := by
        have hkd : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) ≤ (k : ℝ) / 864 := by
          calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * 1 :=
                mul_le_mul_of_nonneg_left hδ35 (by positivity)
            _ = (k : ℝ) ^ ((3 : ℝ) / 5) := mul_one _
            _ ≤ (k : ℝ) / 864 := hk35_le
        exact hQinv_bd.trans (mul_le_mul_of_nonneg_left hkd (by norm_num))
      have h32 : 2 * (16 / A.z) = 32 * (1 / A.z) := by ring
      calc 2 * (16 / A.z) = 32 * (1 / A.z) := h32
        _ ≤ 32 * ((1 / (37796 / 10000 : ℝ)) * ((1 / (294 / 10 : ℝ)) * ((k : ℝ) / 864))) :=
            mul_le_mul_of_nonneg_left (hinv.trans (mul_le_mul_of_nonneg_left hQ1 (by norm_num))) (by norm_num)
        _ ≤ (k : ℝ) / 4 := by linarith only [hk_pos]
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      linarith only [this]
    have hAzW : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) / 4 := by nlinarith only [hz_le_mid, A.hz_pos, hb_half, hδ0]
    linarith only [h12, hAzW, hb_half]
  have hO1 := wallOracleLin_depth1_mid A.hz_pos hz_le_mid
  let E_trap : ℝ :=
    (63 / 10 : ℝ) * Real.sqrt A.z * (b : ℝ) + (14 + 16 * (1 - δ)) / A.z +
      (1 - δ) * (A.z * (b : ℝ)) + 3
  have hTrap : ∀ χ : ℝ, χ_min ≤ χ → χ ≤ χ_min + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ A.z ((b : ℝ) - δ)),
        rightTrapezoidArea χ A.z ((b : ℝ) - δ) - (P.card : ℝ) ≤ E_trap := by
    intro χ hχ_lo hχ_hi
    have hχ_nn : 0 ≤ χ := le_trans (by dsimp only [χ_min]; have := A.hz_pos; positivity) hχ_lo
    rcases hO1 χ A.z (b - 1) hχ_nn hχ_lo le_rfl le_rfl with ⟨P0, hP0⟩
    rcases packTrapezoidReal_sliver hχ_nn A.hz_pos.le hδ0 hδ1 (by omega) P0 with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [hQ]
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by linarith only [hb1]
    have h1 : (63 / 10 : ℝ) * Real.sqrt A.z * ((b - 1 : ℕ) : ℝ) ≤ (63 / 10 : ℝ) * Real.sqrt A.z * (b : ℝ) :=
      mul_le_mul_of_nonneg_left hb1_le (by positivity)
    have h2 : (1 - δ) * (χ + A.z * ((b : ℝ) - 1)) ≤ (1 - δ) * (16 / A.z) + (1 - δ) * (A.z * (b : ℝ)) + 2 := by
      have hχ' : χ + A.z * ((b : ℝ) - 1) ≤ 16 / A.z + 2 + A.z * (b : ℝ) := by
        dsimp only [χ_min] at hχ_hi; nlinarith only [hχ_hi, A.hz_pos]
      have hmul := mul_le_mul_of_nonneg_left hχ' (by linarith only [hδ1] : 0 ≤ 1 - δ)
      nlinarith only [hmul, hδ0, hδ1]
    have h3 : (1 / 2 : ℝ) * A.z * (1 - δ) ^ 2 ≤ 1 := by
      have hsq : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
      nlinarith only [hsq, hz_le_mid, A.hz_pos]
    dsimp only [E_trap]
    have hdiv : 14 / A.z + (1 - δ) * (16 / A.z) = (14 + 16 * (1 - δ)) / A.z := by ring
    linarith only [hP0, h1, h2, h3, hdiv]
  rcases packSquare_of_trapezoid hb_ge6 hbk hδ0 hδ1 (by dsimp only [χ_min]; have := A.hz_pos; positivity)
    hH_ge hTrap with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show (2 * (k : ℝ) - (b : ℝ) - δ) * A.s + 4 * E_trap ≤ _
  -- Assemble the final symbolic bound in `k^(3/5) * δ^(2/5)` and `k^(3/5) * δ^(3/5)`
  have hM_eq : (k : ℝ) * Q = (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by
    dsimp only [Q]
    have hk1 : (k : ℝ) * (k : ℝ) ^ (-(2 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [mul_rpow_self hk_pos]; norm_num
    rw [← mul_assoc, hk1]
  have hband : (2 * (k : ℝ) - (b : ℝ) - δ) * A.s ≤ (75776 / 10000 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
    have h1 : (2 * (k : ℝ) - (b : ℝ) - δ) * A.s ≤ 2 * (k : ℝ) * A.s := by nlinarith only [A.hs_pos, Nat.cast_nonneg (α := ℝ) b, hδ0]
    have h2 : 2 * (k : ℝ) * A.s ≤ 2 * (k : ℝ) * ((37888 / 10000 : ℝ) * Q) :=
      mul_le_mul_of_nonneg_left hs_le_Q (by positivity)
    rw [show 2 * (k : ℝ) * ((37888 / 10000 : ℝ) * Q) = (75776 / 10000 : ℝ) * ((k : ℝ) * Q) by ring, hM_eq] at h2
    linarith only [h1, h2]
  have hlin : 4 * ((63 / 10 : ℝ) * Real.sqrt A.z * (b : ℝ)) ≤
      (688 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
    have hsqz : Real.sqrt A.z ≤ (19466 / 10000 : ℝ) * Real.sqrt Q := by
      have h1 : Real.sqrt A.z ≤ Real.sqrt ((37890 / 10000 : ℝ) * Q) := Real.sqrt_le_sqrt hz_le_Q
      rw [Real.sqrt_mul (by norm_num)] at h1
      have hc : Real.sqrt (37890 / 10000 : ℝ) ≤ 19466 / 10000 := by
        calc Real.sqrt (37890 / 10000 : ℝ) ≤ Real.sqrt ((19466 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 19466 / 10000 := Real.sqrt_sq (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
    have hsqQ_b0 : Real.sqrt Q * b0 = (14 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
      have hsqQ : Real.sqrt Q = (k : ℝ) ^ (-(1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) := by
        rw [Real.sqrt_eq_rpow]; dsimp only [Q]
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hδ0.le]; norm_num
      rw [hsqQ]; dsimp only [b0]
      have hk1 : (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((4 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) = δ ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ (-(1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) * ((14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5))
          = (14 / 100 : ℝ) * (((k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((4 : ℝ) / 5)) * (δ ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5))) := by ring
        _ = (14 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by rw [hk1, hδ1']
    have hmul : Real.sqrt A.z * (b : ℝ) ≤ (19466 / 10000 : ℝ) * (Real.sqrt Q * b0) := by
      calc Real.sqrt A.z * (b : ℝ) ≤ ((19466 / 10000 : ℝ) * Real.sqrt Q) * b0 :=
            mul_le_mul hsqz hb_le (Nat.cast_nonneg _) (by positivity)
        _ = (19466 / 10000 : ℝ) * (Real.sqrt Q * b0) := by ring
    rw [hsqQ_b0] at hmul
    nlinarith only [hmul, show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) by positivity]
  have hov : 4 * ((14 + 16 * (1 - δ)) / A.z) ≤
      ((505 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - δ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
    have hinv : 1 / A.z ≤ (1 / (37796 / 10000 : ℝ)) * (1 / Q) := by
      rw [show (1 / (37796 / 10000 : ℝ)) * (1 / Q) = 1 / ((37796 / 10000 : ℝ) * Q) by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hz_ge_Q
    have hinv2 : 1 / A.z ≤ (1 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ))) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) :=
      hinv.trans (by
        rw [show 1 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) =
          (1 / (37796 / 10000 : ℝ)) * ((1 / (294 / 10 : ℝ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) by ring]
        exact mul_le_mul_of_nonneg_left hQinv_bd (by norm_num))
    have hcoeff_nn : 0 ≤ 4 * (14 + 16 * (1 - δ)) := by linarith only [hδ1]
    have hmul := mul_le_mul_of_nonneg_left hinv2 hcoeff_nn
    have hpos35 : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by positivity
    have h1md : 0 ≤ (1 - δ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := mul_nonneg (by linarith only [hδ1]) hpos35
    have hc1 : 56 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) ≤ 505 / 1000 := by norm_num
    have hc2 : 64 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) ≤ 58 / 100 := by norm_num
    have heq : 4 * (14 + 16 * (1 - δ)) * (1 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) *
        ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) =
        (56 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ))) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) +
        (64 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ))) * ((1 - δ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) := by ring
    have hrhs : 4 * (14 + 16 * (1 - δ)) * (1 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) *
        ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) ≤
        ((505 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - δ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
      rw [heq]; nlinarith only [hc1, hc2, hpos35, h1md]
    have hmul' : 4 * ((14 + 16 * (1 - δ)) / A.z) ≤
        4 * (14 + 16 * (1 - δ)) * (1 / ((37796 / 10000 : ℝ) * (294 / 10 : ℝ)) *
          ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) := by
      rw [show 4 * ((14 + 16 * (1 - δ)) / A.z) = 4 * (14 + 16 * (1 - δ)) * (1 / A.z) by ring]
      exact hmul
    exact hmul'.trans hrhs
  have hsliv_zb : 4 * ((1 - δ) * (A.z * (b : ℝ))) ≤
      (8 / 100 : ℝ) * (1 - δ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
    have hQb0 : Q * b0 = (14 / 100 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
      dsimp only [Q, b0]
      have hk1 : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((4 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((2 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) = δ ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) * ((14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5))
          = (14 / 100 : ℝ) * (((k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ ((4 : ℝ) / 5)) * (δ ^ ((2 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5))) := by ring
        _ = (14 / 100 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by rw [hk1, hδ1']
    have hk25 : (k : ℝ) ^ ((2 : ℝ) / 5) ≤ (1 / (294 / 10 : ℝ)) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hk15 : (294 / 10 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 5) :=
        hK_15_ge.trans (Real.rpow_le_rpow hK_pos.le hk_ge (by norm_num))
      have heq : (k : ℝ) ^ ((2 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hk15 (by positivity : 0 ≤ (k : ℝ) ^ ((2 : ℝ) / 5))
      linarith only [h1, heq]
    have hAzb : A.z * (b : ℝ) ≤ (2 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
      calc A.z * (b : ℝ) ≤ ((37890 / 10000 : ℝ) * Q) * b0 := mul_le_mul hz_le_Q hb_le (Nat.cast_nonneg _) (by positivity)
        _ = (37890 / 10000 : ℝ) * (Q * b0) := by ring
        _ = (37890 / 10000 : ℝ) * ((14 / 100 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) := by rw [hQb0]
        _ ≤ (37890 / 10000 : ℝ) * ((14 / 100 : ℝ) * (((1 / (294 / 10 : ℝ)) * (k : ℝ) ^ ((3 : ℝ) / 5)) * δ ^ ((3 : ℝ) / 5))) := by
            gcongr
        _ ≤ (2 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
            have : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by positivity
            linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hAzb (by linarith only [hδ1] : 0 ≤ 4 * (1 - δ))
    linarith only [hmul, show 4 * (1 - δ) * (A.z * (b : ℝ)) = 4 * ((1 - δ) * (A.z * (b : ℝ))) by ring,
      show 4 * (1 - δ) * ((2 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5))) =
        (8 / 100 : ℝ) * (1 - δ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) by ring]
  have hfix : (12 : ℝ) ≤ (5 / 1000 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by
    have hkd35 : (294 / 10 : ℝ) ^ 3 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ (by norm_num) (hK_15_ge.trans hkd_15) 3
      have h2 : ((k : ℝ) ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)) ^ 3 = (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
      linarith only [h1, h2]
    linarith only [hkd35]
  have hpos25 : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by positivity
  have hpos35 : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by positivity
  dsimp only [E_trap]
  linarith only [hband, hlin, hov, hsliv_zb, hfix, hpos25, hpos35,
    show (1446 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) =
      (1446 / 100 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) by ring,
    show ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) =
      ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) by ring]

/-! ## Section 3: All-Real `O(x^{3/5})` Upper Bound with Constant `15` -/

/-- Parameterized Bernoulli band lemma (`b = ⌊(4/5) * k^(2/3) * δ^(1/3)⌋`) for
`lo ≤ k * δ^5 ≤ hi`, yielding an explicit coefficient times `k^(3/5)`. -/
private theorem bernoulli_three_fifths_band {k : ℕ} (hk : 154 ≤ k) {δ lo hi : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo_pos : 0 < lo) (_hhi_pos : 0 < hi)
    (hlo_le : lo ≤ (k : ℝ) * δ ^ (5 : ℕ)) (hhi_le : (k : ℝ) * δ ^ (5 : ℕ) ≤ hi)
    {b0_min D_fac su_min t_max c_s c_z hi15 lo415 : ℝ}
    (hb0m_pos : 15 ≤ b0_min)
    (hb0_ge : b0_min ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))
    (hD_pos : 0 < D_fac) (hD_le : D_fac ≤ 2 - 3 / b0_min)
    (hsu_pos : 0 < su_min) (hsu_le : su_min ^ 2 ≤ D_fac * (4 / 5 : ℝ) * lo ^ ((2 : ℝ) / 3))
    (hcs_ge : 2 * (1 + 1 / su_min + 1 / (2 * su_min ^ 2)) / Real.sqrt (D_fac * (4 / 5 : ℝ)) ≤ c_s)
    (htmax_lt : t_max < 1) (_htmax_nn : 0 ≤ t_max)
    (ht_bd : (1 / 2 : ℝ) * c_s * lo ^ (-(1 : ℝ) / 3) ≤ t_max)
    (hcz_ge : c_s / (1 - t_max ^ 2) ≤ c_z)
    (hz_lt1 : c_z * lo ^ (-(1 : ℝ) / 3) < 1)
    (hhi15 : hi ^ ((1 : ℝ) / 15) ≤ hi15)
    (hlo415 : lo ^ (-(4 : ℝ) / 15) ≤ lo415) :
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤
        ((2 * c_s + 8 / 5) * hi15 + (32 / 100 + (32 / 5) * c_z) * lo415 + 12 / lo ^ ((3 : ℝ) / 5)) *
          (k : ℝ) ^ ((3 : ℝ) / 5) := by
  have hk_ge154 : (154 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge154]
  have hk_ge_lo : lo ≤ (k : ℝ) := by
    have hδ5 : δ ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    nlinarith only [hlo_le, mul_le_mul_of_nonneg_left hδ5 hk_pos.le]
  let b0 : ℝ := (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hb0_ge' : b0_min ≤ b0 := hb0_ge
  have hb0_pos : 0 < b0 := by linarith only [hb0m_pos, hb0_ge']
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le hb0_pos.le
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge', hb0m_pos]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb0_le : b0 ≤ (k : ℝ) / 2 := by
      have hk13 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) :=
        le_rpow_div_of_pow_le 1 3 (by norm_num) hk_pos.le (by norm_num) (by linarith only [hk_ge154])
      have hδ13 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have hmul : (k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      dsimp only [b0]
      have h1 : (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) := by
        nlinarith only [mul_le_mul_of_nonneg_left hδ13 (by positivity : 0 ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3))]
      nlinarith only [h1, hk13, hmul, show 0 ≤ (k : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hb2 : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le]
    have hb2N : 2 * b ≤ k := by exact_mod_cast hb2
    omega
  -- Weierstrass angle bounds
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  let u : ℝ := δ * D
  let R : ℝ := Real.sqrt (1 + u)
  let t : ℝ := (1 + R) / D
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  have hD_pos : 0 < D := htb.1.1
  have hu_pos : 0 < u := htb.1.2.1
  have hD_ge : D_fac * b0 ≤ D := by
    have h1 : (2 - 3 / b0_min) * b0 ≤ 2 * b0 - 3 := by
      have h3 : 3 ≤ 3 / b0_min * b0 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hb0m_pos])]
        linarith only [hb0_ge']
      linarith only [h3]
    have h2 : D_fac * b0 ≤ (2 - 3 / b0_min) * b0 := mul_le_mul_of_nonneg_right hD_le hb0_pos.le
    dsimp only [D]; linarith only [h1, h2, hb_gt, hδ1]
  have hkd_ge_lo : lo ^ ((2 : ℝ) / 3) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3) := by
    have h1 : lo ≤ (k : ℝ) * δ ^ (2 : ℕ) := by
      have hδ3 : δ ^ (3 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      have hpow : (k : ℝ) * δ ^ (5 : ℕ) = ((k : ℝ) * δ ^ (2 : ℕ)) * δ ^ (3 : ℕ) := by ring
      have h2 := mul_le_mul_of_nonneg_left hδ3 (by positivity : 0 ≤ (k : ℝ) * δ ^ (2 : ℕ))
      linarith only [hlo_le, hpow, h2]
    have h2 := Real.rpow_le_rpow hlo_pos.le h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow hk_pos.le (pow_nonneg hδ0.le 2), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le] at h2
    have hexp : ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 := by norm_num
    rwa [hexp] at h2
  have hu_ge : su_min ^ 2 ≤ u := by
    have hdb0 : δ * b0 = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) := by
      dsimp only [b0]
      have h1 : δ * δ ^ ((1 : ℝ) / 3) = δ ^ ((4 : ℝ) / 3) := by rw [mul_rpow_self hδ0]; norm_num
      calc δ * ((4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))
          = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * (δ * δ ^ ((1 : ℝ) / 3))) := by ring
        _ = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) := by rw [h1]
    dsimp only [u]
    calc su_min ^ 2 ≤ D_fac * (4 / 5 : ℝ) * lo ^ ((2 : ℝ) / 3) := hsu_le
      _ ≤ D_fac * (δ * b0) := by
          rw [hdb0]
          have := mul_le_mul_of_nonneg_left hkd_ge_lo (by positivity : 0 ≤ D_fac * (4 / 5 : ℝ))
          linarith only [this, show D_fac * ((4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3))) =
            D_fac * (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) by ring]
      _ = δ * (D_fac * b0) := by ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
  have hsu_ge : su_min ≤ Real.sqrt u := by
    calc su_min = Real.sqrt (su_min ^ 2) := (Real.sqrt_sq hsu_pos.le).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu_ge
  have hsu_pos' : 0 < Real.sqrt u := lt_of_lt_of_le hsu_pos hsu_ge
  let Q : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hQ_le_lo : Q ≤ lo ^ (-(1 : ℝ) / 3) := by
    have hk_inv : (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ lo ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hlo_pos hk_ge_lo (by norm_num)
    have hδ13 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
    dsimp only [Q]
    calc (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ lo ^ (-(1 : ℝ) / 3) * 1 :=
          mul_le_mul hk_inv hδ13 (by positivity) (by positivity)
      _ = lo ^ (-(1 : ℝ) / 3) := mul_one _
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0_eq : δ / b0 = (5 / 4 : ℝ) * Q ^ 2 := by
    dsimp only [b0]; rw [hQ2]
    have hk_inv : (k : ℝ) ^ (-(2 : ℝ) / 3) = 1 / (k : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hδ_div : δ / δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by rw [div_rpow_self hδ0]; norm_num
    rw [hk_inv, ← hδ_div]; ring
  have hsq_uD : Real.sqrt u / D ≤ (1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q := by
    have hsq_eq : (Real.sqrt u / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt hu_pos.le]; dsimp only [u]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / (D_fac * b0) := div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / (D_fac * b0) = (1 / D_fac) * (δ / b0) := by ring
      have h3 : ((1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q) ^ 2 = (1 / (D_fac * (4 / 5 : ℝ))) * Q ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [h3]; rw [h2, hδ_b0_eq] at h1
      linarith only [h1, show (1 / D_fac) * ((5 / 4 : ℝ) * Q ^ 2) = (1 / (D_fac * (4 / 5 : ℝ))) * Q ^ 2 by ring]
    calc Real.sqrt u / D = Real.sqrt ((Real.sqrt u / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q := Real.sqrt_sq (by positivity)
  have ht_le_Q : t ≤ ((1 / 2 : ℝ) * c_s) * Q := by
    have hR : 1 + R ≤ (1 + 1 / su_min + 1 / (2 * su_min ^ 2)) * Real.sqrt u := by
      have h1 : 1 / Real.sqrt u ≤ 1 / su_min := div_le_div_of_nonneg_left zero_le_one hsu_pos hsu_ge
      have h2 : 1 / (2 * u) ≤ 1 / (2 * su_min ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hu_ge])
      have hmul1 : (1 / Real.sqrt u) * Real.sqrt u = 1 := one_div_mul_cancel hsu_pos'.ne'
      have hmul2 : (1 / (2 * u)) * Real.sqrt u = 1 / (2 * Real.sqrt u) := by
        have hsq := Real.sq_sqrt hu_pos.le
        field_simp [hu_pos.ne', hsu_pos'.ne']; linarith only [hsq]
      have h3 : (1 + 1 / Real.sqrt u + 1 / (2 * u)) * Real.sqrt u =
          Real.sqrt u + 1 + 1 / (2 * Real.sqrt u) := by
        calc (1 + 1 / Real.sqrt u + 1 / (2 * u)) * Real.sqrt u
            = Real.sqrt u + (1 / Real.sqrt u) * Real.sqrt u + (1 / (2 * u)) * Real.sqrt u := by ring
          _ = Real.sqrt u + 1 + 1 / (2 * Real.sqrt u) := by rw [hmul1, hmul2]
      have h4 := mul_le_mul_of_nonneg_right (by linarith only [h1, h2] : 1 + 1 / Real.sqrt u + 1 / (2 * u) ≤
        1 + 1 / su_min + 1 / (2 * su_min ^ 2)) hsu_pos'.le
      linarith only [htb.2.1.2, h3, h4]
    have hcs_half : (1 + 1 / su_min + 1 / (2 * su_min ^ 2)) / Real.sqrt (D_fac * (4 / 5 : ℝ)) ≤ (1 / 2 : ℝ) * c_s := by
      have h' := hcs_ge; rw [mul_div_assoc] at h'; linarith only [h']
    calc t = (1 + R) / D := rfl
      _ ≤ ((1 + 1 / su_min + 1 / (2 * su_min ^ 2)) * Real.sqrt u) / D := div_le_div_of_nonneg_right hR hD_pos.le
      _ = (1 + 1 / su_min + 1 / (2 * su_min ^ 2)) * (Real.sqrt u / D) := by ring
      _ ≤ (1 + 1 / su_min + 1 / (2 * su_min ^ 2)) * ((1 / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q) :=
          mul_le_mul_of_nonneg_left hsq_uD (by positivity)
      _ = ((1 + 1 / su_min + 1 / (2 * su_min ^ 2)) / Real.sqrt (D_fac * (4 / 5 : ℝ))) * Q := by ring
      _ ≤ ((1 / 2 : ℝ) * c_s) * Q := mul_le_mul_of_nonneg_right hcs_half hQ_pos.le
  have hcs_pos : 0 < c_s := lt_of_lt_of_le (by positivity) hcs_ge
  have hs_le_Q : A.s ≤ c_s * Q := by linarith only [htb.2.2.1.1, ht_le_Q]
  have ht_le_max : t ≤ t_max :=
    ht_le_Q.trans ((mul_le_mul_of_nonneg_left hQ_le_lo (by positivity)).trans ht_bd)
  have h1mt2_pos : 0 < 1 - t_max ^ 2 := by nlinarith only [htmax_lt, htb.1.2.2.1, ht_le_max]
  have hz_le_Q : A.z ≤ c_z * Q := by
    rw [htb.2.2.1.2.1]
    have hden : 1 - t_max ^ 2 ≤ 1 - t ^ 2 := by nlinarith only [htb.1.2.2.1, ht_le_max]
    calc 2 * t / (1 - t ^ 2) ≤ (c_s * Q) / (1 - t_max ^ 2) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_Q]) h1mt2_pos hden
      _ = (c_s / (1 - t_max ^ 2)) * Q := by ring
      _ ≤ c_z * Q := mul_le_mul_of_nonneg_right hcz_ge hQ_pos.le
  have hcz_pos : 0 < c_z := lt_of_lt_of_le (div_pos hcs_pos h1mt2_pos) hcz_ge
  have hz_lt1' : A.z < 1 :=
    lt_of_le_of_lt (hz_le_Q.trans (mul_le_mul_of_nonneg_left hQ_le_lo hcz_pos.le)) hz_lt1
  have hH_ge : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      linarith only [this]
    nlinarith only [hz_lt1', A.hz_pos, hb_half, hδ0]
  rcases packSquare_bernoulli_sliver hb_ge6 hbk hδ0 hδ1 hz_lt1' hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤ _
  -- Bound each term in terms of `k^(3/5)`
  have hmain_scale : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have heq : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
        ((k : ℝ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [Real.mul_rpow hk_pos.le (pow_nonneg hδ0.le 5), ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]
      have h1 : (k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 15) = (1 : ℝ) / 3 := by norm_num
      rw [h2]
      calc (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
          = ((k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5)) * δ ^ ((1 : ℝ) / 3) := by rw [h1]
        _ = (k : ℝ) ^ ((1 : ℝ) / 15) * δ ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
    rw [heq]
    have hhi' : ((k : ℝ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 15) ≤ hi15 :=
      (Real.rpow_le_rpow (by positivity) hhi_le (by norm_num)).trans hhi15
    exact mul_le_mul_of_nonneg_right hhi' (by positivity)
  have hband : 2 * (k : ℝ) * A.s ≤ 2 * c_s * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hkQ : (k : ℝ) * Q = (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [Q]
      have hk1 : (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_rpow_self hk_pos]; norm_num
      rw [← mul_assoc, hk1]
    calc 2 * (k : ℝ) * A.s ≤ 2 * (k : ℝ) * (c_s * Q) := mul_le_mul_of_nonneg_left hs_le_Q (by positivity)
      _ = 2 * c_s * ((k : ℝ) * Q) := by ring
      _ ≤ 2 * c_s * (hi15 * (k : ℝ) ^ ((3 : ℝ) / 5)) := by rw [hkQ]; exact mul_le_mul_of_nonneg_left hmain_scale (by positivity)
      _ = 2 * c_s * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have h2b : 2 * (b : ℝ) ≤ (8 / 5 : ℝ) * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    calc 2 * (b : ℝ) ≤ 2 * b0 := by linarith only [hb_le]
      _ = (8 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) := by dsimp only [b0]; ring
      _ ≤ (8 / 5 : ℝ) * (hi15 * (k : ℝ) ^ ((3 : ℝ) / 5)) := mul_le_mul_of_nonneg_left hmain_scale (by norm_num)
      _ = (8 / 5 : ℝ) * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have hinvz : 1 / (2 * A.z) ≤ (32 / 100 : ℝ) * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hz_lo : Real.sqrt (5 / 2 : ℝ) * Q ≤ A.z := by
      have hbd : (Real.sqrt (5 / 2 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have h1 : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
        have h2 : 2 * δ / b0 = 2 * (δ / b0) := by ring
        rw [h2, hδ_b0_eq] at h1; linarith only [h1]
      calc Real.sqrt (5 / 2 : ℝ) * Q = Real.sqrt ((Real.sqrt (5 / 2 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
        _ ≤ A.z := htb.2.2.2.2
    have h4sq : 1 / (2 * Real.sqrt (5 / 2 : ℝ)) ≤ 32 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (1 : ℝ) ^ 2 ≤ ((32 / 100 : ℝ) * (2 * Real.sqrt (5 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg (5 / 2 : ℝ)]
    have hQinv : 1 / Q ≤ lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have heq : 1 / Q = ((k : ℝ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 15) * (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
        dsimp only [Q]
        rw [Real.mul_rpow hk_pos.le (pow_nonneg hδ0.le 5), ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]
        have h1 : ((5 : ℕ) : ℝ) * (-(1 : ℝ) / 15) = -(1 : ℝ) / 3 := by norm_num
        have h2 : (k : ℝ) ^ (-(1 : ℝ) / 15) * (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
        have h3 : 1 / ((k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) = (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ (-(1 : ℝ) / 3) := by
          rw [one_div, mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg hδ0.le]
          have : -(-(1 : ℝ) / 3) = (1 : ℝ) / 3 := by ring
          rw [this, neg_div]
        rw [h1, h3]
        calc (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ (-(1 : ℝ) / 3)
            = ((k : ℝ) ^ (-(1 : ℝ) / 15) * (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5)) * δ ^ (-(1 : ℝ) / 3) := by rw [h2]
          _ = (k : ℝ) ^ (-(1 : ℝ) / 15) * δ ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ (-(1 : ℝ) / 5) * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
      rw [heq]
      have h1 : ((k : ℝ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 15) ≤ lo ^ (-(1 : ℝ) / 15) :=
        Real.rpow_le_rpow_of_nonpos hlo_pos hlo_le (by norm_num)
      have h2 : (k : ℝ) ^ (-(1 : ℝ) / 5) ≤ lo ^ (-(1 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_nonpos hlo_pos hk_ge_lo (by norm_num)
      have h3 : lo ^ (-(1 : ℝ) / 15) * lo ^ (-(1 : ℝ) / 5) = lo ^ (-(4 : ℝ) / 15) := by
        rw [← Real.rpow_add hlo_pos]; norm_num
      have hprod : ((k : ℝ) * δ ^ (5 : ℕ)) ^ (-(1 : ℝ) / 15) * (k : ℝ) ^ (-(1 : ℝ) / 5) ≤ lo415 :=
        (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by rw [h3]; exact hlo415)
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    calc 1 / (2 * A.z) ≤ 1 / (2 * (Real.sqrt (5 / 2 : ℝ) * Q)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hz_lo])
      _ = (1 / (2 * Real.sqrt (5 / 2 : ℝ))) * (1 / Q) := by ring
      _ ≤ (32 / 100 : ℝ) * (lo415 * (k : ℝ) ^ ((3 : ℝ) / 5)) := mul_le_mul h4sq hQinv (by positivity) (by norm_num)
      _ = (32 / 100 : ℝ) * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have hzb : 8 * A.z * (b : ℝ) ≤ (32 / 5 : ℝ) * c_z * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hQb0 : Q * b0 = (4 / 5 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by
      dsimp only [Q, b0]
      have hk1 : (k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) * ((4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))
          = (4 / 5 : ℝ) * (((k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)) * (δ ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))) := by ring
        _ = (4 / 5 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by rw [hk1, hδ1']
    have hk13 : (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) ≤ lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hδ23 : δ ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have hk415 : (k : ℝ) ^ (-(4 : ℝ) / 15) ≤ lo415 :=
        (Real.rpow_le_rpow_of_nonpos hlo_pos hk_ge_lo (by norm_num)).trans hlo415
      have heq : (k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) ^ (-(4 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) * 1 :=
            mul_le_mul_of_nonneg_left hδ23 (by positivity)
        _ = (k : ℝ) ^ (-(4 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by rw [mul_one, heq]
        _ ≤ lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := mul_le_mul_of_nonneg_right hk415 (by positivity)
    calc 8 * A.z * (b : ℝ) ≤ 8 * (c_z * Q) * b0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_le_Q (by norm_num)) hb_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * c_z * (Q * b0) := by ring
      _ = (32 / 5 : ℝ) * c_z * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by rw [hQb0]; ring
      _ ≤ (32 / 5 : ℝ) * c_z * (lo415 * (k : ℝ) ^ ((3 : ℝ) / 5)) := mul_le_mul_of_nonneg_left hk13 (by positivity)
      _ = (32 / 5 : ℝ) * c_z * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have h12 : (12 : ℝ) ≤ (12 / lo ^ ((3 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hk35 : lo ^ ((3 : ℝ) / 5) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow hlo_pos.le hk_ge_lo (by norm_num)
    calc (12 : ℝ) = (12 / lo ^ ((3 : ℝ) / 5)) * lo ^ ((3 : ℝ) / 5) := by
          field_simp [show lo ^ ((3 : ℝ) / 5) ≠ 0 by positivity]
      _ ≤ (12 / lo ^ ((3 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hk35 (by positivity)
  linarith only [hband, h2b, hinvz, hzb, h12,
    show ((2 * c_s + 8 / 5) * hi15 + (32 / 100 + 32 / 5 * c_z) * lo415 + 12 / lo ^ ((3 : ℝ) / 5)) *
        (k : ℝ) ^ ((3 : ℝ) / 5) =
      2 * c_s * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) + (8 / 5 : ℝ) * hi15 * (k : ℝ) ^ ((3 : ℝ) / 5) +
      (32 / 100 : ℝ) * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) + (32 / 5 : ℝ) * c_z * lo415 * (k : ℝ) ^ ((3 : ℝ) / 5) +
      (12 / lo ^ ((3 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 5) by ring]

/-- Small-shortfall Bernoulli branch (`k ≥ 154`, `δ ≤ 4 * k^(-1/2)`): `b = ⌊√k⌋` gives
waste `≤ 11 * k^(3/5)`. -/
private theorem three_fifths_small_delta {k : ℕ} (hk : 154 ≤ k) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ_le : δ ≤ 4 * (k : ℝ) ^ (-(1 : ℝ) / 2)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 11 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
  have hk_ge154 : (154 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge154]
  have hsk_ge : (124 / 10 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    calc (124 / 10 : ℝ) = Real.sqrt ((124 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith only [hk_ge154])
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := by linarith only [hsk_ge]
  have hsk_eq : (k : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (k : ℝ) := by
    rw [neg_div, Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  let b : ℕ := Nat.floor (Real.sqrt (k : ℝ))
  have hb_le : (b : ℝ) ≤ Real.sqrt (k : ℝ) := Nat.floor_le hsk_pos.le
  have hb_gt : Real.sqrt (k : ℝ) - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one (Real.sqrt (k : ℝ))]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hsk_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 2 := by nlinarith only [Real.sq_sqrt hk_pos.le, hsk_ge]
      linarith only [hb_le, this]
    have hb2 : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_half]
    have hb2N : 2 * b ≤ k := by exact_mod_cast hb2
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  let u : ℝ := δ * D
  let R : ℝ := Real.sqrt (1 + u)
  let t : ℝ := (1 + R) / D
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  have hD_pos : 0 < D := htb.1.1
  have hD_ge : (175 / 100 : ℝ) * Real.sqrt (k : ℝ) ≤ D := by dsimp only [D]; linarith only [hb_gt, hsk_ge, hδ1]
  have hu_le : u ≤ 8 := by
    have hD_le : D ≤ 2 * Real.sqrt (k : ℝ) := by dsimp only [D]; linarith only [hb_le, hδ0]
    have hδ_le' : δ ≤ 4 / Real.sqrt (k : ℝ) := by
      rw [hsk_eq] at hδ_le; linarith only [hδ_le, show 4 * (1 / Real.sqrt (k : ℝ)) = 4 / Real.sqrt (k : ℝ) by ring]
    dsimp only [u]
    calc δ * D ≤ (4 / Real.sqrt (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) :=
          mul_le_mul hδ_le' hD_le hD_pos.le (by positivity)
      _ = 8 := by field_simp [hsk_pos.ne']; ring
  have hR_le : R ≤ 3 := by
    dsimp only [R]
    calc Real.sqrt (1 + u) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith only [hu_le])
      _ = 3 := Real.sqrt_sq (by norm_num)
  have ht_le : t ≤ (4 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ) := by
    calc t = (1 + R) / D := rfl
      _ ≤ 4 / ((175 / 100 : ℝ) * Real.sqrt (k : ℝ)) := div_le_div₀ (by norm_num) (by linarith only [hR_le]) (by positivity) hD_ge
      _ = (4 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ) := by ring
  have ht_le_c : t ≤ 19 / 100 := by
    calc t ≤ (4 / (175 / 100 : ℝ)) / (124 / 10 : ℝ) :=
          ht_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsk_ge)
      _ ≤ 19 / 100 := by norm_num
  have hs_le : A.s ≤ (46 / 10 : ℝ) / Real.sqrt (k : ℝ) := by
    have h1 := htb.2.2.1.1.trans (mul_le_mul_of_nonneg_left ht_le (by norm_num))
    have h2 : 2 * ((4 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ)) ≤ (46 / 10 : ℝ) / Real.sqrt (k : ℝ) := by
      rw [show 2 * ((4 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ)) = (8 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hsk_pos.le
    exact h1.trans h2
  have hz_le : A.z ≤ (48 / 10 : ℝ) / Real.sqrt (k : ℝ) := by
    rw [htb.2.2.1.2.1]
    have hden : (96 / 100 : ℝ) ≤ 1 - t ^ 2 := by nlinarith only [htb.1.2.2.1, ht_le_c]
    calc 2 * t / (1 - t ^ 2) ≤ (2 * ((4 / (175 / 100 : ℝ)) / Real.sqrt (k : ℝ))) / (96 / 100 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht_le (by norm_num)) (by norm_num) hden
      _ = (8 / ((175 / 100 : ℝ) * (96 / 100 : ℝ))) / Real.sqrt (k : ℝ) := by ring
      _ ≤ (48 / 10 : ℝ) / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsk_pos.le
  have hz_lt1 : A.z < 1 := by
    calc A.z ≤ (48 / 10 : ℝ) / (124 / 10 : ℝ) :=
          hz_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsk_ge)
      _ < 1 := by norm_num
  have hH_ge : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      linarith only [this]
    nlinarith only [hz_lt1, A.hz_pos, hb_half, hδ0]
  rcases packSquare_bernoulli_sliver hb_ge6 hbk hδ0 hδ1 hz_lt1 hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤ _
  have hband : 2 * (k : ℝ) * A.s ≤ (92 / 10 : ℝ) * Real.sqrt (k : ℝ) := by
    have hk_sq : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
      field_simp [hsk_pos.ne']; exact (Real.sq_sqrt hk_pos.le).symm
    calc 2 * (k : ℝ) * A.s ≤ 2 * (k : ℝ) * ((46 / 10 : ℝ) / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = (92 / 10 : ℝ) * ((k : ℝ) / Real.sqrt (k : ℝ)) := by ring
      _ = (92 / 10 : ℝ) * Real.sqrt (k : ℝ) := by rw [hk_sq]
  have hinvz : 1 / (2 * A.z) ≤ (1 / 4 : ℝ) * Real.sqrt (k : ℝ) := by
    have hz_ge : 2 / Real.sqrt (k : ℝ) ≤ A.z :=
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < b)) hb_le).trans htb.2.2.2.1
    calc 1 / (2 * A.z) ≤ 1 / (2 * (2 / Real.sqrt (k : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hz_ge])
      _ = (1 / 4 : ℝ) * Real.sqrt (k : ℝ) := by field_simp [hsk_pos.ne']; ring
  have hzb : 8 * A.z * (b : ℝ) ≤ 39 := by
    calc 8 * A.z * (b : ℝ) ≤ 8 * ((48 / 10 : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by norm_num)) hb_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (48 / 10 : ℝ) := by field_simp [hsk_pos.ne']
      _ ≤ 39 := by norm_num
  have hsk_le_k35 : Real.sqrt (k : ℝ) ≤ (61 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have h154 : (164 / 100 : ℝ) ≤ (154 : ℝ) ^ ((1 : ℝ) / 10) :=
      le_rpow_div_of_pow_le 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hk10 : (164 / 100 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) :=
      h154.trans (Real.rpow_le_rpow (by norm_num) hk_ge154 (by norm_num))
    have hmul : Real.sqrt (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 10) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk_pos]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hk10 hsk_pos.le, hmul, show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) by positivity]
  have h51_le : (51 : ℝ) ≤ (26 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hk35 : (20 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
      (le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (20 : ℝ) ^ 5 ≤ 154 ^ 3)).trans
        (Real.rpow_le_rpow (by norm_num) hk_ge154 (by norm_num))
    linarith only [hk35]
  linarith only [hband, hb_le, hinvz, hzb, hsk_le_k35, h51_le]

/-- Intermediate Bernoulli branch (`k ≥ 154`, `δ > 4 * k^(-1/2)`, `k * δ^5 ≤ 100`):
`b = ⌊(4/5) * k^(2/3) * δ^(1/3)⌋` gives waste `≤ 14 * k^(3/5)`. -/
private theorem three_fifths_mid_small {k : ℕ} (hk : 154 ≤ k) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ_gt : 4 * (k : ℝ) ^ (-(1 : ℝ) / 2) < δ)
    (hhi : (k : ℝ) * δ ^ (5 : ℕ) ≤ 100) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 14 * (k : ℝ) ^ ((3 : ℝ) / 5) := by
  have hk_ge154 : (154 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge154]
  have hkd2 : (16 : ℝ) ≤ (k : ℝ) * δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hδ_gt.le 2
    have h2 : (4 * (k : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = 16 / (k : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
      norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    rwa [mul_div_cancel₀ _ hk_pos.ne'] at h3
  let b0 : ℝ := (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hb0_pos : 0 < b0 := by dsimp only [b0]; positivity
  have hb0_ge : (157 / 10 : ℝ) ≤ b0 := by
    have hk_d_cube : (16 : ℝ) * (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ 2 * δ) ^ 2 := by
      have : ((k : ℝ) ^ 2 * δ) ^ 2 = ((k : ℝ) * δ ^ 2) * (k : ℝ) ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hkd2 (by positivity)
    have h157 : (157 / 10 : ℝ) ^ 6 ≤ (4 / 5 : ℝ) ^ 6 * (16 * (154 : ℝ) ^ 3) := by norm_num
    have hb0_6 : b0 ^ 6 = (4 / 5 : ℝ) ^ 6 * ((k : ℝ) ^ 2 * δ) ^ 2 := by
      dsimp only [b0]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num; ring
    have hle6 : (157 / 10 : ℝ) ^ 6 ≤ b0 ^ 6 := by
      rw [hb0_6]
      have h1 : (154 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk_ge154 3
      nlinarith only [h157, h1, hk_d_cube]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hb0_pos.le (by norm_num : 6 ≠ 0)
    linarith only [this, hle6]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le hb0_pos.le
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb0_le : b0 ≤ (k : ℝ) / 2 := by
      have hk13 : (2 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) :=
        le_rpow_div_of_pow_le 1 3 (by norm_num) hk_pos.le (by norm_num) (by linarith only [hk_ge154])
      have hδ13 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have hmul : (k : ℝ) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      dsimp only [b0]
      have h1 : (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) := by
        nlinarith only [mul_le_mul_of_nonneg_left hδ13 (by positivity : 0 ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3))]
      nlinarith only [h1, hk13, hmul, show 0 ≤ (k : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hb2 : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le]
    have hb2N : 2 * b ≤ k := by exact_mod_cast hb2
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  let u : ℝ := δ * D
  let R : ℝ := Real.sqrt (1 + u)
  let t : ℝ := (1 + R) / D
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  have hD_pos : 0 < D := htb.1.1
  have hu_pos : 0 < u := htb.1.2.1
  have hD_ge : (18 / 10 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ1]
  have hu_ge : (9 : ℝ) ≤ u := by
    have hkd_23 : (63 / 10 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hkd2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow hk_pos.le (sq_nonneg δ), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le] at h1
      have hc : (63 / 10 : ℝ) ≤ (16 : ℝ) ^ ((2 : ℝ) / 3) :=
        le_rpow_div_of_pow_le 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hexp : ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 := by norm_num
      rw [hexp] at h1; exact hc.trans h1
    have hdb0 : δ * b0 = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) := by
      dsimp only [b0]
      have h1 : δ * δ ^ ((1 : ℝ) / 3) = δ ^ ((4 : ℝ) / 3) := by rw [mul_rpow_self hδ0]; norm_num
      calc δ * ((4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))
          = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * (δ * δ ^ ((1 : ℝ) / 3))) := by ring
        _ = (4 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((4 : ℝ) / 3)) := by rw [h1]
    dsimp only [u]
    calc (9 : ℝ) ≤ (18 / 10 : ℝ) * ((4 / 5 : ℝ) * (63 / 10 : ℝ)) := by norm_num
      _ ≤ (18 / 10 : ℝ) * (δ * b0) := by rw [hdb0]; nlinarith only [hkd_23]
      _ = δ * ((18 / 10 : ℝ) * b0) := by ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
  have hsu_ge : (3 : ℝ) ≤ Real.sqrt u := by
    calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith only [hu_ge])
  have hsu_pos : 0 < Real.sqrt u := by linarith only [hsu_ge]
  let Q : ℝ := (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hQ_le_c : Q ≤ 19 / 100 := by
    have hk13 : (535 / 100 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) :=
      (le_rpow_div_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (535 / 100 : ℝ) ^ 3 ≤ 154 ^ 1)).trans
        (Real.rpow_le_rpow (by norm_num) hk_ge154 (by norm_num))
    have hδ13 : δ ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
    have hkinv : (k : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / (535 / 100 : ℝ) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk13
    dsimp only [Q]
    calc (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ (1 / (535 / 100 : ℝ)) * 1 :=
          mul_le_mul hkinv hδ13 (by positivity) (by norm_num)
      _ ≤ 19 / 100 := by norm_num
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0_eq : δ / b0 = (5 / 4 : ℝ) * Q ^ 2 := by
    dsimp only [b0]; rw [hQ2]
    have hk_inv : (k : ℝ) ^ (-(2 : ℝ) / 3) = 1 / (k : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hδ_div : δ / δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by rw [div_rpow_self hδ0]; norm_num
    rw [hk_inv, ← hδ_div]; ring
  have hsq_uD : Real.sqrt u / D ≤ (5 / 6 : ℝ) * Q := by
    have hsq_eq : (Real.sqrt u / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt hu_pos.le]; dsimp only [u]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((5 / 6 : ℝ) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / ((18 / 10 : ℝ) * b0) := div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / ((18 / 10 : ℝ) * b0) = (1 / (18 / 10 : ℝ)) * (δ / b0) := by ring
      rw [h2, hδ_b0_eq] at h1
      have hc : (1 / (18 / 10 : ℝ)) * (5 / 4 : ℝ) ≤ (5 / 6 : ℝ) ^ 2 := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc Real.sqrt u / D = Real.sqrt ((Real.sqrt u / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((5 / 6 : ℝ) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (5 / 6 : ℝ) * Q := Real.sqrt_sq (by positivity)
  have ht_le_Q : t ≤ (116 / 100 : ℝ) * Q := by
    have hR : 1 + R ≤ (25 / 18 : ℝ) * Real.sqrt u := by
      have h1 : 1 ≤ (1 / 3 : ℝ) * Real.sqrt u := by linarith only [hsu_ge]
      have h2 : 1 / (2 * Real.sqrt u) ≤ (1 / 18 : ℝ) * Real.sqrt u := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 18 : ℝ) * Real.sqrt u * (2 * Real.sqrt u) = (1 / 9 : ℝ) * Real.sqrt u ^ 2 := by ring
        rw [this, Real.sq_sqrt hu_pos.le]; linarith only [hu_ge]
      linarith only [htb.2.1.2, h1, h2, hsu_pos]
    calc t = (1 + R) / D := rfl
      _ ≤ ((25 / 18 : ℝ) * Real.sqrt u) / D := div_le_div_of_nonneg_right hR hD_pos.le
      _ = (25 / 18 : ℝ) * (Real.sqrt u / D) := by ring
      _ ≤ (25 / 18 : ℝ) * ((5 / 6 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (116 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hs_le_Q : A.s ≤ (232 / 100 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le_Q]
  have ht_le_c : t ≤ 23 / 100 := by nlinarith only [ht_le_Q, hQ_le_c]
  have hz_le_Q : A.z ≤ (246 / 100 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    have hden : (947 / 1000 : ℝ) ≤ 1 - t ^ 2 := by nlinarith only [htb.1.2.2.1, ht_le_c]
    calc 2 * t / (1 - t ^ 2) ≤ (2 * ((116 / 100 : ℝ) * Q)) / (947 / 1000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le_Q]) (by norm_num) hden
      _ ≤ (246 / 100 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hz_lt1 : A.z < 1 := by nlinarith only [hz_le_Q, hQ_le_c]
  have hH_ge : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      linarith only [this]
    nlinarith only [hz_lt1, A.hz_pos, hb_half, hδ0]
  rcases packSquare_bernoulli_sliver hb_ge6 hbk hδ0 hδ1 hz_lt1 hH_ge with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + 2 * (b : ℝ) + 1 / (2 * A.z) + 8 * A.z * (b : ℝ) + 12 ≤ _
  have h100_15 : (100 : ℝ) ^ ((1 : ℝ) / 15) ≤ 136 / 100 :=
    rpow_div_le_of_le_pow 1 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmain_scale : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) ≤ (136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have heq : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
        ((k : ℝ) * δ ^ (5 : ℕ)) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [Real.mul_rpow hk_pos.le (pow_nonneg hδ0.le 5), ← Real.rpow_natCast δ 5, ← Real.rpow_mul hδ0.le]
      have h1 : (k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 15) = (1 : ℝ) / 3 := by norm_num
      rw [h2]
      calc (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)
          = ((k : ℝ) ^ ((1 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5)) * δ ^ ((1 : ℝ) / 3) := by rw [h1]
        _ = (k : ℝ) ^ ((1 : ℝ) / 15) * δ ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) hhi (by norm_num)).trans h100_15) (by positivity)
  have hband : 2 * (k : ℝ) * A.s ≤ (464 / 100 : ℝ) * (136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hkQ : (k : ℝ) * Q = (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
      dsimp only [Q]
      have hk1 : (k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 3) = (k : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_rpow_self hk_pos]; norm_num
      rw [← mul_assoc, hk1]
    calc 2 * (k : ℝ) * A.s ≤ 2 * (k : ℝ) * ((232 / 100 : ℝ) * Q) := mul_le_mul_of_nonneg_left hs_le_Q (by positivity)
      _ = (464 / 100 : ℝ) * ((k : ℝ) * Q) := by ring
      _ ≤ (464 / 100 : ℝ) * ((136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by rw [hkQ]; gcongr
      _ = (464 / 100 : ℝ) * (136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have h2b : 2 * (b : ℝ) ≤ (8 / 5 : ℝ) * (136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    calc 2 * (b : ℝ) ≤ 2 * b0 := by linarith only [hb_le]
      _ = (8 / 5 : ℝ) * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) := by dsimp only [b0]; ring
      _ ≤ (8 / 5 : ℝ) * ((136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by gcongr
      _ = (8 / 5 : ℝ) * (136 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by ring
  have hinvz : 1 / (2 * A.z) ≤ (15 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hz_lo : Real.sqrt (5 / 2 : ℝ) * Q ≤ A.z := by
      have hbd : (Real.sqrt (5 / 2 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have h1 : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
        have h2 : 2 * δ / b0 = 2 * (δ / b0) := by ring
        rw [h2, hδ_b0_eq] at h1; linarith only [h1]
      calc Real.sqrt (5 / 2 : ℝ) * Q = Real.sqrt ((Real.sqrt (5 / 2 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
        _ ≤ A.z := htb.2.2.2.2
    have h4sq : 1 / (2 * Real.sqrt (5 / 2 : ℝ)) ≤ 32 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (1 : ℝ) ^ 2 ≤ ((32 / 100 : ℝ) * (2 * Real.sqrt (5 / 2 : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg (5 / 2 : ℝ)]
    have hQinv : 1 / Q ≤ (41 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hδm13 : δ ^ (-(1 : ℝ) / 3) ≤ (4 : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hδ_gt.le (by norm_num : (-(1 : ℝ) / 3) ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk_pos.le] at h1
        simpa [show (-(1 : ℝ) / 2) * (-(1 : ℝ) / 3) = (1 : ℝ) / 6 by norm_num] using h1
      have h4m13 : (4 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 64 / 100 :=
        rpow_neg_div_le_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hk10 : (k : ℝ) ^ (-(1 : ℝ) / 10) ≤ 61 / 100 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hk_ge154 (by norm_num)).trans
          (rpow_neg_div_le_of_pow_le 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      have h1Q : 1 / Q = (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ (-(1 : ℝ) / 3) := by
        dsimp only [Q]
        rw [one_div, mul_inv, ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg hδ0.le]
        have : -(-(1 : ℝ) / 3) = (1 : ℝ) / 3 := by ring
        rw [this, neg_div]
      rw [h1Q]
      calc (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ (-(1 : ℝ) / 3)
          ≤ (k : ℝ) ^ ((1 : ℝ) / 3) * ((64 / 100 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left (hδm13.trans (mul_le_mul_of_nonneg_right h4m13 (by positivity))) (by positivity)
        _ = (64 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 10) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by
            have h1 : (k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6) = (k : ℝ) ^ (-(1 : ℝ) / 10) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
              rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
            calc (k : ℝ) ^ ((1 : ℝ) / 3) * ((64 / 100 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 6))
                = (64 / 100 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((1 : ℝ) / 6)) := by ring
              _ = (64 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 10) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by rw [h1]
        _ ≤ (64 / 100 : ℝ) * ((61 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by gcongr
        _ ≤ (41 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by nlinarith only [show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) by positivity]
    calc 1 / (2 * A.z) ≤ 1 / (2 * (Real.sqrt (5 / 2 : ℝ) * Q)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hz_lo])
      _ = (1 / (2 * Real.sqrt (5 / 2 : ℝ))) * (1 / Q) := by ring
      _ ≤ (32 / 100 : ℝ) * ((41 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)) := mul_le_mul h4sq hQinv (by positivity) (by norm_num)
      _ ≤ (15 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by nlinarith only [show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) by positivity]
  have hzb : 8 * A.z * (b : ℝ) ≤ (42 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hQb0 : Q * b0 = (4 / 5 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by
      dsimp only [Q, b0]
      have hk1 : (k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hδ0]; norm_num
      calc (k : ℝ) ^ (-(1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) * ((4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))
          = (4 / 5 : ℝ) * (((k : ℝ) ^ (-(1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)) * (δ ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))) := by ring
        _ = (4 / 5 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by rw [hk1, hδ1']
    have hk415 : (k : ℝ) ^ (-(4 : ℝ) / 15) ≤ 262 / 1000 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hk_ge154 (by norm_num)).trans
        (rpow_neg_div_le_of_pow_le 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hk13 : (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) ≤ (262 / 1000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have hδ23 : δ ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have heq : (k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) ^ (-(4 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) ≤ (k : ℝ) ^ ((1 : ℝ) / 3) * 1 :=
            mul_le_mul_of_nonneg_left hδ23 (by positivity)
        _ = (k : ℝ) ^ (-(4 : ℝ) / 15) * (k : ℝ) ^ ((3 : ℝ) / 5) := by rw [mul_one, heq]
        _ ≤ (262 / 1000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := mul_le_mul_of_nonneg_right hk415 (by positivity)
    calc 8 * A.z * (b : ℝ) ≤ 8 * ((246 / 100 : ℝ) * Q) * b0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_le_Q (by norm_num)) hb_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (246 / 100 : ℝ) * (Q * b0) := by ring
      _ = 8 * (246 / 100 : ℝ) * (4 / 5 : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3)) := by rw [hQb0]; ring
      _ ≤ 8 * (246 / 100 : ℝ) * (4 / 5 : ℝ) * ((262 / 1000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5)) := by gcongr
      _ ≤ (42 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by nlinarith only [show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) by positivity]
  have h12 : (12 : ℝ) ≤ (6 / 10 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
    have hk35 : (20 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
      (le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num : (20 : ℝ) ^ 5 ≤ 154 ^ 3)).trans
        (Real.rpow_le_rpow (by norm_num) hk_ge154 (by norm_num))
    linarith only [hk35]
  have hk35_nn : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by positivity
  linarith only [hband, h2b, hinvz, hzb, h12, hk35_nn]

/-- Helper turning `lo ≤ k * δ^5` (`δ ∈ (0, 1)`) into `(4/5) * lo^(2/3) ≤ (4/5) * k^(2/3) * δ^(1/3)`. -/
private theorem b0_lower_of_kd5 {k : ℕ} {δ lo : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo_pos : 0 < lo) (hlo : lo ≤ (k : ℝ) * δ ^ (5 : ℕ)) :
    (4 / 5 : ℝ) * lo ^ ((2 : ℝ) / 3) ≤ (4 / 5 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < (k : ℝ) * δ ^ (5 : ℕ) := lt_of_lt_of_le hlo_pos hlo
    by_contra hle; push Not at hle
    have : (k : ℝ) * δ ^ (5 : ℕ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith only [this, ‹0 < (k : ℝ) * δ ^ (5 : ℕ)›]
  have hk_ge_lo : lo ≤ (k : ℝ) := by
    have hδ5 : δ ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    nlinarith only [hlo, mul_le_mul_of_nonneg_left hδ5 hk_pos.le]
  have h1 : lo ^ 2 ≤ (k : ℝ) ^ 2 * δ := by
    have hδ4 : δ ^ (4 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    have hkd : lo ≤ (k : ℝ) * δ := by
      have h2 := mul_le_mul_of_nonneg_left hδ4 (mul_nonneg hk_pos.le hδ0.le)
      have h3 : (k : ℝ) * δ ^ (5 : ℕ) = (k : ℝ) * δ * δ ^ (4 : ℕ) := by ring
      linarith only [hlo, h2, h3]
    calc lo ^ 2 = lo * lo := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) * δ) := mul_le_mul hk_ge_lo hkd hlo_pos.le hk_pos.le
      _ = (k : ℝ) ^ 2 * δ := by ring
  have h2 := Real.rpow_le_rpow (sq_nonneg lo) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast lo 2, ← Real.rpow_mul hlo_pos.le,
    Real.mul_rpow (sq_nonneg _) hδ0.le, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le] at h2
  have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 := by norm_num
  rw [hexp] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4 / 5)]

/-- Non-grid core theorem: for every integer `k ≥ 154` and every `δ ∈ (0, 1)`, there exists
`P : Packing (k - δ)` with `wastedArea P ≤ 15 * (k - δ)^(3/5)`. -/
private theorem three_fifths_non_grid (k : ℕ) (hk_ge154 : 154 ≤ k) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 15 * ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) := by
  have hk154R : (154 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge154
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk154R]
  have hx_pos : 0 < (k : ℝ) - δ := by linarith only [hk154R, hδ1]
  have hk35_le_x : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ (1004 / 1000 : ℝ) * ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) := by
    have hkx' : (153 / 154 : ℝ) * (k : ℝ) ≤ (k : ℝ) - δ := by linarith only [hk154R, hδ1]
    have h1 := Real.rpow_le_rpow (by positivity) hkx' (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [Real.mul_rpow (by norm_num) hk_pos.le] at h1
    have hc : (1000 / 1004 : ℝ) ≤ (153 / 154 : ℝ) ^ ((3 : ℝ) / 5) :=
      le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith only [h1, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5))]
  have hk35_tight_of_ge : ∀ (C : ℝ), C ≤ 1495 / 100 → 1000 ≤ (k : ℝ) →
      C * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ 15 * ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) := by
    intro C hC hk1000
    have h1 : (999 / 1000 : ℝ) * (k : ℝ) ≤ (k : ℝ) - δ := by linarith only [hk1000, hδ1]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [Real.mul_rpow (by norm_num) hk_pos.le] at h2
    have hc : (1495 / 1500 : ℝ) ≤ (999 / 1000 : ℝ) ^ ((3 : ℝ) / 5) :=
      le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5))
    nlinarith only [h2, h3, hC, show 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) by positivity]
  -- Branch M1-3: `k * δ^5 ≥ 2.2 * 10^7` via `packSquare_depth1_mid`
  by_cases hBig : 22 * (10 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) * δ ^ (5 : ℕ)
  · rcases packSquare_depth1_mid hδ0 hδ1 hBig with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    let q : ℝ := δ ^ ((1 : ℝ) / 5)
    have hq0 : 0 < q := by dsimp only [q]; positivity
    have hq1 : q < 1 := Real.rpow_lt_one hδ0.le hδ1 (by norm_num)
    have hq2 : δ ^ ((2 : ℝ) / 5) = q ^ 2 := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
    have hq3 : δ ^ ((3 : ℝ) / 5) = q ^ 3 := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
    have hq5 : δ = q ^ 5 := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; norm_num
    have hpoly : (1446 / 100 : ℝ) * q ^ 2 + ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - q ^ 5)) * q ^ 3 ≤ 1497 / 100 := by
      have hq2_le : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hq3_le : q ^ 3 ≤ q ^ 2 := by nlinarith only [hq0, hq1, sq_nonneg q]
      have h1mq5 : q ^ 3 * (1 - q ^ 5) ≤ (5 / 2 : ℝ) * (1 - q ^ 2) := by
        have hfac : (5 / 2 : ℝ) * (1 - q ^ 2) - q ^ 3 * (1 - q ^ 5) =
            (1 - q) * ((5 / 2 : ℝ) * (1 + q) - q ^ 3 * (1 + q) - q ^ 5 * (1 + q) - q ^ 7) := by ring
        have hq3_1 : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hq5_1 : q ^ 5 ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hq7_1 : q ^ 7 ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hinner : 0 ≤ (5 / 2 : ℝ) * (1 + q) - q ^ 3 * (1 + q) - q ^ 5 * (1 + q) - q ^ 7 := by
          nlinarith only [hq0, hq1, hq3_1, hq5_1, hq7_1]
        have hprod := mul_nonneg (by linarith only [hq1] : 0 ≤ 1 - q) hinner
        linarith only [hfac, hprod]
      have hexp : ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - q ^ 5)) * q ^ 3 =
          (51 / 100 : ℝ) * q ^ 3 + (66 / 100 : ℝ) * (q ^ 3 * (1 - q ^ 5)) := by ring
      linarith only [hexp, hq3_le, h1mq5, hq2_le]
    have hk_ge_22m : 22 * (10 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) := by
      have hδ5 : δ ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      nlinarith only [hBig, mul_le_mul_of_nonneg_left hδ5 hk_pos.le]
    have hk35_x_tight : (1497 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ 15 * ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) := by
      have h1 : (999 / 1000 : ℝ) * (k : ℝ) ≤ (k : ℝ) - δ := by linarith only [hk_ge_22m, hδ1]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [Real.mul_rpow (by norm_num) hk_pos.le] at h2
      have hc : (1497 / 1500 : ℝ) ≤ (999 / 1000 : ℝ) ^ ((3 : ℝ) / 5) :=
        le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      nlinarith only [h2, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5))]
    have hcomb : (1446 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) +
        ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) ≤
        (1497 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
      have heq : (1446 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) +
          ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) =
          ((1446 / 100 : ℝ) * q ^ 2 + ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - q ^ 5)) * q ^ 3) * (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [hq2, hq3]; conv_lhs => rw [hq5]
        ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    exact hcomb.trans hk35_x_tight
  push Not at hBig
  -- Branch M1-2a: `δ ≤ 4 * k^(-1/2)`
  by_cases hsd : δ ≤ 4 * (k : ℝ) ^ (-(1 : ℝ) / 2)
  · rcases three_fifths_small_delta hk_ge154 hδ0 hδ1 hsd with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    nlinarith only [hk35_le_x, show 0 ≤ ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) by positivity]
  push Not at hsd
  -- Branch M1-2b(0): `k * δ^5 ≤ 100`
  by_cases h100 : (k : ℝ) * δ ^ (5 : ℕ) ≤ 100
  · rcases three_fifths_mid_small hk_ge154 hδ0 hδ1 hsd h100 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    nlinarith only [hk35_le_x, show 0 ≤ ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) by positivity]
  push Not at h100
  -- Branch M1-2b(1): `100 < k * δ^5 ≤ 1000`
  by_cases h1e3 : (k : ℝ) * δ ^ (5 : ℕ) ≤ 1000
  · have hlo23 : (215 / 10 : ℝ) ≤ (100 : ℝ) ^ ((2 : ℝ) / 3) :=
      le_rpow_div_of_pow_le 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlo13 : (100 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 216 / 1000 :=
      rpow_neg_div_le_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hhi15 : (1000 : ℝ) ^ ((1 : ℝ) / 15) ≤ 159 / 100 :=
      rpow_div_le_of_le_pow 1 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlo415 : (100 : ℝ) ^ (-(4 : ℝ) / 15) ≤ 30 / 100 :=
      rpow_neg_div_le_of_pow_le 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlo35 : (158 / 10 : ℝ) ≤ (100 : ℝ) ^ ((3 : ℝ) / 5) :=
      le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h12_lo : 12 / (100 : ℝ) ^ ((3 : ℝ) / 5) ≤ 76 / 100 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo35).trans (by norm_num)
    have hsq1 : (12 / 10 : ℝ) ≤ Real.sqrt ((182 / 100 : ℝ) * (4 / 5 : ℝ)) := by
      calc (12 / 10 : ℝ) = Real.sqrt ((12 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((182 / 100 : ℝ) * (4 / 5 : ℝ)) := Real.sqrt_le_sqrt (by norm_num)
    rcases bernoulli_three_fifths_band hk_ge154 hδ0 hδ1 (by norm_num : (0 : ℝ) < 100) (by norm_num)
      h100.le h1e3 (b0_min := 172 / 10) (D_fac := 182 / 100) (su_min := 55 / 10)
      (t_max := 22 / 100) (c_s := 2) (c_z := 211 / 100) (hi15 := 159 / 100) (lo415 := 30 / 100)
      (by norm_num) (le_trans (by linarith only [hlo23]) (b0_lower_of_kd5 hδ0 hδ1 (by norm_num) h100.le))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hlo23])
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq1).trans (by norm_num))
      (by norm_num) (by norm_num) (by nlinarith only [hlo13]) (by norm_num) (by nlinarith only [hlo13])
      hhi15 hlo415 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    have hnum : (2 * (2 : ℝ) + 8 / 5) * (159 / 100 : ℝ) +
        (32 / 100 + 32 / 5 * (211 / 100 : ℝ)) * (30 / 100 : ℝ) +
        12 / (100 : ℝ) ^ ((3 : ℝ) / 5) ≤ 145 / 10 := by linarith only [h12_lo]
    have hpos : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hnum hpos, hk35_le_x, show 0 ≤ ((k : ℝ) - δ) ^ ((3 : ℝ) / 5) by positivity]
  push Not at h1e3
  -- Branch M1-2b(2): `1000 < k * δ^5 ≤ 10^5`
  have hk_ge_1000 : (1000 : ℝ) ≤ (k : ℝ) := by
    have hδ5 : δ ^ (5 : ℕ) ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
    nlinarith only [h1e3, mul_le_mul_of_nonneg_left hδ5 hk_pos.le]
  by_cases h1e5 : (k : ℝ) * δ ^ (5 : ℕ) ≤ (10 : ℝ) ^ (5 : ℕ)
  · have hlo23 : (100 : ℝ) ≤ (1000 : ℝ) ^ ((2 : ℝ) / 3) :=
      le_rpow_div_of_pow_le 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlo13 : (1000 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 / 10 :=
      rpow_neg_div_le_of_pow_le 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hhi15 : ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 15) ≤ 216 / 100 :=
      rpow_div_le_of_le_pow 1 15 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have hlo415 : (1000 : ℝ) ^ (-(4 : ℝ) / 15) ≤ 16 / 100 :=
      rpow_neg_div_le_of_pow_le 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlo35 : (60 : ℝ) ≤ (1000 : ℝ) ^ ((3 : ℝ) / 5) :=
      le_rpow_div_of_pow_le 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h12_lo : 12 / (1000 : ℝ) ^ ((3 : ℝ) / 5) ≤ 2 / 10 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo35).trans (by norm_num)
    have hsq1 : (125 / 100 : ℝ) ≤ Real.sqrt ((196 / 100 : ℝ) * (4 / 5 : ℝ)) := by
      calc (125 / 100 : ℝ) = Real.sqrt ((125 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((196 / 100 : ℝ) * (4 / 5 : ℝ)) := Real.sqrt_le_sqrt (by norm_num)
    rcases bernoulli_three_fifths_band hk_ge154 hδ0 hδ1 (by norm_num : (0 : ℝ) < 1000) (by positivity)
      h1e3.le h1e5 (b0_min := 80) (D_fac := 196 / 100) (su_min := 12)
      (t_max := 9 / 100) (c_s := 175 / 100) (c_z := 178 / 100) (hi15 := 216 / 100) (lo415 := 16 / 100)
      (by norm_num) (le_trans (by linarith only [hlo23]) (b0_lower_of_kd5 hδ0 hδ1 (by norm_num) h1e3.le))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hlo23])
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq1).trans (by norm_num))
      (by norm_num) (by norm_num) (by nlinarith only [hlo13]) (by norm_num) (by nlinarith only [hlo13])
      hhi15 hlo415 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    have hnum : (2 * (175 / 100 : ℝ) + 8 / 5) * (216 / 100 : ℝ) +
        (32 / 100 + 32 / 5 * (178 / 100 : ℝ)) * (16 / 100 : ℝ) +
        12 / (1000 : ℝ) ^ ((3 : ℝ) / 5) ≤ 1495 / 100 := by linarith only [h12_lo]
    exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans (hk35_tight_of_ge _ le_rfl hk_ge_1000)
  push Not at h1e5
  -- Branch M1-2b(3): `10^5 < k * δ^5 ≤ 4 * 10^6`
  by_cases h4e6 : (k : ℝ) * δ ^ (5 : ℕ) ≤ 4 * (10 : ℝ) ^ (6 : ℕ)
  · have hlo23 : (2154 : ℝ) ≤ ((10 : ℝ) ^ (5 : ℕ)) ^ ((2 : ℝ) / 3) :=
      le_rpow_div_of_pow_le 2 3 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have hlo13 : ((10 : ℝ) ^ (5 : ℕ)) ^ (-(1 : ℝ) / 3) ≤ 22 / 1000 :=
      rpow_neg_div_le_of_pow_le 1 3 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have hhi15 : (4 * (10 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 15) ≤ 69 / 25 :=
      rpow_div_le_of_le_pow 1 15 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have hlo415 : ((10 : ℝ) ^ (5 : ℕ)) ^ (-(4 : ℝ) / 15) ≤ 1 / 20 :=
      rpow_neg_div_le_of_pow_le 4 15 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have hlo35 : (1000 : ℝ) ≤ ((10 : ℝ) ^ (5 : ℕ)) ^ ((3 : ℝ) / 5) :=
      le_rpow_div_of_pow_le 3 5 (by norm_num) (by positivity) (by norm_num) (by norm_num)
    have h12_lo : 12 / ((10 : ℝ) ^ (5 : ℕ)) ^ ((3 : ℝ) / 5) ≤ 12 / 1000 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo35).trans (by norm_num)
    have hsq1 : (1264 / 1000 : ℝ) ≤ Real.sqrt ((1998 / 1000 : ℝ) * (4 / 5 : ℝ)) := by
      calc (1264 / 1000 : ℝ) = Real.sqrt ((1264 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1998 / 1000 : ℝ) * (4 / 5 : ℝ)) := Real.sqrt_le_sqrt (by norm_num)
    rcases bernoulli_three_fifths_band hk_ge154 hδ0 hδ1 (by positivity) (by positivity)
      h1e5.le h4e6 (b0_min := 1723) (D_fac := 1998 / 1000) (su_min := 58)
      (t_max := 2 / 100) (c_s := 162 / 100) (c_z := 163 / 100) (hi15 := 69 / 25) (lo415 := 1 / 20)
      (by norm_num) (le_trans (by linarith only [hlo23]) (b0_lower_of_kd5 hδ0 hδ1 (by positivity) h1e5.le))
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hlo23])
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq1).trans (by norm_num))
      (by norm_num) (by norm_num) (by nlinarith only [hlo13]) (by norm_num) (by nlinarith only [hlo13])
      hhi15 hlo415 with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    have hnum : (2 * (162 / 100 : ℝ) + 8 / 5) * (69 / 25 : ℝ) +
        (32 / 100 + 32 / 5 * (163 / 100 : ℝ)) * (1 / 20 : ℝ) +
        12 / ((10 : ℝ) ^ (5 : ℕ)) ^ ((3 : ℝ) / 5) ≤ 1495 / 100 := by linarith only [h12_lo]
    exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans (hk35_tight_of_ge _ le_rfl hk_ge_1000)
  push Not at h4e6
  -- Branch M1-2b(4): `4 * 10^6 < k * δ^5 < 2.2 * 10^7`
  have hlo23 : (25198 : ℝ) ≤ (4 * (10 : ℝ) ^ (6 : ℕ)) ^ ((2 : ℝ) / 3) :=
    le_rpow_div_of_pow_le 2 3 (by norm_num) (by positivity) (by norm_num) (by norm_num)
  have hlo13 : (4 * (10 : ℝ) ^ (6 : ℕ)) ^ (-(1 : ℝ) / 3) ≤ 63 / 10000 :=
    rpow_neg_div_le_of_pow_le 1 3 (by norm_num) (by positivity) (by norm_num) (by norm_num)
  have hhi15 : (22 * (10 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 15) ≤ 386 / 125 :=
    rpow_div_le_of_le_pow 1 15 (by norm_num) (by positivity) (by norm_num) (by norm_num)
  have hlo415 : (4 * (10 : ℝ) ^ (6 : ℕ)) ^ (-(4 : ℝ) / 15) ≤ 2 / 115 :=
    rpow_neg_div_le_of_pow_le 4 15 (by norm_num) (by positivity) (by norm_num) (by norm_num)
  have hlo35 : (6000 : ℝ) ≤ (4 * (10 : ℝ) ^ (6 : ℕ)) ^ ((3 : ℝ) / 5) :=
    le_rpow_div_of_pow_le 3 5 (by norm_num) (by positivity) (by norm_num) (by norm_num)
  have h12_lo : 12 / (4 * (10 : ℝ) ^ (6 : ℕ)) ^ ((3 : ℝ) / 5) ≤ 2 / 1000 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlo35).trans (by norm_num)
  have hsq1 : (12648 / 10000 : ℝ) ≤ Real.sqrt ((19998 / 10000 : ℝ) * (4 / 5 : ℝ)) := by
    calc (12648 / 10000 : ℝ) = Real.sqrt ((12648 / 10000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((19998 / 10000 : ℝ) * (4 / 5 : ℝ)) := Real.sqrt_le_sqrt (by norm_num)
  rcases bernoulli_three_fifths_band hk_ge154 hδ0 hδ1 (by positivity) (by positivity)
    h4e6.le hBig.le (b0_min := 20158) (D_fac := 19998 / 10000) (su_min := 200)
    (t_max := 6 / 1000) (c_s := 159 / 100) (c_z := 160 / 100) (hi15 := 386 / 125) (lo415 := 2 / 115)
    (by norm_num) (le_trans (by linarith only [hlo23]) (b0_lower_of_kd5 hδ0 hδ1 (by positivity) h4e6.le))
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hlo23])
    ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq1).trans (by norm_num))
    (by norm_num) (by norm_num) (by nlinarith only [hlo13]) (by norm_num) (by nlinarith only [hlo13])
    hhi15 hlo415 with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  have hnum : (2 * (159 / 100 : ℝ) + 8 / 5) * (386 / 125 : ℝ) +
      (32 / 100 + 32 / 5 * (160 / 100 : ℝ)) * (2 / 115 : ℝ) +
      12 / (4 * (10 : ℝ) ^ (6 : ℕ)) ^ ((3 : ℝ) / 5) ≤ 1495 / 100 := by linarith only [h12_lo]
  exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans (hk35_tight_of_ge _ le_rfl hk_ge_1000)

/-- Core all-real `O(x^{3/5})` upper bound with explicit constant `15`:
for every real `x ≥ 1`, there exists `P : Packing x` with `wastedArea P ≤ 15 * x^(3/5)`. -/
theorem explicit_three_fifths_ub_all_real_core (x : ℝ) (hx : 1 ≤ x) :
    ∃ P : Packing x, wastedArea P ≤ 15 * x ^ ((3 : ℝ) / 5) := by
  have hx_pos : 0 < x := by linarith only [hx]
  let m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases hgrid : x ^ 2 - (m : ℝ) ^ 2 ≤ 15 * x ^ ((3 : ℝ) / 5)
  · refine ⟨axisAlignedGridPacking m hm_le, ?_⟩
    rw [wastedArea_axisAlignedGridPacking]; exact hgrid
  push Not at hgrid
  have hm_lt : (m : ℝ) < x := by
    by_contra hle; push Not at hle
    have hxm : x = (m : ℝ) := le_antisymm hle hm_le
    rw [hxm, sub_self] at hgrid
    have : 0 ≤ 15 * ((m : ℝ) ^ ((3 : ℝ) / 5)) := by positivity
    linarith only [hgrid, this]
  have hk_ge154 : 154 ≤ m + 1 := by
    by_contra hlt; push Not at hlt
    have hm_le152 : (m : ℝ) ≤ 152 := by exact_mod_cast (by omega : m ≤ 152)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have h1 : 1 ≤ m := Nat.le_floor (by simpa using hx)
      exact_mod_cast h1
    have hx_le : x ^ 2 - (m : ℝ) ^ 2 ≤ 2 * (m : ℝ) + 1 := by nlinarith only [hm_le, hx_lt]
    have hbd : 2 * (m : ℝ) + 1 ≤ 15 * (m : ℝ) ^ ((3 : ℝ) / 5) := by
      have h5 : (2 * (m : ℝ) + 1) ^ 5 ≤ 15 ^ 5 * (m : ℝ) ^ 3 := by
        by_cases hm4 : (4 : ℝ) ≤ (m : ℝ)
        · by_cases hm16 : (16 : ℝ) ≤ (m : ℝ)
          · by_cases hm64 : (64 : ℝ) ≤ (m : ℝ)
            · by_cases hm145 : (145 : ℝ) ≤ (m : ℝ)
              · have ha : 2 * (m : ℝ) + 1 ≤ (291 / 145 : ℝ) * (m : ℝ) := by linarith only [hm145]
                have hb := pow_le_pow_left₀ (by linarith only [hm_ge1]) ha 5
                have heq : ((291 / 145 : ℝ) * (m : ℝ)) ^ 5 = (291 / 145 : ℝ) ^ 5 * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
                have hm2 : (m : ℝ) ^ 2 ≤ 152 ^ 2 := by nlinarith only [hm_ge1, hm_le152]
                have hc : (291 / 145 : ℝ) ^ 5 * 152 ^ 2 ≤ 15 ^ 5 := by norm_num
                have hnn : 0 ≤ (m : ℝ) ^ 3 := by positivity
                nlinarith only [hb, heq, hm2, hc, hnn]
              · push Not at hm145
                have ha : 2 * (m : ℝ) + 1 ≤ (129 / 64 : ℝ) * (m : ℝ) := by linarith only [hm64]
                have hb := pow_le_pow_left₀ (by linarith only [hm_ge1]) ha 5
                have heq : ((129 / 64 : ℝ) * (m : ℝ)) ^ 5 = (129 / 64 : ℝ) ^ 5 * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
                have hm2 : (m : ℝ) ^ 2 ≤ 145 ^ 2 := by nlinarith only [hm_ge1, hm145]
                have hc : (129 / 64 : ℝ) ^ 5 * 145 ^ 2 ≤ 15 ^ 5 := by norm_num
                have hnn : 0 ≤ (m : ℝ) ^ 3 := by positivity
                nlinarith only [hb, heq, hm2, hc, hnn]
            · push Not at hm64
              have ha : 2 * (m : ℝ) + 1 ≤ (33 / 16 : ℝ) * (m : ℝ) := by linarith only [hm16]
              have hb := pow_le_pow_left₀ (by linarith only [hm_ge1]) ha 5
              have heq : ((33 / 16 : ℝ) * (m : ℝ)) ^ 5 = (33 / 16 : ℝ) ^ 5 * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
              have hm2 : (m : ℝ) ^ 2 ≤ 64 ^ 2 := by nlinarith only [hm_ge1, hm64]
              have hc : (33 / 16 : ℝ) ^ 5 * 64 ^ 2 ≤ 15 ^ 5 := by norm_num
              have hnn : 0 ≤ (m : ℝ) ^ 3 := by positivity
              nlinarith only [hb, heq, hm2, hc, hnn]
          · push Not at hm16
            have ha : 2 * (m : ℝ) + 1 ≤ (9 / 4 : ℝ) * (m : ℝ) := by linarith only [hm4]
            have hb := pow_le_pow_left₀ (by linarith only [hm_ge1]) ha 5
            have heq : ((9 / 4 : ℝ) * (m : ℝ)) ^ 5 = (9 / 4 : ℝ) ^ 5 * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
            have hm2 : (m : ℝ) ^ 2 ≤ 16 ^ 2 := by nlinarith only [hm_ge1, hm16]
            have hc : (9 / 4 : ℝ) ^ 5 * 16 ^ 2 ≤ 15 ^ 5 := by norm_num
            have hnn : 0 ≤ (m : ℝ) ^ 3 := by positivity
            nlinarith only [hb, heq, hm2, hc, hnn]
        · push Not at hm4
          have ha : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith only [hm_ge1]
          have hb := pow_le_pow_left₀ (by linarith only [hm_ge1]) ha 5
          have heq : (3 * (m : ℝ)) ^ 5 = 243 * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by ring
          have hm2 : (m : ℝ) ^ 2 ≤ 4 ^ 2 := by nlinarith only [hm_ge1, hm4]
          have hnn : 0 ≤ (m : ℝ) ^ 3 := by positivity
          nlinarith only [hb, heq, hm2, hnn]
      have hdiv : ((2 * (m : ℝ) + 1) / 15) ^ 5 ≤ (m : ℝ) ^ 3 := by
        rw [div_pow, div_le_iff₀ (by norm_num)]; linarith only [h5]
      have hle : (2 * (m : ℝ) + 1) / 15 ≤ (m : ℝ) ^ ((3 : ℝ) / 5) :=
        le_rpow_div_of_pow_le 3 5 (by linarith only [hm_ge1] : 0 ≤ (2 * (m : ℝ) + 1) / 15)
          (by linarith only [hm_ge1]) (by norm_num) hdiv
      linarith only [hle]
    have hm_x : (m : ℝ) ^ ((3 : ℝ) / 5) ≤ x ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (by linarith only [hm_ge1]) hm_le (by norm_num)
    linarith only [hx_le, hbd, hm_x, hgrid]
  have hδ0 : 0 < ((m + 1 : ℕ) : ℝ) - x := by push_cast; linarith only [hx_lt]
  have hδ1 : ((m + 1 : ℕ) : ℝ) - x < 1 := by push_cast; linarith only [hm_lt]
  have hkx : ((m + 1 : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ) - x) = x := by ring
  have hres := three_fifths_non_grid (m + 1) hk_ge154 (((m + 1 : ℕ) : ℝ) - x) hδ0 hδ1
  rwa [hkx] at hres

end SquarePacking.UpperBound
