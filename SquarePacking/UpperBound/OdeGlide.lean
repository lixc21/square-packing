module

public import SquarePacking.UpperBound.TrapezoidChain

/-!
# Reciprocal-Potential ODE-Glide Trapezoid Engine (`SquarePacking.UpperBound.OdeGlide`)

Self-contained bent-cut multi-block trapezoid packer using strictly monotone forced-drop
chains (`nm ≥ 2`), Abel lower-staircase summation with deterministic Bernoulli seam bounds,
reciprocal-potential telescoping (`reciprocal_step_le` / `reciprocal_step_ge4`), width
conservation on terminal partial slabs, and affine wall oracles (`WallOracleLin`):
1. Sharp Lipschitz and recurrence helpers for `BentCutParams` (`bentCut_u_a_lip`,
   `bentCut_wq_lip`, `bentCut_q_diff_ge`, `bentCut_r_next_identity`);
2. Full-slab packer `packFullSlab_ode` with exact natural width `w_seg ≥ L_seg_lo` and
   telescoped bulk + seam + wall waste `≤ w_slab`;
3. Width-conserved partial-slab packer `packPartialSlab_ode` valid for arbitrary `w : ℕ`;
4. Multi-slab integer-width trapezoid packer `packTrapezoidInt_ode` achieving both the
   multi-slab (`c_full * W + ov_A`) and partial-slab (`max c_full c_part * W + w_fix`)
   affine bounds simultaneously;
5. Sharp Depth-0 (`wallOracleLin_depth0`) and Depth-1 (`wallOracleLin_depth1`) affine
   wall oracles.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-! ## Section 1: Sharp `BentCutParams` Identities, Lipschitz Bounds, and Recurrence -/

/-- Exact `q` bounds for `0 < T ≤ T0 ≤ 1/4`: `T^2 / (lam0 * (lam0 + 1)) ≤ q ≤ T^2 / 2`. -/
theorem bentCut_q_bounds_of_le {T T0 z : ℝ} (hT0 : 0 < T) (hTT0 : T ≤ T0) (hT0_le : T0 ≤ 1 / 4)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) :
    let B := mkBentCutParams hT0 (hTT0.trans hT0_le) hz0 hz1
    let lam0 := Real.sqrt (1 + T0 ^ 2)
    T ^ 2 / (lam0 * (lam0 + 1)) ≤ B.q ∧ B.q ≤ (1 / 2 : ℝ) * T ^ 2 ∧ B.lam ≤ lam0 := by
  intro B lam0
  have hid := bentCutParams_identities hT0 (hTT0.trans hT0_le) hz0 hz1
  have hlam_gt1 := hid.1.1
  have hlam_sq := hid.1.2.2
  have hlam_pos : 0 < B.lam := by linarith
  have hlam_le0 : B.lam ≤ lam0 := Real.sqrt_le_sqrt (by nlinarith)
  have hq_id : B.q = T ^ 2 / (B.lam * (B.lam + 1)) := by
    change 1 - 1 / B.lam = T ^ 2 / (B.lam * (B.lam + 1))
    field_simp [hlam_pos.ne', show B.lam + 1 ≠ 0 by linarith]
    nlinarith [hlam_sq]
  have hden_le : B.lam * (B.lam + 1) ≤ lam0 * (lam0 + 1) := by nlinarith [hlam_pos, hlam_le0]
  have hq_lo : T ^ 2 / (lam0 * (lam0 + 1)) ≤ B.q := by
    rw [hq_id]
    exact div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) hden_le
  exact ⟨hq_lo, hid.2.2.1.2, hlam_le0⟩

/-- Elementary Lipschitz bounds for `1 / √(1 + T^2)` and `T / √(1 + T^2)`. -/
theorem ode_u_a_lip {T1 T2 : ℝ} (h1 : 0 ≤ T1) (h2 : 0 ≤ T2) (h12 : T2 ≤ T1) :
    let l1 := Real.sqrt (1 + T1 ^ 2)
    let l2 := Real.sqrt (1 + T2 ^ 2)
    0 ≤ 1 / l2 - 1 / l1 ∧ 1 / l2 - 1 / l1 ≤ T1 * (T1 - T2) ∧
    0 ≤ T1 / l1 - T2 / l2 ∧ T1 / l1 - T2 / l2 ≤ T1 - T2 := by
  intro l1 l2
  have hl1_ge1 : 1 ≤ l1 := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + T1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hl2_ge1 : 1 ≤ l2 := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + T2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hl2_le_l1 : l2 ≤ l1 := Real.sqrt_le_sqrt (by nlinarith)
  have hl1_sq : l1 ^ 2 = 1 + T1 ^ 2 := Real.sq_sqrt (by positivity)
  have hl2_sq : l2 ^ 2 = 1 + T2 ^ 2 := Real.sq_sqrt (by positivity)
  have hl1_pos : 0 < l1 := by linarith
  have hl2_pos : 0 < l2 := by linarith
  have hl_diff : l1 - l2 = (T1 + T2) * (T1 - T2) / (l1 + l2) := by
    rw [eq_div_iff (by linarith : l1 + l2 ≠ 0)]; nlinarith
  have hl_diff_le : l1 - l2 ≤ T1 * (T1 - T2) := by
    rw [hl_diff]
    calc (T1 + T2) * (T1 - T2) / (l1 + l2)
        ≤ (2 * T1 * (T1 - T2)) / 2 := div_le_div₀ (by nlinarith) (by nlinarith) (by norm_num) (by linarith)
      _ = T1 * (T1 - T2) := by ring
  have ha_eq : 1 / l2 - 1 / l1 = (l1 - l2) / (l1 * l2) := by field_simp [hl1_pos.ne', hl2_pos.ne']
  have ha_nn : 0 ≤ 1 / l2 - 1 / l1 := by rw [ha_eq]; exact div_nonneg (by linarith) (by positivity)
  have ha_le : 1 / l2 - 1 / l1 ≤ T1 * (T1 - T2) := by
    rw [ha_eq]; exact (div_le_self (by linarith) (by nlinarith)).trans hl_diff_le
  have hu_num : (T1 * l2 - T2 * l1) * (T1 * l2 + T2 * l1) = T1 ^ 2 - T2 ^ 2 := by nlinarith
  have hu_nn : 0 ≤ T1 / l1 - T2 / l2 := by
    have heq : T1 / l1 - T2 / l2 = (T1 * l2 - T2 * l1) / (l1 * l2) := by
      field_simp [hl1_pos.ne', hl2_pos.ne']
    rw [heq]; refine div_nonneg ?_ (by positivity)
    by_cases h0 : T1 * l2 + T2 * l1 = 0
    · have : T1 = 0 := by nlinarith
      have : T2 = 0 := by nlinarith
      simp [*]
    · have hpos : 0 < T1 * l2 + T2 * l1 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      nlinarith
  have hu_le : T1 / l1 - T2 / l2 ≤ T1 - T2 := by
    have heq : T1 / l1 - T2 / l2 = (T1 - T2) / l1 - T2 * (1 / l2 - 1 / l1) := by
      field_simp [hl1_pos.ne', hl2_pos.ne']; ring
    rw [heq]
    have h1 : (T1 - T2) / l1 ≤ T1 - T2 := div_le_self (by linarith) hl1_ge1
    have h2 : 0 ≤ T2 * (1 / l2 - 1 / l1) := mul_nonneg h2 ha_nn
    linarith
  exact ⟨ha_nn, ha_le, hu_nn, hu_le⟩

/-- Lower bound on `q(T1) - q(T2)` for `0 < T2 ≤ T1 ≤ T0`:
`T2 / lam0^3 * (T1 - T2) ≤ q(T1) - q(T2)`. -/
theorem ode_q_diff_ge {T1 T2 T0 z : ℝ} (hT2 : 0 < T2) (h12 : T2 ≤ T1) (h10 : T1 ≤ T0)
    (hT0 : T0 ≤ 1 / 4) (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) :
    let B1 := mkBentCutParams (lt_of_lt_of_le hT2 h12) (h10.trans hT0) hz0 hz1
    let B2 := mkBentCutParams hT2 ((h12.trans h10).trans hT0) hz0 hz1
    let lam0 := Real.sqrt (1 + T0 ^ 2)
    T2 / lam0 ^ 3 * (T1 - T2) ≤ B1.q - B2.q := by
  intro B1 B2 lam0
  have hl1_pos : 0 < B1.lam := lt_trans zero_lt_one (bentCutParams_identities _ _ _ _).1.1
  have hl2_pos : 0 < B2.lam := lt_trans zero_lt_one (bentCutParams_identities _ _ _ _).1.1
  have hl1_sq : B1.lam ^ 2 = 1 + T1 ^ 2 := Real.sq_sqrt (by positivity)
  have hl2_sq : B2.lam ^ 2 = 1 + T2 ^ 2 := Real.sq_sqrt (by positivity)
  have hl1_le0 : B1.lam ≤ lam0 := Real.sqrt_le_sqrt (by nlinarith)
  have hl2_le1 : B2.lam ≤ B1.lam := Real.sqrt_le_sqrt (by nlinarith)
  have hlam0_pos : 0 < lam0 := by linarith
  have hq_eq : B1.q - B2.q = (T1 + T2) * (T1 - T2) / (B1.lam * B2.lam * (B1.lam + B2.lam)) := by
    change (1 - 1 / B1.lam) - (1 - 1 / B2.lam) = _
    have hden : B1.lam + B2.lam ≠ 0 := by linarith
    field_simp [hl1_pos.ne', hl2_pos.ne', hden]
    nlinarith [hl1_sq, hl2_sq]
  rw [hq_eq]
  have hnum : 2 * T2 * (T1 - T2) ≤ (T1 + T2) * (T1 - T2) := by nlinarith
  have hden_le : B1.lam * B2.lam * (B1.lam + B2.lam) ≤ 2 * lam0 ^ 3 := by
    have h1 : B1.lam * B2.lam ≤ lam0 ^ 2 := by nlinarith
    have h2 : B1.lam + B2.lam ≤ 2 * lam0 := by linarith
    nlinarith [mul_pos hl1_pos hl2_pos]
  calc T2 / lam0 ^ 3 * (T1 - T2)
      = 2 * T2 * (T1 - T2) / (2 * lam0 ^ 3) := by field_simp [hlam0_pos.ne']
    _ ≤ (T1 + T2) * (T1 - T2) / (B1.lam * B2.lam * (B1.lam + B2.lam)) :=
        div_le_div₀ (by nlinarith) hnum (by positivity) hden_le

/-- Lipschitz bounds on `B.q` and `B.w` for `0 < T2 ≤ T1 ≤ 1/4`. -/
theorem ode_wq_lip {T1 T2 z : ℝ} (hT2 : 0 < T2) (h12 : T2 ≤ T1) (hT1 : T1 ≤ 1 / 4)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) :
    let B1 := mkBentCutParams (lt_of_lt_of_le hT2 h12) hT1 hz0 hz1
    let B2 := mkBentCutParams hT2 (h12.trans hT1) hz0 hz1
    0 ≤ B1.q - B2.q ∧ B1.q - B2.q ≤ T1 * (T1 - T2) ∧ |B1.w - B2.w| ≤ 2 * (T1 - T2) := by
  intro B1 B2
  have hlip := ode_u_a_lip (by linarith : 0 ≤ T1) hT2.le h12
  have hq_eq : B1.q - B2.q = 1 / Real.sqrt (1 + T2 ^ 2) - 1 / Real.sqrt (1 + T1 ^ 2) := by
    change (1 - 1 / Real.sqrt (1 + T1 ^ 2)) - (1 - 1 / Real.sqrt (1 + T2 ^ 2)) = _; ring
  refine ⟨by rw [hq_eq]; exact hlip.1, by rw [hq_eq]; exact hlip.2.1, ?_⟩
  have hmax_lip : ∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y| := fun x y => by
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy]
  refine (hmax_lip _ _).trans ?_
  have hdiff : (T1 / Real.sqrt (1 + T1 ^ 2) - z / Real.sqrt (1 + T1 ^ 2)) -
      (T2 / Real.sqrt (1 + T2 ^ 2) - z / Real.sqrt (1 + T2 ^ 2)) =
      (T1 / Real.sqrt (1 + T1 ^ 2) - T2 / Real.sqrt (1 + T2 ^ 2)) +
      z * (1 / Real.sqrt (1 + T2 ^ 2) - 1 / Real.sqrt (1 + T1 ^ 2)) := by ring
  change |(T1 / Real.sqrt (1 + T1 ^ 2) - z / Real.sqrt (1 + T1 ^ 2)) -
      (T2 / Real.sqrt (1 + T2 ^ 2) - z / Real.sqrt (1 + T2 ^ 2))| ≤ 2 * (T1 - T2)
  rw [hdiff]
  have hnn : 0 ≤ (T1 / Real.sqrt (1 + T1 ^ 2) - T2 / Real.sqrt (1 + T2 ^ 2)) +
      z * (1 / Real.sqrt (1 + T2 ^ 2) - 1 / Real.sqrt (1 + T1 ^ 2)) :=
    add_nonneg hlip.2.2.1 (mul_nonneg hz0.le hlip.1)
  rw [abs_of_nonneg hnn]
  have hzx : z * (1 / Real.sqrt (1 + T2 ^ 2) - 1 / Real.sqrt (1 + T1 ^ 2)) ≤ z * (T1 * (T1 - T2)) :=
    mul_le_mul_of_nonneg_left hlip.2.1 hz0.le
  have hzT1 : z * T1 ≤ 1 := by nlinarith only [hz0, hz1, hT1, hT2, h12]
  have hzx' : z * (T1 * (T1 - T2)) ≤ T1 - T2 := by nlinarith only [hzT1, h12]
  linarith only [hlip.2.2.2, hzx, hzx']

/-- Exact `r_{m+1}` recurrence across a full bent-cut block. -/
theorem ode_r_next_identity {T z χ C : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1 / 4)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) (N M P : ℕ) (hMN : M ≤ N)
    (hT'_pos : 0 < (mkBentCutParams hT0 hT1 hz0 hz1).T') :
    let B := mkBentCutParams hT0 hT1 hz0 hz1
    let B' := mkBentCutParams hT'_pos (by
      have hid0 := bentCutParams_identities hT0 hT1 hz0 hz1
      have hd0 : 0 ≤ B.d := by linarith [hid0.2.2.2.1.1]
      have hκ_nn : 0 ≤ B.κ := by rw [hid0.2.2.2.2.2.1]; positivity
      change T - B.κ ≤ 1 / 4; linarith) hz0 hz1
    let Y : ℕ := N - M
    let s : ℝ := C - T * (Y : ℝ)
    let C' : ℝ := s + (P : ℝ) + B.c0 + B.T' * (Y : ℝ)
    let η : ℝ := (χ - (Y : ℝ)) + z * s - (M : ℝ) * B.a * B.d - B.w
    let α : ℝ := (M : ℝ) * B.Z - (P : ℝ)
    let r' : ℝ := (χ + z * C' - B'.w) / B'.d
    r' = (N : ℝ) + (η - z * α + z * B.c0 + (B.w - B'.w)) / B'.d := by
  intro B B' Y s C' η α r'
  have hid := bentCutParams_identities hT0 hT1 hz0 hz1
  have haq := hid.2.1.2.2.2.2.2
  have hκ_eq := hid.2.2.2.2.2.1
  have hd_diff := hid.2.2.2.2.2.2.1
  have hqad := hid.2.2.2.2.2.2.2.1
  have hd'_eq : B'.d = B.d' := rfl
  have hd'_pos : 0 < B'.d := by change 0 < 1 + z * B.T'; nlinarith
  have hY_cast : (Y : ℝ) = (N : ℝ) - (M : ℝ) := by dsimp only [Y]; exact Nat.cast_sub hMN
  have hzκ : z * B.κ = B.q ^ 2 * B.d := by rw [hκ_eq, mul_div_cancel₀ _ hz0.ne']
  have hd'_factor : B'.d = (1 - B.q ^ 2) * B.d := by rw [hd'_eq]; linarith
  have hC'_eq : C' = C - B.κ * (Y : ℝ) + (P : ℝ) + B.c0 := by
    dsimp only [C', s]; have : B.T' = T - B.κ := rfl; rw [this]; ring
  dsimp only [r']
  rw [div_eq_iff hd'_pos.ne', add_mul, div_mul_cancel₀ _ hd'_pos.ne']
  have hnum : χ + z * C' - B'.w = (N : ℝ) * B'.d + (η - z * α + z * B.c0 + (B.w - B'.w)) := by
    rw [hC'_eq, hd'_factor]
    have hη_exp : η = χ + z * C - (Y : ℝ) * B.d - (M : ℝ) * B.a * B.d - B.w := by
      dsimp only [η, s]; change _ = χ + z * C - (Y : ℝ) * (1 + z * T) - (M : ℝ) * B.a * B.d - B.w; ring
    have hP_exp : z * (P : ℝ) = (M : ℝ) * (B.q * B.a * B.d) - z * α := by
      dsimp only [α]; rw [hqad]; ring
    rw [hη_exp]
    have h1 : χ + z * (C - B.κ * (Y : ℝ) + (P : ℝ) + B.c0) - B'.w =
        (χ + z * C) - (z * B.κ) * (Y : ℝ) + z * (P : ℝ) + z * B.c0 - B'.w := by ring
    rw [h1, hzκ, hP_exp, hY_cast]
    have ha_eq : B.a = 1 - B.q := by linarith only [haq]
    rw [ha_eq]; ring
  linarith

/-- Monotonicity of the conservative slope step `h(T) = T - (d0 / (4 * z)) * T^4` on `[0, T0]`
whenever `(d0 / z) * T0^3 ≤ 1`. -/
theorem ode_slope_step_mono {T_lo T T0 d0 z : ℝ} (hlo : 0 ≤ T_lo) (hle : T_lo ≤ T) (hT0 : T ≤ T0)
    (hd0 : 0 ≤ d0) (hz : 0 < z) (hrho : d0 * T0 ^ 3 / z ≤ 1) :
    T_lo - (1 / 4 : ℝ) * T_lo ^ 4 * d0 / z ≤ T - (1 / 4 : ℝ) * T ^ 4 * d0 / z := by
  have hdiff : (T - (1 / 4 : ℝ) * T ^ 4 * d0 / z) - (T_lo - (1 / 4 : ℝ) * T_lo ^ 4 * d0 / z) =
      (T - T_lo) * (1 - (1 / 4 : ℝ) * (T ^ 3 + T ^ 2 * T_lo + T * T_lo ^ 2 + T_lo ^ 3) * d0 / z) := by
    ring
  have hsum : T ^ 3 + T ^ 2 * T_lo + T * T_lo ^ 2 + T_lo ^ 3 ≤ 4 * T0 ^ 3 := by
    have h1 : T ^ 3 ≤ T0 ^ 3 := pow_le_pow_left₀ (by linarith) hT0 3
    have h2 : T ^ 2 * T_lo ≤ T0 ^ 3 := by
      have := mul_le_mul (pow_le_pow_left₀ (by linarith) hT0 2) (hle.trans hT0) hlo (sq_nonneg T0)
      linarith [show T0 ^ 2 * T0 = T0 ^ 3 by ring]
    have h3 : T * T_lo ^ 2 ≤ T0 ^ 3 := by
      have := mul_le_mul hT0 (pow_le_pow_left₀ hlo (hle.trans hT0) 2) (sq_nonneg T_lo) (by linarith)
      linarith [show T0 * T0 ^ 2 = T0 ^ 3 by ring]
    have h4 : T_lo ^ 3 ≤ T0 ^ 3 := pow_le_pow_left₀ hlo (hle.trans hT0) 3
    linarith
  have hfac : (1 / 4 : ℝ) * (T ^ 3 + T ^ 2 * T_lo + T * T_lo ^ 2 + T_lo ^ 3) * d0 / z ≤ 1 := by
    calc (1 / 4 : ℝ) * (T ^ 3 + T ^ 2 * T_lo + T * T_lo ^ 2 + T_lo ^ 3) * d0 / z
        ≤ (1 / 4 : ℝ) * (4 * T0 ^ 3) * d0 / z := by
            gcongr
      _ = d0 * T0 ^ 3 / z := by ring
      _ ≤ 1 := hrho
  have hnn : 0 ≤ (T - T_lo) * (1 - (1 / 4 : ℝ) * (T ^ 3 + T ^ 2 * T_lo + T * T_lo ^ 2 + T_lo ^ 3) * d0 / z) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-! ## Section 2: ODE-Glide Parameter Bundle and Derived Constants -/

/-- Parameter bundle for a monotone forced-drop ODE-glide trapezoid slab (`nm ≥ 2`). -/
structure OdeCfg where
  T0 : ℝ
  r : ℝ
  nm : ℕ
  z : ℝ
  χ_w : ℝ
  c_w : ℝ
  ov_w : ℝ

namespace OdeCfg

def lam0 (cfg : OdeCfg) : ℝ := Real.sqrt (1 + cfg.T0 ^ 2)
def qLoC (cfg : OdeCfg) : ℝ := 1 / (cfg.lam0 * (cfg.lam0 + 1))
def d0 (cfg : OdeCfg) : ℝ := 1 + cfg.z * cfg.T0
def Tlo (cfg : OdeCfg) : ℝ := cfg.r * cfg.T0
def kap0Max (cfg : OdeCfg) : ℝ := (1 / 4 : ℝ) * cfg.T0 ^ 4 * cfg.d0 / cfg.z
def rhoMax (cfg : OdeCfg) : ℝ := cfg.kap0Max / cfg.T0
def sMin (cfg : OdeCfg) : ℝ := 1 - cfg.rhoMax
def T1Lo (cfg : OdeCfg) : ℝ := cfg.T0 - cfg.kap0Max
def TendLo (cfg : OdeCfg) : ℝ := cfg.Tlo - (1 / 4 : ℝ) * cfg.Tlo ^ 4 * cfg.d0 / cfg.z
def betaT (cfg : OdeCfg) : ℝ := 1 + cfg.T0 / 2 + cfg.rhoMax
def errHi (cfg : OdeCfg) : ℝ := (1 / 2 : ℝ) * cfg.T0 ^ 2 * cfg.d0 + cfg.z * cfg.betaT * cfg.T0 + 2 * cfg.kap0Max
def nmLo (cfg : OdeCfg) : ℝ := (cfg.nm : ℝ) - cfg.errHi
def nmHi (cfg : OdeCfg) : ℝ := (cfg.nm : ℝ) + cfg.z
def M0Hi (cfg : OdeCfg) : ℝ := (3 / 2 : ℝ) / (cfg.qLoC * cfg.T0 ^ 2) + 1
def M1Lo (cfg : OdeCfg) : ℝ := cfg.nmLo / ((1 / 2 : ℝ) * cfg.T0 ^ 2) - 1
def M1Hi (cfg : OdeCfg) : ℝ := cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) + 1
def MKHi (cfg : OdeCfg) : ℝ := cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) + 1
def MZMin (cfg : OdeCfg) : ℝ := cfg.nmLo / (cfg.z * cfg.lam0)
def PFracLo (cfg : OdeCfg) : ℝ := 1 - 1 / cfg.MZMin
def PzLo (cfg : OdeCfg) : ℝ := cfg.PFracLo * cfg.nmLo / cfg.lam0
def PzAdvLo (cfg : OdeCfg) : ℝ := cfg.PzLo - ((cfg.nm : ℝ) - 1) * cfg.T0 * cfg.z
def cPAdv (cfg : OdeCfg) : ℝ := cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0)
def odeLoFac (cfg : OdeCfg) : ℝ := 3 * cfg.sMin ^ 3 / (1 + cfg.sMin + cfg.sMin ^ 2)
def LSegLo (cfg : OdeCfg) : ℝ :=
  cfg.cPAdv * cfg.odeLoFac * ((1 / cfg.Tlo ^ 3 - 1 / cfg.T1Lo ^ 3) / 3)
def I3 (cfg : OdeCfg) : ℝ := (1 / cfg.TendLo ^ 2 - 1 / cfg.T0 ^ 2) / 2
def I4 (cfg : OdeCfg) : ℝ := (1 / cfg.TendLo ^ 3 - 1 / cfg.T0 ^ 3) / 3
def I5 (cfg : OdeCfg) : ℝ := (1 / cfg.TendLo ^ 4 - 1 / cfg.T0 ^ 4) / 4
def wEtaT (cfg : OdeCfg) : ℝ := 1 + (1 / 2 : ℝ) * cfg.T0 * cfg.d0
def eRT (cfg : OdeCfg) : ℝ := max (cfg.z / cfg.TendLo) (cfg.wEtaT + cfg.z * cfg.betaT)
def wBlk0 (cfg : OdeCfg) : ℝ :=
  cfg.M0Hi * cfg.betaT * cfg.T0 +
    ((3 / 2 : ℝ) + (1 / 2 : ℝ) * cfg.T0 ^ 2) / cfg.z * (cfg.T0 * cfg.wEtaT) +
    (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z)
def cI3 (cfg : OdeCfg) : ℝ :=
  ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * cfg.wEtaT + cfg.betaT * cfg.z +
    (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0) / cfg.qLoC ^ 2
def cI5 (cfg : OdeCfg) : ℝ := cfg.nmHi * cfg.betaT * cfg.z / cfg.qLoC ^ 3
def wSeam (cfg : OdeCfg) : ℝ :=
  (1 / 2 + cfg.T0) * (cfg.MKHi - cfg.M1Lo) +
    (cfg.z / cfg.qLoC ^ 2) * cfg.I4 +
    (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) * cfg.I5
def wTerm (cfg : OdeCfg) : ℝ :=
  (1 / 2 : ℝ) * cfg.kap0Max + cfg.T0 ^ 2 / 2 + cfg.z * cfg.lam0 ^ 2 / 2
def hRMax (cfg : OdeCfg) : ℝ := cfg.MKHi + 2
def wWall (cfg : OdeCfg) : ℝ :=
  cfg.c_w * (cfg.M1Hi + 2 + cfg.hRMax) + 4 * cfg.ov_w
def wLCap (cfg : OdeCfg) : ℝ := cfg.χ_w + 1
def wRCap (cfg : OdeCfg) : ℝ := cfg.χ_w + 2 + cfg.betaT * cfg.T0 + cfg.T0 * cfg.hRMax
def wCap (cfg : OdeCfg) : ℝ :=
  cfg.wLCap * (1 + cfg.z * cfg.wLCap) +
    cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0
def wSlab (cfg : OdeCfg) : ℝ :=
  cfg.wBlk0 + cfg.cI3 * cfg.I3 + cfg.cI5 * cfg.I5 + cfg.wSeam + cfg.wTerm + cfg.wWall + cfg.wCap
def cFull (cfg : OdeCfg) : ℝ := cfg.wSlab / cfg.LSegLo
def cPart (cfg : OdeCfg) : ℝ :=
  cfg.lam0 * cfg.wEtaT * cfg.T0 +
    (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z +
    (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2 / cfg.PzLo +
    (cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
      1 + 1 / (8 * cfg.TendLo)) * (cfg.z / cfg.PzLo) +
    (1 / 2 + cfg.T0) * (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
      (cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) +
      cfg.z / cfg.PzLo)
def wSmallThresh (cfg : OdeCfg) : ℝ :=
  2 * cfg.χ_w + cfg.T0 * (cfg.M0Hi + 2) + cfg.betaT * cfg.T0 + 8
def wBlk0Fix (cfg : OdeCfg) : ℝ :=
  cfg.lam0 * cfg.wEtaT * cfg.T0 +
    cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.T0) +
    (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) + cfg.wTerm
def wFix (cfg : OdeCfg) : ℝ :=
  max (cfg.wBlk0Fix + cfg.wWall + cfg.wCap) ((1 + cfg.z / 2) * cfg.wSmallThresh)
def chiNeed (cfg : OdeCfg) : ℝ := cfg.d0 * (cfg.MKHi + 4) + cfg.z * (cfg.χ_w + 2) + 4

/-- Validity hypotheses for an ODE-glide configuration (pure rational/real inequalities). -/
structure Valid (cfg : OdeCfg) : Prop where
  hT0_pos : 0 < cfg.T0
  hT0_le : cfg.T0 ≤ 1 / 4
  hr_pos : 0 < cfg.r
  hr_lt1 : cfg.r < 1
  hnm_ge2 : 2 ≤ cfg.nm
  hz_pos : 0 < cfg.z
  hz_lt_Tlo : cfg.z < cfg.Tlo
  hχw_nn : 0 ≤ cfg.χ_w
  hcw_nn : 0 ≤ cfg.c_w
  hovw_nn : 0 ≤ cfg.ov_w
  hrho_lt : cfg.rhoMax < 1 / 4
  hnmLo_pos : (1 / 2 : ℝ) < cfg.nmLo
  hT1_gt : cfg.Tlo < cfg.T1Lo
  hTend_pos : (1 / 2 : ℝ) * cfg.Tlo ≤ cfg.TendLo
  hMZ_ge : 4 ≤ cfg.MZMin
  hPzAdv_pos : 0 < cfg.PzAdvLo
  hDrop0 : (cfg.nm : ℝ) + 1 ≤ (cfg.nmLo - 3 / 2) / ((1 / 2 : ℝ) * cfg.T0 ^ 2)
  hDropStep :
    cfg.d0 / (2 * cfg.qLoC) + cfg.z * cfg.betaT / (cfg.qLoC * cfg.TendLo) +
      cfg.T0 ^ 2 * cfg.d0 / cfg.z + cfg.z / (cfg.qLoC * cfg.TendLo ^ 2) + (cfg.nm : ℝ) + 1 ≤
    cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z)
  hP0_gt : cfg.T0 * cfg.M0Hi + 2 ≤ ((1 / 2 : ℝ) / (cfg.z * cfg.lam0) - 1)
  hDropY0 : 3 + cfg.z * (cfg.χ_w + 1) ≤ 1 / cfg.T0 ^ 2
  hLSeg_pos : 0 < cfg.LSegLo

/-- Basic positivity and ordering consequences of `cfg.Valid`. -/
theorem Valid.basics {cfg : OdeCfg} (hV : cfg.Valid) :
    (1 < cfg.lam0 ∧ cfg.lam0 ≤ 1 + cfg.T0 ^ 2 / 2 ∧ 0 < cfg.qLoC ∧ cfg.qLoC ≤ 1 / 2) ∧
    (1 ≤ cfg.d0 ∧ cfg.d0 ≤ 17 / 16 ∧ 0 < cfg.Tlo ∧ cfg.Tlo < cfg.T0) ∧
    (0 < cfg.kap0Max ∧ 0 < cfg.rhoMax ∧ 3 / 4 < cfg.sMin ∧ cfg.sMin < 1) ∧
    (0 < cfg.TendLo ∧ cfg.TendLo < cfg.Tlo ∧ cfg.z < cfg.T0 ∧ cfg.z ≤ 1 / 4) := by
  have hT0 := hV.hT0_pos; have hT1 := hV.hT0_le
  have hz0 := hV.hz_pos; have hr0 := hV.hr_pos; have hr1 := hV.hr_lt1
  have hTlo_pos : 0 < cfg.Tlo := mul_pos hr0 hT0
  have hTlo_lt : cfg.Tlo < cfg.T0 := by unfold Tlo; nlinarith
  have hz_lt_T0 : cfg.z < cfg.T0 := lt_trans hV.hz_lt_Tlo hTlo_lt
  have hz1 : cfg.z ≤ 1 / 4 := by linarith
  have hlam_gt1 : 1 < cfg.lam0 := by
    unfold lam0
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (1 + cfg.T0 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hlam_le : cfg.lam0 ≤ 1 + cfg.T0 ^ 2 / 2 := by
    unfold lam0
    calc Real.sqrt (1 + cfg.T0 ^ 2) ≤ Real.sqrt ((1 + cfg.T0 ^ 2 / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + cfg.T0 ^ 2 / 2 := Real.sqrt_sq (by positivity)
  have hqLoC_pos : 0 < cfg.qLoC := by unfold qLoC; positivity
  have hqLoC_le : cfg.qLoC ≤ 1 / 2 := by
    unfold qLoC; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hd0_ge1 : 1 ≤ cfg.d0 := by unfold d0; nlinarith
  have hd0_le : cfg.d0 ≤ 17 / 16 := by unfold d0; nlinarith
  have hkap_pos : 0 < cfg.kap0Max := by unfold kap0Max; positivity
  have hrho_pos : 0 < cfg.rhoMax := div_pos hkap_pos hT0
  have hsMin_gt : 3 / 4 < cfg.sMin := by unfold sMin; linarith [hV.hrho_lt]
  have hsMin_lt1 : cfg.sMin < 1 := by unfold sMin; linarith
  have hTend_pos : 0 < cfg.TendLo := by linarith [hV.hTend_pos]
  have hTend_lt : cfg.TendLo < cfg.Tlo := by
    unfold TendLo
    have : 0 < (1 / 4 : ℝ) * cfg.Tlo ^ 4 * cfg.d0 / cfg.z := by positivity
    linarith
  exact ⟨⟨hlam_gt1, hlam_le, hqLoC_pos, hqLoC_le⟩,
    ⟨hd0_ge1, hd0_le, hTlo_pos, hTlo_lt⟩,
    ⟨hkap_pos, hrho_pos, hsMin_gt, hsMin_lt1⟩,
    ⟨hTend_pos, hTend_lt, hz_lt_T0, hz1⟩⟩

/-- Clamped slope keeping `T` inside `[TendLo / 2, 1/4]` for total recursive definitions. -/
def clampT (cfg : OdeCfg) (T : ℝ) : ℝ :=
  min (max (cfg.TendLo / 2) T) (1 / 4)

theorem clampT_pos {cfg : OdeCfg} (hV : cfg.Valid) (T : ℝ) : 0 < cfg.clampT T := by
  have hTend := hV.basics.2.2.2.1
  unfold clampT
  exact lt_min (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (by norm_num)

theorem clampT_le (cfg : OdeCfg) (T : ℝ) : cfg.clampT T ≤ 1 / 4 :=
  min_le_right _ _

theorem clampT_eq_self {cfg : OdeCfg} {T : ℝ} (hlo : cfg.TendLo ≤ T) (hhi : T ≤ cfg.T0)
    (hV : cfg.Valid) : cfg.clampT T = T := by
  have hTend := hV.basics.2.2.2.1
  unfold clampT
  rw [max_eq_right (by linarith), min_eq_left (hhi.trans hV.hT0_le)]

/-- Deterministic ODE-glide chain state `(C_m, T_m, N_m)` on `rightTrapezoid χ' z _`. -/
def chainStep (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (st : ℝ × ℝ × ℕ) : ℝ × ℝ × ℕ :=
  let C := st.1
  let T := st.2.1
  let N := st.2.2
  let Tc := cfg.clampT T
  let B := mkBentCutParams (cfg.clampT_pos hV T) (cfg.clampT_le T) hV.hz_pos hV.basics.2.2.2.2.2.2
  let r := (χ' + cfg.z * C - B.w) / B.d
  let M := Nat.ceil (((N : ℝ) - r) / B.q)
  let Y := N - M
  let s := C - Tc * (Y : ℝ)
  let P := Nat.floor ((M : ℝ) * B.Z)
  (s + (P : ℝ) + B.c0 + B.T' * (Y : ℝ), B.T', N + cfg.nm)

def chainState (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) : ℕ → ℝ × ℝ × ℕ
  | 0 =>
    let H_left := Nat.floor χ'
    let C0 := cfg.T0 * (H_left : ℝ) + cfg.χ_w + 1
    let B0 := mkBentCutParams hV.hT0_pos hV.hT0_le hV.hz_pos hV.basics.2.2.2.2.2.2
    let r0 := (χ' + cfg.z * C0 - B0.w) / B0.d
    (C0, cfg.T0, Nat.ceil (r0 + 1 / 2))
  | m + 1 => cfg.chainStep hV χ' (cfg.chainState hV χ' m)

def C_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ := (cfg.chainState hV χ' m).1
def T_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ := (cfg.chainState hV χ' m).2.1
def N_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℕ := (cfg.chainState hV χ' m).2.2

def B_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) :
    BentCutParams (cfg.clampT (cfg.T_seq hV χ' m)) cfg.z :=
  mkBentCutParams (cfg.clampT_pos hV _) (cfg.clampT_le _) hV.hz_pos hV.basics.2.2.2.2.2.2

def r_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ :=
  (χ' + cfg.z * cfg.C_seq hV χ' m - (cfg.B_seq hV χ' m).w) / (cfg.B_seq hV χ' m).d

def M_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (((cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m) / (cfg.B_seq hV χ' m).q)

def Y_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℕ :=
  cfg.N_seq hV χ' m - cfg.M_seq hV χ' m

def s_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ :=
  cfg.C_seq hV χ' m - cfg.clampT (cfg.T_seq hV χ' m) * (cfg.Y_seq hV χ' m : ℝ)

def P_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℕ :=
  Nat.floor ((cfg.M_seq hV χ' m : ℝ) * (cfg.B_seq hV χ' m).Z)

def η_seq (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ :=
  (χ' - (cfg.Y_seq hV χ' m : ℝ)) + cfg.z * cfg.s_seq hV χ' m -
    (cfg.M_seq hV χ' m : ℝ) * (cfg.B_seq hV χ' m).a * (cfg.B_seq hV χ' m).d -
    (cfg.B_seq hV χ' m).w

/-- Per-block chain invariant holding at every index `m` provided `T_seq j > Tlo` for all `j < m`. -/
structure StepInv (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : Prop where
  hT_lo : cfg.TendLo ≤ cfg.T_seq hV χ' m
  hT_hi : cfg.T_seq hV χ' m ≤ cfg.T0
  hNr_lo : (if m = 0 then (1 / 2 : ℝ) else cfg.nmLo) ≤ (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m
  hNr_hi : (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m ≤ (if m = 0 then (3 / 2 : ℝ) else cfg.nmHi)
  hM_ge1 : 1 ≤ cfg.M_seq hV χ' m
  hMN : cfg.M_seq hV χ' m ≤ cfg.N_seq hV χ' m
  hM_le : (cfg.M_seq hV χ' m : ℝ) ≤ (if m = 0 then cfg.M0Hi else cfg.MKHi)
  hY_le_H : cfg.Y_seq hV χ' m ≤ Nat.floor χ'
  hη_nn : 0 ≤ cfg.η_seq hV χ' m
  hη_lt : cfg.η_seq hV χ' m < (cfg.B_seq hV χ' m).q * (cfg.B_seq hV χ' m).d
  hP_ge1 : 1 ≤ cfg.P_seq hV χ' m
  hs_ge : cfg.χ_w + 1 ≤ cfg.s_seq hV χ' m

/-! ## Section 3: Chain Invariants, Monotone Drop, and Prefix Assembly -/

/-- Helper: `B_seq` agrees with `mkBentCutParams` whenever `T_seq m ∈ [TendLo, T0]`. -/
private theorem B_seq_clamp {cfg : OdeCfg} (hV : cfg.Valid) (χ' : ℝ) {m : ℕ}
    (hlo : cfg.TendLo ≤ cfg.T_seq hV χ' m) (hhi : cfg.T_seq hV χ' m ≤ cfg.T0) :
    cfg.clampT (cfg.T_seq hV χ' m) = cfg.T_seq hV χ' m :=
  cfg.clampT_eq_self hlo hhi hV

/-- Helper: equal slopes give equal `w` and `d` fields without dependent casts. -/
private theorem mkBentCutParams_wd_eq {T1 T2 z : ℝ} (hT1 : 0 < T1) (hT1' : T1 ≤ 1 / 4)
    (hT2 : 0 < T2) (hT2' : T2 ≤ 1 / 4) (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) (heq : T1 = T2) :
    (mkBentCutParams hT1 hT1' hz0 hz1).w = (mkBentCutParams hT2 hT2' hz0 hz1).w ∧
    (mkBentCutParams hT1 hT1' hz0 hz1).d = (mkBentCutParams hT2 hT2' hz0 hz1).d := by
  subst heq; exact ⟨rfl, rfl⟩

/-- Basic bounds on `B_seq m` whenever `T_seq m ∈ [TendLo, T0]`. -/
private theorem B_seq_bounds {cfg : OdeCfg} (hV : cfg.Valid) (χ' : ℝ) {m : ℕ}
    (hlo : cfg.TendLo ≤ cfg.T_seq hV χ' m) (hhi : cfg.T_seq hV χ' m ≤ cfg.T0) :
    let T := cfg.T_seq hV χ' m
    let B := cfg.B_seq hV χ' m
    (1 < B.lam ∧ B.lam ≤ cfg.lam0) ∧
    (cfg.qLoC * T ^ 2 ≤ B.q ∧ B.q ≤ (1 / 2 : ℝ) * T ^ 2 ∧ 0 < B.q) ∧
    (1 ≤ B.d ∧ B.d ≤ cfg.d0 ∧ 0 ≤ B.w ∧ B.w ≤ T) ∧
    (0 < B.Z ∧ cfg.qLoC ^ 2 * T ^ 4 / cfg.z ≤ B.κ ∧ B.κ ≤ (1 / 4 : ℝ) * T ^ 4 * cfg.d0 / cfg.z ∧
      B.κ ≤ cfg.kap0Max ∧ B.κ ≤ cfg.rhoMax * T ∧ cfg.sMin * T ≤ B.T' ∧
      B.c0 ≤ cfg.betaT * T ∧ 0 < B.c0) := by
  intro T B
  have hbas := hV.basics
  have hqLoC_pos := hbas.1.2.2.1
  have hT_pos : 0 < T := lt_of_lt_of_le hbas.2.2.2.1 hlo
  have hz0 := hV.hz_pos; have hz1 := hbas.2.2.2.2.2.2
  have hTc : cfg.clampT T = T := cfg.clampT_eq_self hlo hhi hV
  have hid := bentCutParams_identities (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1
  have hqbd := bentCut_q_bounds_of_le (cfg.clampT_pos hV T) (by rw [hTc]; exact hhi) hV.hT0_le hz0 hz1
  have hlam_gt1 : 1 < B.lam := hid.1.1
  have hlam_leT : B.lam ≤ 1 + T ^ 2 / 2 := by
    calc B.lam ≤ 1 + cfg.clampT T ^ 2 / 2 := hid.1.2.1
      _ = 1 + T ^ 2 / 2 := by rw [hTc]
  have hlam_le0 : B.lam ≤ cfg.lam0 := hqbd.2.2
  have hq_lo : cfg.qLoC * T ^ 2 ≤ B.q := by
    have h1 : T ^ 2 / (cfg.lam0 * (cfg.lam0 + 1)) ≤ B.q := by
      calc T ^ 2 / (cfg.lam0 * (cfg.lam0 + 1)) = cfg.clampT T ^ 2 / (cfg.lam0 * (cfg.lam0 + 1)) := by rw [hTc]
        _ ≤ B.q := hqbd.1
    unfold qLoC
    linarith only [h1, show T ^ 2 / (cfg.lam0 * (cfg.lam0 + 1)) = 1 / (cfg.lam0 * (cfg.lam0 + 1)) * T ^ 2 by ring]
  have hq_hi : B.q ≤ (1 / 2 : ℝ) * T ^ 2 := by
    calc B.q ≤ (1 / 2 : ℝ) * cfg.clampT T ^ 2 := hqbd.2.1
      _ = (1 / 2 : ℝ) * T ^ 2 := by rw [hTc]
  have hq_pos : 0 < B.q := by nlinarith only [hq_lo, hqLoC_pos, sq_pos_of_pos hT_pos]
  have hd_ge1 : 1 ≤ B.d := hid.2.2.2.1.1
  have hd_le0 : B.d ≤ cfg.d0 := by
    have hdef : B.d = 1 + cfg.z * cfg.clampT T := rfl
    unfold d0; nlinarith only [hdef, hTc, hhi, hz0]
  have hw_nn : 0 ≤ B.w := hid.2.2.2.1.2.2.1
  have hw_le : B.w ≤ T := by
    calc B.w ≤ cfg.clampT T := hid.2.2.2.1.2.2.2
      _ = T := hTc
  have hZ_pos : 0 < B.Z := hid.2.2.2.2.1
  have hκ_eq : B.κ = B.q ^ 2 * B.d / cfg.z := hid.2.2.2.2.2.1
  have hκ_lo : cfg.qLoC ^ 2 * T ^ 4 / cfg.z ≤ B.κ := by
    rw [hκ_eq]
    have h1 : (cfg.qLoC * T ^ 2) ^ 2 ≤ B.q ^ 2 := pow_le_pow_left₀ (by positivity) hq_lo 2
    have h2 : (cfg.qLoC * T ^ 2) ^ 2 = cfg.qLoC ^ 2 * T ^ 4 := by ring
    have h3 : cfg.qLoC ^ 2 * T ^ 4 ≤ B.q ^ 2 * B.d := by nlinarith only [h1, h2, hd_ge1, sq_nonneg B.q]
    exact div_le_div_of_nonneg_right h3 hz0.le
  have hκ_hi : B.κ ≤ (1 / 4 : ℝ) * T ^ 4 * cfg.d0 / cfg.z := by
    rw [hκ_eq]
    have h1 : B.q ^ 2 ≤ ((1 / 2 : ℝ) * T ^ 2) ^ 2 := pow_le_pow_left₀ hq_pos.le hq_hi 2
    have h2 : ((1 / 2 : ℝ) * T ^ 2) ^ 2 = (1 / 4 : ℝ) * T ^ 4 := by ring
    have h3 : B.q ^ 2 * B.d ≤ (1 / 4 : ℝ) * T ^ 4 * cfg.d0 := by
      nlinarith only [h1, h2, hd_ge1, hd_le0, sq_nonneg B.q]
    exact div_le_div_of_nonneg_right h3 hz0.le
  have hT4_le : T ^ 4 ≤ cfg.T0 ^ 4 := pow_le_pow_left₀ hT_pos.le hhi 4
  have hκ_le_max : B.κ ≤ cfg.kap0Max := by
    unfold kap0Max
    exact hκ_hi.trans (div_le_div_of_nonneg_right (by nlinarith only [hT4_le, hbas.2.1.1]) hz0.le)
  have hκ_rho : B.κ ≤ cfg.rhoMax * T := by
    unfold rhoMax kap0Max
    have hT3 : T ^ 3 ≤ cfg.T0 ^ 3 := pow_le_pow_left₀ hT_pos.le hhi 3
    have h1 : (1 / 4 : ℝ) * T ^ 4 * cfg.d0 / cfg.z = ((1 / 4 : ℝ) * T ^ 3 * cfg.d0 / cfg.z) * T := by ring
    have h2 : (1 / 4 : ℝ) * T ^ 3 * cfg.d0 / cfg.z ≤ (1 / 4 : ℝ) * cfg.T0 ^ 4 * cfg.d0 / cfg.z / cfg.T0 := by
      rw [show (1 / 4 : ℝ) * cfg.T0 ^ 4 * cfg.d0 / cfg.z / cfg.T0 = (1 / 4 : ℝ) * cfg.T0 ^ 3 * cfg.d0 / cfg.z by
        field_simp [hV.hT0_pos.ne', hz0.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith only [hT3, hbas.2.1.1]) hz0.le
    calc B.κ ≤ (1 / 4 : ℝ) * T ^ 4 * cfg.d0 / cfg.z := hκ_hi
      _ = ((1 / 4 : ℝ) * T ^ 3 * cfg.d0 / cfg.z) * T := h1
      _ ≤ ((1 / 4 : ℝ) * cfg.T0 ^ 4 * cfg.d0 / cfg.z / cfg.T0) * T := mul_le_mul_of_nonneg_right h2 hT_pos.le
  have hT'_lo : cfg.sMin * T ≤ B.T' := by
    have hdef : B.T' = cfg.clampT T - B.κ := rfl
    unfold sMin; linarith only [hdef, hTc, hκ_rho]
  have hc0_le : B.c0 ≤ cfg.betaT * T := by
    have hdef : B.c0 = cfg.clampT T + (B.lam - 1) + B.κ := rfl
    unfold betaT; nlinarith only [hdef, hTc, hlam_leT, hκ_rho, hT_pos, hhi]
  have hc0_pos : 0 < B.c0 := by
    have hdef : B.c0 = cfg.clampT T + (B.lam - 1) + B.κ := rfl
    have hκ_pos : 0 < B.κ := lt_of_lt_of_le (by positivity) hκ_lo
    linarith only [hdef, hTc, hT_pos, hlam_gt1, hκ_pos]
  exact ⟨⟨hlam_gt1, hlam_le0⟩, ⟨hq_lo, hq_hi, hq_pos⟩, ⟨hd_ge1, hd_le0, hw_nn, hw_le⟩,
    ⟨hZ_pos, hκ_lo, hκ_hi, hκ_le_max, hκ_rho, hT'_lo, hc0_le, hc0_pos⟩⟩

/-- Base invariant at `m = 0` for any `χ' ≥ cfg.chiNeed`. -/
theorem stepInv_zero {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ') :
    cfg.StepInv hV χ' 0 := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, hTlo_pos, hTlo_lt⟩,
    ⟨_, _, _, _⟩, ⟨hTend_pos, hTend_lt, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hT0_eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
  have hT0_ge_Tend : cfg.TendLo ≤ cfg.T_seq hV χ' 0 := by rw [hT0_eq]; linarith only [hTlo_lt, hTend_lt]
  have hTc0 : cfg.clampT cfg.T0 = cfg.T0 := cfg.clampT_eq_self (by linarith only [hTlo_lt, hTend_lt]) le_rfl hV
  rcases cfg.B_seq_bounds hV χ' (m := 0) hT0_ge_Tend (by rw [hT0_eq]) with
    ⟨⟨hlam_gt, hlam_le⟩, ⟨hq_lo0, hq_hi0, hq0_pos⟩, ⟨hd_ge, hd_le, hw_nn, hw_le0⟩, _⟩
  have hT0_sq : cfg.T_seq hV χ' 0 ^ 2 = cfg.T0 ^ 2 := by rw [hT0_eq]
  have hq_lo : cfg.qLoC * cfg.T0 ^ 2 ≤ (cfg.B_seq hV χ' 0).q := by rw [← hT0_sq]; exact hq_lo0
  have hq_hi : (cfg.B_seq hV χ' 0).q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 := by rw [← hT0_sq]; exact hq_hi0
  have hw_le : (cfg.B_seq hV χ' 0).w ≤ cfg.T0 := by linarith only [hw_le0, hT0_eq]
  set B0 := cfg.B_seq hV χ' 0
  set H_left := Nat.floor χ'
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold MKHi nmHi; have := hV.hnm_ge2; positivity
  have hχ_nn : 0 ≤ χ' := by
    have h1 : 0 ≤ cfg.chiNeed := by unfold chiNeed; nlinarith only [hd0_ge, hMKHi_nn, hz0, hV.hχw_nn]
    linarith only [h1, hχ]
  have hH_le : (H_left : ℝ) ≤ χ' := Nat.floor_le hχ_nn
  have hH_gt : χ' - 1 < (H_left : ℝ) := by dsimp only [H_left]; linarith only [Nat.lt_floor_add_one χ']
  have hC0_eq : cfg.C_seq hV χ' 0 = cfg.T0 * (H_left : ℝ) + cfg.χ_w + 1 := rfl
  have hr0_eq_init : cfg.r_seq hV χ' 0 =
      (χ' + cfg.z * cfg.C_seq hV χ' 0 - (mkBentCutParams hV.hT0_pos hV.hT0_le hz0 hz1).w) /
        (mkBentCutParams hV.hT0_pos hV.hT0_le hz0 hz1).d := by
    dsimp only [r_seq, B_seq]
    have hwd := mkBentCutParams_wd_eq (cfg.clampT_pos hV (cfg.T_seq hV χ' 0))
      (cfg.clampT_le (cfg.T_seq hV χ' 0)) hV.hT0_pos hV.hT0_le hz0 hz1 (by rw [hT0_eq, hTc0])
    rw [hwd.1, hwd.2]
  have hN0_eq : cfg.N_seq hV χ' 0 = Nat.ceil (cfg.r_seq hV χ' 0 + 1 / 2) := by
    dsimp only [N_seq, chainState]; rw [hr0_eq_init]; rfl
  have hr0_ge : cfg.MKHi + 2 ≤ cfg.r_seq hV χ' 0 := by
    dsimp only [r_seq]
    rw [le_div_iff₀ (by linarith only [hd_ge] : 0 < B0.d), hC0_eq]
    have h1 : (cfg.MKHi + 2) * B0.d ≤ (cfg.MKHi + 2) * cfg.d0 :=
      mul_le_mul_of_nonneg_left hd_le (by linarith only [hMKHi_nn])
    unfold chiNeed at hχ
    have h2 : 0 ≤ cfg.z * (cfg.T0 * (H_left : ℝ) + cfg.χ_w + 1) :=
      mul_nonneg hz0.le (by linarith only [mul_nonneg hT0.le (Nat.cast_nonneg (α := ℝ) H_left), hV.hχw_nn])
    have h3 : 0 ≤ cfg.z * (cfg.χ_w + 2) := by nlinarith only [hz0, hV.hχw_nn]
    nlinarith only [h1, hχ, h2, h3, hw_le, hV.hT0_le, hd0_ge]
  have hNr_lo : (1 / 2 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 := by
    rw [hN0_eq]; linarith only [Nat.le_ceil (cfg.r_seq hV χ' 0 + 1 / 2)]
  have hNr_hi : (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 ≤ 3 / 2 := by
    rw [hN0_eq]
    have hnn : 0 ≤ cfg.r_seq hV χ' 0 + 1 / 2 := by linarith only [hr0_ge, hMKHi_nn]
    linarith only [Nat.ceil_lt_add_one hnn]
  have hM0_ge_div : ((cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0) / B0.q ≤ (cfg.M_seq hV χ' 0 : ℝ) :=
    Nat.le_ceil _
  have hM0_lt_div : (cfg.M_seq hV χ' 0 : ℝ) < ((cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0) / B0.q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hNr_lo]) hq0_pos.le)
  have hM0_ge_invT2 : 1 / cfg.T0 ^ 2 ≤ (cfg.M_seq hV χ' 0 : ℝ) := by
    have h1 : 1 / cfg.T0 ^ 2 = (1 / 2 : ℝ) / ((1 / 2 : ℝ) * cfg.T0 ^ 2) := by ring
    rw [h1]
    exact (div_le_div₀ (by linarith only [hNr_lo]) hNr_lo hq0_pos hq_hi).trans hM0_ge_div
  have hM0_ge1 : 1 ≤ cfg.M_seq hV χ' 0 := by
    have : (1 : ℝ) ≤ 1 / cfg.T0 ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hT0)]; nlinarith only [hT0, hV.hT0_le]
    exact_mod_cast (this.trans hM0_ge_invT2)
  have hM0_le : (cfg.M_seq hV χ' 0 : ℝ) ≤ cfg.M0Hi := by
    have h1 : ((cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0) / B0.q ≤
        (3 / 2 : ℝ) / (cfg.qLoC * cfg.T0 ^ 2) :=
      div_le_div₀ (by norm_num) hNr_hi (by positivity) hq_lo
    unfold M0Hi; linarith only [hM0_lt_div, h1]
  have hM0_le_MK : cfg.M0Hi ≤ cfg.MKHi := by
    unfold M0Hi MKHi
    have h1 : (3 / 2 : ℝ) ≤ cfg.nmHi := by
      unfold nmHi
      have hnm2 : (2 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast hV.hnm_ge2
      linarith only [hnm2, hz0]
    have h2 : cfg.qLoC * cfg.TendLo ^ 2 ≤ cfg.qLoC * cfg.T0 ^ 2 := by
      have : cfg.TendLo ≤ cfg.T0 := by linarith only [hTlo_lt, hTend_lt]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le this 2) hqLoC_pos.le
    linarith only [div_le_div₀ (by linarith only [h1]) h1 (by positivity) h2]
  have hMN0 : cfg.M_seq hV χ' 0 ≤ cfg.N_seq hV χ' 0 := by
    have : (cfg.M_seq hV χ' 0 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) := by linarith only [hM0_le, hM0_le_MK, hr0_ge, hNr_lo]
    exact_mod_cast this
  have hY0_cast : (cfg.Y_seq hV χ' 0 : ℝ) = (cfg.N_seq hV χ' 0 : ℝ) - (cfg.M_seq hV χ' 0 : ℝ) :=
    Nat.cast_sub hMN0
  have hY0_le_H : cfg.Y_seq hV χ' 0 ≤ H_left := by
    have hr0_le_H : cfg.r_seq hV χ' 0 ≤ (H_left : ℝ) + 1 + cfg.z * (cfg.χ_w + 1) := by
      dsimp only [r_seq]; rw [div_le_iff₀ (by linarith only [hd_ge] : 0 < B0.d), hC0_eq]
      have h1 : (H_left : ℝ) * B0.d = (H_left : ℝ) + cfg.z * (cfg.T0 * (H_left : ℝ)) := by
        change (H_left : ℝ) * (1 + cfg.z * cfg.clampT (cfg.T_seq hV χ' 0)) = _
        rw [hT0_eq, hTc0]; ring
      have h2 : 1 + cfg.z * (cfg.χ_w + 1) ≤ (1 + cfg.z * (cfg.χ_w + 1)) * B0.d := by
        nlinarith only [hd_ge, show 0 ≤ cfg.z * (cfg.χ_w + 1) by nlinarith only [hz0, hV.hχw_nn]]
      linarith only [h1, h2, hH_gt, hw_nn]
    have hY_R : (cfg.Y_seq hV χ' 0 : ℝ) ≤ (H_left : ℝ) := by
      linarith only [hY0_cast, hNr_hi, hr0_le_H, hM0_ge_invT2, hV.hDropY0]
    exact_mod_cast hY_R
  have hη0_eq : cfg.η_seq hV χ' 0 = B0.d * (cfg.r_seq hV χ' 0 - (cfg.N_seq hV χ' 0 : ℝ) + (cfg.M_seq hV χ' 0 : ℝ) * B0.q) := by
    have h1 : χ' + cfg.z * cfg.C_seq hV χ' 0 - B0.w = cfg.r_seq hV χ' 0 * B0.d :=
      (div_eq_iff (by linarith only [hd_ge] : B0.d ≠ 0)).mp rfl
    have hid0 := bentCutParams_identities (cfg.clampT_pos hV (cfg.T_seq hV χ' 0))
      (cfg.clampT_le (cfg.T_seq hV χ' 0)) hz0 hz1
    have haq_sum0 : B0.a + B0.q = 1 := hid0.2.1.2.2.2.2.2
    have haq0 : B0.a = 1 - B0.q := by linarith only [haq_sum0]
    dsimp only [η_seq, s_seq]
    have h2 : (χ' - (cfg.Y_seq hV χ' 0 : ℝ)) +
        cfg.z * (cfg.C_seq hV χ' 0 - cfg.clampT (cfg.T_seq hV χ' 0) * (cfg.Y_seq hV χ' 0 : ℝ)) -
        (cfg.M_seq hV χ' 0 : ℝ) * B0.a * B0.d - B0.w =
        (χ' + cfg.z * cfg.C_seq hV χ' 0 - B0.w) - (cfg.Y_seq hV χ' 0 : ℝ) * B0.d -
        (cfg.M_seq hV χ' 0 : ℝ) * B0.a * B0.d := by
      change _ = _ - (cfg.Y_seq hV χ' 0 : ℝ) * (1 + cfg.z * cfg.clampT (cfg.T_seq hV χ' 0)) - _; ring
    rw [h2, h1, hY0_cast, haq0]; ring
  have hη0_nn : 0 ≤ cfg.η_seq hV χ' 0 := by
    rw [hη0_eq]
    exact mul_nonneg (by linarith only [hd_ge]) (by linarith only [(div_le_iff₀ hq0_pos).mp hM0_ge_div])
  have hη0_lt : cfg.η_seq hV χ' 0 < B0.q * B0.d := by
    rw [hη0_eq]
    have h1 : cfg.r_seq hV χ' 0 - (cfg.N_seq hV χ' 0 : ℝ) + (cfg.M_seq hV χ' 0 : ℝ) * B0.q < B0.q := by
      have := (lt_div_iff₀ hq0_pos).mp (by linarith only [hM0_lt_div] : (cfg.M_seq hV χ' 0 : ℝ) - 1 < _)
      linarith only [this]
    nlinarith only [h1, hd_ge]
  have hP0_ge1 : 1 ≤ cfg.P_seq hV χ' 0 := by
    have hMZ : (1 / 2 : ℝ) / (cfg.z * cfg.lam0) ≤ (cfg.M_seq hV χ' 0 : ℝ) * B0.Z := by
      have hZ : B0.q * B0.d / (cfg.z * B0.lam) = B0.Z := rfl
      have hMq : (1 / 2 : ℝ) ≤ (cfg.M_seq hV χ' 0 : ℝ) * B0.q := by
        linarith only [(div_le_iff₀ hq0_pos).mp hM0_ge_div, hNr_lo]
      have h1 : (1 / 2 : ℝ) / (cfg.z * cfg.lam0) ≤ (cfg.M_seq hV χ' 0 : ℝ) * B0.q * B0.d / (cfg.z * B0.lam) :=
        div_le_div₀ (by positivity) (by nlinarith only [hMq, hd_ge]) (by nlinarith only [hz0, hlam_gt])
          (by nlinarith only [hz0, hlam_le])
      rw [← hZ]
      linarith only [h1, show (cfg.M_seq hV χ' 0 : ℝ) * (B0.q * B0.d / (cfg.z * B0.lam)) =
        (cfg.M_seq hV χ' 0 : ℝ) * B0.q * B0.d / (cfg.z * B0.lam) by ring]
    have hge2 : ((1 : ℕ) : ℝ) ≤ (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).Z := by
      have hM0_nn : 0 ≤ cfg.M0Hi := by unfold M0Hi; positivity
      have : 0 ≤ cfg.T0 * cfg.M0Hi := mul_nonneg hT0.le hM0_nn
      push_cast; linarith only [hV.hP0_gt, hMZ, this]
    exact Nat.le_floor hge2
  have hs0_ge : cfg.χ_w + 1 ≤ cfg.s_seq hV χ' 0 := by
    dsimp only [s_seq]; rw [hT0_eq, hTc0, hC0_eq]
    have : (cfg.Y_seq hV χ' 0 : ℝ) ≤ (H_left : ℝ) := by exact_mod_cast hY0_le_H
    nlinarith only [this, hT0]
  exact ⟨hT0_ge_Tend, by rw [hT0_eq],
    by simpa using hNr_lo, by simpa using hNr_hi, hM0_ge1, hMN0, by simpa using hM0_le,
    hY0_le_H, hη0_nn, hη0_lt, hP0_ge1, hs0_ge⟩

/-- Auxiliary: `N_seq` grows linearly: `N_seq m = N_seq 0 + m * nm`. -/
private theorem N_seq_eq {cfg : OdeCfg} (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) :
    cfg.N_seq hV χ' m = cfg.N_seq hV χ' 0 + m * cfg.nm := by
  induction m with
  | zero => simp
  | succ k ih =>
    change cfg.N_seq hV χ' k + cfg.nm = cfg.N_seq hV χ' 0 + (k + 1) * cfg.nm
    rw [ih]; ring

/-- Nonnegativity of `w(T1) - w(T2)` for `0 < T2 ≤ T1 ≤ 1/4`. -/
private theorem ode_w_mono {T1 T2 z : ℝ} (hT2 : 0 < T2) (h12 : T2 ≤ T1) (hT1 : T1 ≤ 1 / 4)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 4) :
    (mkBentCutParams hT2 (h12.trans hT1) hz0 hz1).w ≤
      (mkBentCutParams (lt_of_lt_of_le hT2 h12) hT1 hz0 hz1).w := by
  have hlip := ode_u_a_lip (by linarith only [hT2, h12] : 0 ≤ T1) hT2.le h12
  change max (T2 / Real.sqrt (1 + T2 ^ 2) - z / Real.sqrt (1 + T2 ^ 2)) 0 ≤
    max (T1 / Real.sqrt (1 + T1 ^ 2) - z / Real.sqrt (1 + T1 ^ 2)) 0
  refine max_le_max_right 0 ?_
  have h1 : (T1 / Real.sqrt (1 + T1 ^ 2) - z / Real.sqrt (1 + T1 ^ 2)) -
      (T2 / Real.sqrt (1 + T2 ^ 2) - z / Real.sqrt (1 + T2 ^ 2)) =
      (T1 / Real.sqrt (1 + T1 ^ 2) - T2 / Real.sqrt (1 + T2 ^ 2)) +
      z * (1 / Real.sqrt (1 + T2 ^ 2) - 1 / Real.sqrt (1 + T1 ^ 2)) := by ring
  nlinarith only [h1, hlip.1, hlip.2.2.1, hz0]

/-- Auxiliary monotone-drop bound `M_seq m + nm ≤ M_seq (m + 1)` extracted from `stepInv_step`. -/
private theorem stepInv_M_jump {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {m : ℕ}
    (hm : cfg.StepInv hV χ' m)
    (hTnext_le_Tm : cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m)
    (hTnext_lo : cfg.TendLo ≤ cfg.T_seq hV χ' (m + 1))
    (hTnext_sub : cfg.T_seq hV χ' (m + 1) = cfg.T_seq hV χ' m - (cfg.B_seq hV χ' m).κ)
    (hr_sub_le_loc : cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' m : ℝ) ≤
      (cfg.B_seq hV χ' m).q * (cfg.B_seq hV χ' m).d + cfg.z * (cfg.B_seq hV χ' m).c0 +
        2 * (cfg.B_seq hV χ' m).κ)
    (hNnext_eq : (cfg.N_seq hV χ' (m + 1) : ℝ) = (cfg.N_seq hV χ' m : ℝ) + (cfg.nm : ℝ))
    (hMn_ge_div : ((cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1)) /
      (cfg.B_seq hV χ' (m + 1)).q ≤ (cfg.M_seq hV χ' (m + 1) : ℝ))
    (hMn_ge_lo : cfg.nmLo / (cfg.B_seq hV χ' (m + 1)).q ≤ (cfg.M_seq hV χ' (m + 1) : ℝ)) :
    (cfg.M_seq hV χ' m : ℝ) + (cfg.nm : ℝ) ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, hqLoC_le⟩, ⟨hd0_ge, _, _, _⟩,
    ⟨_, hrho_pos, hsMin_gt, hsMin_lt⟩, ⟨hTend_pos, _, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  set Tm := cfg.T_seq hV χ' m
  set Tn := cfg.T_seq hV χ' (m + 1)
  set Bm := cfg.B_seq hV χ' m
  set Bn := cfg.B_seq hV χ' (m + 1)
  have hTm_pos : 0 < Tm := lt_of_lt_of_le hTend_pos hm.hT_lo
  have hTnext_le_T0 : Tn ≤ cfg.T0 := hTnext_le_Tm.trans hm.hT_hi
  have hTcm : cfg.clampT Tm = Tm := cfg.clampT_eq_self hm.hT_lo hm.hT_hi hV
  have hTcnext : cfg.clampT Tn = Tn := cfg.clampT_eq_self hTnext_lo hTnext_le_T0 hV
  have hTle_c : cfg.clampT Tn ≤ cfg.clampT Tm := by linarith only [hTcm, hTcnext, hTnext_le_Tm]
  have hsub_c : cfg.clampT Tm - cfg.clampT Tn = Bm.κ := by linarith only [hTcm, hTcnext, hTnext_sub]
  rcases cfg.B_seq_bounds hV χ' hm.hT_lo hm.hT_hi with
    ⟨_, ⟨hqm_lo, hqm_hi, hqm_pos⟩, ⟨hdm_ge, hdm_le, _, _⟩,
     ⟨_, _, _, hκm_max, _, _, hc0m_le, _⟩⟩
  rcases cfg.B_seq_bounds hV χ' hTnext_lo hTnext_le_T0 with ⟨_, ⟨_, _, hqn_pos⟩, _, _⟩
  have hqn_le_qm : Bn.q ≤ Bm.q := by
    have hlip := ode_wq_lip (cfg.clampT_pos hV Tn) hTle_c (cfg.clampT_le Tm) hz0 hz1
    have h1 : 0 ≤ Bm.q - Bn.q := hlip.1
    linarith only [h1]
  have hMm_lt : (cfg.M_seq hV χ' m : ℝ) < ((cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m) / Bm.q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by
      have h1 := hm.hNr_lo; split_ifs at h1 <;> linarith only [h1, hV.hnmLo_pos]) hqm_pos.le)
  by_cases hm0 : m = 0
  · subst hm0
    have hNr0_hi : (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 ≤ 3 / 2 := by
      have h := hm.hNr_hi; simp only [↓reduceIte] at h; exact h
    have h1 : (cfg.M_seq hV χ' 0 : ℝ) < (3 / 2 : ℝ) / Bm.q + 1 := by
      have hdiv := div_le_div_of_nonneg_right hNr0_hi hqm_pos.le
      linarith only [hMm_lt, hdiv]
    have h2 : cfg.nmLo / Bm.q ≤ (cfg.M_seq hV χ' 1 : ℝ) :=
      (div_le_div_of_nonneg_left (by linarith only [hV.hnmLo_pos]) hqn_pos hqn_le_qm).trans hMn_ge_lo
    have hdiff_q : (cfg.nmLo - 3 / 2) / ((1 / 2 : ℝ) * cfg.T0 ^ 2) ≤ (cfg.nmLo - 3 / 2) / Bm.q := by
      have hpos_num : 0 ≤ cfg.nmLo - 3 / 2 := by
        have hden : 0 < (1 / 2 : ℝ) * cfg.T0 ^ 2 := by positivity
        have hnm2 : (2 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast hV.hnm_ge2
        have h1' : (0 : ℝ) ≤ (cfg.nmLo - 3 / 2) / ((1 / 2 : ℝ) * cfg.T0 ^ 2) := by
          linarith only [hV.hDrop0, hnm2]
        exact (div_nonneg_iff.mp h1').elim (fun h => h.1) (fun h => by linarith only [h.2, hden])
      have hqm_le : Bm.q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 := by
        have hT0sq : cfg.T_seq hV χ' 0 ^ 2 = cfg.T0 ^ 2 := rfl
        linarith only [hqm_hi, hT0sq]
      exact div_le_div_of_nonneg_left hpos_num hqm_pos hqm_le
    have hsplit : (cfg.nmLo - 3 / 2) / Bm.q = cfg.nmLo / Bm.q - (3 / 2 : ℝ) / Bm.q := by ring
    linarith only [h1, h2, hdiff_q, hsplit, hV.hDrop0]
  · have hNr_hi_m : (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m ≤ cfg.nmHi := by
      have h := hm.hNr_hi; simp only [hm0, ↓reduceIte] at h; exact h
    have hMm_le_div : (cfg.M_seq hV χ' m : ℝ) < cfg.nmHi / Bm.q + 1 := by
      have hdiv := div_le_div_of_nonneg_right hNr_hi_m hqm_pos.le
      linarith only [hMm_lt, hdiv]
    have hq_diff : Tn / cfg.lam0 ^ 3 * Bm.κ ≤ Bm.q - Bn.q := by
      have h := ode_q_diff_ge (cfg.clampT_pos hV Tn) hTle_c (by linarith only [hTcm, hm.hT_hi]) hV.hT0_le hz0 hz1
      calc Tn / cfg.lam0 ^ 3 * Bm.κ
          = cfg.clampT Tn / cfg.lam0 ^ 3 * (cfg.clampT Tm - cfg.clampT Tn) := by rw [hsub_c, hTcnext]
        _ ≤ Bm.q - Bn.q := h
    have hinv_diff : cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z) ≤ 1 / Bn.q - 1 / Bm.q := by
      have h1 : 1 / Bn.q - 1 / Bm.q = (Bm.q - Bn.q) / (Bm.q * Bn.q) := by
        rw [div_sub_div _ _ hqn_pos.ne' hqm_pos.ne']; ring
      rw [h1]
      have hκ_id : Bm.κ = Bm.q ^ 2 * Bm.d / cfg.z :=
        (bentCutParams_identities (cfg.clampT_pos hV Tm) (cfg.clampT_le Tm) hz0 hz1).2.2.2.2.2.1
      have hTn_pos : 0 < Tn := lt_of_lt_of_le hTend_pos hTnext_lo
      have hlam0_pos : 0 < cfg.lam0 := by linarith only [hlam0_gt]
      have hnum_ge : Tn / cfg.lam0 ^ 3 * (Bm.q ^ 2 / cfg.z) ≤ Bm.q - Bn.q := by
        have hκ_ge : Bm.q ^ 2 / cfg.z ≤ Bm.κ := by
          rw [hκ_id]; exact div_le_div_of_nonneg_right (by nlinarith only [hdm_ge, sq_nonneg Bm.q]) hz0.le
        exact (mul_le_mul_of_nonneg_left hκ_ge (by positivity)).trans hq_diff
      have hden_le : Bm.q * Bn.q ≤ Bm.q ^ 2 := by nlinarith only [hqn_le_qm, hqm_pos]
      calc cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z)
          ≤ Tn / (cfg.lam0 ^ 3 * cfg.z) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith only [hsMin_lt, hTend_pos, hTnext_lo]
        _ = (Tn / cfg.lam0 ^ 3 * (Bm.q ^ 2 / cfg.z)) / Bm.q ^ 2 := by
              have hq2_ne : Bm.q ^ 2 ≠ 0 := pow_ne_zero 2 hqm_pos.ne'
              have hlam3_ne : cfg.lam0 ^ 3 ≠ 0 := pow_ne_zero 3 hlam0_pos.ne'
              rw [div_eq_div_iff (mul_ne_zero hlam3_ne hz0.ne') hq2_ne]
              field_simp [hlam3_ne, hz0.ne']
        _ ≤ (Bm.q - Bn.q) / (Bm.q * Bn.q) :=
              div_le_div₀ (by positivity) hnum_ge (mul_pos hqm_pos hqn_pos) hden_le
    have hNr'_loc : (cfg.nm : ℝ) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ) ≤
        (cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1) := by linarith only [hr_sub_le_loc, hNnext_eq]
    have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
    have hsplit_loc : (cfg.M_seq hV χ' (m + 1) : ℝ) - (cfg.M_seq hV χ' m : ℝ) ≥
        cfg.nmLo * (1 / Bn.q - 1 / Bm.q) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ + cfg.z) / Bm.q - 1 := by
      have h1 : ((cfg.nm : ℝ) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ)) / Bn.q ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) :=
        (div_le_div_of_nonneg_right hNr'_loc hqn_pos.le).trans hMn_ge_div
      have h2 : cfg.nmLo * (1 / Bn.q - 1 / Bm.q) ≤
          ((cfg.nm : ℝ) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ)) * (1 / Bn.q - 1 / Bm.q) := by
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (one_div_le_one_div_of_le hqn_pos hqn_le_qm))
        unfold nmLo errHi
        have hq_T0 : Bm.q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
          hqm_hi.trans (by nlinarith only [pow_le_pow_left₀ hTm_pos.le hm.hT_hi 2])
        have hq1 : Bm.q * Bm.d ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 * cfg.d0 :=
          mul_le_mul hq_T0 hdm_le (by linarith only [hdm_ge]) (by positivity)
        have hc1 : cfg.z * Bm.c0 ≤ cfg.z * cfg.betaT * cfg.T0 := by
          have hc0_T0 : Bm.c0 ≤ cfg.betaT * cfg.T0 := hc0m_le.trans (mul_le_mul_of_nonneg_left hm.hT_hi hbeta_pos.le)
          nlinarith only [hc0_T0, hz0]
        linarith only [hq1, hc1, hκm_max]
      have halg : ((cfg.nm : ℝ) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ)) / Bn.q - cfg.nmHi / Bm.q =
          ((cfg.nm : ℝ) - (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ)) * (1 / Bn.q - 1 / Bm.q) -
            (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ + cfg.z) / Bm.q := by
        unfold nmHi; ring
      linarith only [h1, h2, halg, hMm_le_div]
    have hterm1 : Bm.q * Bm.d / Bm.q ≤ cfg.d0 / (2 * cfg.qLoC) := by
      rw [mul_div_cancel_left₀ _ hqm_pos.ne']
      have h1 : (1 : ℝ) ≤ 1 / (2 * cfg.qLoC) := by rw [one_le_div (by positivity)]; linarith only [hqLoC_le]
      calc Bm.d ≤ cfg.d0 := hdm_le
        _ = cfg.d0 * 1 := (mul_one _).symm
        _ ≤ cfg.d0 * (1 / (2 * cfg.qLoC)) := mul_le_mul_of_nonneg_left h1 (by linarith only [hd0_ge])
        _ = cfg.d0 / (2 * cfg.qLoC) := by ring
    have hterm2 : cfg.z * Bm.c0 / Bm.q ≤ cfg.z * cfg.betaT / (cfg.qLoC * cfg.TendLo) := by
      calc cfg.z * Bm.c0 / Bm.q ≤ cfg.z * (cfg.betaT * Tm) / (cfg.qLoC * Tm ^ 2) :=
            div_le_div₀ (mul_nonneg hz0.le (mul_nonneg hbeta_pos.le hTm_pos.le)) (mul_le_mul_of_nonneg_left hc0m_le hz0.le)
              (by positivity) hqm_lo
        _ = cfg.z * cfg.betaT / (cfg.qLoC * Tm) := by field_simp [hTm_pos.ne', hqLoC_pos.ne']
        _ ≤ cfg.z * cfg.betaT / (cfg.qLoC * cfg.TendLo) :=
            div_le_div_of_nonneg_left (mul_nonneg hz0.le hbeta_pos.le) (by positivity)
              (mul_le_mul_of_nonneg_left hm.hT_lo hqLoC_pos.le)
    have hterm3 : 2 * Bm.κ / Bm.q ≤ cfg.T0 ^ 2 * cfg.d0 / cfg.z := by
      have hκ_id : Bm.κ = Bm.q ^ 2 * Bm.d / cfg.z :=
        (bentCutParams_identities (cfg.clampT_pos hV Tm) (cfg.clampT_le Tm) hz0 hz1).2.2.2.2.2.1
      rw [hκ_id]
      have heq : 2 * (Bm.q ^ 2 * Bm.d / cfg.z) / Bm.q = 2 * Bm.q * Bm.d / cfg.z := by
        field_simp [hqm_pos.ne', hz0.ne']
      rw [heq]
      have h1 : 2 * Bm.q ≤ cfg.T0 ^ 2 := by
        have hsq := pow_le_pow_left₀ hTm_pos.le hm.hT_hi 2; linarith only [hqm_hi, hsq]
      exact div_le_div_of_nonneg_right (mul_le_mul h1 hdm_le (by linarith only [hdm_ge]) (sq_nonneg _)) hz0.le
    have hterm4 : cfg.z / Bm.q ≤ cfg.z / (cfg.qLoC * cfg.TendLo ^ 2) := by
      have hq : cfg.qLoC * cfg.TendLo ^ 2 ≤ Bm.q :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le hm.hT_lo 2) hqLoC_pos.le).trans hqm_lo
      exact div_le_div_of_nonneg_left hz0.le (by positivity) hq
    have hsum_terms : (Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ + cfg.z) / Bm.q =
        Bm.q * Bm.d / Bm.q + cfg.z * Bm.c0 / Bm.q + 2 * Bm.κ / Bm.q + cfg.z / Bm.q := by ring
    have hmul_lhs : cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z) ≤
        cfg.nmLo * (1 / Bn.q - 1 / Bm.q) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_diff (by linarith only [hV.hnmLo_pos] : 0 ≤ cfg.nmLo)
      linarith only [h1, show cfg.nmLo * (cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z)) =
        cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z) by ring]
    linarith only [hsplit_loc, hterm1, hterm2, hterm3, hterm4, hsum_terms, hmul_lhs, hV.hDropStep]

/-- Inductive step for `StepInv`: from `StepInv m` and `Tlo < T_seq m`, deduces `StepInv (m + 1)`
together with strict monotone drop `Y_seq (m + 1) ≤ Y_seq m`, slope contraction, width advance,
and `m = 0` / `m ≥ 1` sharpened bounds. -/
theorem stepInv_step {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ') {m : ℕ}
    (hm : cfg.StepInv hV χ' m) (hT_gt : cfg.Tlo < cfg.T_seq hV χ' m) :
    cfg.StepInv hV χ' (m + 1) ∧
    cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m ∧
    cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m ∧
    cfg.sMin * cfg.T_seq hV χ' m ≤ cfg.T_seq hV χ' (m + 1) ∧
    cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' (m + 1) ∧
    cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' (m + 1) : ℝ) ∧
    (m = 0 → cfg.T1Lo ≤ cfg.T_seq hV χ' 1 ∧ cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ) ∧
      (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.M1Hi) := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, hTlo_pos, _⟩,
    ⟨_, hrho_pos, _, _⟩, ⟨hTend_pos, _, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  set Tm := cfg.T_seq hV χ' m
  set Bm := cfg.B_seq hV χ' m
  rcases cfg.B_seq_bounds hV χ' hm.hT_lo hm.hT_hi with
    ⟨_, ⟨_, hqm_hi, hqm_pos⟩, ⟨hdm_ge, hdm_le, _, _⟩,
     ⟨hZm_pos, hκm_lo, hκm_hi, hκm_max, _, hT'm_lo, hc0m_le, hc0m_pos⟩⟩
  have hTcm : cfg.clampT Tm = Tm := cfg.clampT_eq_self hm.hT_lo hm.hT_hi hV
  have hTm_pos : 0 < Tm := lt_of_lt_of_le hTend_pos hm.hT_lo
  have hTnext_eq : cfg.T_seq hV χ' (m + 1) = Bm.T' := rfl
  have hTnext_sub : cfg.T_seq hV χ' (m + 1) = Tm - Bm.κ := by
    have hdef : Bm.T' = cfg.clampT Tm - Bm.κ := rfl
    linarith only [hTnext_eq, hdef, hTcm]
  have hκ_pos : 0 < Bm.κ := lt_of_lt_of_le (by positivity) hκm_lo
  have hTnext_le_Tm : cfg.T_seq hV χ' (m + 1) ≤ Tm := by linarith only [hTnext_sub, hκ_pos]
  have hTnext_le_T0 : cfg.T_seq hV χ' (m + 1) ≤ cfg.T0 := hTnext_le_Tm.trans hm.hT_hi
  have hTnext_sMin : cfg.sMin * Tm ≤ cfg.T_seq hV χ' (m + 1) := by rw [hTnext_eq]; exact hT'm_lo
  have hTnext_lo : cfg.TendLo ≤ cfg.T_seq hV χ' (m + 1) := by
    have hrho1 : cfg.d0 * cfg.T0 ^ 3 / cfg.z ≤ 1 := by
      have hr := hV.hrho_lt; unfold rhoMax kap0Max at hr
      have h1 : (1 / 4 : ℝ) * cfg.T0 ^ 4 * cfg.d0 / cfg.z / cfg.T0 = (1 / 4 : ℝ) * (cfg.d0 * cfg.T0 ^ 3 / cfg.z) := by
        field_simp [hT0.ne', hz0.ne']
      linarith only [hr, h1]
    have hmono := ode_slope_step_mono hTlo_pos.le hT_gt.le hm.hT_hi (by linarith only [hd0_ge]) hz0 hrho1
    unfold TendLo; linarith only [hmono, hTnext_sub, hκm_hi]
  have hTnext_pos : 0 < cfg.T_seq hV χ' (m + 1) := lt_of_lt_of_le hTend_pos hTnext_lo
  have hTcnext : cfg.clampT (cfg.T_seq hV χ' (m + 1)) = cfg.T_seq hV χ' (m + 1) :=
    cfg.clampT_eq_self hTnext_lo hTnext_le_T0 hV
  set Tn := cfg.T_seq hV χ' (m + 1)
  set Bn := cfg.B_seq hV χ' (m + 1)
  rcases cfg.B_seq_bounds hV χ' hTnext_lo hTnext_le_T0 with
    ⟨⟨hlamn_gt, hlamn_le⟩, ⟨hqn_lo, hqn_hi, hqn_pos⟩, ⟨hdn_ge, _, _, _⟩, _⟩
  have hTle_c : cfg.clampT Tn ≤ cfg.clampT Tm := by linarith only [hTcm, hTcnext, hTnext_le_Tm]
  have hsub_c : cfg.clampT Tm - cfg.clampT Tn = Bm.κ := by linarith only [hTcm, hTcnext, hTnext_sub]
  -- Exact `r_{m+1}` recurrence via `ode_r_next_identity`
  have hCnext_eq : cfg.C_seq hV χ' (m + 1) =
      cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) + Bm.c0 + Bm.T' * (cfg.Y_seq hV χ' m : ℝ) := rfl
  have hr_next_id : cfg.r_seq hV χ' (m + 1) = (cfg.N_seq hV χ' m : ℝ) +
      (cfg.η_seq hV χ' m - cfg.z * ((cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ)) +
        cfg.z * Bm.c0 + (Bm.w - Bn.w)) / Bn.d := by
    have hT'_pos_B : 0 < Bm.T' := by rw [← hTnext_eq]; exact hTnext_pos
    have hT'_le_B : Bm.T' ≤ 1 / 4 := by
      have hdef : Bm.T' = cfg.clampT Tm - Bm.κ := rfl
      linarith only [hdef, cfg.clampT_le Tm, hκ_pos]
    have hid := ode_r_next_identity (cfg.clampT_pos hV Tm) (cfg.clampT_le Tm) hz0 hz1
      (cfg.N_seq hV χ' m) (cfg.M_seq hV χ' m) (cfg.P_seq hV χ' m) hm.hMN hT'_pos_B (χ := χ') (C := cfg.C_seq hV χ' m)
    dsimp only at hid
    have hwd := mkBentCutParams_wd_eq (cfg.clampT_pos hV Tn) (cfg.clampT_le Tn) hT'_pos_B hT'_le_B hz0 hz1
      (by linarith only [hTcnext, hTnext_eq])
    have hw_eq : Bn.w = (mkBentCutParams hT'_pos_B hT'_le_B hz0 hz1).w := hwd.1
    have hd_eq : Bn.d = (mkBentCutParams hT'_pos_B hT'_le_B hz0 hz1).d := hwd.2
    dsimp only [r_seq]; rw [hCnext_eq, hw_eq, hd_eq]
    exact hid
  have hα_nn : 0 ≤ (cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ) := by
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (cfg.M_seq hV χ' m)) hZm_pos.le)
    change (cfg.P_seq hV χ' m : ℝ) ≤ (cfg.M_seq hV χ' m : ℝ) * Bm.Z at h
    linarith only [h]
  have hα_lt1 : (cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ) < 1 := by
    have h := Nat.lt_floor_add_one ((cfg.M_seq hV χ' m : ℝ) * Bm.Z)
    change (cfg.M_seq hV χ' m : ℝ) * Bm.Z < (cfg.P_seq hV χ' m : ℝ) + 1 at h
    linarith only [h]
  have hw_diff_nn : 0 ≤ Bm.w - Bn.w := by
    have h1 := ode_w_mono (cfg.clampT_pos hV Tn) hTle_c (cfg.clampT_le Tm) hz0 hz1
    have h2 : Bn.w ≤ Bm.w := h1
    linarith only [h2]
  have hw_diff_le : Bm.w - Bn.w ≤ 2 * Bm.κ := by
    have hlip := ode_wq_lip (cfg.clampT_pos hV Tn) hTle_c (cfg.clampT_le Tm) hz0 hz1
    have hle : Bm.w - Bn.w ≤ 2 * (cfg.clampT Tm - cfg.clampT Tn) := (le_abs_self (Bm.w - Bn.w)).trans hlip.2.2
    linarith only [hle, hsub_c]
  have hr_sub_ge : -cfg.z ≤ cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' m : ℝ) := by
    rw [hr_next_id, add_sub_cancel_left]
    have hnum : -cfg.z ≤ cfg.η_seq hV χ' m - cfg.z * ((cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ)) +
        cfg.z * Bm.c0 + (Bm.w - Bn.w) := by
      have hzc : 0 ≤ cfg.z * Bm.c0 := mul_nonneg hz0.le hc0m_pos.le
      nlinarith only [hm.hη_nn, hα_lt1, hw_diff_nn, hz0, hzc]
    rw [le_div_iff₀ (by linarith only [hdn_ge] : 0 < Bn.d)]
    nlinarith only [hnum, hdn_ge, hz0]
  have hr_sub_le_loc : cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' m : ℝ) ≤
      Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ := by
    rw [hr_next_id, add_sub_cancel_left]
    have hnum : cfg.η_seq hV χ' m - cfg.z * ((cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ)) +
        cfg.z * Bm.c0 + (Bm.w - Bn.w) ≤ Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ := by
      have hza : 0 ≤ cfg.z * ((cfg.M_seq hV χ' m : ℝ) * Bm.Z - (cfg.P_seq hV χ' m : ℝ)) := mul_nonneg hz0.le hα_nn
      linarith only [hm.hη_lt, hw_diff_le, hza]
    have hnn : 0 ≤ Bm.q * Bm.d + cfg.z * Bm.c0 + 2 * Bm.κ := by
      nlinarith only [hqm_pos, hdm_ge, hz0, hc0m_pos, hκ_pos]
    exact (div_le_self hnn hdn_ge).trans' (div_le_div_of_nonneg_right hnum (by linarith only [hdn_ge]))
  have hr_sub_le : cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' m : ℝ) ≤ cfg.errHi := by
    refine hr_sub_le_loc.trans ?_
    unfold errHi
    have hq : Bm.q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
      hqm_hi.trans (by nlinarith only [pow_le_pow_left₀ hTm_pos.le hm.hT_hi 2])
    have h1 : Bm.q * Bm.d ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 * cfg.d0 :=
      mul_le_mul hq hdm_le (by linarith only [hdm_ge]) (by positivity)
    have hbt : 0 ≤ cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
    have h2 : cfg.z * Bm.c0 ≤ cfg.z * cfg.betaT * cfg.T0 := by
      have : Bm.c0 ≤ cfg.betaT * cfg.T0 := hc0m_le.trans (mul_le_mul_of_nonneg_left hm.hT_hi hbt)
      nlinarith only [this, hz0]
    linarith only [h1, h2, hκm_max]
  have hNnext_eq : (cfg.N_seq hV χ' (m + 1) : ℝ) = (cfg.N_seq hV χ' m : ℝ) + (cfg.nm : ℝ) := by
    change ((cfg.N_seq hV χ' m + cfg.nm : ℕ) : ℝ) = _; push_cast; rfl
  have hNr'_lo : cfg.nmLo ≤ (cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1) := by
    unfold nmLo; linarith only [hr_sub_le, hNnext_eq]
  have hNr'_hi : (cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1) ≤ cfg.nmHi := by
    unfold nmHi; linarith only [hr_sub_ge, hNnext_eq]
  have hMn_ge_div : ((cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1)) / Bn.q ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) :=
    Nat.le_ceil _
  have hMn_lt_div : (cfg.M_seq hV χ' (m + 1) : ℝ) <
      ((cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1)) / Bn.q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hNr'_lo, hV.hnmLo_pos]) hqn_pos.le)
  have hMn_ge_lo : cfg.nmLo / Bn.q ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) :=
    (div_le_div_of_nonneg_right hNr'_lo hqn_pos.le).trans hMn_ge_div
  have hMn_le_MK : (cfg.M_seq hV χ' (m + 1) : ℝ) ≤ cfg.MKHi := by
    unfold MKHi
    have hq_ge : cfg.qLoC * cfg.TendLo ^ 2 ≤ Bn.q :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le hTnext_lo 2) hqLoC_pos.le).trans hqn_lo
    have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
    have h1 : ((cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1)) / Bn.q ≤
        cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) :=
      div_le_div₀ hnmHi_nn hNr'_hi (by positivity) hq_ge
    linarith only [hMn_lt_div, h1]
  have hMn_ge1 : 1 ≤ cfg.M_seq hV χ' (m + 1) := by
    have hq_le : Bn.q ≤ 1 / 32 := by nlinarith only [hqn_hi, hTnext_pos, hTnext_le_T0, hV.hT0_le]
    have h1 : (1 : ℝ) ≤ cfg.nmLo / Bn.q := by rw [one_le_div hqn_pos]; linarith only [hq_le, hV.hnmLo_pos]
    exact_mod_cast (h1.trans hMn_ge_lo)
  have hMNn : cfg.M_seq hV χ' (m + 1) ≤ cfg.N_seq hV χ' (m + 1) := by
    have h0 := cfg.stepInv_zero hV hχ
    have hN0_ge : cfg.MKHi + 2 ≤ (cfg.N_seq hV χ' 0 : ℝ) := by
      have hC0_eq : cfg.C_seq hV χ' 0 = cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1 := rfl
      rcases cfg.B_seq_bounds hV χ' h0.hT_lo h0.hT_hi with ⟨_, _, ⟨hd0b_ge, hd0b_le, _, hw0_le0⟩, _⟩
      have hT0eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
      have hw0_le : (cfg.B_seq hV χ' 0).w ≤ cfg.T0 := by linarith only [hw0_le0, hT0eq]
      have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold MKHi nmHi; have := hV.hnm_ge2; positivity
      have hr0_ge : cfg.MKHi + 2 ≤ cfg.r_seq hV χ' 0 := by
        dsimp only [r_seq]; rw [le_div_iff₀ (by linarith only [hd0b_ge] : 0 < (cfg.B_seq hV χ' 0).d), hC0_eq]
        have h1 : (cfg.MKHi + 2) * (cfg.B_seq hV χ' 0).d ≤ (cfg.MKHi + 2) * cfg.d0 :=
          mul_le_mul_of_nonneg_left hd0b_le (by linarith only [hMKHi_nn])
        unfold chiNeed at hχ
        have h2 : 0 ≤ cfg.z * (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) :=
          mul_nonneg hz0.le (by linarith only [mul_nonneg hT0.le (Nat.cast_nonneg (α := ℝ) (Nat.floor χ')), hV.hχw_nn])
        have h3 : 0 ≤ cfg.z * (cfg.χ_w + 2) := by nlinarith only [hz0, hV.hχw_nn]
        nlinarith only [h1, hχ, h2, h3, hw0_le, hV.hT0_le, hd0_ge]
      have hNr0 : (1 / 2 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 := by
        have h := h0.hNr_lo; simp only [↓reduceIte] at h; exact h
      linarith only [hr0_ge, hNr0]
    have hN_mono : cfg.N_seq hV χ' 0 ≤ cfg.N_seq hV χ' (m + 1) := by rw [cfg.N_seq_eq hV χ' (m + 1)]; omega
    have hN_R : (cfg.N_seq hV χ' 0 : ℝ) ≤ (cfg.N_seq hV χ' (m + 1) : ℝ) := by exact_mod_cast hN_mono
    exact_mod_cast (by linarith only [hMn_le_MK, hN0_ge, hN_R] : (cfg.M_seq hV χ' (m + 1) : ℝ) ≤ (cfg.N_seq hV χ' (m + 1) : ℝ))
  have hM_jump := cfg.stepInv_M_jump hV hm hTnext_le_Tm hTnext_lo hTnext_sub hr_sub_le_loc hNnext_eq hMn_ge_div hMn_ge_lo
  have hY_drop : cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m := by
    have hY_R : (cfg.Y_seq hV χ' (m + 1) : ℝ) ≤ (cfg.Y_seq hV χ' m : ℝ) := by
      dsimp only [Y_seq]; rw [Nat.cast_sub hMNn, Nat.cast_sub hm.hMN, hNnext_eq]; linarith only [hM_jump]
    exact_mod_cast hY_R
  have hY_le_H : cfg.Y_seq hV χ' (m + 1) ≤ Nat.floor χ' := hY_drop.trans hm.hY_le_H
  have hs_adv : cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' (m + 1) := by
    change cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤
      cfg.C_seq hV χ' (m + 1) - cfg.clampT Tn * (cfg.Y_seq hV χ' (m + 1) : ℝ)
    rw [hCnext_eq, hTcnext, hTnext_eq]
    have hYd : (cfg.Y_seq hV χ' (m + 1) : ℝ) ≤ (cfg.Y_seq hV χ' m : ℝ) := by exact_mod_cast hY_drop
    have hT'_pos : 0 < Bm.T' := by rw [← hTnext_eq]; exact hTnext_pos
    nlinarith only [hYd, hT'_pos, hc0m_pos]
  have hs_ge' : cfg.χ_w + 1 ≤ cfg.s_seq hV χ' (m + 1) := by
    have hPnn : (0 : ℝ) ≤ (cfg.P_seq hV χ' m : ℝ) := Nat.cast_nonneg _
    linarith only [hm.hs_ge, hs_adv, hPnn]
  have hηn_eq : cfg.η_seq hV χ' (m + 1) =
      Bn.d * (cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' (m + 1) : ℝ) + (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.q) := by
    have h1 : χ' + cfg.z * cfg.C_seq hV χ' (m + 1) - Bn.w = cfg.r_seq hV χ' (m + 1) * Bn.d :=
      (div_eq_iff (by linarith only [hdn_ge] : Bn.d ≠ 0)).mp rfl
    have hidn := bentCutParams_identities (cfg.clampT_pos hV Tn) (cfg.clampT_le Tn) hz0 hz1
    have haq_sum : Bn.a + Bn.q = 1 := hidn.2.1.2.2.2.2.2
    have haqn : Bn.a = 1 - Bn.q := by linarith only [haq_sum]
    dsimp only [η_seq, s_seq]
    have h2 : (χ' - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
        cfg.z * (cfg.C_seq hV χ' (m + 1) - cfg.clampT Tn * (cfg.Y_seq hV χ' (m + 1) : ℝ)) -
        (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.a * Bn.d - Bn.w =
        (χ' + cfg.z * cfg.C_seq hV χ' (m + 1) - Bn.w) - (cfg.Y_seq hV χ' (m + 1) : ℝ) * Bn.d -
        (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.a * Bn.d := by
      change _ = _ - (cfg.Y_seq hV χ' (m + 1) : ℝ) * (1 + cfg.z * cfg.clampT Tn) - _; ring
    have hYn : (cfg.Y_seq hV χ' (m + 1) : ℝ) = (cfg.N_seq hV χ' (m + 1) : ℝ) - (cfg.M_seq hV χ' (m + 1) : ℝ) :=
      Nat.cast_sub hMNn
    rw [h2, h1, hYn, haqn]; ring
  have hηn_nn : 0 ≤ cfg.η_seq hV χ' (m + 1) := by
    rw [hηn_eq]; exact mul_nonneg (by linarith only [hdn_ge]) (by linarith only [(div_le_iff₀ hqn_pos).mp hMn_ge_div])
  have hηn_lt : cfg.η_seq hV χ' (m + 1) < Bn.q * Bn.d := by
    rw [hηn_eq]
    have h1 : cfg.r_seq hV χ' (m + 1) - (cfg.N_seq hV χ' (m + 1) : ℝ) + (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.q < Bn.q := by
      have := (lt_div_iff₀ hqn_pos).mp (by linarith only [hMn_lt_div] : (cfg.M_seq hV χ' (m + 1) : ℝ) - 1 < _)
      linarith only [this]
    nlinarith only [h1, hdn_ge]
  have hMZ_ge : cfg.MZMin ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.Z := by
    unfold MZMin
    have hZ : Bn.q * Bn.d / (cfg.z * Bn.lam) = Bn.Z := rfl
    have hMq : cfg.nmLo ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.q := (div_le_iff₀ hqn_pos).mp hMn_ge_lo
    have h1 : cfg.nmLo / (cfg.z * cfg.lam0) ≤ (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.q * Bn.d / (cfg.z * Bn.lam) :=
      div_le_div₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hqn_pos.le) (by linarith only [hdn_ge]))
        (by nlinarith only [hMq, hdn_ge, hV.hnmLo_pos])
        (by nlinarith only [hz0, hlamn_gt]) (by nlinarith only [hz0, hlamn_le])
    rw [← hZ]
    linarith only [h1, show (cfg.M_seq hV χ' (m + 1) : ℝ) * (Bn.q * Bn.d / (cfg.z * Bn.lam)) =
      (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.q * Bn.d / (cfg.z * Bn.lam) by ring]
  have hPz_eq : cfg.PzLo / cfg.z = cfg.MZMin - 1 := by
    unfold PzLo PFracLo MZMin
    have hlam_ne : cfg.lam0 ≠ 0 := by linarith only [hlam0_gt]
    have hnm_ne : cfg.nmLo ≠ 0 := by linarith only [hV.hnmLo_pos]
    field_simp [hz0.ne', hlam_ne, hnm_ne]
  have hPn_ge_Pz : cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' (m + 1) : ℝ) := by
    have hfl : (cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.Z - 1 < (cfg.P_seq hV χ' (m + 1) : ℝ) := by
      dsimp only [P_seq]; linarith only [Nat.lt_floor_add_one ((cfg.M_seq hV χ' (m + 1) : ℝ) * Bn.Z)]
    linarith only [hfl, hMZ_ge, hPz_eq]
  have hPn_ge1 : 1 ≤ cfg.P_seq hV χ' (m + 1) := by
    have hge3 : (3 : ℝ) ≤ (cfg.P_seq hV χ' (m + 1) : ℝ) := by linarith only [hPn_ge_Pz, hPz_eq, hV.hMZ_ge]
    exact_mod_cast (by linarith only [hge3] : (1 : ℝ) ≤ (cfg.P_seq hV χ' (m + 1) : ℝ))
  have hm0_extra : m = 0 → cfg.T1Lo ≤ cfg.T_seq hV χ' 1 ∧ cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ) ∧
      (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.M1Hi := by
    intro hm0; subst hm0
    have hT0eq : Tm = cfg.T0 := rfl
    have hT1_ge : cfg.T1Lo ≤ cfg.T_seq hV χ' 1 := by
      unfold T1Lo; linarith only [hTnext_sub, hT0eq, hκm_max]
    have hM1_lo : cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ) := by
      unfold M1Lo
      have hq1_le : Bn.q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
        hqn_hi.trans (by nlinarith only [pow_le_pow_left₀ hTnext_pos.le hTnext_le_T0 2])
      have h1 : cfg.nmLo / ((1 / 2 : ℝ) * cfg.T0 ^ 2) ≤ cfg.nmLo / Bn.q :=
        div_le_div_of_nonneg_left (by linarith only [hV.hnmLo_pos]) hqn_pos hq1_le
      linarith only [h1, hMn_ge_lo]
    have hM1_hi : (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.M1Hi := by
      unfold M1Hi
      have hT1_pos : 0 < cfg.T1Lo := lt_trans hTlo_pos hV.hT1_gt
      have hq1_ge : cfg.qLoC * cfg.T1Lo ^ 2 ≤ Bn.q :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT1_pos.le hT1_ge 2) hqLoC_pos.le).trans hqn_lo
      have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
      have h1 : ((cfg.N_seq hV χ' 1 : ℝ) - cfg.r_seq hV χ' 1) / Bn.q ≤
          cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) :=
        div_le_div₀ hnmHi_nn hNr'_hi (by positivity) hq1_ge
      linarith only [h1, hMn_lt_div]
    exact ⟨hT1_ge, hM1_lo, hM1_hi⟩
  refine ⟨⟨hTnext_lo, hTnext_le_T0, by simpa using hNr'_lo, by simpa using hNr'_hi,
    hMn_ge1, hMNn, by simpa using hMn_le_MK, hY_le_H, hηn_nn, hηn_lt, hPn_ge1, hs_ge'⟩,
    hY_drop, hTnext_le_Tm, hTnext_sMin, hs_adv, hPn_ge_Pz, hm0_extra⟩

/-- Per-block full bent-cut area deficit at step `m`. -/
def blkDeficit (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : ℝ :=
  let B := cfg.B_seq hV χ' m
  let M := cfg.M_seq hV χ' m
  let P := cfg.P_seq hV χ' m
  let η := cfg.η_seq hV χ' m
  let eR := cfg.z * ((P : ℝ) - (M : ℝ) * B.Z) + B.w + η + cfg.z * B.c0
  (M : ℝ) * B.c0 + ((M : ℝ) * B.q / cfg.z) * (B.w + η) - (B.w + η) ^ 2 / (2 * cfg.z * B.d) +
    eR ^ 2 / (2 * cfg.z * B.d')

/-- Prefix region `{0 ≤ x_0, x_0 + T_m x_1 ≤ C_m, Y_m ≤ x_1 ≤ χ' + z x_0}` before block `m`. -/
def prefixRegion (cfg : OdeCfg) (hV : cfg.Valid) (χ' : ℝ) (m : ℕ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 + cfg.T_seq hV χ' m * x 1 ≤ cfg.C_seq hV χ' m ∧
    (cfg.Y_seq hV χ' m : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}

/-- Inductive prefix packer assembling the left wall, the step wall (`m = 0`), the first `K`
full bent-cut blocks (`0 ≤ m < K`), and the `K - 1` Bernoulli seams (`1 ≤ m < K`) inside
`prefixRegion K`, with exact per-block and per-seam waste accounting. -/
theorem packPrefix_ode {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ')
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    (K : ℕ) (hRun : ∀ m < K, cfg.Tlo < cfg.T_seq hV χ' m) :
    (∀ m ≤ K, cfg.StepInv hV χ' m) ∧
    (∀ m < K, cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m ∧
      cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m ∧
      cfg.sMin * cfg.T_seq hV χ' m ≤ cfg.T_seq hV χ' (m + 1) ∧
      cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' (m + 1) ∧
      cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' (m + 1) : ℝ)) ∧
    (1 ≤ K → cfg.T1Lo ≤ cfg.T_seq hV χ' 1 ∧ cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ) ∧
      (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.M1Hi) ∧
    ∃ P : RegionPacking (cfg.prefixRegion hV χ' K),
      trapCutArea χ' cfg.z (cfg.C_seq hV χ' K) (cfg.T_seq hV χ' K) -
        (cfg.Y_seq hV χ' K : ℝ) * (cfg.C_seq hV χ' K - (1 / 2 : ℝ) * cfg.T_seq hV χ' K * (cfg.Y_seq hV χ' K : ℝ)) -
        (P.card : ℝ) ≤
        (if K = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
         else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) +
        cfg.wLCap * (1 + cfg.z * cfg.wLCap) +
        (∑ m ∈ Finset.range K, cfg.blkDeficit hV χ' m) +
        (∑ m ∈ Finset.Ico 1 K,
          ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
            (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1))))) := by
  rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, _, _⟩,
    ⟨_, _, _, _⟩, ⟨hTend_pos, _, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold MKHi nmHi; have := hV.hnm_ge2; positivity
  have hχ_nn : 0 ≤ χ' := by
    have h1 : 0 ≤ cfg.chiNeed := by unfold chiNeed; nlinarith only [hd0_ge, hMKHi_nn, hz0, hV.hχw_nn]
    linarith only [h1, hχ]
  have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
  have hH_gt : χ' - 1 < (Nat.floor χ' : ℝ) := by linarith only [Nat.lt_floor_add_one χ']
  induction K with
  | zero =>
    have h0 := cfg.stepInv_zero hV hχ
    have hC0_base : cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * (Nat.floor χ' : ℝ) = cfg.χ_w + 1 := by
      change (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) - cfg.T0 * (Nat.floor χ' : ℝ) = _; ring
    rcases packLeftWall_of_oracleLin hO (C := cfg.C_seq hV χ' 0) (T := cfg.T_seq hV χ' 0)
      (cfg.Y_seq hV χ' 0) (Nat.floor χ') h0.hY_le_H
      (by linarith only [hC0_base, hV.hχw_nn]) (by linarith only [hC0_base]) h0.hT_lo h0.hT_hi
      with ⟨P_lwall, hPlwall⟩
    have hsub : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * x 1 ∧
        (cfg.Y_seq hV χ' 0 : ℝ) ≤ x 1 ∧ x 1 ≤ (Nat.floor χ' : ℝ)} ⊆ cfg.prefixRegion hV χ' 0 := by
      intro x hx
      refine ⟨hx.1, by linarith only [hx.2.1], hx.2.2.1,
        by linarith only [hx.2.2.2, hH_le, mul_nonneg hz0.le hx.1]⟩
    refine ⟨fun m hm => by rcases Nat.eq_zero_of_le_zero hm with rfl; exact h0,
      fun m hm => by omega, fun h => by omega, ⟨P_lwall.mono hsub, ?_⟩⟩
    have hL_id := trapCutArea_left_wall_le (T := cfg.T_seq hV χ' 0) (z := cfg.z) (χ := χ') (C := cfg.C_seq hV χ' 0)
      (by linarith only [h0.hT_lo, hTend_pos]) hz0.le
      (cfg.Y_seq hV χ' 0) (Nat.floor χ') h0.hY_le_H hH_le (by linarith only [hC0_base, hV.hχw_nn])
    have hcap : (cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * (Nat.floor χ' : ℝ)) *
        ((χ' - (Nat.floor χ' : ℝ)) + cfg.z * (cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * (Nat.floor χ' : ℝ))) ≤
        cfg.wLCap * (1 + cfg.z * cfg.wLCap) := by
      rw [hC0_base]; unfold wLCap
      have h1 : (χ' - (Nat.floor χ' : ℝ)) + cfg.z * (cfg.χ_w + 1) ≤ 1 + cfg.z * (cfg.χ_w + 1) := by linarith only [hH_gt]
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [hV.hχw_nn])
    change trapCutArea χ' cfg.z (cfg.C_seq hV χ' 0) (cfg.T_seq hV χ' 0) - _ - (P_lwall.card : ℝ) ≤ _
    simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, Finset.Ico_eq_empty (by omega : ¬ 1 < 0), add_zero]
    linarith only [hL_id, hPlwall, hcap]
  | succ k ih =>
    rcases ih (fun m hm => hRun m (by omega)) with ⟨hInv_le, hStep_lt, h1_prev, P_pre, hP_pre⟩
    have hk_inv := hInv_le k le_rfl
    have hk_Tgt := hRun k (by omega)
    rcases cfg.stepInv_step hV hχ hk_inv hk_Tgt with
      ⟨hInv_succ, hY_drop, hT_drop, hT_sMin, hs_adv, hP_ge_Pz, hk0_extra⟩
    have hInv_all : ∀ m ≤ k + 1, cfg.StepInv hV χ' m := fun m hm => by
      by_cases hmk : m = k + 1
      · subst hmk; exact hInv_succ
      · exact hInv_le m (by omega)
    have hStep_all : ∀ m < k + 1, cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m ∧
        cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m ∧
        cfg.sMin * cfg.T_seq hV χ' m ≤ cfg.T_seq hV χ' (m + 1) ∧
        cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' (m + 1) ∧
        cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' (m + 1) : ℝ) := fun m hm => by
      by_cases hmk : m = k
      · subst hmk; exact ⟨hY_drop, hT_drop, hT_sMin, hs_adv, hP_ge_Pz⟩
      · exact hStep_lt m (by omega)
    have h1_all : 1 ≤ k + 1 → cfg.T1Lo ≤ cfg.T_seq hV χ' 1 ∧ cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ) ∧
        (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.M1Hi := fun _ => by
      by_cases hk0 : k = 0
      · exact hk0_extra hk0
      · exact h1_prev (by omega)
    set Tk := cfg.T_seq hV χ' k
    set Bk := cfg.B_seq hV χ' k
    have hTck : cfg.clampT Tk = Tk := cfg.clampT_eq_self hk_inv.hT_lo hk_inv.hT_hi hV
    have hTk_pos : 0 < Tk := lt_of_lt_of_le hTend_pos hk_inv.hT_lo
    rcases cfg.B_seq_bounds hV χ' hk_inv.hT_lo hk_inv.hT_hi with
      ⟨_, _, _, ⟨hZk_pos, hκk_lo, _, _, _, _, _, hck_pos⟩⟩
    have hκk_nn : 0 ≤ Bk.κ := le_trans (by positivity) hκk_lo
    have hTsucc_eq : cfg.T_seq hV χ' (k + 1) = Bk.T' := rfl
    have hCsucc_eq : cfg.C_seq hV χ' (k + 1) =
        cfg.s_seq hV χ' k + (cfg.P_seq hV χ' k : ℝ) + Bk.c0 + Bk.T' * (cfg.Y_seq hV χ' k : ℝ) := rfl
    have hT'k_def : Bk.T' = cfg.clampT Tk - Bk.κ := rfl
    have hsk_def : cfg.s_seq hV χ' k = cfg.C_seq hV χ' k - cfg.clampT Tk * (cfg.Y_seq hV χ' k : ℝ) := rfl
    have hPk_le_MZ : (cfg.P_seq hV χ' k : ℝ) ≤ (cfg.M_seq hV χ' k : ℝ) * Bk.Z :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hZk_pos.le)
    rcases bentCutBlock_pack (cfg.clampT_pos hV Tk) (cfg.clampT_le Tk) hz0 hz1
      (cfg.Y_seq hV χ' k) (cfg.M_seq hV χ' k) (cfg.P_seq hV χ' k)
      hk_inv.hM_ge1 hk_inv.hP_ge1 hPk_le_MZ hk_inv.hη_nn with ⟨P_blk, hPblk_card⟩
    let Ω_pb : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 + cfg.T_seq hV χ' (k + 1) * x 1 ≤ cfg.C_seq hV χ' (k + 1) ∧
        (cfg.Y_seq hV χ' k : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}
    let P_pb : RegionPacking Ω_pb :=
      P_pre.appendHalfspace P_blk
        (fun x hx => by
          have hTdiff : Tk - cfg.T_seq hV χ' (k + 1) = Bk.κ := by linarith only [hTsucc_eq, hT'k_def, hTck]
          have hCdiff : cfg.C_seq hV χ' (k + 1) - cfg.C_seq hV χ' k =
              (cfg.P_seq hV χ' k : ℝ) + Bk.c0 - Bk.κ * (cfg.Y_seq hV χ' k : ℝ) := by
            nlinarith only [hCsucc_eq, hsk_def, hT'k_def]
          have hline : x 0 + cfg.T_seq hV χ' (k + 1) * x 1 ≤ cfg.C_seq hV χ' (k + 1) := by
            nlinarith only [hTdiff, hCdiff, hx.2.1, hx.2.2.1, hκk_nn, hck_pos, Nat.cast_nonneg (α := ℝ) (cfg.P_seq hV χ' k)]
          exact ⟨hx.1, hline, hx.2.2.1, hx.2.2.2⟩)
        (fun x hx => by
          have hx0_ge : 0 ≤ x 0 := by
            by_contra hneg; push Not at hneg
            have hx1_le : x 1 ≤ χ' := by nlinarith only [hx.2.1, hz0, hneg]
            have hC_mono : ∀ j ≤ k, cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * ((Nat.floor χ' : ℝ) + 1) ≤
                cfg.C_seq hV χ' j - cfg.T_seq hV χ' j * ((Nat.floor χ' : ℝ) + 1) := by
              intro j hj
              induction j with
              | zero => exact le_rfl
              | succ j' ihj =>
                have hinvj := hInv_le j' (by omega)
                rcases cfg.B_seq_bounds hV χ' hinvj.hT_lo hinvj.hT_hi with
                  ⟨_, _, _, ⟨_, hκj_lo, _, _, _, _, _, hcj_pos⟩⟩
                have hTcj : cfg.clampT (cfg.T_seq hV χ' j') = cfg.T_seq hV χ' j' :=
                  cfg.clampT_eq_self hinvj.hT_lo hinvj.hT_hi hV
                have hTj_pos : 0 < cfg.T_seq hV χ' j' := lt_of_lt_of_le hTend_pos hinvj.hT_lo
                have hT'j_def : (cfg.B_seq hV χ' j').T' = cfg.clampT (cfg.T_seq hV χ' j') - (cfg.B_seq hV χ' j').κ := rfl
                have hsj_def : cfg.s_seq hV χ' j' = cfg.C_seq hV χ' j' - cfg.clampT (cfg.T_seq hV χ' j') * (cfg.Y_seq hV χ' j' : ℝ) := rfl
                have hCjs : cfg.C_seq hV χ' (j' + 1) = cfg.s_seq hV χ' j' + (cfg.P_seq hV χ' j' : ℝ) +
                    (cfg.B_seq hV χ' j').c0 + (cfg.B_seq hV χ' j').T' * (cfg.Y_seq hV χ' j' : ℝ) := rfl
                have hTjs : cfg.T_seq hV χ' (j' + 1) = (cfg.B_seq hV χ' j').T' := rfl
                have hstep_C : (cfg.C_seq hV χ' (j' + 1) - cfg.T_seq hV χ' (j' + 1) * ((Nat.floor χ' : ℝ) + 1)) -
                    (cfg.C_seq hV χ' j' - cfg.T_seq hV χ' j' * ((Nat.floor χ' : ℝ) + 1)) =
                    (cfg.P_seq hV χ' j' : ℝ) + (cfg.B_seq hV χ' j').c0 +
                      (cfg.B_seq hV χ' j').κ * (((Nat.floor χ' : ℝ) + 1) - (cfg.Y_seq hV χ' j' : ℝ)) := by
                  nlinarith only [hCjs, hTjs, hT'j_def, hsj_def, hTcj]
                have hY_le : (cfg.Y_seq hV χ' j' : ℝ) ≤ (Nat.floor χ' : ℝ) := by exact_mod_cast hinvj.hY_le_H
                have hκj : 0 ≤ (cfg.B_seq hV χ' j').κ := le_trans (by positivity) hκj_lo
                have hinc : 0 ≤ (cfg.P_seq hV χ' j' : ℝ) + (cfg.B_seq hV χ' j').c0 +
                    (cfg.B_seq hV χ' j').κ * (((Nat.floor χ' : ℝ) + 1) - (cfg.Y_seq hV χ' j' : ℝ)) := by
                  nlinarith only [hY_le, hκj, hcj_pos, Nat.cast_nonneg (α := ℝ) (cfg.P_seq hV χ' j')]
                linarith only [ihj (by omega), hstep_C, hinc]
            have hCk_ge := hC_mono k le_rfl
            have hC0_val : cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * ((Nat.floor χ' : ℝ) + 1) = cfg.χ_w + 1 - cfg.T0 := by
              change (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) - cfg.T0 * ((Nat.floor χ' : ℝ) + 1) = _; ring
            have hx_line : cfg.C_seq hV χ' k ≤ x 0 + Tk * x 1 := by
              have h := hx.2.2.1
              have hdist : cfg.clampT Tk * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) =
                  Tk * x 1 - cfg.clampT Tk * (cfg.Y_seq hV χ' k : ℝ) := by
                have heq : cfg.clampT Tk * x 1 = Tk * x 1 := congrArg (· * x 1) hTck
                linarith only [heq, show cfg.clampT Tk * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) =
                  cfg.clampT Tk * x 1 - cfg.clampT Tk * (cfg.Y_seq hV χ' k : ℝ) by ring]
              linarith only [h, hdist, hsk_def]
            have hTx : Tk * x 1 ≤ Tk * ((Nat.floor χ' : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hTk_pos.le
            linarith only [hCk_ge, hC0_val, hx_line, hTx, hneg, hV.hχw_nn, hV.hT0_le]
          have hx_right : x 0 + cfg.T_seq hV χ' (k + 1) * x 1 ≤ cfg.C_seq hV χ' (k + 1) := by
            have h : x 0 + Bk.T' * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) ≤
                cfg.s_seq hV χ' k + (cfg.P_seq hV χ' k : ℝ) + Bk.c0 := hx.2.2.2.1
            have hexp : Bk.T' * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) = Bk.T' * x 1 - Bk.T' * (cfg.Y_seq hV χ' k : ℝ) := by ring
            rw [hTsucc_eq, hCsucc_eq]; linarith only [h, hexp]
          exact ⟨hx0_ge, hx_right, hx.1, hx.2.1⟩)
        (u := vec2 1 Tk) (Or.inl one_ne_zero) (cfg.C_seq hV χ' k)
        (fun x hx => by simp only [dot2, vec2_0, vec2_1, one_mul]; exact hx.2.1)
        (fun x hx => by
          simp only [dot2, vec2_0, vec2_1, one_mul]
          have h := hx.2.2.1
          have hdist : cfg.clampT Tk * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) =
              Tk * x 1 - cfg.clampT Tk * (cfg.Y_seq hV χ' k : ℝ) := by
            have heq : cfg.clampT Tk * x 1 = Tk * x 1 := congrArg (· * x 1) hTck
            linarith only [heq, show cfg.clampT Tk * (x 1 - (cfg.Y_seq hV χ' k : ℝ)) =
              cfg.clampT Tk * x 1 - cfg.clampT Tk * (cfg.Y_seq hV χ' k : ℝ) by ring]
          change cfg.C_seq hV χ' k ≤ x 0 + Tk * x 1
          linarith only [h, hdist, hsk_def])
    have hSeam_base_eq : cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ) =
        cfg.s_seq hV χ' k + (cfg.P_seq hV χ' k : ℝ) + Bk.c0 := by
      rw [hCsucc_eq, hTsucc_eq]; ring
    have hSeam_base_ge : cfg.χ_w ≤ cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ) := by
      rw [hSeam_base_eq]
      have hPnn : (0 : ℝ) ≤ (cfg.P_seq hV χ' k : ℝ) := Nat.cast_nonneg _
      linarith only [hk_inv.hs_ge, hck_pos, hPnn]
    have hSeam_pack : ∃ P_s : RegionPacking
        {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * x 1 ∧
          (cfg.Y_seq hV χ' (k + 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (cfg.Y_seq hV χ' k : ℝ)},
        rightTrapezoidArea (cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ))
          (cfg.T_seq hV χ' (k + 1)) ((cfg.Y_seq hV χ' k - cfg.Y_seq hV χ' (k + 1) : ℕ) : ℝ) - (P_s.card : ℝ) ≤
        (if k = 0 then cfg.c_w * ((cfg.Y_seq hV χ' 0 - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + cfg.ov_w
         else (1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' k : ℝ) - (cfg.Y_seq hV χ' (k + 1) : ℝ)) +
           (1 + 1 / (8 * cfg.T_seq hV χ' (k + 1)))) := by
      by_cases hk0 : k = 0
      · subst hk0
        rcases packLeftWall_of_oracleLin hO (C := cfg.C_seq hV χ' 1) (T := cfg.T_seq hV χ' 1)
          (cfg.Y_seq hV χ' 1) (cfg.Y_seq hV χ' 0) hY_drop
          (by linarith only [hSeam_base_ge, hV.hχw_nn]) hSeam_base_ge hInv_succ.hT_lo hInv_succ.hT_hi with ⟨Ps, hPs⟩
        exact ⟨Ps, by simpa using hPs⟩
      · have hTs_pos : 0 < cfg.T_seq hV χ' (k + 1) := lt_of_lt_of_le hTend_pos hInv_succ.hT_lo
        have hTs_le1 : cfg.T_seq hV χ' (k + 1) ≤ 1 := by linarith only [hInv_succ.hT_hi, hV.hT0_le]
        rcases packLeftWall_of_bernoulli (C := cfg.C_seq hV χ' (k + 1)) hTs_pos hTs_le1
          (cfg.Y_seq hV χ' (k + 1)) (cfg.Y_seq hV χ' k) hY_drop
          (by linarith only [hSeam_base_ge, hV.hχw_nn]) with ⟨Ps, hPs⟩
        refine ⟨Ps, hPs.trans ?_⟩
        simp only [hk0, ↓reduceIte]
        rw [Nat.cast_sub hY_drop]
        have hYnn : 0 ≤ (cfg.Y_seq hV χ' k : ℝ) - (cfg.Y_seq hV χ' (k + 1) : ℝ) := by
          have : (cfg.Y_seq hV χ' (k + 1) : ℝ) ≤ (cfg.Y_seq hV χ' k : ℝ) := by exact_mod_cast hY_drop
          linarith only [this]
        have hmul : (1 / 2 + cfg.T_seq hV χ' (k + 1)) * ((cfg.Y_seq hV χ' k : ℝ) - (cfg.Y_seq hV χ' (k + 1) : ℝ)) ≤
            (1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' k : ℝ) - (cfg.Y_seq hV χ' (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hInv_succ.hT_hi]) hYnn
        linarith only [hmul]
    rcases hSeam_pack with ⟨P_seam, hPseam⟩
    let P_next : RegionPacking (cfg.prefixRegion hV χ' (k + 1)) :=
      P_seam.appendHalfspace P_pb
        (fun x hx => ⟨hx.1, by linarith only [hx.2.1], hx.2.2.1,
          by have hYk : (cfg.Y_seq hV χ' k : ℝ) ≤ (Nat.floor χ' : ℝ) := by exact_mod_cast hk_inv.hY_le_H
             linarith only [hx.2.2.2, hYk, hH_le, mul_nonneg hz0.le hx.1]⟩)
        (fun x hx => ⟨hx.1, hx.2.1,
          by have : (cfg.Y_seq hV χ' (k + 1) : ℝ) ≤ (cfg.Y_seq hV χ' k : ℝ) := by exact_mod_cast hY_drop
             linarith only [hx.2.2.1, this], hx.2.2.2⟩)
        (u := vec2 0 1) (Or.inr one_ne_zero) (cfg.Y_seq hV χ' k : ℝ)
        (fun x hx => by simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact hx.2.2.2)
        (fun x hx => by simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact hx.2.2.1)
    refine ⟨hInv_all, hStep_all, h1_all, P_next, ?_⟩
    have hcard_next : (P_next.card : ℝ) = (P_seam.card : ℝ) + (P_pre.card : ℝ) +
        (cfg.M_seq hV χ' k : ℝ) * (cfg.P_seq hV χ' k : ℝ) := by
      change (((P_seam.card + (P_pre.card + P_blk.card) : ℕ) : ℝ)) = _
      rw [hPblk_card]; push_cast; ring
    have hFull_id := trapCutArea_full_block_identity_general (cfg.clampT_pos hV Tk) (cfg.clampT_le Tk)
      hz0 hz1 (cfg.Y_seq hV χ' k) (cfg.M_seq hV χ' k) (cfg.P_seq hV χ' k) (χ := χ') (C := cfg.C_seq hV χ' k)
    dsimp only at hFull_id
    have hDef_id := (bentCutBlock_full_area_deficit_id (cfg.clampT_pos hV Tk) (cfg.clampT_le Tk)
      hz0 hz1 (cfg.M_seq hV χ' k) (cfg.P_seq hV χ' k) (η := cfg.η_seq hV χ' k)).2
    have hFull_sub : trapCutArea χ' cfg.z (cfg.C_seq hV χ' (k + 1)) (cfg.T_seq hV χ' (k + 1)) -
        trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.T_seq hV χ' k) -
        (cfg.Y_seq hV χ' k : ℝ) * ((cfg.C_seq hV χ' (k + 1) - cfg.C_seq hV χ' k) -
          (1 / 2 : ℝ) * (cfg.T_seq hV χ' (k + 1) - cfg.T_seq hV χ' k) * (cfg.Y_seq hV χ' k : ℝ)) -
        (cfg.M_seq hV χ' k : ℝ) * (cfg.P_seq hV χ' k : ℝ) = cfg.blkDeficit hV χ' k := by
      have hTca_eq : trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.clampT Tk) =
          trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.T_seq hV χ' k) :=
        congrArg (trapCutArea χ' cfg.z (cfg.C_seq hV χ' k)) hTck
      have hTdiff_eq : Bk.T' - cfg.clampT Tk = cfg.T_seq hV χ' (k + 1) - cfg.T_seq hV χ' k := by
        linarith only [hTsucc_eq, hTck]
      have h1 : trapCutArea χ' cfg.z (cfg.C_seq hV χ' (k + 1)) (cfg.T_seq hV χ' (k + 1)) -
          trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.T_seq hV χ' k) -
          (cfg.Y_seq hV χ' k : ℝ) * ((cfg.C_seq hV χ' (k + 1) - cfg.C_seq hV χ' k) -
            (1 / 2 : ℝ) * (cfg.T_seq hV χ' (k + 1) - cfg.T_seq hV χ' k) * (cfg.Y_seq hV χ' k : ℝ)) =
          (cfg.M_seq hV χ' k : ℝ) * ((cfg.P_seq hV χ' k : ℝ) + Bk.c0) +
            (1 / 2 : ℝ) * Bk.κ * (cfg.M_seq hV χ' k : ℝ) ^ 2 -
            ((cfg.M_seq hV χ' k : ℝ) * Bk.q * Bk.d - Bk.w - cfg.η_seq hV χ' k) ^ 2 / (2 * cfg.z * Bk.d) +
            (cfg.z * ((cfg.P_seq hV χ' k : ℝ) - (cfg.M_seq hV χ' k : ℝ) * Bk.Z) + Bk.w + cfg.η_seq hV χ' k +
              cfg.z * Bk.c0) ^ 2 / (2 * cfg.z * Bk.d') := by
        rw [← hTca_eq, ← hTdiff_eq]
        exact hFull_id
      have h2 : (cfg.M_seq hV χ' k : ℝ) * ((cfg.P_seq hV χ' k : ℝ) + Bk.c0) +
            (1 / 2 : ℝ) * Bk.κ * (cfg.M_seq hV χ' k : ℝ) ^ 2 -
            ((cfg.M_seq hV χ' k : ℝ) * Bk.q * Bk.d - Bk.w - cfg.η_seq hV χ' k) ^ 2 / (2 * cfg.z * Bk.d) +
            (cfg.z * ((cfg.P_seq hV χ' k : ℝ) - (cfg.M_seq hV χ' k : ℝ) * Bk.Z) + Bk.w + cfg.η_seq hV χ' k +
              cfg.z * Bk.c0) ^ 2 / (2 * cfg.z * Bk.d') -
            (cfg.M_seq hV χ' k : ℝ) * (cfg.P_seq hV χ' k : ℝ) = cfg.blkDeficit hV χ' k := hDef_id
      linarith only [h1, h2]
    have hSeam_area : rightTrapezoidArea (cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ))
        (cfg.T_seq hV χ' (k + 1)) ((cfg.Y_seq hV χ' k - cfg.Y_seq hV χ' (k + 1) : ℕ) : ℝ) =
        (cfg.Y_seq hV χ' k : ℝ) * (cfg.C_seq hV χ' (k + 1) - (1 / 2 : ℝ) * cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ)) -
        (cfg.Y_seq hV χ' (k + 1) : ℝ) * (cfg.C_seq hV χ' (k + 1) - (1 / 2 : ℝ) * cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' (k + 1) : ℝ)) := by
      unfold rightTrapezoidArea; rw [Nat.cast_sub hY_drop]; ring
    have hBot_rel :
        (cfg.Y_seq hV χ' k : ℝ) * ((cfg.C_seq hV χ' (k + 1) - cfg.C_seq hV χ' k) -
          (1 / 2 : ℝ) * (cfg.T_seq hV χ' (k + 1) - cfg.T_seq hV χ' k) * (cfg.Y_seq hV χ' k : ℝ)) +
        (cfg.Y_seq hV χ' k : ℝ) * (cfg.C_seq hV χ' k - (1 / 2 : ℝ) * cfg.T_seq hV χ' k * (cfg.Y_seq hV χ' k : ℝ)) -
        (cfg.Y_seq hV χ' (k + 1) : ℝ) * (cfg.C_seq hV χ' (k + 1) - (1 / 2 : ℝ) * cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' (k + 1) : ℝ)) =
        rightTrapezoidArea (cfg.C_seq hV χ' (k + 1) - cfg.T_seq hV χ' (k + 1) * (cfg.Y_seq hV χ' k : ℝ))
          (cfg.T_seq hV χ' (k + 1)) ((cfg.Y_seq hV χ' k - cfg.Y_seq hV χ' (k + 1) : ℕ) : ℝ) := by
      rw [hSeam_area]; ring
    rw [hcard_next, Finset.sum_range_succ]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.Ico_self,
        Finset.Ico_eq_empty (by omega : ¬ 1 < 0), Finset.sum_empty, add_zero] at hP_pre hPseam ⊢
      have hP_pre' : trapCutArea χ' cfg.z (cfg.C_seq hV χ' 0) (cfg.T_seq hV χ' 0) -
          (cfg.Y_seq hV χ' 0 : ℝ) * (cfg.C_seq hV χ' 0 - (1 / 2 : ℝ) * cfg.T_seq hV χ' 0 * (cfg.Y_seq hV χ' 0 : ℝ)) -
          (P_pre.card : ℝ) ≤
          cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w +
            cfg.wLCap * (1 + cfg.z * cfg.wLCap) + ∑ m ∈ Finset.range 0, cfg.blkDeficit hV χ' m := hP_pre
      have hHsub : ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + ((cfg.Y_seq hV χ' 0 - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) =
          ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_inv.hY_le_H, Nat.cast_sub hY_drop, Nat.cast_sub hInv_succ.hY_le_H]; ring
      have hcw_eq : cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) +
          cfg.c_w * ((cfg.Y_seq hV χ' 0 - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) =
          cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) := by rw [← mul_add, hHsub]
      linarith only [hP_pre', hPseam, hFull_sub, hBot_rel, hcw_eq]
    · have hk1 : 1 ≤ k := by omega
      simp only [hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hP_pre hPseam ⊢
      rw [Finset.sum_Ico_succ_top hk1]
      have hP_pre' : trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.T_seq hV χ' k) -
          (cfg.Y_seq hV χ' k : ℝ) * (cfg.C_seq hV χ' k - (1 / 2 : ℝ) * cfg.T_seq hV χ' k * (cfg.Y_seq hV χ' k : ℝ)) -
          (P_pre.card : ℝ) ≤
          cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w +
            cfg.wLCap * (1 + cfg.z * cfg.wLCap) + ∑ m ∈ Finset.range k, cfg.blkDeficit hV χ' m +
            ∑ m ∈ Finset.Ico 1 k, ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
              (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1)))) := hP_pre
      linarith only [hP_pre', hPseam, hFull_sub, hBot_rel]

/-! ## Section 4: Per-Block Deficit Bounds, Full/Partial Slabs, and Inductive Trapezoid Packer -/

/-- Uniform bound on `w + η` and the quadratic residual `eR^2 / (2 * z * B.d')` at any step `m`. -/
private theorem blkDeficit_wEta_eR {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {m : ℕ}
    (hm : cfg.StepInv hV χ' m) :
    let T := cfg.T_seq hV χ' m
    let B := cfg.B_seq hV χ' m
    let M := cfg.M_seq hV χ' m
    let P := cfg.P_seq hV χ' m
    let η := cfg.η_seq hV χ' m
    let eR := cfg.z * ((P : ℝ) - (M : ℝ) * B.Z) + B.w + η + cfg.z * B.c0
    B.w + η ≤ T * cfg.wEtaT ∧
    eR ^ 2 / (2 * cfg.z * B.d') ≤ (cfg.eRT * T) ^ 2 / (2 * cfg.z) := by
  intro T B M P η eR
  rcases hV.basics with ⟨_, ⟨hd0_ge, _, _, _⟩, ⟨_, hrho_pos, hsMin_gt, _⟩, ⟨hTend_pos, _, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hT_pos : 0 < T := lt_of_lt_of_le hTend_pos hm.hT_lo
  rcases cfg.B_seq_bounds hV χ' hm.hT_lo hm.hT_hi with
    ⟨_, ⟨_, hq_hi, hq_pos⟩, ⟨hd_ge, hd_le, hw_nn, hw_le⟩, ⟨hZ_pos, _, _, _, _, hT'_lo, hc0_le, hc0_pos⟩⟩
  have hqd_le : B.q * B.d ≤ (1 / 2 : ℝ) * T * cfg.T0 * cfg.d0 := by
    have hq_T : B.q ≤ (1 / 2 : ℝ) * T * cfg.T0 := by nlinarith only [hq_hi, hm.hT_hi, hT_pos]
    exact mul_le_mul hq_T hd_le (by linarith only [hd_ge]) (by positivity)
  have hwη_le : B.w + η ≤ T * cfg.wEtaT := by
    unfold wEtaT; nlinarith only [hw_le, hm.hη_lt, hqd_le]
  have hα_nn : 0 ≤ (M : ℝ) * B.Z - (P : ℝ) := by
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hZ_pos.le)
    change (P : ℝ) ≤ (M : ℝ) * B.Z at h; linarith only [h]
  have hα_lt1 : (M : ℝ) * B.Z - (P : ℝ) < 1 := by
    have h := Nat.lt_floor_add_one ((M : ℝ) * B.Z)
    change (M : ℝ) * B.Z < (P : ℝ) + 1 at h; linarith only [h]
  have heR_lo : -(cfg.eRT * T) ≤ eR := by
    have h1 : -cfg.z ≤ eR := by
      dsimp only [eR]
      have hzc : 0 ≤ cfg.z * B.c0 := mul_nonneg hz0.le hc0_pos.le
      nlinarith only [hα_lt1, hw_nn, hm.hη_nn, hzc, hz0]
    have h2 : cfg.z ≤ (cfg.z / cfg.TendLo) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hTend_pos]; nlinarith only [hm.hT_lo, hz0]
    have h3 : (cfg.z / cfg.TendLo) * T ≤ cfg.eRT * T :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hT_pos.le
    linarith only [h1, h2, h3]
  have heR_hi : eR ≤ cfg.eRT * T := by
    have h1 : eR ≤ T * cfg.wEtaT + cfg.z * (cfg.betaT * T) := by
      dsimp only [eR]
      have hza : 0 ≤ cfg.z * ((M : ℝ) * B.Z - (P : ℝ)) := mul_nonneg hz0.le hα_nn
      have hzc : cfg.z * B.c0 ≤ cfg.z * (cfg.betaT * T) := mul_le_mul_of_nonneg_left hc0_le hz0.le
      linarith only [hwη_le, hza, hzc]
    have h2 : T * cfg.wEtaT + cfg.z * (cfg.betaT * T) = (cfg.wEtaT + cfg.z * cfg.betaT) * T := by ring
    have h3 : (cfg.wEtaT + cfg.z * cfg.betaT) * T ≤ cfg.eRT * T :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hT_pos.le
    linarith only [h1, h2, h3]
  have heR_sq : eR ^ 2 ≤ (cfg.eRT * T) ^ 2 := by nlinarith only [heR_lo, heR_hi]
  have hd'_ge1 : 1 ≤ B.d' := by
    have hdef : B.d' = 1 + cfg.z * B.T' := rfl
    have hT'_nn : 0 ≤ B.T' := by nlinarith only [hT'_lo, hsMin_gt, hT_pos]
    nlinarith only [hdef, hz0, hT'_nn]
  have hdiv : eR ^ 2 / (2 * cfg.z * B.d') ≤ (cfg.eRT * T) ^ 2 / (2 * cfg.z) := by
    calc eR ^ 2 / (2 * cfg.z * B.d')
        ≤ (cfg.eRT * T) ^ 2 / (2 * cfg.z * B.d') :=
          div_le_div_of_nonneg_right heR_sq (by nlinarith only [hz0, hd'_ge1])
      _ ≤ (cfg.eRT * T) ^ 2 / (2 * cfg.z) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [hz0, hd'_ge1])
  exact ⟨hwη_le, hdiv⟩

/-- Block-0 deficit bound for full-slab telescoping (`blkDeficit 0 ≤ cfg.wBlk0`), together with
the same bound on its positive linear part for partial-block termination. -/
private theorem blkDeficit_zero_le {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ}
    (h0 : cfg.StepInv hV χ' 0) :
    cfg.blkDeficit hV χ' 0 ≤ cfg.wBlk0 ∧
    (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).c0 +
      ((cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).q / cfg.z) *
        ((cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0) ≤ cfg.wBlk0 := by
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hT0_eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
  have hT0_sq : cfg.T_seq hV χ' 0 ^ 2 = cfg.T0 ^ 2 := rfl
  rcases cfg.B_seq_bounds hV χ' h0.hT_lo h0.hT_hi with
    ⟨_, ⟨_, hq_hi0, hq_pos⟩, ⟨hd_ge, _, hw_nn, _⟩, ⟨_, _, _, _, _, _, hc0_le0, hc0_pos⟩⟩
  have hq_hi : (cfg.B_seq hV χ' 0).q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 := by rw [← hT0_sq]; exact hq_hi0
  have hc0_le : (cfg.B_seq hV χ' 0).c0 ≤ cfg.betaT * cfg.T0 := by rw [← hT0_eq]; exact hc0_le0
  rcases cfg.blkDeficit_wEta_eR hV h0 with ⟨hwη0, heR0⟩
  have hwη : (cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0 ≤ cfg.T0 * cfg.wEtaT := by rw [← hT0_eq]; exact hwη0
  have heR : (cfg.z * ((cfg.P_seq hV χ' 0 : ℝ) - (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).Z) +
      (cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0 + cfg.z * (cfg.B_seq hV χ' 0).c0) ^ 2 /
      (2 * cfg.z * (cfg.B_seq hV χ' 0).d') ≤ (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) := by
    rw [← hT0_eq]; exact heR0
  have hM0_le : (cfg.M_seq hV χ' 0 : ℝ) ≤ cfg.M0Hi := by have h := h0.hM_le; simp only [↓reduceIte] at h; exact h
  have hNr0_hi : (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 ≤ 3 / 2 := by
    have h := h0.hNr_hi; simp only [↓reduceIte] at h; exact h
  have hNr0_lo : (1 / 2 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 := by
    have h := h0.hNr_lo; simp only [↓reduceIte] at h; exact h
  have hM0_lt : (cfg.M_seq hV χ' 0 : ℝ) < ((cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0) / (cfg.B_seq hV χ' 0).q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hNr0_lo]) hq_pos.le)
  have hMq_le : (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).q ≤ 3 / 2 + (1 / 2 : ℝ) * cfg.T0 ^ 2 := by
    have h1 : (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).q <
        ((cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0) + (cfg.B_seq hV χ' 0).q := by
      have h2 := mul_lt_mul_of_pos_right hM0_lt hq_pos
      rw [add_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne'] at h2; exact h2
    linarith only [h1, hNr0_hi, hq_hi]
  have hterm1 : (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).c0 ≤ cfg.M0Hi * cfg.betaT * cfg.T0 := by
    have h1 : (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).c0 ≤ cfg.M0Hi * (cfg.betaT * cfg.T0) :=
      mul_le_mul hM0_le hc0_le hc0_pos.le (by unfold M0Hi; have := hV.basics.1.2.2.1; positivity)
    linarith only [h1, show cfg.M0Hi * (cfg.betaT * cfg.T0) = cfg.M0Hi * cfg.betaT * cfg.T0 by ring]
  have hterm2 : ((cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).q / cfg.z) *
      ((cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0) ≤
      ((3 / 2 : ℝ) + (1 / 2 : ℝ) * cfg.T0 ^ 2) / cfg.z * (cfg.T0 * cfg.wEtaT) :=
    mul_le_mul (div_le_div_of_nonneg_right hMq_le hz0.le) hwη (by linarith only [hw_nn, h0.hη_nn]) (by positivity)
  have hneg : 0 ≤ ((cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0) ^ 2 / (2 * cfg.z * (cfg.B_seq hV χ' 0).d) :=
    div_nonneg (sq_nonneg _) (by nlinarith only [hz0, hd_ge])
  have heR_nn : 0 ≤ (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) := by positivity
  unfold blkDeficit wBlk0
  exact ⟨by linarith only [hterm1, hterm2, heR, hneg], by linarith only [hterm1, hterm2, heR_nn]⟩

/-- Telescoping per-block deficit bound for `m ≥ 1`, together with the same bound on its
positive linear part for partial-block termination. -/
private theorem blkDeficit_le_tele {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm : cfg.StepInv hV χ' m) :
    cfg.blkDeficit hV χ' m ≤
      cfg.cI3 * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
      cfg.cI5 * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) ∧
    (cfg.M_seq hV χ' m : ℝ) * (cfg.B_seq hV χ' m).c0 +
      ((cfg.M_seq hV χ' m : ℝ) * (cfg.B_seq hV χ' m).q / cfg.z) *
        ((cfg.B_seq hV χ' m).w + cfg.η_seq hV χ' m) ≤
      cfg.cI3 * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
      cfg.cI5 * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
  rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, _, _⟩, ⟨_, hrho_pos, _, _⟩, ⟨hTend_pos, _, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  set T := cfg.T_seq hV χ' m
  set B := cfg.B_seq hV χ' m
  have hT_pos : 0 < T := lt_of_lt_of_le hTend_pos hm.hT_lo
  rcases cfg.B_seq_bounds hV χ' hm.hT_lo hm.hT_hi with
    ⟨_, ⟨hq_lo, hq_hi, hq_pos⟩, ⟨hd_ge, _, hw_nn, _⟩, ⟨_, hκ_lo, _, _, _, _, hc0_le, hc0_pos⟩⟩
  rcases cfg.blkDeficit_wEta_eR hV hm with ⟨hwη, heR⟩
  have hm0 : m ≠ 0 := by omega
  have hNr_lo : cfg.nmLo ≤ (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m := by
    have h := hm.hNr_lo; simp only [hm0, ↓reduceIte] at h; exact h
  have hNr_hi : (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m ≤ cfg.nmHi := by
    have h := hm.hNr_hi; simp only [hm0, ↓reduceIte] at h; exact h
  have hM_lt : (cfg.M_seq hV χ' m : ℝ) < ((cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m) / B.q + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hNr_lo, hV.hnmLo_pos]) hq_pos.le)
  have hM_le_div : (cfg.M_seq hV χ' m : ℝ) ≤ cfg.nmHi / (cfg.qLoC * T ^ 2) + 1 := by
    have h1 : ((cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m) / B.q ≤ cfg.nmHi / (cfg.qLoC * T ^ 2) :=
      div_le_div₀ (by unfold nmHi; have := hV.hnm_ge2; positivity) hNr_hi (by positivity) hq_lo
    linarith only [hM_lt, h1]
  have hMq_le : (cfg.M_seq hV χ' m : ℝ) * B.q ≤ cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2 := by
    have h1 : (cfg.M_seq hV χ' m : ℝ) * B.q < ((cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m) + B.q := by
      have h2 := mul_lt_mul_of_pos_right hM_lt hq_pos
      rw [add_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne'] at h2; exact h2
    have hq_T0 : B.q ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
      hq_hi.trans (by nlinarith only [pow_le_pow_left₀ hT_pos.le hm.hT_hi 2])
    linarith only [h1, hNr_hi, hq_T0]
  -- Key conversion: `1 / z ≤ B.κ / (qLoC^2 * T^4)` and `1 ≤ z * B.κ / (qLoC^2 * T^4)`
  have h1z_le : 1 / cfg.z ≤ B.κ / (cfg.qLoC ^ 2 * T ^ 4) := by
    rw [div_le_div_iff₀ hz0 (by positivity)]
    have := (div_le_iff₀ hz0).mp hκ_lo
    linarith only [this]
  have h1_le : 1 ≤ cfg.z * B.κ / (cfg.qLoC ^ 2 * T ^ 4) := by
    rw [one_le_div (by positivity)]
    linarith only [(div_le_iff₀ hz0).mp hκ_lo]
  have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
  have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold wEtaT; nlinarith only [hT0, hd0_ge]
  -- Term 1: `M * B.c0`
  have ht1 : (cfg.M_seq hV χ' m : ℝ) * B.c0 ≤
      (cfg.betaT * cfg.z / cfg.qLoC ^ 2) * (B.κ / T ^ 3) +
      (cfg.nmHi * cfg.betaT * cfg.z / cfg.qLoC ^ 3) * (B.κ / T ^ 5) := by
    have hMc : (cfg.M_seq hV χ' m : ℝ) * B.c0 ≤ (cfg.nmHi / (cfg.qLoC * T ^ 2) + 1) * (cfg.betaT * T) :=
      mul_le_mul hM_le_div hc0_le hc0_pos.le (by positivity)
    have h1a : (cfg.nmHi / (cfg.qLoC * T ^ 2)) * (cfg.betaT * T) ≤
        (cfg.nmHi * cfg.betaT * cfg.z / cfg.qLoC ^ 3) * (B.κ / T ^ 5) := by
      have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ (cfg.nmHi / (cfg.qLoC * T ^ 2)) * (cfg.betaT * T) by positivity)
      rw [mul_one] at hmul
      refine hmul.trans_eq ?_
      field_simp [hqLoC_pos.ne', hT_pos.ne']
    have h1b : cfg.betaT * T ≤ (cfg.betaT * cfg.z / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left h1_le (mul_nonneg hbeta_pos.le hT_pos.le)
      rw [mul_one] at hmul
      refine hmul.trans_eq ?_
      field_simp [hqLoC_pos.ne', hT_pos.ne']
    have hexp : (cfg.nmHi / (cfg.qLoC * T ^ 2) + 1) * (cfg.betaT * T) =
        (cfg.nmHi / (cfg.qLoC * T ^ 2)) * (cfg.betaT * T) + cfg.betaT * T := by ring
    linarith only [hMc, hexp, h1a, h1b]
  -- Term 2: `(M * q / z) * (w + η)`
  have ht2 : ((cfg.M_seq hV χ' m : ℝ) * B.q / cfg.z) * (B.w + cfg.η_seq hV χ' m) ≤
      ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * cfg.wEtaT / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by
    have h1 : ((cfg.M_seq hV χ' m : ℝ) * B.q / cfg.z) * (B.w + cfg.η_seq hV χ' m) ≤
        ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * (T * cfg.wEtaT)) * (1 / cfg.z) := by
      have h2 := mul_le_mul (div_le_div_of_nonneg_right hMq_le hz0.le) hwη (by linarith only [hw_nn, hm.hη_nn]) (by positivity)
      linarith only [h2, show (cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) / cfg.z * (T * cfg.wEtaT) =
        ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * (T * cfg.wEtaT)) * (1 / cfg.z) by ring]
    have h3 : ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * (T * cfg.wEtaT)) * (1 / cfg.z) ≤
        ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * (T * cfg.wEtaT)) * (B.κ / (cfg.qLoC ^ 2 * T ^ 4)) :=
      mul_le_mul_of_nonneg_left h1z_le (by positivity)
    refine (h1.trans h3).trans_eq ?_
    field_simp [hqLoC_pos.ne', hT_pos.ne']
  -- Term 3: `eR^2 / (2 * z * d')`
  have ht3 : (cfg.z * ((cfg.P_seq hV χ' m : ℝ) - (cfg.M_seq hV χ' m : ℝ) * B.Z) + B.w + cfg.η_seq hV χ' m +
      cfg.z * B.c0) ^ 2 / (2 * cfg.z * B.d') ≤
      ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by
    have h1 : (cfg.eRT * T) ^ 2 / (2 * cfg.z) = ((1 / 2 : ℝ) * cfg.eRT ^ 2 * T ^ 2) * (1 / cfg.z) := by ring
    have h2 : ((1 / 2 : ℝ) * cfg.eRT ^ 2 * T ^ 2) * (1 / cfg.z) ≤
        ((1 / 2 : ℝ) * cfg.eRT ^ 2 * T ^ 2) * (B.κ / (cfg.qLoC ^ 2 * T ^ 4)) :=
      mul_le_mul_of_nonneg_left h1z_le (by positivity)
    have h3 : ((1 / 2 : ℝ) * cfg.eRT ^ 2 * T ^ 2) * (B.κ / (cfg.qLoC ^ 2 * T ^ 4)) =
        ((1 / 2 : ℝ) * cfg.eRT ^ 2 / cfg.qLoC ^ 2) * T * (B.κ / T ^ 3) := by
      field_simp [hqLoC_pos.ne', hT_pos.ne']
    have h4 : ((1 / 2 : ℝ) * cfg.eRT ^ 2 / cfg.qLoC ^ 2) * T * (B.κ / T ^ 3) ≤
        ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by
      have hκ_nn : 0 ≤ B.κ := le_trans (by positivity) hκ_lo
      have h5 : ((1 / 2 : ℝ) * cfg.eRT ^ 2 / cfg.qLoC ^ 2) * T ≤ (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2 := by
        have := mul_le_mul_of_nonneg_left hm.hT_hi (show 0 ≤ (1 / 2 : ℝ) * cfg.eRT ^ 2 / cfg.qLoC ^ 2 by positivity)
        linarith only [this, show (1 / 2 : ℝ) * cfg.eRT ^ 2 / cfg.qLoC ^ 2 * cfg.T0 =
          (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h5 (div_nonneg hκ_nn (pow_pos hT_pos 3).le)
    exact heR.trans (by linarith only [h1, h2, h3, h4])
  have hneg : 0 ≤ (B.w + cfg.η_seq hV χ' m) ^ 2 / (2 * cfg.z * B.d) :=
    div_nonneg (sq_nonneg _) (by nlinarith only [hz0, hd_ge])
  unfold blkDeficit cI3 cI5
  have hsplit : ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * cfg.wEtaT + cfg.betaT * cfg.z +
      (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0) / cfg.qLoC ^ 2 * (B.κ / T ^ 3) =
      ((cfg.nmHi + (1 / 2 : ℝ) * cfg.T0 ^ 2) * cfg.wEtaT / cfg.qLoC ^ 2) * (B.κ / T ^ 3) +
      (cfg.betaT * cfg.z / cfg.qLoC ^ 2) * (B.κ / T ^ 3) +
      ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by ring
  have ht3_nn : 0 ≤ ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 / cfg.qLoC ^ 2) * (B.κ / T ^ 3) := by
    have hκ_nn : 0 ≤ B.κ := le_trans (by positivity) hκ_lo
    positivity
  exact ⟨by linarith only [ht1, ht2, ht3, hneg, hsplit], by linarith only [ht1, ht2, ht3_nn, hsplit]⟩

/-- Width-linear block-0 deficit bound for partial slabs:
`blkDeficit 0 ≤ cfg.cPart * P_0 + (cfg.wBlk0Fix - cfg.wTerm)`. -/
private theorem blkDeficit_zero_le_part {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ}
    (h0 : cfg.StepInv hV χ' 0) :
    cfg.blkDeficit hV χ' 0 ≤ cfg.cPart * (cfg.P_seq hV χ' 0 : ℝ) + (cfg.wBlk0Fix - cfg.wTerm) := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, _, _⟩, ⟨_, hrho_pos, hsMin_gt, _⟩, ⟨hTend_pos, hTend_lt, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hT0_eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
  have hT0_sq : cfg.T_seq hV χ' 0 ^ 2 = cfg.T0 ^ 2 := rfl
  set B0 := cfg.B_seq hV χ' 0
  rcases cfg.B_seq_bounds hV χ' h0.hT_lo h0.hT_hi with
    ⟨⟨hlam_gt, hlam_le⟩, ⟨hq_lo0, _, hq_pos⟩, ⟨hd_ge, _, hw_nn, _⟩, ⟨hZ_pos, _, _, _, _, _, hc0_le0, hc0_pos⟩⟩
  have hq_lo : cfg.qLoC * cfg.T0 ^ 2 ≤ B0.q := by rw [← hT0_sq]; exact hq_lo0
  have hc0_le : B0.c0 ≤ cfg.betaT * cfg.T0 := by rw [← hT0_eq]; exact hc0_le0
  rcases cfg.blkDeficit_wEta_eR hV h0 with ⟨hwη0, heR0⟩
  have hwη : B0.w + cfg.η_seq hV χ' 0 ≤ cfg.T0 * cfg.wEtaT := by rw [← hT0_eq]; exact hwη0
  have heR : (cfg.z * ((cfg.P_seq hV χ' 0 : ℝ) - (cfg.M_seq hV χ' 0 : ℝ) * B0.Z) + B0.w + cfg.η_seq hV χ' 0 +
      cfg.z * B0.c0) ^ 2 / (2 * cfg.z * B0.d') ≤ (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) := by
    rw [← hT0_eq]; exact heR0
  have hMqz_le : (cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z ≤ cfg.lam0 * ((cfg.P_seq hV χ' 0 : ℝ) + 1) := by
    have hMZ_lt : (cfg.M_seq hV χ' 0 : ℝ) * B0.Z < (cfg.P_seq hV χ' 0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hZ_def : B0.Z = B0.q * B0.d / (cfg.z * B0.lam) := rfl
    have h1 : (cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z ≤ (cfg.M_seq hV χ' 0 : ℝ) * B0.Z * B0.lam := by
      rw [hZ_def]
      have h2 : (cfg.M_seq hV χ' 0 : ℝ) * (B0.q * B0.d / (cfg.z * B0.lam)) * B0.lam =
          ((cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z) * B0.d := by field_simp [hz0.ne', (show B0.lam ≠ 0 by linarith only [hlam_gt])]
      rw [h2]; nlinarith only [hd_ge, show 0 ≤ (cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z by positivity]
    have h2 : (cfg.M_seq hV χ' 0 : ℝ) * B0.Z * B0.lam ≤ ((cfg.P_seq hV χ' 0 : ℝ) + 1) * cfg.lam0 :=
      mul_le_mul hMZ_lt.le hlam_le (by linarith only [hlam_gt]) (by positivity)
    linarith only [h1, h2]
  have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold wEtaT; nlinarith only [hT0, hd0_ge]
  have hlam0_pos : 0 < cfg.lam0 := by linarith only [hlam0_gt]
  have hT_c0q : cfg.z * B0.c0 / B0.q ≤ cfg.betaT * cfg.z / (cfg.qLoC * cfg.T0) := by
    calc cfg.z * B0.c0 / B0.q
        ≤ cfg.z * (cfg.betaT * cfg.T0) / (cfg.qLoC * cfg.T0 ^ 2) :=
          div_le_div₀ (mul_nonneg hz0.le (mul_nonneg hbeta_pos.le hT0.le)) (mul_le_mul_of_nonneg_left hc0_le hz0.le)
            (by positivity) hq_lo
      _ = cfg.betaT * cfg.z / (cfg.qLoC * cfg.T0) := by field_simp [hqLoC_pos.ne', hT0.ne']
  have hMc0 : (cfg.M_seq hV χ' 0 : ℝ) * B0.c0 ≤
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0)) * cfg.z * ((cfg.P_seq hV χ' 0 : ℝ) + 1) := by
    have heq : (cfg.M_seq hV χ' 0 : ℝ) * B0.c0 = ((cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z) * (cfg.z * B0.c0 / B0.q) := by
      field_simp [hz0.ne', hq_pos.ne']; rw [mul_div_cancel_right₀ _ hq_pos.ne']
    rw [heq]
    have h1 := mul_le_mul hMqz_le hT_c0q (by positivity) (by positivity)
    linarith only [h1, show cfg.lam0 * ((cfg.P_seq hV χ' 0 : ℝ) + 1) * (cfg.betaT * cfg.z / (cfg.qLoC * cfg.T0)) =
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0)) * cfg.z * ((cfg.P_seq hV χ' 0 : ℝ) + 1) by ring]
  have hMc0_slope : cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0) * cfg.z ≤
      cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * cfg.z := by
    have hTend_le_T0 : cfg.TendLo ≤ cfg.T0 := by linarith only [hTend_lt, hV.basics.2.1.2.2.2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_nonneg hbeta_pos.le hlam0_pos.le)
      (by positivity) (mul_le_mul_of_nonneg_left hTend_le_T0 hqLoC_pos.le)) hz0.le
  have hMq_wη : ((cfg.M_seq hV χ' 0 : ℝ) * B0.q / cfg.z) * (B0.w + cfg.η_seq hV χ' 0) ≤
      cfg.lam0 * cfg.wEtaT * cfg.T0 * ((cfg.P_seq hV χ' 0 : ℝ) + 1) := by
    have h1 := mul_le_mul hMqz_le hwη (by linarith only [hw_nn, h0.hη_nn]) (by positivity)
    linarith only [h1, show cfg.lam0 * ((cfg.P_seq hV χ' 0 : ℝ) + 1) * (cfg.T0 * cfg.wEtaT) =
      cfg.lam0 * cfg.wEtaT * cfg.T0 * ((cfg.P_seq hV χ' 0 : ℝ) + 1) by ring]
  have hPz_pos : 0 < cfg.PzLo := by
    have hPz_eq : cfg.PzLo / cfg.z = cfg.MZMin - 1 := by
      unfold PzLo PFracLo MZMin
      field_simp [hz0.ne', hlam0_pos.ne', (show cfg.nmLo ≠ 0 by linarith only [hV.hnmLo_pos])]
    have : 0 < cfg.PzLo / cfg.z := by linarith only [hPz_eq, hV.hMZ_ge]
    nlinarith only [this, hz0, div_mul_cancel₀ cfg.PzLo hz0.ne']
  have hcPart_ge : cfg.lam0 * cfg.wEtaT * cfg.T0 + (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z ≤ cfg.cPart := by
    unfold cPart
    have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
    have herr_nn : 0 ≤ cfg.errHi := by
      unfold errHi; have := hV.basics.2.2.1.1; have : 0 < cfg.d0 := by linarith only [hd0_ge]
      positivity
    have h1 : 0 ≤ (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2 / cfg.PzLo := by positivity
    have h2 : 0 ≤ (cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
        1 + 1 / (8 * cfg.TendLo)) * (cfg.z / cfg.PzLo) := by positivity
    have h3 : 0 ≤ (1 / 2 + cfg.T0) * (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
        (cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + cfg.z / cfg.PzLo) := by
      have hsMin_pos : 0 < cfg.sMin := by linarith only [hsMin_gt]
      positivity
    linarith only [h1, h2, h3]
  have hneg : 0 ≤ (B0.w + cfg.η_seq hV χ' 0) ^ 2 / (2 * cfg.z * B0.d) :=
    div_nonneg (sq_nonneg _) (by nlinarith only [hz0, hd_ge])
  have hP0_nn : 0 ≤ (cfg.P_seq hV χ' 0 : ℝ) := Nat.cast_nonneg _
  have hmul_cP : (cfg.lam0 * cfg.wEtaT * cfg.T0 + (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z) *
      (cfg.P_seq hV χ' 0 : ℝ) ≤ cfg.cPart * (cfg.P_seq hV χ' 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hcPart_ge hP0_nn
  have hmul_s : ((cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0)) * cfg.z) * (cfg.P_seq hV χ' 0 : ℝ) ≤
      ((cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z) * (cfg.P_seq hV χ' 0 : ℝ) :=
    mul_le_mul_of_nonneg_right hMc0_slope hP0_nn
  have halg1 : (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0)) * cfg.z * ((cfg.P_seq hV χ' 0 : ℝ) + 1) =
      ((cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.T0)) * cfg.z) * (cfg.P_seq hV χ' 0 : ℝ) +
      cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.T0) := by ring
  unfold blkDeficit wBlk0Fix
  linarith only [hMc0, halg1, hmul_s, hMq_wη, heR, hneg, hmul_cP]

/-- Width-linear per-block plus seam deficit bound for `m ≥ 1`:
`blkDeficit m + seam(m) ≤ cfg.cPart * P_m`. -/
private theorem blkDeficit_le_part {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hm : cfg.StepInv hV χ' m) (hnext : cfg.StepInv hV χ' (m + 1))
    (hT_drop : cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m)
    (hT_sMin : cfg.sMin * cfg.T_seq hV χ' m ≤ cfg.T_seq hV χ' (m + 1))
    (hT_sub : cfg.T_seq hV χ' (m + 1) = cfg.T_seq hV χ' m - (cfg.B_seq hV χ' m).κ)
    (_hY_drop : cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m)
    (hP_ge : cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' m : ℝ)) :
    cfg.blkDeficit hV χ' m +
      ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
        (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1)))) ≤
    cfg.cPart * (cfg.P_seq hV χ' m : ℝ) := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, _, _⟩, ⟨_, hrho_pos, hsMin_gt, _⟩, ⟨hTend_pos, _, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  set Tm := cfg.T_seq hV χ' m; set Tn := cfg.T_seq hV χ' (m + 1)
  set Bm := cfg.B_seq hV χ' m; set Bn := cfg.B_seq hV χ' (m + 1)
  have hTm_pos : 0 < Tm := lt_of_lt_of_le hTend_pos hm.hT_lo
  have hTn_pos : 0 < Tn := lt_of_lt_of_le hTend_pos hnext.hT_lo
  have hlam0_pos : 0 < cfg.lam0 := by linarith only [hlam0_gt]
  have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
  have hsMin_pos : 0 < cfg.sMin := by linarith only [hsMin_gt]
  have hPz_pos : 0 < cfg.PzLo := by
    have hPz_eq : cfg.PzLo / cfg.z = cfg.MZMin - 1 := by
      unfold PzLo PFracLo MZMin
      field_simp [hz0.ne', hlam0_pos.ne', (show cfg.nmLo ≠ 0 by linarith only [hV.hnmLo_pos])]
    have : 0 < cfg.PzLo / cfg.z := by linarith only [hPz_eq, hV.hMZ_ge]
    nlinarith only [this, hz0, div_mul_cancel₀ cfg.PzLo hz0.ne']
  have h1_le_P : 1 ≤ (cfg.z / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hP_ge (div_nonneg hz0.le hPz_pos.le)
    rwa [div_mul_div_cancel₀ hPz_pos.ne', div_self hz0.ne'] at h1
  have h1z_le_P : 1 / cfg.z ≤ (cfg.P_seq hV χ' m : ℝ) / cfg.PzLo := by
    rw [div_le_div_iff₀ hz0 hPz_pos, one_mul, mul_comm]; linarith only [(div_le_iff₀ hz0).mp hP_ge]
  rcases cfg.B_seq_bounds hV χ' hm.hT_lo hm.hT_hi with
    ⟨⟨hlamm_gt, hlamm_le⟩, ⟨hqm_lo, _, hqm_pos⟩, ⟨hdm_ge, hdm_le, hwm_nn, _⟩, ⟨_, _, _, _, _, _, hc0m_le, _⟩⟩
  rcases cfg.B_seq_bounds hV χ' hnext.hT_lo hnext.hT_hi with
    ⟨⟨hlamn_gt, _⟩, ⟨hqn_lo, _, hqn_pos⟩, _, _⟩
  rcases cfg.blkDeficit_wEta_eR hV hm with ⟨hwη, heR⟩
  -- 1. `M * q / z ≤ lam0 * (P + 1)`
  have hMqz_le : (cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z ≤ cfg.lam0 * ((cfg.P_seq hV χ' m : ℝ) + 1) := by
    have hMZ_lt : (cfg.M_seq hV χ' m : ℝ) * Bm.Z < (cfg.P_seq hV χ' m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hZ_def : Bm.Z = Bm.q * Bm.d / (cfg.z * Bm.lam) := rfl
    have h1 : (cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z ≤ (cfg.M_seq hV χ' m : ℝ) * Bm.Z * Bm.lam := by
      rw [hZ_def]
      have h2 : (cfg.M_seq hV χ' m : ℝ) * (Bm.q * Bm.d / (cfg.z * Bm.lam)) * Bm.lam =
          ((cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z) * Bm.d := by
        field_simp [hz0.ne', (show Bm.lam ≠ 0 by linarith only [hlamm_gt])]
      rw [h2]; nlinarith only [hdm_ge, show 0 ≤ (cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z by positivity]
    have h2 : (cfg.M_seq hV χ' m : ℝ) * Bm.Z * Bm.lam ≤ ((cfg.P_seq hV χ' m : ℝ) + 1) * cfg.lam0 :=
      mul_le_mul hMZ_lt.le hlamm_le (by linarith only [hlamm_gt]) (by positivity)
    linarith only [h1, h2]
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold wEtaT; nlinarith only [hT0, hd0_ge]
  have ht_wη : ((cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z) * (Bm.w + cfg.η_seq hV χ' m) ≤
      cfg.lam0 * cfg.wEtaT * cfg.T0 * ((cfg.P_seq hV χ' m : ℝ) + 1) := by
    have h1 : Bm.w + cfg.η_seq hV χ' m ≤ cfg.T0 * cfg.wEtaT :=
      hwη.trans (mul_le_mul_of_nonneg_right hm.hT_hi hwEta_nn)
    have h2 := mul_le_mul hMqz_le h1 (by linarith only [hwm_nn, hm.hη_nn]) (by positivity)
    linarith only [h2, show cfg.lam0 * ((cfg.P_seq hV χ' m : ℝ) + 1) * (cfg.T0 * cfg.wEtaT) =
      cfg.lam0 * cfg.wEtaT * cfg.T0 * ((cfg.P_seq hV χ' m : ℝ) + 1) by ring]
  have ht_c0 : (cfg.M_seq hV χ' m : ℝ) * Bm.c0 ≤
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z * ((cfg.P_seq hV χ' m : ℝ) + 1) := by
    have h1 : cfg.z * Bm.c0 / Bm.q ≤ cfg.betaT * cfg.z / (cfg.qLoC * cfg.TendLo) := by
      calc cfg.z * Bm.c0 / Bm.q
          ≤ cfg.z * (cfg.betaT * Tm) / (cfg.qLoC * Tm ^ 2) :=
            div_le_div₀ (mul_nonneg hz0.le (mul_nonneg hbeta_pos.le hTm_pos.le))
              (mul_le_mul_of_nonneg_left hc0m_le hz0.le) (by positivity) hqm_lo
        _ = cfg.betaT * cfg.z / (cfg.qLoC * Tm) := by field_simp [hqLoC_pos.ne', hTm_pos.ne']
        _ ≤ cfg.betaT * cfg.z / (cfg.qLoC * cfg.TendLo) :=
            div_le_div_of_nonneg_left (mul_nonneg hbeta_pos.le hz0.le) (by positivity)
              (mul_le_mul_of_nonneg_left hm.hT_lo hqLoC_pos.le)
    have heq : (cfg.M_seq hV χ' m : ℝ) * Bm.c0 = ((cfg.M_seq hV χ' m : ℝ) * Bm.q / cfg.z) * (cfg.z * Bm.c0 / Bm.q) := by
      field_simp [hz0.ne', hqm_pos.ne']; rw [mul_div_cancel_right₀ _ hqm_pos.ne']
    rw [heq]
    have h2 := mul_le_mul hMqz_le h1 (by positivity) (by positivity)
    linarith only [h2, show cfg.lam0 * ((cfg.P_seq hV χ' m : ℝ) + 1) * (cfg.betaT * cfg.z / (cfg.qLoC * cfg.TendLo)) =
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z * ((cfg.P_seq hV χ' m : ℝ) + 1) by ring]
  have ht_eR : (cfg.z * ((cfg.P_seq hV χ' m : ℝ) - (cfg.M_seq hV χ' m : ℝ) * Bm.Z) + Bm.w + cfg.η_seq hV χ' m +
      cfg.z * Bm.c0) ^ 2 / (2 * cfg.z * Bm.d') ≤
      ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2 / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) := by
    have hsq : (cfg.eRT * Tm) ^ 2 ≤ (cfg.eRT * cfg.T0) ^ 2 := by
      have heRT_nn : 0 ≤ cfg.eRT := le_trans (by positivity) (le_max_left _ _)
      exact pow_le_pow_left₀ (mul_nonneg heRT_nn hTm_pos.le) (mul_le_mul_of_nonneg_left hm.hT_hi heRT_nn) 2
    calc _ ≤ (cfg.eRT * Tm) ^ 2 / (2 * cfg.z) := heR
      _ ≤ (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) := div_le_div_of_nonneg_right hsq (by positivity)
      _ = ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2) * (1 / cfg.z) := by ring
      _ ≤ ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2) * ((cfg.P_seq hV χ' m : ℝ) / cfg.PzLo) :=
          mul_le_mul_of_nonneg_left h1z_le_P (by positivity)
      _ = ((1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2 / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) := by ring
  -- 2. Seam height drop `Y_m - Y_{m+1}` bound via `q_m / q_{m+1} ≤ 1 / sMin^2`
  have hYdiff_le : (cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ) ≤
      (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
        (cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + cfg.z / cfg.PzLo) *
        (cfg.P_seq hV χ' m : ℝ) := by
    have hm0 : m ≠ 0 := by omega
    have hNr_lo : cfg.nmLo ≤ (cfg.N_seq hV χ' m : ℝ) - cfg.r_seq hV χ' m := by
      have h := hm.hNr_lo; simp only [hm0, ↓reduceIte] at h; exact h
    have hNr'_hi : (cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1) ≤ cfg.nmHi := by
      have h := hnext.hNr_hi; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h; exact h
    have hNr'_lo : cfg.nmLo ≤ (cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1) := by
      have h := hnext.hNr_lo; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h; exact h
    have hMm_ge : cfg.nmLo / Bm.q ≤ (cfg.M_seq hV χ' m : ℝ) :=
      (div_le_div_of_nonneg_right hNr_lo hqm_pos.le).trans (Nat.le_ceil _)
    have hMn_lt : (cfg.M_seq hV χ' (m + 1) : ℝ) < cfg.nmHi / Bn.q + 1 := by
      have h1 : (cfg.M_seq hV χ' (m + 1) : ℝ) <
          ((cfg.N_seq hV χ' (m + 1) : ℝ) - cfg.r_seq hV χ' (m + 1)) / Bn.q + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith only [hNr'_lo, hV.hnmLo_pos]) hqn_pos.le)
      have h2 := div_le_div_of_nonneg_right hNr'_hi hqn_pos.le
      linarith only [h1, h2]
    have hY_eq : (cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ) =
        ((cfg.M_seq hV χ' (m + 1) : ℝ) - (cfg.M_seq hV χ' m : ℝ)) - (cfg.nm : ℝ) := by
      dsimp only [Y_seq]; rw [Nat.cast_sub hm.hMN, Nat.cast_sub hnext.hMN]
      have hN : (cfg.N_seq hV χ' (m + 1) : ℝ) = (cfg.N_seq hV χ' m : ℝ) + (cfg.nm : ℝ) := by
        change ((cfg.N_seq hV χ' m + cfg.nm : ℕ) : ℝ) = _; push_cast; rfl
      linarith only [hN]
    have hTcm : cfg.clampT Tm = Tm := cfg.clampT_eq_self hm.hT_lo hm.hT_hi hV
    have hTcnext : cfg.clampT Tn = Tn := cfg.clampT_eq_self hnext.hT_lo hnext.hT_hi hV
    have hTle_c : cfg.clampT Tn ≤ cfg.clampT Tm := by linarith only [hTcm, hTcnext, hT_drop]
    have hlip := ode_wq_lip (cfg.clampT_pos hV Tn) hTle_c (cfg.clampT_le Tm) hz0 hz1
    have hq_diff : Bm.q - Bn.q ≤ Tm * Bm.κ := by
      have h1 : Bm.q - Bn.q ≤ cfg.clampT Tm * (cfg.clampT Tm - cfg.clampT Tn) := hlip.2.1
      have h2a : cfg.clampT Tm * (cfg.clampT Tm - cfg.clampT Tn) = Tm * (Tm - Tn) := by rw [hTcm, hTcnext]
      have h2b : Tm * (Tm - Tn) = Tm * Bm.κ := congrArg (Tm * ·) (by linarith only [hT_sub])
      linarith only [h1, h2a, h2b]
    -- Key exact identity: `q_m / q_{m+1} ≤ Tm^2 / Tn^2 ≤ 1 / sMin^2`
    have hq_ratio : Bm.q / Bn.q ≤ 1 / cfg.sMin ^ 2 := by
      have hidm := bentCutParams_identities (cfg.clampT_pos hV Tm) (cfg.clampT_le Tm) hz0 hz1
      have hidn := bentCutParams_identities (cfg.clampT_pos hV Tn) (cfg.clampT_le Tn) hz0 hz1
      have hqm_id : Bm.q * (Bm.lam * (Bm.lam + 1)) = Tm ^ 2 := by
        have h1 : Bm.lam ^ 2 = 1 + cfg.clampT Tm ^ 2 := hidm.1.2.2
        have h2 : Bm.lam - 1 = Bm.q * Bm.lam := hidm.2.2.2.2.2.2.2.2.1
        have hsq : cfg.clampT Tm ^ 2 = Tm ^ 2 := congrArg (· ^ 2) hTcm
        have h3 : Bm.q * (Bm.lam * (Bm.lam + 1)) = (Bm.q * Bm.lam) * (Bm.lam + 1) := by ring
        rw [h3, ← h2]; nlinarith only [h1, hsq]
      have hqn_id : Bn.q * (Bn.lam * (Bn.lam + 1)) = Tn ^ 2 := by
        have h1 : Bn.lam ^ 2 = 1 + cfg.clampT Tn ^ 2 := hidn.1.2.2
        have h2 : Bn.lam - 1 = Bn.q * Bn.lam := hidn.2.2.2.2.2.2.2.2.1
        have hsq : cfg.clampT Tn ^ 2 = Tn ^ 2 := congrArg (· ^ 2) hTcnext
        have h3 : Bn.q * (Bn.lam * (Bn.lam + 1)) = (Bn.q * Bn.lam) * (Bn.lam + 1) := by ring
        rw [h3, ← h2]; nlinarith only [h1, hsq]
      have hlam_mono : Bn.lam ≤ Bm.lam := by
        have h1 : Bn.lam ^ 2 ≤ Bm.lam ^ 2 := by
          have hm2 : Bm.lam ^ 2 = 1 + Tm ^ 2 := by rw [← hTcm]; exact hidm.1.2.2
          have hn2 : Bn.lam ^ 2 = 1 + Tn ^ 2 := by rw [← hTcnext]; exact hidn.1.2.2
          nlinarith only [hm2, hn2, hT_drop, hTn_pos]
        nlinarith only [h1, hlamm_gt, hlamn_gt]
      have hden_le : Bn.lam * (Bn.lam + 1) ≤ Bm.lam * (Bm.lam + 1) := by nlinarith only [hlam_mono, hlamn_gt]
      have hT_rat : Bm.q * Tn ^ 2 ≤ Bn.q * Tm ^ 2 := by
        have h1 : Bm.q * (Bn.lam * (Bn.lam + 1)) ≤ Bm.q * (Bm.lam * (Bm.lam + 1)) :=
          mul_le_mul_of_nonneg_left hden_le hqm_pos.le
        have h2 : Bn.q * (Bm.q * (Bm.lam * (Bm.lam + 1))) = Bn.q * Tm ^ 2 := by rw [hqm_id]
        have h3 : Bm.q * (Bn.q * (Bn.lam * (Bn.lam + 1))) = Bm.q * Tn ^ 2 := by rw [hqn_id]
        nlinarith only [h1, h2, h3, hqn_pos]
      have hs_sq : cfg.sMin ^ 2 * Tm ^ 2 ≤ Tn ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg hsMin_pos.le hTm_pos.le) hT_sMin 2
        linarith only [h, show (cfg.sMin * Tm) ^ 2 = cfg.sMin ^ 2 * Tm ^ 2 by ring]
      rw [div_le_div_iff₀ hqn_pos (sq_pos_of_pos hsMin_pos), one_mul]
      nlinarith only [hT_rat, hs_sq, hqm_pos, sq_pos_of_pos hTm_pos]
    have hinv_diff : 1 / Bn.q - 1 / Bm.q ≤ cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.z) := by
      have hκ_id : Bm.κ = Bm.q ^ 2 * Bm.d / cfg.z :=
        (bentCutParams_identities (cfg.clampT_pos hV Tm) (cfg.clampT_le Tm) hz0 hz1).2.2.2.2.2.1
      rw [div_sub_div _ _ hqn_pos.ne' hqm_pos.ne', one_mul, mul_one]
      have hnum : Bm.q - Bn.q ≤ Tm * (Bm.q ^ 2 * Bm.d / cfg.z) := by rw [← hκ_id]; exact hq_diff
      calc (Bm.q - Bn.q) / (Bn.q * Bm.q)
          ≤ (Tm * (Bm.q ^ 2 * Bm.d / cfg.z)) / (Bn.q * Bm.q) :=
            div_le_div_of_nonneg_right hnum (mul_pos hqn_pos hqm_pos).le
        _ = (Tm * Bm.d / cfg.z) * (Bm.q / Bn.q) := by field_simp [hqn_pos.ne', hqm_pos.ne', hz0.ne']
        _ ≤ (cfg.T0 * cfg.d0 / cfg.z) * (1 / cfg.sMin ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hm.hT_hi hdm_le (by linarith only [hdm_ge]) hT0.le) hz0.le)
              hq_ratio (div_nonneg hqm_pos.le hqn_pos.le) (by positivity)
        _ = cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.z) := by ring
    have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
    have herr_nn : 0 ≤ cfg.errHi + cfg.z := by
      unfold errHi; have := hV.basics.2.2.1.1; have : 0 < cfg.d0 := by linarith only [hd0_ge]
      positivity
    have h1 : cfg.nmHi / Bn.q - cfg.nmLo / Bm.q =
        cfg.nmHi * (1 / Bn.q - 1 / Bm.q) + (cfg.errHi + cfg.z) / Bm.q := by
      unfold nmHi nmLo; ring
    have h2 : cfg.nmHi * (1 / Bn.q - 1 / Bm.q) ≤
        (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo)) * (cfg.P_seq hV χ' m : ℝ) := by
      calc cfg.nmHi * (1 / Bn.q - 1 / Bm.q)
          ≤ cfg.nmHi * (cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.z)) := mul_le_mul_of_nonneg_left hinv_diff hnmHi_nn
        _ = (cfg.nmHi * cfg.T0 * cfg.d0 / cfg.sMin ^ 2) * (1 / cfg.z) := by ring
        _ ≤ (cfg.nmHi * cfg.T0 * cfg.d0 / cfg.sMin ^ 2) * ((cfg.P_seq hV χ' m : ℝ) / cfg.PzLo) :=
            mul_le_mul_of_nonneg_left h1z_le_P (by positivity)
        _ = (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo)) * (cfg.P_seq hV χ' m : ℝ) := by ring
    have h3 : (cfg.errHi + cfg.z) / Bm.q ≤
        ((cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo)) * (cfg.P_seq hV χ' m : ℝ) := by
      have hqm_ge : cfg.qLoC * cfg.TendLo ^ 2 ≤ Bm.q :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le hm.hT_lo 2) hqLoC_pos.le).trans hqm_lo
      have h3a : (cfg.errHi + cfg.z) / Bm.q ≤ (cfg.errHi + cfg.z) / (cfg.qLoC * cfg.TendLo ^ 2) :=
        div_le_div_of_nonneg_left herr_nn (by positivity) hqm_ge
      have h3b := mul_le_mul_of_nonneg_left h1_le_P (show 0 ≤ (cfg.errHi + cfg.z) / (cfg.qLoC * cfg.TendLo ^ 2) by positivity)
      rw [mul_one] at h3b
      refine (h3a.trans h3b).trans_eq ?_; ring
    have hnm_nn : (0 : ℝ) ≤ (cfg.nm : ℝ) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (cfg.z / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) := h1_le_P
    linarith only [hY_eq, hMm_ge, hMn_lt, h1, h2, h3, h4, hnm_nn]
  -- 3. Combine all terms into `cfg.cPart * P_m`
  have h18_le : 1 + 1 / (8 * Tn) ≤ 1 + 1 / (8 * cfg.TendLo) := by
    have h := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 8 * cfg.TendLo)
      (by linarith only [hnext.hT_lo] : 8 * cfg.TendLo ≤ 8 * Tn)
    linarith only [h]
  have hfix_mul : cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
      (1 + 1 / (8 * cfg.TendLo)) ≤
      (cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
        1 + 1 / (8 * cfg.TendLo)) * (cfg.z / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) := by
    have hnn : 0 ≤ cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
        1 + 1 / (8 * cfg.TendLo) := by positivity
    have h := mul_le_mul_of_nonneg_left h1_le_P hnn
    rw [mul_one] at h; linarith only [h, show (cfg.lam0 * cfg.wEtaT * cfg.T0 +
      cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) + 1 + 1 / (8 * cfg.TendLo)) *
      ((cfg.z / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ)) =
      (cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
        1 + 1 / (8 * cfg.TendLo)) * (cfg.z / cfg.PzLo) * (cfg.P_seq hV χ' m : ℝ) by ring]
  have hseam_mul : (1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) ≤
      (1 / 2 + cfg.T0) * (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
        (cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + cfg.z / cfg.PzLo) *
        (cfg.P_seq hV χ' m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hYdiff_le (by linarith only [hT0] : 0 ≤ 1 / 2 + cfg.T0)
    exact h.trans_eq (by ring)
  have hneg : 0 ≤ (Bm.w + cfg.η_seq hV χ' m) ^ 2 / (2 * cfg.z * Bm.d) :=
    div_nonneg (sq_nonneg _) (by nlinarith only [hz0, hdm_ge])
  have halg_c0 : (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z * ((cfg.P_seq hV χ' m : ℝ) + 1) =
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z * (cfg.P_seq hV χ' m : ℝ) +
      cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) := by ring
  unfold blkDeficit cPart
  linarith only [ht_wη, ht_c0, halg_c0, ht_eR, h18_le, hfix_mul, hseam_mul, hneg]

/-- Existence of the first stopping index `K ≥ 2` where `T_seq K ≤ Tlo` while `Tlo < T_seq m`
for all `m < K`. -/
theorem chain_stop_exists {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ') :
    ∃ K : ℕ, 2 ≤ K ∧ cfg.T_seq hV χ' K ≤ cfg.Tlo ∧ ∀ m < K, cfg.Tlo < cfg.T_seq hV χ' m := by
  rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, ⟨_, _, hTlo_pos, hTlo_lt⟩, _, ⟨hTend_pos, _, _, _⟩⟩
  have hz0 := hV.hz_pos
  have hstep_drop : ∀ k, (∀ m < k, cfg.Tlo < cfg.T_seq hV χ' m) →
      cfg.StepInv hV χ' k ∧ cfg.T_seq hV χ' k ≤ cfg.T0 - (k : ℝ) * (cfg.qLoC ^ 2 * cfg.Tlo ^ 4 / cfg.z) := by
    intro k
    induction k with
    | zero =>
      intro _; refine ⟨cfg.stepInv_zero hV hχ, ?_⟩
      rw [show cfg.T_seq hV χ' 0 = cfg.T0 from rfl]; norm_num
    | succ k ih =>
      intro hrun
      rcases ih (fun m hm => hrun m (by omega)) with ⟨hinv, hTle⟩
      have hgt := hrun k (by omega)
      rcases cfg.stepInv_step hV hχ hinv hgt with ⟨hinv', _, _, _, _, _, _⟩
      rcases cfg.B_seq_bounds hV χ' hinv.hT_lo hinv.hT_hi with ⟨_, _, _, ⟨_, hκ_lo, _, _, _, _, _, _⟩⟩
      have hT_sub : cfg.T_seq hV χ' (k + 1) = cfg.T_seq hV χ' k - (cfg.B_seq hV χ' k).κ := by
        have hdef : (cfg.B_seq hV χ' k).T' = cfg.clampT (cfg.T_seq hV χ' k) - (cfg.B_seq hV χ' k).κ := rfl
        have hTc := cfg.clampT_eq_self hinv.hT_lo hinv.hT_hi hV
        change (cfg.B_seq hV χ' k).T' = _; linarith only [hdef, hTc]
      have hpow : cfg.Tlo ^ 4 ≤ cfg.T_seq hV χ' k ^ 4 := pow_le_pow_left₀ hTlo_pos.le hgt.le 4
      have hκ_ge : cfg.qLoC ^ 2 * cfg.Tlo ^ 4 / cfg.z ≤ (cfg.B_seq hV χ' k).κ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hz0.le).trans hκ_lo
      refine ⟨hinv', ?_⟩
      push_cast; linarith only [hTle, hT_sub, hκ_ge]
  have hex : ∃ n : ℕ, cfg.T_seq hV χ' n ≤ cfg.Tlo := by
    by_contra hall; push Not at hall
    let δs : ℝ := cfg.qLoC ^ 2 * cfg.Tlo ^ 4 / cfg.z
    have hδs_pos : 0 < δs := by dsimp only [δs]; positivity
    let n : ℕ := Nat.ceil (cfg.T0 / δs) + 1
    have hn_ge : cfg.T0 / δs < (n : ℝ) := by
      dsimp only [n]; push_cast; linarith only [Nat.le_ceil (cfg.T0 / δs)]
    have h1 := (hstep_drop n (fun m _ => hall m)).2
    have h2 : cfg.T0 < (n : ℝ) * δs := (div_lt_iff₀ hδs_pos).mp hn_ge
    linarith only [h1, h2, hall n, hTlo_pos]
  classical
  let K : ℕ := Nat.find hex
  have hK_le : cfg.T_seq hV χ' K ≤ cfg.Tlo := Nat.find_spec hex
  have hK_min : ∀ m < K, cfg.Tlo < cfg.T_seq hV χ' m := fun m hm => lt_of_not_ge (Nat.find_min hex hm)
  have hK_ge1 : 1 ≤ K := by
    by_contra h0; have hK0 : K = 0 := by omega
    rw [hK0] at hK_le; change cfg.T0 ≤ cfg.Tlo at hK_le; linarith only [hK_le, hTlo_lt]
  have hK_ge2 : 2 ≤ K := by
    by_contra h1; have hK1 : K = 1 := by omega
    have h0 := cfg.stepInv_zero hV hχ
    have hT1 := (cfg.stepInv_step hV hχ h0 (by change cfg.Tlo < cfg.T0; exact hTlo_lt)).2.2.2.2.2.2 rfl
    rw [hK1] at hK_le; linarith only [hK_le, hT1.1, hV.hT1_gt]
  exact ⟨K, hK_ge2, hK_le, hK_min⟩

/-- Helper: monotonic left-clearance `C_0 - T_0 * (⌊χ'⌋ + 1) ≤ C_k - T_k * (⌊χ'⌋ + 1)` along the chain. -/
private theorem C_sub_TH_mono {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {K : ℕ}
    (hInv : ∀ m ≤ K, cfg.StepInv hV χ' m) :
    0 < cfg.C_seq hV χ' K - cfg.T_seq hV χ' K * ((Nat.floor χ' : ℝ) + 1) := by
  rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, _, _, ⟨hTend_pos, _, _, _⟩⟩
  have hz0 := hV.hz_pos
  have hmono : ∀ j ≤ K, cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * ((Nat.floor χ' : ℝ) + 1) ≤
      cfg.C_seq hV χ' j - cfg.T_seq hV χ' j * ((Nat.floor χ' : ℝ) + 1) := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j' ihj =>
      have hinvj := hInv j' (by omega)
      rcases cfg.B_seq_bounds hV χ' hinvj.hT_lo hinvj.hT_hi with
        ⟨_, _, _, ⟨_, hκj_lo, _, _, _, _, _, hcj_pos⟩⟩
      have hTcj : cfg.clampT (cfg.T_seq hV χ' j') = cfg.T_seq hV χ' j' :=
        cfg.clampT_eq_self hinvj.hT_lo hinvj.hT_hi hV
      have hTj_pos : 0 < cfg.T_seq hV χ' j' := lt_of_lt_of_le hTend_pos hinvj.hT_lo
      have hT'j_def : (cfg.B_seq hV χ' j').T' = cfg.clampT (cfg.T_seq hV χ' j') - (cfg.B_seq hV χ' j').κ := rfl
      have hsj_def : cfg.s_seq hV χ' j' = cfg.C_seq hV χ' j' - cfg.clampT (cfg.T_seq hV χ' j') * (cfg.Y_seq hV χ' j' : ℝ) := rfl
      have hCjs : cfg.C_seq hV χ' (j' + 1) = cfg.s_seq hV χ' j' + (cfg.P_seq hV χ' j' : ℝ) +
          (cfg.B_seq hV χ' j').c0 + (cfg.B_seq hV χ' j').T' * (cfg.Y_seq hV χ' j' : ℝ) := rfl
      have hTjs : cfg.T_seq hV χ' (j' + 1) = (cfg.B_seq hV χ' j').T' := rfl
      have hstep_C : (cfg.C_seq hV χ' (j' + 1) - cfg.T_seq hV χ' (j' + 1) * ((Nat.floor χ' : ℝ) + 1)) -
          (cfg.C_seq hV χ' j' - cfg.T_seq hV χ' j' * ((Nat.floor χ' : ℝ) + 1)) =
          (cfg.P_seq hV χ' j' : ℝ) + (cfg.B_seq hV χ' j').c0 +
            (cfg.B_seq hV χ' j').κ * (((Nat.floor χ' : ℝ) + 1) - (cfg.Y_seq hV χ' j' : ℝ)) := by
        nlinarith only [hCjs, hTjs, hT'j_def, hsj_def, hTcj]
      have hY_le : (cfg.Y_seq hV χ' j' : ℝ) ≤ (Nat.floor χ' : ℝ) := by exact_mod_cast hinvj.hY_le_H
      have hκj : 0 ≤ (cfg.B_seq hV χ' j').κ := le_trans (by positivity) hκj_lo
      have hinc : 0 ≤ (cfg.P_seq hV χ' j' : ℝ) + (cfg.B_seq hV χ' j').c0 +
          (cfg.B_seq hV χ' j').κ * (((Nat.floor χ' : ℝ) + 1) - (cfg.Y_seq hV χ' j' : ℝ)) := by
        nlinarith only [hY_le, hκj, hcj_pos, Nat.cast_nonneg (α := ℝ) (cfg.P_seq hV χ' j')]
      linarith only [ihj (by omega), hstep_C, hinc]
  have h0 : cfg.C_seq hV χ' 0 - cfg.T_seq hV χ' 0 * ((Nat.floor χ' : ℝ) + 1) = cfg.χ_w + 1 - cfg.T0 := by
    change (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) - cfg.T0 * ((Nat.floor χ' : ℝ) + 1) = _; ring
  linarith only [hmono K le_rfl, h0, hV.hχw_nn, hV.hT0_le]

/-- Reusable straight-line right-end closer: given a packing of
`{0 ≤ x_0, x_0 + T_k x_1 ≤ C_k, Y_bot ≤ x_1 ≤ χ' + z x_0}` (with `Y_k ≤ Y_bot ≤ H_R`),
attaches one slope-`T_k` right wall via `hO` and the zero-waste bottom rectangle `[0, w] × [0, Y_bot]`. -/
private theorem closeRightWall_straight_ode {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ}
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    {k Y_bot w : ℕ} (hk : cfg.StepInv hV χ' k)
    (hχ_nn : 0 ≤ χ') (hYk_le_Ybot : cfg.Y_seq hV χ' k ≤ Y_bot)
    (hYbot_le_H : Y_bot ≤ Nat.floor χ')
    (hYbot_le_r : (Y_bot : ℝ) ≤ cfg.r_seq hV χ' k)
    (hC_pos : 0 < cfg.C_seq hV χ' k - cfg.T_seq hV χ' k * ((Nat.floor χ' : ℝ) + 1))
    (hBase_ge : cfg.χ_w ≤ (w : ℝ) - (cfg.C_seq hV χ' k - cfg.T_seq hV χ' k * (Y_bot : ℝ)))
    (hCap_le : (w : ℝ) - cfg.s_seq hV χ' k + cfg.T_seq hV χ' k * cfg.hRMax ≤ cfg.wRCap)
    (P_left : RegionPacking {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 + cfg.T_seq hV χ' k * x 1 ≤ cfg.C_seq hV χ' k ∧
      (Y_bot : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}) :
    ∃ P : RegionPacking (rightTrapezoid χ' cfg.z (w : ℝ)),
      rightTrapezoidArea χ' cfg.z (w : ℝ) - (P.card : ℝ) ≤
        (trapCutArea χ' cfg.z (cfg.C_seq hV χ' k) (cfg.T_seq hV χ' k) -
          (Y_bot : ℝ) * (cfg.C_seq hV χ' k - (1 / 2 : ℝ) * cfg.T_seq hV χ' k * (Y_bot : ℝ)) -
          (P_left.card : ℝ)) +
        cfg.c_w * cfg.hRMax + cfg.ov_w +
        cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 := by
  rcases hV.basics with ⟨_, ⟨hd0_ge, hd0_le, _, _⟩, _, ⟨hTend_pos, _, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  let Tk := cfg.T_seq hV χ' k
  let Ck := cfg.C_seq hV χ' k
  let Bk := cfg.B_seq hV χ' k
  have hTck : cfg.clampT Tk = Tk := cfg.clampT_eq_self hk.hT_lo hk.hT_hi hV
  have hTk_pos : 0 < Tk := lt_of_lt_of_le hTend_pos hk.hT_lo
  rcases cfg.B_seq_bounds hV χ' hk.hT_lo hk.hT_hi with ⟨_, _, ⟨hdk_ge, hdk_le, hwk_nn, hwk_le⟩, _⟩
  have hdk_pos : 0 < Bk.d := by linarith only [hdk_ge]
  have hdk_eq : Bk.d = 1 + cfg.z * Tk := by change 1 + cfg.z * cfg.clampT Tk = _; rw [hTck]
  have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
  have hH_gt : χ' - 1 < (Nat.floor χ' : ℝ) := by linarith only [Nat.lt_floor_add_one χ']
  let y_top_R : ℝ := (χ' + cfg.z * Ck) / Bk.d
  have hytop_eq : y_top_R = cfg.r_seq hV χ' k + Bk.w / Bk.d := by
    dsimp only [y_top_R, r_seq, Bk, Ck]; field_simp [hdk_pos.ne']; ring
  have hytop_ge : (Y_bot : ℝ) ≤ y_top_R := by
    rw [hytop_eq]; linarith only [hYbot_le_r, div_nonneg hwk_nn hdk_pos.le]
  have hytop_nn : 0 ≤ y_top_R := le_trans (Nat.cast_nonneg _) hytop_ge
  let H_R : ℕ := Nat.floor y_top_R
  have hHR_le_ytop : (H_R : ℝ) ≤ y_top_R := Nat.floor_le hytop_nn
  have hHR_gt_ytop : y_top_R - 1 < (H_R : ℝ) := by dsimp only [H_R]; linarith only [Nat.lt_floor_add_one y_top_R]
  have hYbot_le_HR : Y_bot ≤ H_R := Nat.le_floor hytop_ge
  have hHR_sub_le : ((H_R - cfg.Y_seq hV χ' k : ℕ) : ℝ) ≤ cfg.hRMax := by
    have hYk_le_HR : cfg.Y_seq hV χ' k ≤ H_R := hYk_le_Ybot.trans hYbot_le_HR
    rw [Nat.cast_sub hYk_le_HR]
    have hYk_cast : (cfg.Y_seq hV χ' k : ℝ) = (cfg.N_seq hV χ' k : ℝ) - (cfg.M_seq hV χ' k : ℝ) :=
      Nat.cast_sub hk.hMN
    have hNr_nn : 0 ≤ (cfg.N_seq hV χ' k : ℝ) - cfg.r_seq hV χ' k := by
      have h := hk.hNr_lo; split_ifs at h <;> linarith only [h, hV.hnmLo_pos]
    have hM_le_MK : (cfg.M_seq hV χ' k : ℝ) ≤ cfg.MKHi := by
      have h := hk.hM_le; split_ifs at h
      · have h1 : cfg.M0Hi ≤ cfg.MKHi := by
          unfold M0Hi MKHi
          have hnm2 : (2 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast hV.hnm_ge2
          have h32 : (3 / 2 : ℝ) ≤ cfg.nmHi := by unfold nmHi; linarith only [hnm2, hz0]
          have hq1 : cfg.qLoC * cfg.TendLo ^ 2 ≤ cfg.qLoC * cfg.T0 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 2)
              hV.basics.1.2.2.1.le
          have hqLoC_pos := hV.basics.1.2.2.1
          linarith only [div_le_div₀ (by linarith only [h32]) h32 (by positivity) hq1]
        linarith only [h, h1]
      · exact h
    have hwd_le1 : Bk.w / Bk.d ≤ 1 := (div_le_one hdk_pos).mpr (by linarith only [hwk_le, hk.hT_hi, hV.hT0_le, hdk_ge])
    unfold hRMax; linarith only [hHR_le_ytop, hytop_eq, hYk_cast, hNr_nn, hM_le_MK, hwd_le1]
  have hHR_sub_Ybot : ((H_R - Y_bot : ℕ) : ℝ) ≤ cfg.hRMax := by
    have h1 : H_R - Y_bot ≤ H_R - cfg.Y_seq hV χ' k := Nat.sub_le_sub_left hYk_le_Ybot H_R
    exact (by exact_mod_cast h1 : ((H_R - Y_bot : ℕ) : ℝ) ≤ ((H_R - cfg.Y_seq hV χ' k : ℕ) : ℝ)).trans hHR_sub_le
  rcases packRightWall_of_oracleLin hO (W := (w : ℝ)) (C := Ck) (T := Tk) Y_bot H_R hYbot_le_HR
    (by linarith only [hBase_ge, hV.hχw_nn]) hBase_ge hk.hT_lo hk.hT_hi with ⟨P_rwall, hPrwall⟩
  let Ω_up : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (w : ℝ) ∧ (Y_bot : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}
  let P_up : RegionPacking Ω_up :=
    P_left.appendHalfspace P_rwall
      (fun x hx => by
        have hx0_le : x 0 ≤ (w : ℝ) := by
          have h1 : x 0 ≤ Ck - Tk * (Y_bot : ℝ) := by nlinarith only [hx.2.1, hx.2.2.1, hTk_pos]
          linarith only [h1, hBase_ge, hV.hχw_nn]
        exact ⟨hx.1, hx0_le, hx.2.2.1, hx.2.2.2⟩)
      (fun x hx => by
        have hx1_le_roof : x 1 ≤ χ' + cfg.z * x 0 := by
          have h1 : x 1 ≤ y_top_R := hx.2.2.2.trans hHR_le_ytop
          have h2 : y_top_R * Bk.d = χ' + cfg.z * Ck := div_mul_cancel₀ _ hdk_pos.ne'
          have h3 : (1 + cfg.z * Tk) * x 1 ≤ χ' + cfg.z * Ck := by
            rw [← hdk_eq]; nlinarith only [h1, h2, hdk_pos]
          nlinarith only [h3, hx.1, hz0]
        have hx0_ge : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_le : x 1 ≤ χ' := by nlinarith only [hx1_le_roof, hz0, hneg]
          have hTx : Tk * x 1 ≤ Tk * ((Nat.floor χ' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hTk_pos.le
          linarith only [hx.1, hC_pos, hTx, hneg]
        exact ⟨hx0_ge, hx.2.1, hx.2.2.1, hx1_le_roof⟩)
      (u := vec2 1 Tk) (Or.inl one_ne_zero) Ck
      (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; exact hx.2.1)
      (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; linarith only [hx.1])
  let P_bot := (axisGrid2D w Y_bot).1
  let P_all : RegionPacking (rightTrapezoid χ' cfg.z (w : ℝ)) :=
    P_bot.appendHalfspace P_up
      (fun x hx => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        have hY_le : (Y_bot : ℝ) ≤ χ' := (by exact_mod_cast hYbot_le_H : (Y_bot : ℝ) ≤ (Nat.floor χ' : ℝ)).trans hH_le
        exact ⟨h0.1, h0.2, h1.1, by nlinarith only [h1.2, hY_le, h0.1, hz0]⟩)
      (fun x hx => ⟨hx.1, hx.2.1, (Nat.cast_nonneg Y_bot).trans hx.2.2.1, hx.2.2.2⟩)
      (u := vec2 0 1) (Or.inr one_ne_zero) (Y_bot : ℝ)
      (fun x hx => by
        have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.2)
      (fun x hx => by simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact hx.2.2.1)
  refine ⟨P_all, ?_⟩
  have hcard : (P_all.card : ℝ) = (w : ℝ) * (Y_bot : ℝ) + (P_left.card : ℝ) + (P_rwall.card : ℝ) := by
    have hbot : (P_bot.card : ℝ) = (w : ℝ) * (Y_bot : ℝ) := by
      dsimp only [P_bot]; rw [(axisGrid2D w Y_bot).2]; push_cast; ring
    change ((P_bot.card + (P_left.card + P_rwall.card) : ℕ) : ℝ) = _
    push_cast; linarith only [hbot]
  have hR_id := trapCutArea_right_wall_identity hTk_pos.le hz0.le Y_bot H_R hYbot_le_HR
    (χ := χ') (W := (w : ℝ)) (C := Ck)
  dsimp only at hR_id
  have hArea_tot : rightTrapezoidArea χ' cfg.z (w : ℝ) = trapCutArea χ' cfg.z (w : ℝ) 0 :=
    (trapCutArea_vertical χ' cfg.z (w : ℝ)).symm
  have hbot_sum : (Y_bot : ℝ) * (Ck - (1 / 2 : ℝ) * Tk * (Y_bot : ℝ)) +
      (Y_bot : ℝ) * ((w : ℝ) - Ck + (1 / 2 : ℝ) * Tk * (Y_bot : ℝ)) = (w : ℝ) * (Y_bot : ℝ) := by ring
  -- Right roof cap bound
  let x_top : ℝ := Ck - Tk * (H_R : ℝ)
  have hWx_nn : 0 ≤ (w : ℝ) - x_top := by
    have h1 : (w : ℝ) - x_top = ((w : ℝ) - (Ck - Tk * (Y_bot : ℝ))) + Tk * ((H_R - Y_bot : ℕ) : ℝ) := by
      dsimp only [x_top]; rw [Nat.cast_sub hYbot_le_HR]; ring
    rw [h1]; linarith only [hBase_ge, hV.hχw_nn, mul_nonneg hTk_pos.le (Nat.cast_nonneg (α := ℝ) (H_R - Y_bot))]
  have hWx_le : (w : ℝ) - x_top ≤ cfg.wRCap := by
    have h1 : (w : ℝ) - x_top = ((w : ℝ) - cfg.s_seq hV χ' k) + Tk * ((H_R - cfg.Y_seq hV χ' k : ℕ) : ℝ) := by
      have hYk_le_HR : cfg.Y_seq hV χ' k ≤ H_R := hYk_le_Ybot.trans hYbot_le_HR
      dsimp only [x_top, s_seq]; rw [hTck, Nat.cast_sub hYk_le_HR]; ring
    have h2 : Tk * ((H_R - cfg.Y_seq hV χ' k : ℕ) : ℝ) ≤ Tk * cfg.hRMax :=
      mul_le_mul_of_nonneg_left hHR_sub_le hTk_pos.le
    linarith only [h1, h2, hCap_le]
  have hR_cap : ((w : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top)) +
      Tk * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 / (2 * (1 + cfg.z * Tk)) ≤
      cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 := by
    have hres_eq : χ' - (H_R : ℝ) + cfg.z * x_top = Bk.d * (y_top_R - (H_R : ℝ)) := by
      have h1 : y_top_R * Bk.d = χ' + cfg.z * Ck := div_mul_cancel₀ _ hdk_pos.ne'
      dsimp only [x_top]; nlinarith only [h1, hdk_eq]
    have hres_nn : 0 ≤ χ' - (H_R : ℝ) + cfg.z * x_top := by rw [hres_eq]; nlinarith only [hHR_le_ytop, hdk_pos]
    have hres_le : χ' - (H_R : ℝ) + cfg.z * x_top ≤ Bk.d := by rw [hres_eq]; nlinarith only [hHR_gt_ytop, hdk_pos]
    have ht1 : ((w : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top)) ≤
        cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) := by
      have hfeq : (χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top) =
          (χ' - (H_R : ℝ) + cfg.z * x_top) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) - x_top) := by ring
      rw [hfeq]
      have hfle : (χ' - (H_R : ℝ) + cfg.z * x_top) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) - x_top) ≤
          cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap := by nlinarith only [hres_le, hdk_le, hWx_le, hz0]
      exact mul_le_mul hWx_le hfle (by positivity) (by linarith only [hWx_nn, hWx_le])
    have ht2 : Tk * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 / (2 * (1 + cfg.z * Tk)) ≤ cfg.T0 := by
      rw [← hdk_eq, div_le_iff₀ (by positivity)]
      have hsq : (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 ≤ Bk.d ^ 2 := pow_le_pow_left₀ hres_nn hres_le 2
      have hd2 : Bk.d ^ 2 ≤ 2 * Bk.d := by nlinarith only [hdk_pos, hdk_le, hd0_le]
      have h1 : Tk * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 ≤ Tk * (2 * Bk.d) :=
        mul_le_mul_of_nonneg_left (hsq.trans hd2) hTk_pos.le
      nlinarith only [h1, hk.hT_hi, hdk_pos]
    linarith only [ht1, ht2]
  have hWall_le : cfg.c_w * ((H_R - Y_bot : ℕ) : ℝ) ≤ cfg.c_w * cfg.hRMax :=
    mul_le_mul_of_nonneg_left hHR_sub_Ybot hV.hcw_nn
  rw [hArea_tot, hcard]
  dsimp only [Ck, Tk, x_top] at hR_id hbot_sum hPrwall hR_cap
  linarith only [hR_id, hbot_sum, hPrwall, hR_cap, hWall_le]

/-- Telescoping sum helper on `Finset.Ico a b`. -/
private theorem sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f (m + 1) - f m) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

/-- Split `Finset.range n` (`0 < n`) into `0` and `Finset.Ico 1 n`. -/
private theorem sum_range_eq_bot_add_Ico (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.range n, f m = f 0 + ∑ m ∈ Finset.Ico 1 n, f m := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]

/-- Reusable reciprocal-potential telescoping and seam-sum bounds for any prefix `J ≤ K`
of a valid chain with `1 ≤ K`. -/
private theorem ode_tele_sum_le {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} {J K : ℕ}
    (hK1 : 1 ≤ K) (hJK : J ≤ K)
    (hInv : ∀ m ≤ K, cfg.StepInv hV χ' m)
    (hStep : ∀ m < K, cfg.Y_seq hV χ' (m + 1) ≤ cfg.Y_seq hV χ' m ∧
      cfg.T_seq hV χ' (m + 1) ≤ cfg.T_seq hV χ' m ∧
      cfg.sMin * cfg.T_seq hV χ' m ≤ cfg.T_seq hV χ' (m + 1) ∧
      cfg.s_seq hV χ' m + (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' (m + 1) ∧
      cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' (m + 1) : ℝ))
    (hM1_lo : cfg.M1Lo ≤ (cfg.M_seq hV χ' 1 : ℝ)) :
    (∀ p : ℕ, 2 ≤ p →
      ∑ m ∈ Finset.Ico 1 J, ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ p) ≤
        (1 / cfg.TendLo ^ (p - 1) - 1 / cfg.T0 ^ (p - 1)) / ((p : ℝ) - 1)) ∧
    (∑ m ∈ Finset.Ico 1 J,
      ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
        (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1))))) ≤ cfg.wSeam := by
  rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, ⟨_, _, _, hTlo_lt⟩,
    ⟨_, _, hsMin_gt, _⟩, ⟨hTend_pos, hTend_lt, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hTend_le_T0 : cfg.TendLo ≤ cfg.T0 := by linarith only [hTend_lt, hTlo_lt]
  have h1_inv := hInv 1 hK1
  have hTele : ∀ p : ℕ, 2 ≤ p →
      ∑ m ∈ Finset.Ico 1 J, ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ p) ≤
        (1 / cfg.TendLo ^ (p - 1) - 1 / cfg.T0 ^ (p - 1)) / ((p : ℝ) - 1) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith only [hp2]
    by_cases hJ1 : J ≤ 1
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have h1 : 1 / cfg.T0 ^ (p - 1) ≤ 1 / cfg.TendLo ^ (p - 1) :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos _) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 _)
      exact div_nonneg (by linarith only [h1]) hp_pos.le
    · push Not at hJ1
      have hJ_inv := hInv J hJK
      have hstep_p : ∀ m ∈ Finset.Ico 1 J,
          (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ p ≤
            (1 / cfg.T_seq hV χ' (m + 1) ^ (p - 1) - 1 / cfg.T_seq hV χ' m ^ (p - 1)) / ((p : ℝ) - 1) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hmi := hInv m (by omega); have hm1 := hInv (m + 1) (by omega); have hms := hStep m (by omega)
        have hT_sub : cfg.T_seq hV χ' m - cfg.T_seq hV χ' (m + 1) = (cfg.B_seq hV χ' m).κ := by
          have hdef : (cfg.B_seq hV χ' m).T' = cfg.clampT (cfg.T_seq hV χ' m) - (cfg.B_seq hV χ' m).κ := rfl
          have hTc := cfg.clampT_eq_self hmi.hT_lo hmi.hT_hi hV
          change cfg.T_seq hV χ' m - (cfg.B_seq hV χ' m).T' = _; linarith only [hdef, hTc]
        rw [← hT_sub]
        exact reciprocal_step_le (lt_of_lt_of_le hTend_pos hm1.hT_lo) hms.2.1 p hp
      have hsum := Finset.sum_le_sum hstep_p
      rw [← Finset.sum_div, sum_Ico_sub (fun m => 1 / cfg.T_seq hV χ' m ^ (p - 1)) (by omega : 1 ≤ J)] at hsum
      have hTJ_pos : 0 < cfg.T_seq hV χ' J := lt_of_lt_of_le hTend_pos hJ_inv.hT_lo
      have hT1_pos : 0 < cfg.T_seq hV χ' 1 := lt_of_lt_of_le hTend_pos h1_inv.hT_lo
      have h1 : 1 / cfg.T_seq hV χ' J ^ (p - 1) ≤ 1 / cfg.TendLo ^ (p - 1) :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos _) (pow_le_pow_left₀ hTend_pos.le hJ_inv.hT_lo _)
      have h2 : 1 / cfg.T0 ^ (p - 1) ≤ 1 / cfg.T_seq hV χ' 1 ^ (p - 1) :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hT1_pos _) (pow_le_pow_left₀ hT1_pos.le h1_inv.hT_hi _)
      exact hsum.trans (div_le_div_of_nonneg_right (by linarith only [h1, h2]) hp_pos.le)
  refine ⟨hTele, ?_⟩
  have hsMin_pos : 0 < cfg.sMin := by linarith only [hsMin_gt]
  have hI4_nn : 0 ≤ cfg.I4 := by
    unfold I4
    have h1 : 1 / cfg.T0 ^ 3 ≤ 1 / cfg.TendLo ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 3) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 3)
    linarith only [h1]
  have hI5_nn : 0 ≤ cfg.I5 := by
    unfold I5
    have h1 : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 4)
    linarith only [h1]
  have hMK_ge_M1 : cfg.M1Lo ≤ cfg.MKHi := by
    have h1 : (cfg.M_seq hV χ' 1 : ℝ) ≤ cfg.MKHi := by
      have h := h1_inv.hM_le; simp only [one_ne_zero, ↓reduceIte] at h; exact h
    linarith only [hM1_lo, h1]
  by_cases hJ1 : J ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    unfold wSeam
    have h1 : 0 ≤ (1 / 2 + cfg.T0) * (cfg.MKHi - cfg.M1Lo) := by nlinarith only [hT0, hMK_ge_M1]
    have h2 : 0 ≤ (cfg.z / cfg.qLoC ^ 2) * cfg.I4 := by positivity
    have h3 : 0 ≤ (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) * cfg.I5 := by positivity
    linarith only [h1, h2, h3]
  · push Not at hJ1
    have hJ0 : J ≠ 0 := by omega
    have hJ_inv := hInv J hJK
    have hsplit : ∑ m ∈ Finset.Ico 1 J,
        ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
          (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1)))) =
        (1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' 1 : ℝ) - (cfg.Y_seq hV χ' J : ℝ)) +
        (∑ _m ∈ Finset.Ico 1 J, (1 : ℝ)) +
        (∑ m ∈ Finset.Ico 1 J, 1 / (8 * cfg.T_seq hV χ' (m + 1))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ht := sum_Ico_sub (fun m => -(cfg.Y_seq hV χ' m : ℝ)) (by omega : 1 ≤ J)
      have ht' : ∑ m ∈ Finset.Ico 1 J, ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) =
          (cfg.Y_seq hV χ' 1 : ℝ) - (cfg.Y_seq hV χ' J : ℝ) := by
        have : ∀ m, (cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ) =
            -(cfg.Y_seq hV χ' (m + 1) : ℝ) - -(cfg.Y_seq hV χ' m : ℝ) := fun _ => by ring
        simp_rw [this]; rw [ht]; ring
      rw [ht']; ring
    rw [hsplit]
    have hY_span : (cfg.Y_seq hV χ' 1 : ℝ) - (cfg.Y_seq hV χ' J : ℝ) ≤ cfg.MKHi - cfg.M1Lo := by
      have hY1 : (cfg.Y_seq hV χ' 1 : ℝ) = (cfg.N_seq hV χ' 1 : ℝ) - (cfg.M_seq hV χ' 1 : ℝ) := Nat.cast_sub h1_inv.hMN
      have hYJ : (cfg.Y_seq hV χ' J : ℝ) = (cfg.N_seq hV χ' J : ℝ) - (cfg.M_seq hV χ' J : ℝ) := Nat.cast_sub hJ_inv.hMN
      have hN_le : (cfg.N_seq hV χ' 1 : ℝ) ≤ (cfg.N_seq hV χ' J : ℝ) := by
        have h : cfg.N_seq hV χ' 1 ≤ cfg.N_seq hV χ' J := by
          rw [cfg.N_seq_eq hV χ' 1, cfg.N_seq_eq hV χ' J]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        exact_mod_cast h
      have hMJ_le : (cfg.M_seq hV χ' J : ℝ) ≤ cfg.MKHi := by
        have h := hJ_inv.hM_le; simp only [hJ0, ↓reduceIte] at h; exact h
      linarith only [hY1, hYJ, hN_le, hM1_lo, hMJ_le]
    have h1_sum : (∑ _m ∈ Finset.Ico 1 J, (1 : ℝ)) ≤ (cfg.z / cfg.qLoC ^ 2) * cfg.I4 := by
      have hterm : ∀ m ∈ Finset.Ico 1 J, (1 : ℝ) ≤ (cfg.z / cfg.qLoC ^ 2) * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 4) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hmi := hInv m (by omega)
        have hTm_pos : 0 < cfg.T_seq hV χ' m := lt_of_lt_of_le hTend_pos hmi.hT_lo
        rcases cfg.B_seq_bounds hV χ' hmi.hT_lo hmi.hT_hi with ⟨_, _, _, ⟨_, hκ_lo, _, _, _, _, _, _⟩⟩
        have h := (div_le_iff₀ hz0).mp hκ_lo
        rw [show (cfg.z / cfg.qLoC ^ 2) * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 4) =
          (cfg.B_seq hV χ' m).κ * cfg.z / (cfg.qLoC ^ 2 * cfg.T_seq hV χ' m ^ 4) by ring,
          one_le_div (by positivity)]
        exact h
      have hI4 : ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 4 ≤ cfg.I4 := by
        have h := hTele 4 (by norm_num)
        unfold I4; simpa only [show (4 : ℕ) - 1 = 3 by rfl, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] using h
      calc ∑ _m ∈ Finset.Ico 1 J, (1 : ℝ)
          ≤ ∑ m ∈ Finset.Ico 1 J, (cfg.z / cfg.qLoC ^ 2) * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 4) :=
            Finset.sum_le_sum hterm
        _ = (cfg.z / cfg.qLoC ^ 2) * ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 4 := by
            rw [← Finset.mul_sum]
        _ ≤ (cfg.z / cfg.qLoC ^ 2) * cfg.I4 := mul_le_mul_of_nonneg_left hI4 (by positivity)
    have h8_sum : (∑ m ∈ Finset.Ico 1 J, 1 / (8 * cfg.T_seq hV χ' (m + 1))) ≤
        (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) * cfg.I5 := by
      have hterm : ∀ m ∈ Finset.Ico 1 J, 1 / (8 * cfg.T_seq hV χ' (m + 1)) ≤
          (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) * ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hmi := hInv m (by omega); have hms := hStep m (by omega)
        have hTm_pos : 0 < cfg.T_seq hV χ' m := lt_of_lt_of_le hTend_pos hmi.hT_lo
        rcases cfg.B_seq_bounds hV χ' hmi.hT_lo hmi.hT_hi with ⟨_, _, _, ⟨_, hκ_lo, _, _, _, _, _, _⟩⟩
        have h1 : 1 / (8 * cfg.T_seq hV χ' (m + 1)) ≤ 1 / (8 * cfg.sMin * cfg.T_seq hV χ' m) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hms.2.2.1])
        have h2 : 1 ≤ cfg.z * (cfg.B_seq hV χ' m).κ / (cfg.qLoC ^ 2 * cfg.T_seq hV χ' m ^ 4) := by
          rw [one_le_div (by positivity)]; linarith only [(div_le_iff₀ hz0).mp hκ_lo]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (8 * cfg.sMin * cfg.T_seq hV χ' m) by positivity)
        rw [mul_one] at h3
        refine (h1.trans h3).trans_eq ?_
        field_simp [hsMin_pos.ne', hqLoC_pos.ne', hTm_pos.ne']
      have hI5 : ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 ≤ cfg.I5 := by
        have h := hTele 5 (by norm_num)
        unfold I5; simpa only [show (5 : ℕ) - 1 = 4 by rfl, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num] using h
      calc ∑ m ∈ Finset.Ico 1 J, 1 / (8 * cfg.T_seq hV χ' (m + 1))
          ≤ ∑ m ∈ Finset.Ico 1 J, (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) *
              ((cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := Finset.sum_le_sum hterm
        _ = (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) *
              ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 := by rw [← Finset.mul_sum]
        _ ≤ (cfg.z / (8 * cfg.sMin * cfg.qLoC ^ 2)) * cfg.I5 := mul_le_mul_of_nonneg_left hI5 (by positivity)
    have hY_mul := mul_le_mul_of_nonneg_left hY_span (by linarith only [hT0] : 0 ≤ 1 / 2 + cfg.T0)
    unfold wSeam; linarith only [hY_mul, h1_sum, h8_sum]

/-- Full-slab packer at a given stopping index `K ≥ 2` with `T_K ≤ Tlo` and `∀ m < K, Tlo < T_m`. -/
private theorem packFullSlab_at_K {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ')
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    {K : ℕ} (hK_ge2 : 2 ≤ K) (hTK_le : cfg.T_seq hV χ' K ≤ cfg.Tlo)
    (hRun : ∀ m < K, cfg.Tlo < cfg.T_seq hV χ' m) :
    let w_seg : ℕ := Nat.ceil (cfg.s_seq hV χ' K + cfg.χ_w)
    1 ≤ w_seg ∧ cfg.LSegLo ≤ (w_seg : ℝ) ∧
      ∃ P : RegionPacking (rightTrapezoid χ' cfg.z (w_seg : ℝ)),
        rightTrapezoidArea χ' cfg.z (w_seg : ℝ) - (P.card : ℝ) ≤ cfg.wSlab := by
  intro w_seg
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, hd0_le, hTlo_pos, hTlo_lt⟩,
    ⟨hkap_pos, hrho_pos, hsMin_gt, hsMin_lt⟩, ⟨hTend_pos, _, _, _⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold MKHi nmHi; have := hV.hnm_ge2; positivity
  have hχ_nn : 0 ≤ χ' := by
    have h1 : 0 ≤ cfg.chiNeed := by unfold chiNeed; nlinarith only [hd0_ge, hMKHi_nn, hz0, hV.hχw_nn]
    linarith only [h1, hχ]
  rcases cfg.packPrefix_ode hV hχ hO K hRun with ⟨hInv, hStep, h1_extra, P_pre, hP_pre⟩
  have hK_inv := hInv K le_rfl
  have h0_inv := hInv 0 (by omega)
  have h1_inv := hInv 1 (by omega)
  rcases h1_extra (by omega) with ⟨hT1_lo, hM1_lo, hM1_hi⟩
  have hsK_nn : 0 ≤ cfg.s_seq hV χ' K + cfg.χ_w := by linarith only [hK_inv.hs_ge, hV.hχw_nn]
  have hw_ge : cfg.s_seq hV χ' K + cfg.χ_w ≤ (w_seg : ℝ) := Nat.le_ceil _
  have hw_lt : (w_seg : ℝ) < cfg.s_seq hV χ' K + cfg.χ_w + 1 := Nat.ceil_lt_add_one hsK_nn
  have hw_ge1 : 1 ≤ w_seg := by
    have : (1 : ℝ) ≤ (w_seg : ℝ) := by linarith only [hw_ge, hK_inv.hs_ge, hV.hχw_nn]
    exact_mod_cast this
  -- Lower bound `w_seg ≥ LSegLo` via `reciprocal_step_ge4`
  have hw_ge_LSeg : cfg.LSegLo ≤ (w_seg : ℝ) := by
    have hs1_nn : 0 ≤ cfg.s_seq hV χ' 1 := by linarith only [h1_inv.hs_ge, hV.hχw_nn]
    have hsum_s : cfg.s_seq hV χ' K - cfg.s_seq hV χ' 1 =
        ∑ m ∈ Finset.Ico 1 K, (cfg.s_seq hV χ' (m + 1) - cfg.s_seq hV χ' m) :=
      (sum_Ico_sub (cfg.s_seq hV χ') (by omega : 1 ≤ K)).symm
    have hsum_T : (1 / cfg.T_seq hV χ' K ^ 3 - 1 / cfg.T_seq hV χ' 1 ^ 3) / 3 =
        ∑ m ∈ Finset.Ico 1 K, ((1 / cfg.T_seq hV χ' (m + 1) ^ 3 - 1 / cfg.T_seq hV χ' m ^ 3) / 3) := by
      rw [← Finset.sum_div, sum_Ico_sub (fun m => 1 / cfg.T_seq hV χ' m ^ 3) (by omega : 1 ≤ K)]
    have hstep_adv : ∀ m ∈ Finset.Ico 1 K,
        cfg.cPAdv * cfg.odeLoFac * ((1 / cfg.T_seq hV χ' (m + 1) ^ 3 - 1 / cfg.T_seq hV χ' m ^ 3) / 3) ≤
          cfg.s_seq hV χ' (m + 1) - cfg.s_seq hV χ' m := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hmi := hInv m (by omega)
      have hms := hStep m (by omega)
      have hm1 := hInv (m + 1) (by omega)
      have hP_ge : cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' m : ℝ) := by
        obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
        exact (hStep k' (by omega)).2.2.2.2
      have hPzAdv_le : cfg.PzAdvLo ≤ cfg.PzLo := by
        unfold PzAdvLo
        have hnm1 : (1 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast (by have := hV.hnm_ge2; omega : 1 ≤ cfg.nm)
        have hnn : 0 ≤ ((cfg.nm : ℝ) - 1) * cfg.T0 * cfg.z :=
          mul_nonneg (mul_nonneg (by linarith only [hnm1]) hT0.le) hz0.le
        linarith only [hnn]
      have hs_ge_P : cfg.PzAdvLo / cfg.z ≤ cfg.s_seq hV χ' (m + 1) - cfg.s_seq hV χ' m := by
        have h1 : cfg.PzAdvLo / cfg.z ≤ cfg.PzLo / cfg.z := div_le_div_of_nonneg_right hPzAdv_le hz0.le
        linarith only [h1, hP_ge, hms.2.2.2.1]
      rcases cfg.B_seq_bounds hV χ' hmi.hT_lo hmi.hT_hi with ⟨_, _, _, ⟨_, _, hκ_hi, _, _, _, _, _⟩⟩
      have hT_sub : cfg.T_seq hV χ' m - cfg.T_seq hV χ' (m + 1) = (cfg.B_seq hV χ' m).κ := by
        have hdef : (cfg.B_seq hV χ' m).T' = cfg.clampT (cfg.T_seq hV χ' m) - (cfg.B_seq hV χ' m).κ := rfl
        have hTc := cfg.clampT_eq_self hmi.hT_lo hmi.hT_hi hV
        change cfg.T_seq hV χ' m - (cfg.B_seq hV χ' m).T' = _; linarith only [hdef, hTc]
      have hTm_pos : 0 < cfg.T_seq hV χ' m := lt_of_lt_of_le hTend_pos hmi.hT_lo
      have hTn_pos : 0 < cfg.T_seq hV χ' (m + 1) := lt_of_lt_of_le hTend_pos hm1.hT_lo
      have h1z_ge : (cfg.T_seq hV χ' m - cfg.T_seq hV χ' (m + 1)) / ((1 / 4 : ℝ) * cfg.d0 * cfg.T_seq hV χ' m ^ 4) ≤
          1 / cfg.z := by
        rw [div_le_div_iff₀ (by positivity) hz0, one_mul, hT_sub]
        have h := (le_div_iff₀ hz0).mp hκ_hi
        linarith only [h, show (1 / 4 : ℝ) * cfg.T_seq hV χ' m ^ 4 * cfg.d0 = (1 / 4 : ℝ) * cfg.d0 * cfg.T_seq hV χ' m ^ 4 by ring]
      have hrec := reciprocal_step_ge4 hTn_pos hms.2.1 (by linarith only [hsMin_gt])
        ((le_div_iff₀ hTm_pos).mpr hms.2.2.1)
      have hcPAdv_nn : 0 ≤ cfg.cPAdv := by unfold cPAdv; have := hV.hPzAdv_pos; positivity
      calc cfg.cPAdv * cfg.odeLoFac * ((1 / cfg.T_seq hV χ' (m + 1) ^ 3 - 1 / cfg.T_seq hV χ' m ^ 3) / 3)
          = cfg.cPAdv * (cfg.odeLoFac * ((1 / cfg.T_seq hV χ' (m + 1) ^ 3 - 1 / cfg.T_seq hV χ' m ^ 3) / 3)) := by ring
        _ ≤ cfg.cPAdv * ((cfg.T_seq hV χ' m - cfg.T_seq hV χ' (m + 1)) / cfg.T_seq hV χ' m ^ 4) :=
            mul_le_mul_of_nonneg_left hrec hcPAdv_nn
        _ = cfg.PzAdvLo * ((cfg.T_seq hV χ' m - cfg.T_seq hV χ' (m + 1)) / ((1 / 4 : ℝ) * cfg.d0 * cfg.T_seq hV χ' m ^ 4)) := by
            unfold cPAdv; ring
        _ ≤ cfg.PzAdvLo * (1 / cfg.z) := mul_le_mul_of_nonneg_left h1z_ge hV.hPzAdv_pos.le
        _ = cfg.PzAdvLo / cfg.z := by ring
        _ ≤ cfg.s_seq hV χ' (m + 1) - cfg.s_seq hV χ' m := hs_ge_P
    have hsum_le := Finset.sum_le_sum hstep_adv
    rw [← Finset.mul_sum, ← hsum_T, ← hsum_s] at hsum_le
    have hT_end : 1 / cfg.Tlo ^ 3 - 1 / cfg.T1Lo ^ 3 ≤ 1 / cfg.T_seq hV χ' K ^ 3 - 1 / cfg.T_seq hV χ' 1 ^ 3 := by
      have hTK_pos : 0 < cfg.T_seq hV χ' K := lt_of_lt_of_le hTend_pos hK_inv.hT_lo
      have hT1_pos : 0 < cfg.T1Lo := lt_trans hTlo_pos hV.hT1_gt
      have h1 : 1 / cfg.Tlo ^ 3 ≤ 1 / cfg.T_seq hV χ' K ^ 3 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTK_pos 3) (pow_le_pow_left₀ hTK_pos.le hTK_le 3)
      have h2 : 1 / cfg.T_seq hV χ' 1 ^ 3 ≤ 1 / cfg.T1Lo ^ 3 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hT1_pos 3) (pow_le_pow_left₀ hT1_pos.le hT1_lo 3)
      linarith only [h1, h2]
    have hfac_nn : 0 ≤ cfg.cPAdv * cfg.odeLoFac := by
      unfold cPAdv odeLoFac
      have hPzA := hV.hPzAdv_pos
      have hsM : 0 < cfg.sMin := by linarith only [hsMin_gt]
      have hd0p : 0 < cfg.d0 := by linarith only [hd0_ge]
      positivity
    have hL_le : cfg.LSegLo ≤ cfg.cPAdv * cfg.odeLoFac * ((1 / cfg.T_seq hV χ' K ^ 3 - 1 / cfg.T_seq hV χ' 1 ^ 3) / 3) := by
      unfold LSegLo
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hT_end (by norm_num)) hfac_nn
    linarith only [hL_le, hsum_le, hs1_nn, hw_ge, hV.hχw_nn]
  -- Close right wall with `closeRightWall_straight_ode`
  have hYK_le_rK : (cfg.Y_seq hV χ' K : ℝ) ≤ cfg.r_seq hV χ' K := by
    have hYK_cast : (cfg.Y_seq hV χ' K : ℝ) = (cfg.N_seq hV χ' K : ℝ) - (cfg.M_seq hV χ' K : ℝ) :=
      Nat.cast_sub hK_inv.hMN
    rcases cfg.B_seq_bounds hV χ' hK_inv.hT_lo hK_inv.hT_hi with ⟨_, ⟨_, hq_hi, hq_pos⟩, _, _⟩
    have hNr_lo : cfg.nmLo ≤ (cfg.N_seq hV χ' K : ℝ) - cfg.r_seq hV χ' K := by
      have h := hK_inv.hNr_lo; simp only [show K ≠ 0 by omega, ↓reduceIte] at h; exact h
    have hMK_ge : ((cfg.N_seq hV χ' K : ℝ) - cfg.r_seq hV χ' K) / (cfg.B_seq hV χ' K).q ≤ (cfg.M_seq hV χ' K : ℝ) :=
      Nat.le_ceil _
    have hq_le1 : (cfg.B_seq hV χ' K).q ≤ 1 := by nlinarith only [hq_hi, hK_inv.hT_hi, hV.hT0_le, hTend_pos, hK_inv.hT_lo]
    have h1 : (cfg.N_seq hV χ' K : ℝ) - cfg.r_seq hV χ' K ≤ (cfg.M_seq hV χ' K : ℝ) := by
      calc (cfg.N_seq hV χ' K : ℝ) - cfg.r_seq hV χ' K
          ≤ ((cfg.N_seq hV χ' K : ℝ) - cfg.r_seq hV χ' K) / (cfg.B_seq hV χ' K).q :=
            le_div_self (by linarith only [hNr_lo, hV.hnmLo_pos]) hq_pos hq_le1
        _ ≤ (cfg.M_seq hV χ' K : ℝ) := hMK_ge
    linarith only [hYK_cast, h1]
  have hBase_ge : cfg.χ_w ≤ (w_seg : ℝ) - (cfg.C_seq hV χ' K - cfg.T_seq hV χ' K * (cfg.Y_seq hV χ' K : ℝ)) := by
    have hTcK := cfg.clampT_eq_self hK_inv.hT_lo hK_inv.hT_hi hV
    have hsK : cfg.s_seq hV χ' K = cfg.C_seq hV χ' K - cfg.T_seq hV χ' K * (cfg.Y_seq hV χ' K : ℝ) := by
      change cfg.C_seq hV χ' K - cfg.clampT (cfg.T_seq hV χ' K) * (cfg.Y_seq hV χ' K : ℝ) = _; rw [hTcK]
    linarith only [hw_ge, hsK]
  have hCap_le : (w_seg : ℝ) - cfg.s_seq hV χ' K + cfg.T_seq hV χ' K * cfg.hRMax ≤ cfg.wRCap := by
    unfold wRCap
    have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
    have hhR_nn : 0 ≤ cfg.hRMax := by unfold hRMax; linarith only [hMKHi_nn]
    have hTmul : cfg.T_seq hV χ' K * cfg.hRMax ≤ cfg.T0 * cfg.hRMax := mul_le_mul_of_nonneg_right hK_inv.hT_hi hhR_nn
    nlinarith only [hw_lt, hTmul, hbeta_pos, hT0]
  rcases cfg.closeRightWall_straight_ode hV hO hK_inv hχ_nn le_rfl hK_inv.hY_le_H hYK_le_rK
    (cfg.C_sub_TH_mono hV hInv) hBase_ge hCap_le P_pre with ⟨P_all, hPall⟩
  refine ⟨hw_ge1, hw_ge_LSeg, P_all, hPall.trans ?_⟩
  -- Telescoping waste bound `≤ cfg.wSlab`
  have hK0 : K ≠ 0 := by omega
  simp only [hK0, ↓reduceIte] at hP_pre
  have hH_sub_Y1 : ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) ≤ cfg.M1Hi + 2 := by
    rw [Nat.cast_sub h1_inv.hY_le_H]
    have hY1_cast : (cfg.Y_seq hV χ' 1 : ℝ) = (cfg.N_seq hV χ' 1 : ℝ) - (cfg.M_seq hV χ' 1 : ℝ) :=
      Nat.cast_sub h1_inv.hMN
    have hN1_ge : (cfg.N_seq hV χ' 0 : ℝ) ≤ (cfg.N_seq hV χ' 1 : ℝ) := by
      have : cfg.N_seq hV χ' 0 ≤ cfg.N_seq hV χ' 1 := by change cfg.N_seq hV χ' 0 ≤ cfg.N_seq hV χ' 0 + cfg.nm; omega
      exact_mod_cast this
    have hr0_ge_H : (Nat.floor χ' : ℝ) - 1 ≤ cfg.r_seq hV χ' 0 := by
      rcases cfg.B_seq_bounds hV χ' h0_inv.hT_lo h0_inv.hT_hi with ⟨_, _, ⟨hd0_b, _, _, hw0_b⟩, _⟩
      have hT0eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
      have hTc0 := cfg.clampT_eq_self h0_inv.hT_lo h0_inv.hT_hi hV
      dsimp only [r_seq]; rw [le_div_iff₀ (by linarith only [hd0_b] : 0 < (cfg.B_seq hV χ' 0).d)]
      have hC0 : cfg.C_seq hV χ' 0 = cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1 := rfl
      have hd_eq : (cfg.B_seq hV χ' 0).d = 1 + cfg.z * cfg.T0 := by
        change 1 + cfg.z * cfg.clampT (cfg.T_seq hV χ' 0) = _; rw [hTc0, hT0eq]
      have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
      have hzw : 0 ≤ cfg.z * (cfg.χ_w + 1) := by nlinarith only [hz0, hV.hχw_nn]
      have hw0_le : (cfg.B_seq hV χ' 0).w ≤ cfg.T0 := by linarith only [hw0_b, hT0eq]
      rw [hC0, hd_eq]
      have hprod : cfg.z * (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) =
          cfg.z * cfg.T0 * (Nat.floor χ' : ℝ) + cfg.z * (cfg.χ_w + 1) := by ring
      have hmul : ((Nat.floor χ' : ℝ) - 1) * (1 + cfg.z * cfg.T0) =
          (Nat.floor χ' : ℝ) + cfg.z * cfg.T0 * (Nat.floor χ' : ℝ) - 1 - cfg.z * cfg.T0 := by ring
      have hzT_nn : 0 ≤ cfg.z * cfg.T0 := mul_nonneg hz0.le hT0.le
      linarith only [hprod, hmul, hH_le, hzw, hw0_le, hV.hT0_le, hzT_nn]
    have hNr0 : (1 / 2 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 := by
      have h := h0_inv.hNr_lo; simp only [↓reduceIte] at h; exact h
    linarith only [hY1_cast, hN1_ge, hr0_ge_H, hNr0, hM1_hi]
  have hWall_tot : cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w +
      cfg.c_w * cfg.hRMax + cfg.ov_w ≤ cfg.wWall := by
    unfold wWall
    have h1 := mul_le_mul_of_nonneg_left hH_sub_Y1 hV.hcw_nn
    linarith only [h1, hV.hovw_nn]
  rcases cfg.ode_tele_sum_le hV (by omega : 1 ≤ K) le_rfl hInv hStep hM1_lo with ⟨hTele, hSeam_sum⟩
  have hBlk_sum : ∑ m ∈ Finset.range K, cfg.blkDeficit hV χ' m ≤
      cfg.wBlk0 + cfg.cI3 * cfg.I3 + cfg.cI5 * cfg.I5 := by
    have hsplit : ∑ m ∈ Finset.range K, cfg.blkDeficit hV χ' m =
        cfg.blkDeficit hV χ' 0 + ∑ m ∈ Finset.Ico 1 K, cfg.blkDeficit hV χ' m :=
      sum_range_eq_bot_add_Ico (cfg.blkDeficit hV χ') (by omega : 0 < K)
    rw [hsplit]
    have h0_le := (cfg.blkDeficit_zero_le hV h0_inv).1
    have hrest : ∑ m ∈ Finset.Ico 1 K, cfg.blkDeficit hV χ' m ≤
        cfg.cI3 * (∑ m ∈ Finset.Ico 1 K, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
        cfg.cI5 * (∑ m ∈ Finset.Ico 1 K, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_Ico] at hm
        exact (cfg.blkDeficit_le_tele hV hm.1 (hInv m (by omega))).1
    have hcI3_nn : 0 ≤ cfg.cI3 := by
      unfold cI3 nmHi wEtaT betaT; have := hV.hnm_ge2; positivity
    have hcI5_nn : 0 ≤ cfg.cI5 := by
      unfold cI5 nmHi betaT; have := hV.hnm_ge2; positivity
    have hI3 : ∑ m ∈ Finset.Ico 1 K, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 ≤ cfg.I3 := by
      have h := hTele 3 (by norm_num)
      unfold I3; simpa only [show (3 : ℕ) - 1 = 2 by rfl, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using h
    have hI5 : ∑ m ∈ Finset.Ico 1 K, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 ≤ cfg.I5 := by
      have h := hTele 5 (by norm_num)
      unfold I5; simpa only [show (5 : ℕ) - 1 = 4 by rfl, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num] using h
    have h3m := mul_le_mul_of_nonneg_left hI3 hcI3_nn
    have h5m := mul_le_mul_of_nonneg_left hI5 hcI5_nn
    linarith only [h0_le, hrest, h3m, h5m]
  have hwTerm_nn : 0 ≤ cfg.wTerm := by unfold wTerm; positivity
  unfold wSlab wCap
  linarith only [hP_pre, hWall_tot, hBlk_sum, hSeam_sum, hwTerm_nn]

/-- Full-slab packer: given `χ' ≥ cfg.chiNeed`, runs the ODE-glide chain until its stopping index `K`
(`T_K ≤ Tlo`), producing an integer width `w_seg ≥ LSegLo` (`1 ≤ w_seg`) and a packing of
`rightTrapezoid χ' z w_seg` with waste `≤ cfg.wSlab`. -/
theorem packFullSlab_ode {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ')
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w) :
    ∃ (w_seg : ℕ), 1 ≤ w_seg ∧ cfg.LSegLo ≤ (w_seg : ℝ) ∧
      ∃ P : RegionPacking (rightTrapezoid χ' cfg.z (w_seg : ℝ)),
        rightTrapezoidArea χ' cfg.z (w_seg : ℝ) - (P.card : ℝ) ≤ cfg.wSlab := by
  rcases cfg.chain_stop_exists hV hχ with ⟨K, hK_ge2, hTK_le, hRun⟩
  exact ⟨Nat.ceil (cfg.s_seq hV χ' K + cfg.χ_w), cfg.packFullSlab_at_K hV hχ hO hK_ge2 hTK_le hRun⟩

/-- Partial-block right-end closer for `packPartialSlab_ode` Subcase 3:
attaches a partial bent-cut block of width `1 ≤ P_term ≤ P_seq j`, two slope-bounded right walls
(lower at slope `B_j.T'`, upper at slope `T_j`), and the bottom rectangle `[0, w] × [0, Y_j]`. -/
private theorem closeRightWall_partial_ode {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ}
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    {j w P_term : ℕ} (hj : cfg.StepInv hV χ' j) (hsucc : cfg.StepInv hV χ' (j + 1))
    (hχ_nn : 0 ≤ χ') (hP_ge1 : 1 ≤ P_term) (hP_le : P_term ≤ cfg.P_seq hV χ' j)
    (hC_pos : 0 < cfg.C_seq hV χ' j - cfg.T_seq hV χ' j * ((Nat.floor χ' : ℝ) + 1))
    (hLo_ge : cfg.χ_w ≤ (w : ℝ) - (cfg.s_seq hV χ' j + (P_term : ℝ) + (cfg.B_seq hV χ' j).c0))
    (hLo_le : (w : ℝ) - (cfg.s_seq hV χ' j + (P_term : ℝ) + (cfg.B_seq hV χ' j).c0) ≤ cfg.χ_w + 2)
    (P_pre : RegionPacking (cfg.prefixRegion hV χ' j)) :
    let B := cfg.B_seq hV χ' j
    let T := cfg.T_seq hV χ' j
    let J_s : ℕ := Nat.floor (((P_term : ℝ) - 1) / B.Z)
    ∃ P : RegionPacking (rightTrapezoid χ' cfg.z (w : ℝ)),
      rightTrapezoidArea χ' cfg.z (w : ℝ) - (P.card : ℝ) ≤
        (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) T -
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * T * (cfg.Y_seq hV χ' j : ℝ)) -
          (P_pre.card : ℝ)) +
        ((P_term : ℝ) * B.lam * (B.w + cfg.η_seq hV χ' j) / B.d + (J_s : ℝ) * B.c0 + cfg.wTerm) +
        cfg.c_w * cfg.hRMax + 2 * cfg.ov_w +
        cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 := by
  intro B T J_s
  rcases hV.basics with ⟨⟨hlam0_gt, _, _, _⟩, ⟨hd0_ge, hd0_le, _, _⟩, ⟨_, hrho_pos, _, _⟩, ⟨hTend_pos, _, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hTcj : cfg.clampT T = T := cfg.clampT_eq_self hj.hT_lo hj.hT_hi hV
  have hT_pos : 0 < T := lt_of_lt_of_le hTend_pos hj.hT_lo
  rcases cfg.B_seq_bounds hV χ' hj.hT_lo hj.hT_hi with
    ⟨⟨hlam_gt, hlam_le⟩, ⟨_, hq_hi, hq_pos⟩, ⟨hd_ge, hd_le, hw_nn, hw_le⟩,
     ⟨hZ_pos, _, _, hκ_max, _, _, hc0_le, hc0_pos⟩⟩
  have hd_pos : 0 < B.d := by linarith only [hd_ge]
  have hd_eq : B.d = 1 + cfg.z * T := by change 1 + cfg.z * cfg.clampT T = _; rw [hTcj]
  have hlam_pos : 0 < B.lam := by linarith only [hlam_gt]
  have hκ_nn : 0 ≤ B.κ := by
    have h := (bentCutParams_identities (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1).2.2.2.2.2.1
    change B.κ = B.q ^ 2 * B.d / cfg.z at h; rw [h]; positivity
  have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
  have hH_gt : χ' - 1 < (Nat.floor χ' : ℝ) := by linarith only [Nat.lt_floor_add_one χ']
  set Yj := cfg.Y_seq hV χ' j; set Mj := cfg.M_seq hV χ' j
  set sj := cfg.s_seq hV χ' j; set Cj := cfg.C_seq hV χ' j; set ηj := cfg.η_seq hV χ' j
  have hsj_eq : sj = Cj - T * (Yj : ℝ) := by change Cj - cfg.clampT T * (Yj : ℝ) = _; rw [hTcj]
  have hP_le_MZ : (P_term : ℝ) ≤ (Mj : ℝ) * B.Z := by
    have h1 : (P_term : ℝ) ≤ (cfg.P_seq hV χ' j : ℝ) := by exact_mod_cast hP_le
    exact h1.trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hZ_pos.le))
  have hP1 : (1 : ℝ) ≤ (P_term : ℝ) := by exact_mod_cast hP_ge1
  have hJs_le_div : (J_s : ℝ) ≤ ((P_term : ℝ) - 1) / B.Z :=
    Nat.floor_le (div_nonneg (by linarith only [hP1]) hZ_pos.le)
  have hJs_gt_div : ((P_term : ℝ) - 1) / B.Z - 1 < (J_s : ℝ) := by
    dsimp only [J_s]; linarith only [Nat.lt_floor_add_one (((P_term : ℝ) - 1) / B.Z)]
  let C_hi : ℝ := sj + (P_term : ℝ) * B.lam + T * (Yj : ℝ)
  let C_lo : ℝ := sj + (P_term : ℝ) + B.c0 + B.T' * (Yj : ℝ)
  let y_top_R : ℝ := (χ' + cfg.z * C_hi) / B.d
  have hid := bentCutParams_identities (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1
  have haq : B.a + B.q = 1 := hid.2.1.2.2.2.2.2
  have hytop_eq : y_top_R = (Yj : ℝ) + (Mj : ℝ) - B.q * ((Mj : ℝ) - (P_term : ℝ) / B.Z) + (ηj + B.w) / B.d := by
    have hzlam : cfg.z * B.lam / B.d = B.q / B.Z := by
      change cfg.z * B.lam / B.d = B.q / (B.q * B.d / (cfg.z * B.lam))
      field_simp [hq_pos.ne', hd_pos.ne', hz0.ne', hlam_pos.ne']; rw [div_self hq_pos.ne']
    have hnum : χ' + cfg.z * C_hi = (Yj : ℝ) * B.d + (Mj : ℝ) * B.a * B.d + (ηj + B.w) + cfg.z * ((P_term : ℝ) * B.lam) := by
      dsimp only [C_hi, ηj, η_seq]; rw [hd_eq]; ring
    dsimp only [y_top_R]; rw [hnum]
    have h1 : ((Yj : ℝ) * B.d + (Mj : ℝ) * B.a * B.d + (ηj + B.w) + cfg.z * ((P_term : ℝ) * B.lam)) / B.d =
        (Yj : ℝ) + (Mj : ℝ) * B.a + (ηj + B.w) / B.d + (P_term : ℝ) * (cfg.z * B.lam / B.d) := by
      field_simp [hd_pos.ne']
    rw [h1, hzlam, show B.a = 1 - B.q by linarith only [haq]]; ring
  have hYJs_le_ytop : ((Yj + J_s : ℕ) : ℝ) ≤ y_top_R := by
    rw [Nat.cast_add, hytop_eq]
    have hMP : 0 ≤ (Mj : ℝ) - (P_term : ℝ) / B.Z := by linarith only [(div_le_iff₀ hZ_pos).mpr hP_le_MZ]
    have hJs_lt_PZ : (J_s : ℝ) ≤ (P_term : ℝ) / B.Z :=
      hJs_le_div.trans (div_le_div_of_nonneg_right (by linarith only []) hZ_pos.le)
    have hq_le1 : B.q ≤ 1 := by nlinarith only [hq_hi, hj.hT_hi, hV.hT0_le, hT_pos]
    have hnn : 0 ≤ (ηj + B.w) / B.d := div_nonneg (by linarith only [hj.hη_nn, hw_nn]) hd_pos.le
    nlinarith only [hMP, hJs_lt_PZ, hq_le1, hnn]
  let H_R : ℕ := Nat.floor y_top_R
  have hHR_le_ytop : (H_R : ℝ) ≤ y_top_R := Nat.floor_le (le_trans (Nat.cast_nonneg _) hYJs_le_ytop)
  have hHR_gt_ytop : y_top_R - 1 < (H_R : ℝ) := by dsimp only [H_R]; linarith only [Nat.lt_floor_add_one y_top_R]
  have hYJs_le_HR : Yj + J_s ≤ H_R := Nat.le_floor hYJs_le_ytop
  have hYj_le_HR : Yj ≤ H_R := le_trans (Nat.le_add_right _ _) hYJs_le_HR
  have hHR_sub_le : ((H_R - Yj : ℕ) : ℝ) ≤ cfg.hRMax := by
    rw [Nat.cast_sub hYj_le_HR]
    have hytop_le : y_top_R ≤ (Yj : ℝ) + (Mj : ℝ) + 1 := by
      rw [hytop_eq]
      have hMP : 0 ≤ (Mj : ℝ) - (P_term : ℝ) / B.Z := by linarith only [(div_le_iff₀ hZ_pos).mpr hP_le_MZ]
      have hηw : (ηj + B.w) / B.d ≤ 1 := by
        rw [div_le_one hd_pos]
        have hT2 : T ^ 2 ≤ 1 / 16 := by nlinarith only [hT_pos, hj.hT_hi, hV.hT0_le]
        have hqd : B.q * B.d ≤ 1 / 16 := by nlinarith only [hq_hi, hT2, hd_le, hd0_le, hd_ge]
        linarith only [hj.hη_lt, hqd, hw_le, hj.hT_hi, hV.hT0_le, hd_ge]
      nlinarith only [hMP, hηw, hq_pos]
    have hM_le_MK : (Mj : ℝ) ≤ cfg.MKHi := by
      have h := hj.hM_le; split_ifs at h
      · have h1 : cfg.M0Hi ≤ cfg.MKHi := by
          unfold M0Hi MKHi
          have hnm2 : (2 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast hV.hnm_ge2
          have h32 : (3 / 2 : ℝ) ≤ cfg.nmHi := by unfold nmHi; linarith only [hnm2, hz0]
          have hqLoC_pos := hV.basics.1.2.2.1
          have hq1 : cfg.qLoC * cfg.TendLo ^ 2 ≤ cfg.qLoC * cfg.T0 ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 2)
              hqLoC_pos.le
          linarith only [div_le_div₀ (by linarith only [h32]) h32 (by positivity) hq1]
        linarith only [h, h1]
      · exact h
    unfold hRMax; linarith only [hHR_le_ytop, hytop_le, hM_le_MK]
  -- Build partial bent-cut block and two right walls
  rcases bentCutBlock_pack (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1
    Yj Mj P_term hj.hM_ge1 hP_ge1 hP_le_MZ hj.hη_nn with ⟨P_blk, hPblk_card⟩
  have hT'_lo : cfg.TendLo ≤ B.T' := hsucc.hT_lo
  have hT'_hi : B.T' ≤ cfg.T0 := hsucc.hT_hi
  have hT'_pos : 0 < B.T' := lt_of_lt_of_le hTend_pos hT'_lo
  have hLo_base_eq : (w : ℝ) - (C_lo - B.T' * (Yj : ℝ)) = (w : ℝ) - (sj + (P_term : ℝ) + B.c0) := by
    dsimp only [C_lo]; ring
  rcases packRightWall_of_oracleLin hO (W := (w : ℝ)) (C := C_lo) (T := B.T') Yj (Yj + J_s) (Nat.le_add_right _ _)
    (by rw [hLo_base_eq]; linarith only [hLo_ge, hV.hχw_nn]) (by rw [hLo_base_eq]; exact hLo_ge) hT'_lo hT'_hi
    with ⟨P_rlo, hPrlo⟩
  have hChi_at_Js : C_hi - T * ((Yj + J_s : ℕ) : ℝ) ≤ sj + (P_term : ℝ) + B.c0 - B.T' * (J_s : ℝ) := by
    have hfl : ((P_term : ℝ) - 1) / B.Z < (J_s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hPlt : (P_term : ℝ) - 1 < ((J_s : ℝ) + 1) * B.Z := (div_lt_iff₀ hZ_pos).mp hfl
    have hPlam : (P_term : ℝ) * (B.lam - 1) ≤ ((J_s : ℝ) + 1) * B.κ + (B.lam - 1) := by
      have h1 : (P_term : ℝ) ≤ ((J_s : ℝ) + 1) * B.Z + 1 := by linarith only [hPlt]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hlam_gt] : 0 ≤ B.lam - 1)
      have hκd : B.κ = (B.lam - 1) * B.Z := rfl
      rw [hκd]; linarith only [h2]
    have hPexp : (P_term : ℝ) * (B.lam - 1) = (P_term : ℝ) * B.lam - (P_term : ℝ) := by ring
    have hT'def : B.T' = T - B.κ := by
      have h : B.T' = cfg.clampT T - B.κ := rfl
      linarith only [h, hTcj]
    have hc0d : B.c0 = T + (B.lam - 1) + B.κ := by
      have h : B.c0 = cfg.clampT T + (B.lam - 1) + B.κ := rfl
      linarith only [h, hTcj]
    dsimp only [C_hi]; rw [Nat.cast_add]
    have hTexp : T * ((Yj : ℝ) + (J_s : ℝ)) = T * (Yj : ℝ) + T * (J_s : ℝ) := by ring
    have hκexp : ((J_s : ℝ) + 1) * B.κ = B.κ * (J_s : ℝ) + B.κ := by ring
    have hT'j : B.T' * (J_s : ℝ) = T * (J_s : ℝ) - B.κ * (J_s : ℝ) := by rw [hT'def]; ring
    linarith only [hPlam, hPexp, hc0d, hTexp, hκexp, hT'j, hT_pos]
  have hHi_base : cfg.χ_w ≤ (w : ℝ) - (C_hi - T * ((Yj + J_s : ℕ) : ℝ)) := by
    have h1 : 0 ≤ B.T' * (J_s : ℝ) := mul_nonneg hT'_pos.le (Nat.cast_nonneg _)
    linarith only [hLo_ge, hChi_at_Js, h1]
  rcases packRightWall_of_oracleLin hO (W := (w : ℝ)) (C := C_hi) (T := T) (Yj + J_s) H_R hYJs_le_HR
    (by linarith only [hHi_base, hV.hχw_nn]) hHi_base hj.hT_lo hj.hT_hi with ⟨P_rhi, hPrhi⟩
  -- Geometric assembly (identical halfspace/separation pattern to `SingleVerticalBlock`)
  let Ω_up : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ (w : ℝ) ∧ (Yj : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}
  let Ω_pb : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x ∈ Ω_up ∧ x 0 + B.T' * x 1 ≤ C_lo ∧ (((Yj + J_s : ℕ) : ℝ) < x 1 → x 0 + T * x 1 ≤ C_hi)}
  have hT_sub_T' : T - B.T' = B.κ := by
    have h : B.T' = cfg.clampT T - B.κ := rfl
    linarith only [h, hTcj]
  let P_pb : RegionPacking Ω_pb :=
    P_pre.appendHalfspace P_blk
      (fun x hx => by
        have hlo : x 0 + B.T' * x 1 ≤ C_lo := by
          dsimp only [C_lo]
          have h1 : x 0 + B.T' * x 1 = (x 0 + T * x 1) - B.κ * x 1 := by
            have := congrArg (· * x 1) hT_sub_T'; linarith only [this]
          nlinarith only [h1, hx.2.1, hx.2.2.1, hsj_eq, hκ_nn, hc0_pos, Nat.cast_nonneg (α := ℝ) P_term, hT_sub_T']
        have hx0_le : x 0 ≤ (w : ℝ) := by
          have h1 : x 0 ≤ C_lo - B.T' * (Yj : ℝ) := by nlinarith only [hlo, hx.2.2.1, hT'_pos]
          linarith only [h1, hLo_base_eq, hLo_ge, hV.hχw_nn]
        refine ⟨⟨hx.1, hx0_le, hx.2.2.1, hx.2.2.2⟩, hlo, fun _ => ?_⟩
        dsimp only [C_hi]; linarith only [hx.2.1, hsj_eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) P_term) hlam_pos.le])
      (fun x hx => by
        have hx0_ge : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_le : x 1 ≤ χ' := by nlinarith only [hx.2.1, hz0, hneg]
          have h := hx.2.2.1
          have hdist : cfg.clampT T * (x 1 - (Yj : ℝ)) = T * x 1 - T * (Yj : ℝ) := by rw [hTcj]; ring
          have hx_line : Cj ≤ x 0 + T * x 1 := by linarith only [h, hdist, hsj_eq]
          have hTx : T * x 1 ≤ T * ((Nat.floor χ' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hT_pos.le
          linarith only [hC_pos, hx_line, hTx, hneg]
        have hlo : x 0 + B.T' * x 1 ≤ C_lo := by
          have h : x 0 + B.T' * (x 1 - (Yj : ℝ)) ≤ sj + (P_term : ℝ) + B.c0 := hx.2.2.2.1
          have hexp : B.T' * (x 1 - (Yj : ℝ)) = B.T' * x 1 - B.T' * (Yj : ℝ) := by ring
          dsimp only [C_lo]; linarith only [h, hexp]
        have hx0_le : x 0 ≤ (w : ℝ) := by
          have h1 : x 0 ≤ C_lo - B.T' * (Yj : ℝ) := by nlinarith only [hlo, hx.1, hT'_pos]
          linarith only [h1, hLo_base_eq, hLo_ge, hV.hχw_nn]
        refine ⟨⟨hx0_ge, hx0_le, hx.1, hx.2.1⟩, hlo, fun hgt => ?_⟩
        rw [Nat.cast_add] at hgt
        have h : x 0 + cfg.clampT T * (x 1 - (Yj : ℝ)) ≤ sj + (P_term : ℝ) * B.lam :=
          hx.2.2.2.2 (show (J_s : ℝ) < x 1 - (Yj : ℝ) by linarith only [hgt])
        have hdist : cfg.clampT T * (x 1 - (Yj : ℝ)) = T * x 1 - T * (Yj : ℝ) := by rw [hTcj]; ring
        dsimp only [C_hi]; linarith only [h, hdist])
      (u := vec2 1 T) (Or.inl one_ne_zero) Cj
      (fun x hx => by simp only [dot2, vec2_0, vec2_1, one_mul]; exact hx.2.1)
      (fun x hx => by
        simp only [dot2, vec2_0, vec2_1, one_mul]
        have h := hx.2.2.1
        have hdist : cfg.clampT T * (x 1 - (Yj : ℝ)) = T * x 1 - T * (Yj : ℝ) := by rw [hTcj]; ring
        change Cj ≤ x 0 + T * x 1; linarith only [h, hdist, hsj_eq])
  let Ω_mid : Set (Fin 2 → ℝ) :=
    {x : Fin 2 → ℝ | x ∈ Ω_up ∧ (((Yj + J_s : ℕ) : ℝ) < x 1 → x 0 + T * x 1 ≤ C_hi)}
  let P_mid : RegionPacking Ω_mid :=
    P_pb.appendHalfspace P_rlo
      (fun x hx => ⟨hx.1, hx.2.2⟩)
      (fun x hx => by
        have hx1_le_roof : x 1 ≤ χ' + cfg.z * x 0 := by
          have hd'_def : B.d' = 1 + cfg.z * B.T' := rfl
          have hd'_pos : 0 < B.d' := by nlinarith only [hd'_def, hz0, hT'_pos]
          have hBd'_id : B.a * B.d + cfg.z * B.Z = B.d' := by
            have hκ_eq : B.κ = B.q ^ 2 * B.d / cfg.z := hid.2.2.2.2.2.1
            have hqad : B.q * B.a * B.d = cfg.z * B.Z := hid.2.2.2.2.2.2.2.1
            have hdd : B.d' = B.d - cfg.z * B.κ := by
              change 1 + cfg.z * (cfg.clampT T - B.κ) = (1 + cfg.z * cfg.clampT T) - cfg.z * B.κ; ring
            have hzκ : cfg.z * B.κ = B.q ^ 2 * B.d := by rw [hκ_eq, mul_div_cancel₀ _ hz0.ne']
            have ha_eq : B.a = 1 - B.q := by linarith only [haq]
            rw [hdd, hzκ, ← hqad, ha_eq]; ring
          have hBa_nn : 0 ≤ B.a * B.d := by
            have ha_pos : 0 < B.a := by change 0 < 1 / B.lam; positivity
            exact mul_nonneg ha_pos.le hd_pos.le
          have hJs_le_Mj : (J_s : ℝ) ≤ (Mj : ℝ) := by
            have h1 : (J_s : ℝ) ≤ (P_term : ℝ) / B.Z :=
              hJs_le_div.trans (div_le_div_of_nonneg_right (by linarith only []) hZ_pos.le)
            exact h1.trans ((div_le_iff₀ hZ_pos).mpr hP_le_MZ)
          have hZJs_le_P : B.Z * (J_s : ℝ) ≤ (P_term : ℝ) := by
            have h1 := (le_div_iff₀ hZ_pos).mp hJs_le_div; linarith only [h1]
          have hroof_top : B.d' * ((Yj + J_s : ℕ) : ℝ) ≤ χ' + cfg.z * C_lo := by
            rw [Nat.cast_add]
            have hη_exp : χ' - (Yj : ℝ) + cfg.z * sj = ηj + (Mj : ℝ) * (B.a * B.d) + B.w := by
              dsimp only [ηj, η_seq]; ring
            have hdiff : (χ' + cfg.z * C_lo) - B.d' * ((Yj : ℝ) + (J_s : ℝ)) =
                ηj + ((Mj : ℝ) - (J_s : ℝ)) * (B.a * B.d) + B.w +
                  (J_s : ℝ) * (B.a * B.d + cfg.z * B.Z - B.d') +
                  cfg.z * ((P_term : ℝ) - B.Z * (J_s : ℝ)) + cfg.z * B.c0 := by
              dsimp only [C_lo]
              nlinarith only [hd'_def, hη_exp]
            rw [hBd'_id, sub_self, mul_zero, add_zero] at hdiff
            have ht1 : 0 ≤ ((Mj : ℝ) - (J_s : ℝ)) * (B.a * B.d) := mul_nonneg (by linarith only [hJs_le_Mj]) hBa_nn
            have ht2 : 0 ≤ cfg.z * ((P_term : ℝ) - B.Z * (J_s : ℝ)) := mul_nonneg hz0.le (by linarith only [hZJs_le_P])
            have ht3 : 0 ≤ cfg.z * B.c0 := mul_nonneg hz0.le hc0_pos.le
            linarith only [hdiff, hj.hη_nn, ht1, hw_nn, ht2, ht3]
          have hdx1 : B.d' * x 1 ≤ χ' + cfg.z * C_lo :=
            (mul_le_mul_of_nonneg_left hx.2.2.2 hd'_pos.le).trans hroof_top
          have hzx : cfg.z * C_lo - cfg.z * B.T' * x 1 ≤ cfg.z * x 0 := by nlinarith only [hx.1, hz0]
          have h1 : B.d' * x 1 = x 1 + cfg.z * B.T' * x 1 := by rw [hd'_def]; ring
          linarith only [hdx1, hzx, h1]
        have hx0_ge : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_le : x 1 ≤ χ' := by nlinarith only [hx1_le_roof, hz0, hneg]
          have hC_ge : Cj - T * x 1 ≤ C_lo - B.T' * x 1 := by
            dsimp only [C_lo]
            nlinarith only [hsj_eq, hT_sub_T', hκ_nn, hx.2.2.1, hc0_pos, Nat.cast_nonneg (α := ℝ) P_term]
          have hTx : T * x 1 ≤ T * ((Nat.floor χ' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hT_pos.le
          linarith only [hx.1, hC_ge, hC_pos, hTx, hneg]
        exact ⟨⟨hx0_ge, hx.2.1, hx.2.2.1, hx1_le_roof⟩, fun hgt => by linarith only [hx.2.2.2, hgt]⟩)
      (u := vec2 1 B.T') (Or.inl one_ne_zero) C_lo
      (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; exact hx.2.1)
      (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; linarith only [hx.1])
  let P_up : RegionPacking Ω_up :=
    P_mid.append P_rhi
      (fun x hx => hx.1)
      (fun x hx => by
        have hx1_le_roof : x 1 ≤ χ' + cfg.z * x 0 := by
          have h1 : x 1 ≤ y_top_R := hx.2.2.2.trans hHR_le_ytop
          have h2 : y_top_R * B.d = χ' + cfg.z * C_hi := div_mul_cancel₀ _ hd_pos.ne'
          have h3 : (1 + cfg.z * T) * x 1 ≤ χ' + cfg.z * C_hi := by
            rw [← hd_eq]; nlinarith only [h1, h2, hd_pos]
          nlinarith only [h3, hx.1, hz0]
        have hx0_ge : 0 ≤ x 0 := by
          by_contra hneg; push Not at hneg
          have hx1_le : x 1 ≤ χ' := by nlinarith only [hx1_le_roof, hz0, hneg]
          have hCj_le : Cj ≤ C_hi := by
            dsimp only [C_hi]; linarith only [hsj_eq, mul_nonneg (Nat.cast_nonneg (α := ℝ) P_term) hlam_pos.le]
          have hTx : T * x 1 ≤ T * ((Nat.floor χ' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hT_pos.le
          linarith only [hx.1, hCj_le, hC_pos, hTx, hneg]
        exact ⟨hx0_ge, hx.2.1,
          by have : (Yj : ℝ) ≤ ((Yj + J_s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right Yj J_s
             linarith only [this, hx.2.2.1],
          hx1_le_roof⟩)
      (fun i i' => by
        rw [Set.disjoint_left]; intro x hxi hxi'
        have hy_gt : ((Yj + J_s : ℕ) : ℝ) < x 1 := by
          have h := openRegion_strict_halfspace_ge (P_rhi.squares i') (u := vec2 0 1) (Or.inr one_ne_zero)
            (fun y hy => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact (P_rhi.hIn i' hy).2.2.1) hxi'
          simpa [dot2] using h
        have hline_gt : C_hi < x 0 + T * x 1 := by
          have h := openRegion_strict_halfspace_ge (P_rhi.squares i') (u := vec2 1 T) (Or.inl one_ne_zero) (c := C_hi)
            (fun y hy => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; linarith only [(P_rhi.hIn i' hy).1]) hxi'
          simpa [dot2] using h
        have hline_le : x 0 + T * x 1 ≤ C_hi :=
          (P_mid.hIn i ((P_mid.squares i).openRegion_subset_closedRegion hxi)).2 hy_gt
        linarith only [hline_gt, hline_le])
  let P_bot := (axisGrid2D w Yj).1
  let P_all : RegionPacking (rightTrapezoid χ' cfg.z (w : ℝ)) :=
    P_bot.appendHalfspace P_up
      (fun x hx => by
        have h0 := hx 0 (Set.mem_univ 0); have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        have hY_le : (Yj : ℝ) ≤ χ' := (by exact_mod_cast hj.hY_le_H : (Yj : ℝ) ≤ (Nat.floor χ' : ℝ)).trans hH_le
        exact ⟨h0.1, h0.2, h1.1, by nlinarith only [h1.2, hY_le, h0.1, hz0]⟩)
      (fun x hx => ⟨hx.1, hx.2.1, (Nat.cast_nonneg Yj).trans hx.2.2.1, hx.2.2.2⟩)
      (u := vec2 0 1) (Or.inr one_ne_zero) (Yj : ℝ)
      (fun x hx => by
        have h1 := hx 1 (Set.mem_univ 1)
        simp only [Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
        simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact h1.2)
      (fun x hx => by simp only [dot2, vec2_0, vec2_1, zero_mul, one_mul, zero_add]; exact hx.2.2.1)
  refine ⟨P_all, ?_⟩
  -- Area accounting via `trapCutArea_partial_block_identity` + `trapCutArea_right_wall_identity` + `right_wall_piecewise_split_identity`
  have hcard : (P_all.card : ℝ) =
      (w : ℝ) * (Yj : ℝ) + (P_pre.card : ℝ) + (Mj : ℝ) * (P_term : ℝ) + (P_rlo.card : ℝ) + (P_rhi.card : ℝ) := by
    have hbot : (P_bot.card : ℝ) = (w : ℝ) * (Yj : ℝ) := by
      dsimp only [P_bot]; rw [(axisGrid2D w Yj).2]; push_cast; ring
    change ((P_bot.card + (((P_pre.card + P_blk.card) + P_rlo.card) + P_rhi.card) : ℕ) : ℝ) = _
    rw [hPblk_card]; push_cast; linarith only [hbot]
  have hB_id := trapCutArea_partial_block_identity (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1
    Yj Mj P_term J_s (χ := χ') (C := Cj)
  dsimp only at hB_id
  have hR_id := trapCutArea_right_wall_identity hT_pos.le hz0.le Yj H_R hYj_le_HR
    (χ := χ') (W := (w : ℝ)) (C := C_hi)
  dsimp only at hR_id
  have hR_split := right_wall_piecewise_split_identity (cfg.clampT_pos hV T) (cfg.clampT_le T) hz0 hz1
    Yj P_term J_s H_R hYJs_le_HR (W := (w : ℝ)) (s := sj)
  dsimp only at hR_split
  have hTca_Cj : trapCutArea χ' cfg.z Cj (cfg.clampT T) = trapCutArea χ' cfg.z Cj T :=
    congrArg (trapCutArea χ' cfg.z Cj) hTcj
  have hTca_Chi : trapCutArea χ' cfg.z (sj + (P_term : ℝ) * B.lam + cfg.clampT T * (Yj : ℝ)) (cfg.clampT T) =
      trapCutArea χ' cfg.z C_hi T := by
    have h1 : sj + (P_term : ℝ) * B.lam + cfg.clampT T * (Yj : ℝ) = C_hi := by
      dsimp only [C_hi]; nlinarith only [hTcj]
    rw [h1, hTcj]
  have hR_split' : rightTrapezoidArea ((w : ℝ) - (C_hi - T * (Yj : ℝ))) T ((H_R - Yj : ℕ) : ℝ) =
      rightTrapezoidArea ((w : ℝ) - (C_lo - B.T' * (Yj : ℝ))) B.T' (J_s : ℝ) +
      rightTrapezoidArea ((w : ℝ) - (C_hi - T * ((Yj + J_s : ℕ) : ℝ))) T ((H_R - (Yj + J_s) : ℕ) : ℝ) +
      ((J_s : ℝ) * B.c0 + (1 / 2 : ℝ) * B.κ * (J_s : ℝ) ^ 2 - (J_s : ℝ) * (P_term : ℝ) * (B.lam - 1)) := by
    rw [hLo_base_eq]
    have h1 : sj + (P_term : ℝ) * B.lam + cfg.clampT T * (Yj : ℝ) = C_hi := by
      dsimp only [C_hi]; nlinarith only [hTcj]
    have h2 : rightTrapezoidArea ((w : ℝ) - (C_hi - T * (Yj : ℝ))) T ((H_R - Yj : ℕ) : ℝ) =
        rightTrapezoidArea ((w : ℝ) - (sj + (P_term : ℝ) * B.lam + cfg.clampT T * (Yj : ℝ) - cfg.clampT T * (Yj : ℝ)))
          (cfg.clampT T) ((H_R - Yj : ℕ) : ℝ) := by
      rw [h1, show (w : ℝ) - (C_hi - cfg.clampT T * (Yj : ℝ)) = (w : ℝ) - (C_hi - T * (Yj : ℝ)) by nlinarith only [hTcj], hTcj]
    have h3 : rightTrapezoidArea ((w : ℝ) - (C_hi - T * ((Yj + J_s : ℕ) : ℝ))) T ((H_R - (Yj + J_s) : ℕ) : ℝ) =
        rightTrapezoidArea ((w : ℝ) - (sj + (P_term : ℝ) * B.lam + cfg.clampT T * (Yj : ℝ) - cfg.clampT T * ((Yj + J_s : ℕ) : ℝ)))
          (cfg.clampT T) ((H_R - (Yj + J_s) : ℕ) : ℝ) := by
      rw [h1, show (w : ℝ) - (C_hi - cfg.clampT T * ((Yj + J_s : ℕ) : ℝ)) =
        (w : ℝ) - (C_hi - T * ((Yj + J_s : ℕ) : ℝ)) by nlinarith only [hTcj], hTcj]
    rw [h2, h3]; exact hR_split
  have hB_id' : trapCutArea χ' cfg.z C_hi T - trapCutArea χ' cfg.z Cj T +
      ((J_s : ℝ) * B.c0 + (1 / 2 : ℝ) * B.κ * (J_s : ℝ) ^ 2 - (J_s : ℝ) * (P_term : ℝ) * (B.lam - 1)) =
      (P_term : ℝ) * B.lam * (Yj : ℝ) + (Mj : ℝ) * (P_term : ℝ) + (P_term : ℝ) * B.lam * (B.w + ηj) / B.d +
        (J_s : ℝ) * B.c0 + (B.κ / (2 * B.Z ^ 2)) * ((P_term : ℝ) - B.Z * (J_s : ℝ)) ^ 2 := by
    rw [← hTca_Chi, ← hTca_Cj]; exact hB_id
  -- Unconditional partial-block quadratic bound `≤ cfg.wTerm` (works for ALL `B.Z > 0`!)
  have hQuad_le : (B.κ / (2 * B.Z ^ 2)) * ((P_term : ℝ) - B.Z * (J_s : ℝ)) ^ 2 ≤ cfg.wTerm := by
    have hdiff_nn : 0 ≤ (P_term : ℝ) - B.Z * (J_s : ℝ) := by
      have := (le_div_iff₀ hZ_pos).mp hJs_le_div; linarith only [this]
    have hdiff_le : (P_term : ℝ) - B.Z * (J_s : ℝ) ≤ B.Z + 1 := by
      have := (div_lt_iff₀ hZ_pos).mp (Nat.lt_floor_add_one (((P_term : ℝ) - 1) / B.Z))
      linarith only [this]
    have hsq : ((P_term : ℝ) - B.Z * (J_s : ℝ)) ^ 2 ≤ (B.Z + 1) ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have hκZ : B.κ = (B.lam - 1) * B.Z := rfl
    have hκZ2 : B.κ / B.Z ^ 2 = cfg.z * B.lam ^ 2 / B.d := hid.2.2.2.2.2.2.2.2.2.symm
    have hexp : (B.κ / (2 * B.Z ^ 2)) * (B.Z + 1) ^ 2 =
        (1 / 2 : ℝ) * B.κ + (B.lam - 1) + (1 / 2 : ℝ) * (cfg.z * B.lam ^ 2 / B.d) := by
      have h1 : (B.κ / (2 * B.Z ^ 2)) * (B.Z + 1) ^ 2 =
          (1 / 2 : ℝ) * B.κ + B.κ / B.Z + (1 / 2 : ℝ) * (B.κ / B.Z ^ 2) := by
        have hZne : B.Z ≠ 0 := hZ_pos.ne'
        have h2Z2 : 2 * B.Z ^ 2 ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, div_eq_iff h2Z2]
        have ha : (B.κ / B.Z) * (2 * B.Z ^ 2) = 2 * B.κ * B.Z := by
          rw [div_mul_eq_mul_div, show B.κ * (2 * B.Z ^ 2) = (2 * B.κ * B.Z) * B.Z by ring,
            mul_div_cancel_right₀ _ hZne]
        have hb : (B.κ / B.Z ^ 2) * (2 * B.Z ^ 2) = 2 * B.κ := by
          rw [div_mul_eq_mul_div, show B.κ * (2 * B.Z ^ 2) = (2 * B.κ) * B.Z ^ 2 by ring,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 hZne)]
        linarith only [ha, hb, show B.κ * (B.Z + 1) ^ 2 = (1 / 2 : ℝ) * B.κ * (2 * B.Z ^ 2) + 2 * B.κ * B.Z + (1 / 2 : ℝ) * (2 * B.κ) by ring,
          show ((1 / 2 : ℝ) * B.κ + B.κ / B.Z + (1 / 2 : ℝ) * (B.κ / B.Z ^ 2)) * (2 * B.Z ^ 2) =
            (1 / 2 : ℝ) * B.κ * (2 * B.Z ^ 2) + (B.κ / B.Z) * (2 * B.Z ^ 2) + (1 / 2 : ℝ) * ((B.κ / B.Z ^ 2) * (2 * B.Z ^ 2)) by ring]
      have h2 : B.κ / B.Z = B.lam - 1 := by rw [hκZ, mul_div_cancel_right₀ _ hZ_pos.ne']
      rw [h1, hκZ2, h2]
    have hlam_bd : B.lam - 1 ≤ cfg.T0 ^ 2 / 2 := by
      have h1 : B.lam ≤ 1 + cfg.clampT T ^ 2 / 2 := hid.1.2.1
      have h2 := pow_le_pow_left₀ hT_pos.le hj.hT_hi 2
      have hsq : cfg.clampT T ^ 2 = T ^ 2 := congrArg (· ^ 2) hTcj
      linarith only [h1, h2, hsq]
    have hzlam_bd : cfg.z * B.lam ^ 2 / B.d ≤ cfg.z * cfg.lam0 ^ 2 := by
      have hsq_l : B.lam ^ 2 ≤ cfg.lam0 ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_le 2
      exact (div_le_self (by positivity) hd_ge).trans (mul_le_mul_of_nonneg_left hsq_l hz0.le)
    calc (B.κ / (2 * B.Z ^ 2)) * ((P_term : ℝ) - B.Z * (J_s : ℝ)) ^ 2
        ≤ (B.κ / (2 * B.Z ^ 2)) * (B.Z + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (1 / 2 : ℝ) * B.κ + (B.lam - 1) + (1 / 2 : ℝ) * (cfg.z * B.lam ^ 2 / B.d) := hexp
      _ ≤ cfg.wTerm := by unfold wTerm; linarith only [hκ_max, hlam_bd, hzlam_bd]
  -- Right roof cap bound
  let x_top : ℝ := C_hi - T * (H_R : ℝ)
  have hWx_nn : 0 ≤ (w : ℝ) - x_top := by
    have h1 : (w : ℝ) - x_top = ((w : ℝ) - (C_hi - T * ((Yj + J_s : ℕ) : ℝ))) + T * ((H_R - (Yj + J_s) : ℕ) : ℝ) := by
      dsimp only [x_top]; rw [Nat.cast_sub hYJs_le_HR]; ring
    rw [h1]; linarith only [hHi_base, hV.hχw_nn, mul_nonneg hT_pos.le (Nat.cast_nonneg (α := ℝ) (H_R - (Yj + J_s)))]
  have hWx_le : (w : ℝ) - x_top ≤ cfg.wRCap := by
    have h1 : (w : ℝ) - x_top = ((w : ℝ) - (sj + (P_term : ℝ) * B.lam)) + T * ((H_R - Yj : ℕ) : ℝ) := by
      dsimp only [x_top, C_hi]; rw [Nat.cast_sub hYj_le_HR]; ring
    have h2 : (P_term : ℝ) ≤ (P_term : ℝ) * B.lam := by nlinarith only [hlam_gt, hP1]
    have h3 : T * ((H_R - Yj : ℕ) : ℝ) ≤ cfg.T0 * cfg.hRMax :=
      (mul_le_mul_of_nonneg_left hHR_sub_le hT_pos.le).trans (mul_le_mul_of_nonneg_right hj.hT_hi (by unfold hRMax MKHi nmHi; have := hV.hnm_ge2; have := hV.basics.1.2.2.1; positivity))
    have hc0_T0 : B.c0 ≤ cfg.betaT * cfg.T0 :=
      hc0_le.trans (mul_le_mul_of_nonneg_left hj.hT_hi (by unfold betaT; linarith only [hT0, hrho_pos]))
    unfold wRCap; linarith only [h1, h2, h3, hLo_le, hc0_T0]
  have hR_cap : ((w : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top)) +
      T * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 / (2 * (1 + cfg.z * T)) ≤
      cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 := by
    have hres_eq : χ' - (H_R : ℝ) + cfg.z * x_top = B.d * (y_top_R - (H_R : ℝ)) := by
      have h1 : y_top_R * B.d = χ' + cfg.z * C_hi := div_mul_cancel₀ _ hd_pos.ne'
      dsimp only [x_top]; nlinarith only [h1, hd_eq]
    have hres_nn : 0 ≤ χ' - (H_R : ℝ) + cfg.z * x_top := by rw [hres_eq]; nlinarith only [hHR_le_ytop, hd_pos]
    have hres_le : χ' - (H_R : ℝ) + cfg.z * x_top ≤ B.d := by rw [hres_eq]; nlinarith only [hHR_gt_ytop, hd_pos]
    have ht1 : ((w : ℝ) - x_top) * ((χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top)) ≤
        cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) := by
      have hfeq : (χ' - (H_R : ℝ)) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) + x_top) =
          (χ' - (H_R : ℝ) + cfg.z * x_top) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) - x_top) := by ring
      rw [hfeq]
      have hfle : (χ' - (H_R : ℝ) + cfg.z * x_top) + (1 / 2 : ℝ) * cfg.z * ((w : ℝ) - x_top) ≤
          cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap := by nlinarith only [hres_le, hd_le, hWx_le, hz0]
      exact mul_le_mul hWx_le hfle (by positivity) (by linarith only [hWx_nn, hWx_le])
    have ht2 : T * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 / (2 * (1 + cfg.z * T)) ≤ cfg.T0 := by
      rw [← hd_eq, div_le_iff₀ (by positivity)]
      have hsq : (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 ≤ B.d ^ 2 := pow_le_pow_left₀ hres_nn hres_le 2
      have hd2 : B.d ^ 2 ≤ 2 * B.d := by nlinarith only [hd_pos, hd_le, hd0_le]
      have h1 : T * (χ' - (H_R : ℝ) + cfg.z * x_top) ^ 2 ≤ T * (2 * B.d) :=
        mul_le_mul_of_nonneg_left (hsq.trans hd2) hT_pos.le
      nlinarith only [h1, hj.hT_hi, hd_pos]
    linarith only [ht1, ht2]
  have hWall_sum : cfg.c_w * ((Yj + J_s - Yj : ℕ) : ℝ) + cfg.ov_w +
      (cfg.c_w * ((H_R - (Yj + J_s) : ℕ) : ℝ) + cfg.ov_w) ≤ cfg.c_w * cfg.hRMax + 2 * cfg.ov_w := by
    have hsum_nat : ((Yj + J_s - Yj : ℕ) : ℝ) + ((H_R - (Yj + J_s) : ℕ) : ℝ) = ((H_R - Yj : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel_left, Nat.cast_sub hYJs_le_HR, Nat.cast_sub hYj_le_HR, Nat.cast_add]; ring
    have h1 := mul_le_mul_of_nonneg_left hHR_sub_le hV.hcw_nn
    have h2 : cfg.c_w * ((Yj + J_s - Yj : ℕ) : ℝ) + cfg.c_w * ((H_R - (Yj + J_s) : ℕ) : ℝ) =
        cfg.c_w * ((H_R - Yj : ℕ) : ℝ) := by rw [← mul_add, hsum_nat]
    linarith only [h1, h2]
  have hPrlo' : rightTrapezoidArea ((w : ℝ) - (C_lo - B.T' * (Yj : ℝ))) B.T' (J_s : ℝ) - (P_rlo.card : ℝ) ≤
      cfg.c_w * ((Yj + J_s - Yj : ℕ) : ℝ) + cfg.ov_w := by
    simpa only [Nat.add_sub_cancel_left] using hPrlo
  have hbot_sum : (Yj : ℝ) * (Cj - (1 / 2 : ℝ) * T * (Yj : ℝ)) +
      (P_term : ℝ) * B.lam * (Yj : ℝ) +
      (Yj : ℝ) * ((w : ℝ) - C_hi + (1 / 2 : ℝ) * T * (Yj : ℝ)) = (w : ℝ) * (Yj : ℝ) := by
    dsimp only [C_hi]; rw [hsj_eq]; ring
  have hArea_tot : rightTrapezoidArea χ' cfg.z (w : ℝ) = trapCutArea χ' cfg.z (w : ℝ) 0 :=
    (trapCutArea_vertical χ' cfg.z (w : ℝ)).symm
  rw [hArea_tot, hcard]
  linarith only [hB_id', hR_id, hR_split', hbot_sum, hQuad_le, hR_cap, hWall_sum, hPrlo', hPrhi]

/-- Partial-slab packer for any integer width `w < Nat.ceil (s_K + χ_w)` at stopping index `K ≥ 2`,
simultaneously achieving both the fixed-slab bound `max wSlab wFix` and the width-conserved bound
`cPart * w + wFix`. -/
private theorem packPartialSlab_ode {cfg : OdeCfg} (hV : cfg.Valid) {χ' : ℝ} (hχ : cfg.chiNeed ≤ χ')
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    {K : ℕ} (hK_ge2 : 2 ≤ K) (hRun : ∀ m < K, cfg.Tlo < cfg.T_seq hV χ' m)
    (w : ℕ) (hw_lt : (w : ℝ) < cfg.s_seq hV χ' K + cfg.χ_w) :
    ∃ P : RegionPacking (rightTrapezoid χ' cfg.z (w : ℝ)),
      rightTrapezoidArea χ' cfg.z (w : ℝ) - (P.card : ℝ) ≤
        min (max cfg.wSlab cfg.wFix) (cfg.cPart * (w : ℝ) + cfg.wFix) := by
  rcases hV.basics with ⟨⟨hlam0_gt, _, hqLoC_pos, _⟩, ⟨hd0_ge, hd0_le, hTlo_pos, hTlo_lt⟩,
    ⟨hkap_pos, hrho_pos, hsMin_gt, hsMin_lt⟩, ⟨hTend_pos, hTend_lt, _, hz1⟩⟩
  have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
  have hlam0_pos : 0 < cfg.lam0 := by linarith only [hlam0_gt]
  have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
  have hsMin_pos : 0 < cfg.sMin := by linarith only [hsMin_gt]
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold wEtaT; nlinarith only [hT0, hd0_ge]
  have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
  have herr_nn : 0 ≤ cfg.errHi := by
    unfold errHi; have : 0 < cfg.d0 := by linarith only [hd0_ge]
    positivity
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold MKHi; positivity
  have hχ_nn : 0 ≤ χ' := by
    have h1 : 0 ≤ cfg.chiNeed := by unfold chiNeed; nlinarith only [hd0_ge, hMKHi_nn, hz0, hV.hχw_nn]
    linarith only [h1, hχ]
  have hPz_pos : 0 < cfg.PzLo := by
    have hPz_eq : cfg.PzLo / cfg.z = cfg.MZMin - 1 := by
      unfold PzLo PFracLo MZMin
      field_simp [hz0.ne', hlam0_pos.ne', (show cfg.nmLo ≠ 0 by linarith only [hV.hnmLo_pos])]
    have : 0 < cfg.PzLo / cfg.z := by linarith only [hPz_eq, hV.hMZ_ge]
    nlinarith only [this, hz0, div_mul_cancel₀ cfg.PzLo hz0.ne']
  have hcPart_ge_lin : cfg.lam0 * cfg.wEtaT * cfg.T0 +
      (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z ≤ cfg.cPart := by
    unfold cPart
    have h1 : 0 ≤ (1 / 2 : ℝ) * cfg.eRT ^ 2 * cfg.T0 ^ 2 / cfg.PzLo := by positivity
    have h2 : 0 ≤ (cfg.lam0 * cfg.wEtaT * cfg.T0 + cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.TendLo) +
        1 + 1 / (8 * cfg.TendLo)) * (cfg.z / cfg.PzLo) := by positivity
    have h3 : 0 ≤ (1 / 2 + cfg.T0) * (cfg.nmHi * cfg.T0 * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
        (cfg.errHi + cfg.z) * cfg.z / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + cfg.z / cfg.PzLo) := by positivity
    linarith only [h1, h2, h3]
  have hcPart_nn : 0 ≤ cfg.cPart := le_trans (by positivity) hcPart_ge_lin
  have hwTerm_nn : 0 ≤ cfg.wTerm := by unfold wTerm; positivity
  have hwBlk0_nn : 0 ≤ cfg.wBlk0 := by
    unfold wBlk0 M0Hi; positivity
  have hwBlk0Fix_ge_wTerm : cfg.wTerm ≤ cfg.wBlk0Fix := by
    unfold wBlk0Fix
    have h1 : 0 ≤ cfg.lam0 * cfg.wEtaT * cfg.T0 := by positivity
    have h2 : 0 ≤ cfg.betaT * cfg.lam0 * cfg.z / (cfg.qLoC * cfg.T0) := by positivity
    have h3 : 0 ≤ (cfg.eRT * cfg.T0) ^ 2 / (2 * cfg.z) := by positivity
    linarith only [h1, h2, h3]
  -- Case 1: small width `w ≤ wSmallThresh` via deterministic Bernoulli grid
  by_cases hw_small : (w : ℝ) ≤ cfg.wSmallThresh
  · rcases gridRightTrapezoid_pack_bernoulli χ' cfg.z w hχ_nn hz0 (by linarith only [hz1]) with ⟨P, hP⟩
    refine ⟨P, hP.trans ((min_le_left _ _).trans ?_)⟩
    have h1 : (1 + cfg.z / 2) * (w : ℝ) ≤ cfg.wFix := by
      unfold wFix
      exact (mul_le_mul_of_nonneg_left hw_small (by linarith only [hz0])).trans (le_max_right _ _)
    exact le_min (h1.trans (le_max_right _ _)) (by nlinarith only [h1, hcPart_nn, Nat.cast_nonneg (α := ℝ) w])
  -- Case 2: `wSmallThresh < w < s_K + χ_w`
  push Not at hw_small
  rcases cfg.packPrefix_ode hV hχ hO K hRun with ⟨hInvK, hStepK, h1_extraK, _, _⟩
  have h0_inv := hInvK 0 (by omega)
  have h1_inv := hInvK 1 (by omega)
  rcases h1_extraK (by omega) with ⟨hT1_lo, hM1_lo, hM1_hi⟩
  -- Left-wall height bounds for `m = 0` and `m = 1`
  have hr0_ge_H : (Nat.floor χ' : ℝ) - 1 ≤ cfg.r_seq hV χ' 0 := by
    rcases cfg.B_seq_bounds hV χ' h0_inv.hT_lo h0_inv.hT_hi with ⟨_, _, ⟨hd0_b, _, _, hw0_b⟩, _⟩
    have hT0eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
    have hTc0 := cfg.clampT_eq_self h0_inv.hT_lo h0_inv.hT_hi hV
    dsimp only [r_seq]; rw [le_div_iff₀ (by linarith only [hd0_b] : 0 < (cfg.B_seq hV χ' 0).d)]
    have hC0 : cfg.C_seq hV χ' 0 = cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1 := rfl
    have hd_eq : (cfg.B_seq hV χ' 0).d = 1 + cfg.z * cfg.T0 := by
      change 1 + cfg.z * cfg.clampT (cfg.T_seq hV χ' 0) = _; rw [hTc0, hT0eq]
    have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
    have hzw : 0 ≤ cfg.z * (cfg.χ_w + 1) := by nlinarith only [hz0, hV.hχw_nn]
    have hw0_le : (cfg.B_seq hV χ' 0).w ≤ cfg.T0 := by linarith only [hw0_b, hT0eq]
    rw [hC0, hd_eq]
    have hprod : cfg.z * (cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1) =
        cfg.z * cfg.T0 * (Nat.floor χ' : ℝ) + cfg.z * (cfg.χ_w + 1) := by ring
    have hmul : ((Nat.floor χ' : ℝ) - 1) * (1 + cfg.z * cfg.T0) =
        (Nat.floor χ' : ℝ) + cfg.z * cfg.T0 * (Nat.floor χ' : ℝ) - 1 - cfg.z * cfg.T0 := by ring
    have hzT_nn : 0 ≤ cfg.z * cfg.T0 := mul_nonneg hz0.le hT0.le
    linarith only [hprod, hmul, hH_le, hzw, hw0_le, hV.hT0_le, hzT_nn]
  have hNr0_lo : (1 / 2 : ℝ) ≤ (cfg.N_seq hV χ' 0 : ℝ) - cfg.r_seq hV χ' 0 := by
    have h := h0_inv.hNr_lo; simp only [↓reduceIte] at h; exact h
  have hH_sub_Y0 : ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) ≤ cfg.M0Hi + 2 := by
    rw [Nat.cast_sub h0_inv.hY_le_H]
    have hY0_cast : (cfg.Y_seq hV χ' 0 : ℝ) = (cfg.N_seq hV χ' 0 : ℝ) - (cfg.M_seq hV χ' 0 : ℝ) :=
      Nat.cast_sub h0_inv.hMN
    have hM0_le : (cfg.M_seq hV χ' 0 : ℝ) ≤ cfg.M0Hi := by
      have h := h0_inv.hM_le; simp only [↓reduceIte] at h; exact h
    linarith only [hY0_cast, hr0_ge_H, hNr0_lo, hM0_le]
  have hH_sub_Y1 : ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) ≤ cfg.M1Hi + 2 := by
    rw [Nat.cast_sub h1_inv.hY_le_H]
    have hY1_cast : (cfg.Y_seq hV χ' 1 : ℝ) = (cfg.N_seq hV χ' 1 : ℝ) - (cfg.M_seq hV χ' 1 : ℝ) :=
      Nat.cast_sub h1_inv.hMN
    have hN1_ge : (cfg.N_seq hV χ' 0 : ℝ) ≤ (cfg.N_seq hV χ' 1 : ℝ) := by
      have : cfg.N_seq hV χ' 0 ≤ cfg.N_seq hV χ' 1 := by change cfg.N_seq hV χ' 0 ≤ cfg.N_seq hV χ' 0 + cfg.nm; omega
      exact_mod_cast this
    linarith only [hY1_cast, hN1_ge, hr0_ge_H, hNr0_lo, hM1_hi]
  have hM0_le_M1 : cfg.M0Hi ≤ cfg.M1Hi := by
    unfold M0Hi M1Hi
    have hnm2 : (2 : ℝ) ≤ (cfg.nm : ℝ) := by exact_mod_cast hV.hnm_ge2
    have h32 : (3 / 2 : ℝ) ≤ cfg.nmHi := by unfold nmHi; linarith only [hnm2, hz0]
    have hT1_pos : 0 < cfg.T1Lo := lt_trans hTlo_pos hV.hT1_gt
    have hT1_le : cfg.T1Lo ≤ cfg.T0 := by unfold T1Lo; linarith only [hkap_pos]
    have hq1 : cfg.qLoC * cfg.T1Lo ^ 2 ≤ cfg.qLoC * cfg.T0 ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT1_pos.le hT1_le 2) hqLoC_pos.le
    linarith only [div_le_div₀ (by linarith only [h32]) h32 (by positivity) hq1]
  have hs0_le_w : cfg.s_seq hV χ' 0 + cfg.χ_w ≤ (w : ℝ) := by
    have hTc0 := cfg.clampT_eq_self h0_inv.hT_lo h0_inv.hT_hi hV
    have hs0_eq : cfg.s_seq hV χ' 0 = cfg.χ_w + 1 + cfg.T0 * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) := by
      have hC0 : cfg.C_seq hV χ' 0 = cfg.T0 * (Nat.floor χ' : ℝ) + cfg.χ_w + 1 := rfl
      have hT0eq : cfg.T_seq hV χ' 0 = cfg.T0 := rfl
      dsimp only [s_seq]; rw [hTc0, hT0eq, hC0, Nat.cast_sub h0_inv.hY_le_H]; ring
    have h1 : cfg.T0 * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) ≤ cfg.T0 * (cfg.M0Hi + 2) :=
      mul_le_mul_of_nonneg_left hH_sub_Y0 hT0.le
    unfold wSmallThresh at hw_small
    nlinarith only [hs0_eq, h1, hw_small, hbeta_pos, hT0]
  -- Locate the unique index `j < K` with `s_j + χ_w ≤ w < s_{j+1} + χ_w`
  classical
  let S := (Finset.range K).filter (fun m => cfg.s_seq hV χ' m + cfg.χ_w ≤ (w : ℝ))
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs0_le_w⟩
  let j : ℕ := S.max' ⟨0, h0_mem⟩
  have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hj_lt : j < K := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
  have hsj_le : cfg.s_seq hV χ' j + cfg.χ_w ≤ (w : ℝ) := (Finset.mem_filter.mp hj_mem).2
  have hw_lt_next : (w : ℝ) < cfg.s_seq hV χ' (j + 1) + cfg.χ_w := by
    by_cases hj1 : j + 1 < K
    · by_contra hge; push Not at hge
      have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hge⟩
      have hle : j + 1 ≤ j := Finset.le_max' S (j + 1) hmem
      omega
    · have heq : j + 1 = K := by omega
      rw [heq]; exact hw_lt
  -- Pack prefix `[0, j)`
  rcases cfg.packPrefix_ode hV hχ hO j (fun m hm => hRun m (by omega)) with ⟨hInvj, hStepj, _, P_pre, hP_pre⟩
  have hj_inv := hInvK j (by omega)
  have hsucc_inv := hInvK (j + 1) (by omega)
  have hstep_j := hStepK j hj_lt
  -- Common bounds on `P_pre` prefix sums (linear & telescoped)
  have hLWall_le : (if j = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
      else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) ≤
      cfg.c_w * (cfg.M1Hi + 2) + 2 * cfg.ov_w := by
    split_ifs
    · have h0le : ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) ≤ cfg.M1Hi + 2 := by
        linarith only [hH_sub_Y0, hM0_le_M1]
      have h1 := mul_le_mul_of_nonneg_left h0le hV.hcw_nn
      linarith only [h1, hV.hovw_nn]
    · have h1 := mul_le_mul_of_nonneg_left hH_sub_Y1 hV.hcw_nn
      linarith only [h1]
  have hSumP_le_sj : ∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ) ≤ cfg.s_seq hV χ' j := by
    have h1 : ∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ) ≤
        ∑ m ∈ Finset.range j, (cfg.s_seq hV χ' (m + 1) - cfg.s_seq hV χ' m) :=
      Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_range] at hm
        linarith only [(hStepK m (by omega)).2.2.2.1]
    rw [Finset.sum_range_sub (cfg.s_seq hV χ') j] at h1
    have hs0_nn : 0 ≤ cfg.s_seq hV χ' 0 := by linarith only [h0_inv.hs_ge, hV.hχw_nn]
    linarith only [h1, hs0_nn]
  have hPre_lin : (∑ m ∈ Finset.range j, cfg.blkDeficit hV χ' m) +
      (∑ m ∈ Finset.Ico 1 j,
        ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
          (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1))))) ≤
      cfg.cPart * (∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ)) +
        (if j = 0 then 0 else cfg.wBlk0Fix - cfg.wTerm) := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, Finset.range_zero, Finset.sum_empty,
        Finset.Ico_eq_empty (by omega : ¬ 1 < 0), add_zero, mul_zero, le_refl]
    · simp only [hj0, ↓reduceIte]
      have hsplit_d : ∑ m ∈ Finset.range j, cfg.blkDeficit hV χ' m =
          cfg.blkDeficit hV χ' 0 + ∑ m ∈ Finset.Ico 1 j, cfg.blkDeficit hV χ' m :=
        sum_range_eq_bot_add_Ico (cfg.blkDeficit hV χ') (by omega : 0 < j)
      have hsplit_p : ∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ) =
          (cfg.P_seq hV χ' 0 : ℝ) + ∑ m ∈ Finset.Ico 1 j, (cfg.P_seq hV χ' m : ℝ) :=
        sum_range_eq_bot_add_Ico (fun m => (cfg.P_seq hV χ' m : ℝ)) (by omega : 0 < j)
      rw [hsplit_d, hsplit_p, mul_add]
      have h0_part := cfg.blkDeficit_zero_le_part hV h0_inv
      have hrest_part : (∑ m ∈ Finset.Ico 1 j, cfg.blkDeficit hV χ' m) +
          (∑ m ∈ Finset.Ico 1 j,
            ((1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' m : ℝ) - (cfg.Y_seq hV χ' (m + 1) : ℝ)) +
              (1 + 1 / (8 * cfg.T_seq hV χ' (m + 1))))) ≤
          cfg.cPart * ∑ m ∈ Finset.Ico 1 j, (cfg.P_seq hV χ' m : ℝ) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        have hmi := hInvK m (by omega); have hm1 := hInvK (m + 1) (by omega); have hms := hStepK m (by omega)
        have hT_sub : cfg.T_seq hV χ' (m + 1) = cfg.T_seq hV χ' m - (cfg.B_seq hV χ' m).κ := by
          have hdef : (cfg.B_seq hV χ' m).T' = cfg.clampT (cfg.T_seq hV χ' m) - (cfg.B_seq hV χ' m).κ := rfl
          have hTc := cfg.clampT_eq_self hmi.hT_lo hmi.hT_hi hV
          change (cfg.B_seq hV χ' m).T' = _; linarith only [hdef, hTc]
        obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
        exact cfg.blkDeficit_le_part hV hm.1 hmi hm1 hms.2.1 hms.2.2.1 hT_sub hms.1 (hStepK k' (by omega)).2.2.2.2
      linarith only [h0_part, hrest_part]
  rcases cfg.ode_tele_sum_le hV (by omega : 1 ≤ K) (by omega : j ≤ K) hInvK hStepK hM1_lo
    with ⟨hTele_j, hSeam_j⟩
  rcases cfg.ode_tele_sum_le hV (by omega : 1 ≤ K) (by omega : j + 1 ≤ K) hInvK hStepK hM1_lo
    with ⟨hTele_j1, _⟩
  have hcI3_nn : 0 ≤ cfg.cI3 := by unfold cI3; positivity
  have hcI5_nn : 0 ≤ cfg.cI5 := by unfold cI5; positivity
  have hPre_tele : ∀ (J : ℕ), J ≤ j + 1 →
      ∑ m ∈ Finset.range J, cfg.blkDeficit hV χ' m ≤ cfg.wBlk0 + cfg.cI3 * cfg.I3 + cfg.cI5 * cfg.I5 := by
    intro J hJ
    have hI3 : ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 ≤ cfg.I3 := by
      have h := hTele_j1 3 (by norm_num)
      unfold I3; simpa only [show (3 : ℕ) - 1 = 2 by rfl, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using h
    have hI5 : ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 ≤ cfg.I5 := by
      have h := hTele_j1 5 (by norm_num)
      unfold I5; simpa only [show (5 : ℕ) - 1 = 4 by rfl, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num] using h
    have hI3_nn : 0 ≤ cfg.I3 := by
      unfold I3
      have h1 : 1 / cfg.T0 ^ 2 ≤ 1 / cfg.TendLo ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 2)
          (pow_le_pow_left₀ hTend_pos.le (by linarith only [hTend_lt, hTlo_lt]) 2)
      linarith only [h1]
    have hI5_nn : 0 ≤ cfg.I5 := by
      unfold I5
      have h1 : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
          (pow_le_pow_left₀ hTend_pos.le (by linarith only [hTend_lt, hTlo_lt]) 4)
      linarith only [h1]
    by_cases hJ0 : J = 0
    · subst hJ0; simp only [Finset.range_zero, Finset.sum_empty]
      nlinarith only [hwBlk0_nn, hcI3_nn, hI3_nn, hcI5_nn, hI5_nn]
    · have hsplit := sum_range_eq_bot_add_Ico (cfg.blkDeficit hV χ') (by omega : 0 < J)
      rw [hsplit]
      have h0_le := (cfg.blkDeficit_zero_le hV h0_inv).1
      have hsub : Finset.Ico 1 J ⊆ Finset.Ico 1 (j + 1) := Finset.Ico_subset_Ico_right hJ
      have hnn_p : ∀ p : ℕ, ∀ m ∈ Finset.Ico 1 (j + 1), 0 ≤ (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ p := by
        intro p m hm; rw [Finset.mem_Ico] at hm
        have hmi := hInvK m (by omega)
        have hTm_pos : 0 < cfg.T_seq hV χ' m := lt_of_lt_of_le hTend_pos hmi.hT_lo
        rcases cfg.B_seq_bounds hV χ' hmi.hT_lo hmi.hT_hi with ⟨_, _, _, ⟨_, hκ_lo, _, _, _, _, _, _⟩⟩
        have hκ_nn : 0 ≤ (cfg.B_seq hV χ' m).κ := le_trans (by positivity) hκ_lo
        exact div_nonneg hκ_nn (pow_pos hTm_pos p).le
      have hrest : ∑ m ∈ Finset.Ico 1 J, cfg.blkDeficit hV χ' m ≤
          cfg.cI3 * (∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
          cfg.cI5 * (∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
        have h1 : ∑ m ∈ Finset.Ico 1 J, cfg.blkDeficit hV χ' m ≤
            cfg.cI3 * (∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
            cfg.cI5 * (∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun m hm => by
            rw [Finset.mem_Ico] at hm
            exact (cfg.blkDeficit_le_tele hV hm.1 (hInvK m (by omega))).1
        have h3s : ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 ≤
            ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn_p 3 m hm)
        have h5s : ∑ m ∈ Finset.Ico 1 J, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 ≤
            ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn_p 5 m hm)
        have h3m := mul_le_mul_of_nonneg_left h3s hcI3_nn
        have h5m := mul_le_mul_of_nonneg_left h5s hcI5_nn
        linarith only [h1, h3m, h5m]
      have h3m := mul_le_mul_of_nonneg_left hI3 hcI3_nn
      have h5m := mul_le_mul_of_nonneg_left hI5 hcI5_nn
      linarith only [h0_le, hrest, h3m, h5m]
  -- Three subcases on `w ∈ [s_j + χ_w, s_{j+1} + χ_w)`
  set Bj := cfg.B_seq hV χ' j
  set Tj := cfg.T_seq hV χ' j
  have hTcj : cfg.clampT Tj = Tj := cfg.clampT_eq_self hj_inv.hT_lo hj_inv.hT_hi hV
  have hTj_pos : 0 < Tj := lt_of_lt_of_le hTend_pos hj_inv.hT_lo
  have hBj_bds :
      (1 < Bj.lam ∧ Bj.lam ≤ cfg.lam0) ∧
      (cfg.qLoC * Tj ^ 2 ≤ Bj.q ∧ Bj.q ≤ (1 / 2 : ℝ) * Tj ^ 2 ∧ 0 < Bj.q) ∧
      (1 ≤ Bj.d ∧ Bj.d ≤ cfg.d0 ∧ 0 ≤ Bj.w ∧ Bj.w ≤ Tj) ∧
      (0 < Bj.Z ∧ cfg.qLoC ^ 2 * Tj ^ 4 / cfg.z ≤ Bj.κ ∧ Bj.κ ≤ (1 / 4 : ℝ) * Tj ^ 4 * cfg.d0 / cfg.z ∧
        Bj.κ ≤ cfg.kap0Max ∧ Bj.κ ≤ cfg.rhoMax * Tj ∧ cfg.sMin * Tj ≤ Bj.T' ∧
        Bj.c0 ≤ cfg.betaT * Tj ∧ 0 < Bj.c0) :=
    cfg.B_seq_bounds hV χ' hj_inv.hT_lo hj_inv.hT_hi
  rcases hBj_bds with
    ⟨⟨hlamj_gt, hlamj_le⟩, ⟨hqj_lo, hqj_hi, hqj_pos⟩, ⟨hdj_ge, _, hwj_nn, _⟩,
     ⟨hZj_pos, _, _, _, _, _, hc0j_le, hc0j_pos⟩⟩
  have hYj_le_rj : (cfg.Y_seq hV χ' j : ℝ) ≤ cfg.r_seq hV χ' j := by
    have hYj_cast : (cfg.Y_seq hV χ' j : ℝ) = (cfg.N_seq hV χ' j : ℝ) - (cfg.M_seq hV χ' j : ℝ) :=
      Nat.cast_sub hj_inv.hMN
    have hNr_nn : 0 ≤ (cfg.N_seq hV χ' j : ℝ) - cfg.r_seq hV χ' j := by
      have h := hj_inv.hNr_lo; split_ifs at h <;> linarith only [h, hV.hnmLo_pos]
    have hT2 : Tj ^ 2 ≤ 1 / 16 := by nlinarith only [hTj_pos, hj_inv.hT_hi, hV.hT0_le]
    have hq_le1 : Bj.q ≤ 1 := by linarith only [hqj_hi, hT2]
    have hMj_ge : ((cfg.N_seq hV χ' j : ℝ) - cfg.r_seq hV χ' j) / Bj.q ≤ (cfg.M_seq hV χ' j : ℝ) := Nat.le_ceil _
    have h1 : (cfg.N_seq hV χ' j : ℝ) - cfg.r_seq hV χ' j ≤ (cfg.M_seq hV χ' j : ℝ) :=
      (le_div_self hNr_nn hqj_pos hq_le1).trans hMj_ge
    linarith only [hYj_cast, h1]
  have hhR_nn : 0 ≤ cfg.hRMax := by unfold hRMax; linarith only [hMKHi_nn]
  -- Subcase 1: `w < s_j + 1 + Bj.c0 + χ_w` (straight right wall at step `j`)
  by_cases hSub1 : (w : ℝ) < cfg.s_seq hV χ' j + 1 + Bj.c0 + cfg.χ_w
  · have hBase_ge : cfg.χ_w ≤ (w : ℝ) - (cfg.C_seq hV χ' j - Tj * (cfg.Y_seq hV χ' j : ℝ)) := by
      have hsj : cfg.s_seq hV χ' j = cfg.C_seq hV χ' j - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
        change cfg.C_seq hV χ' j - cfg.clampT Tj * (cfg.Y_seq hV χ' j : ℝ) = _; rw [hTcj]
      linarith only [hsj_le, hsj]
    have hCap_le : (w : ℝ) - cfg.s_seq hV χ' j + Tj * cfg.hRMax ≤ cfg.wRCap := by
      unfold wRCap
      have hc0_T0 : Bj.c0 ≤ cfg.betaT * cfg.T0 := hc0j_le.trans (mul_le_mul_of_nonneg_left hj_inv.hT_hi hbeta_pos.le)
      have hTmul : Tj * cfg.hRMax ≤ cfg.T0 * cfg.hRMax := mul_le_mul_of_nonneg_right hj_inv.hT_hi hhR_nn
      linarith only [hSub1, hc0_T0, hTmul]
    rcases cfg.closeRightWall_straight_ode hV hO hj_inv hχ_nn le_rfl hj_inv.hY_le_H hYj_le_rj
      (cfg.C_sub_TH_mono hV hInvj) hBase_ge hCap_le P_pre with ⟨P_all, hPall⟩
    refine ⟨P_all, hPall.trans (le_min ?_ ?_)⟩
    · have hBlk := hPre_tele j (by omega)
      have hWall : (if j = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
          else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) +
          cfg.c_w * cfg.hRMax + cfg.ov_w ≤ cfg.wWall := by
        unfold wWall; linarith only [hLWall_le, hV.hovw_nn]
      have hslab : (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) -
          (P_pre.card : ℝ)) + cfg.c_w * cfg.hRMax + cfg.ov_w +
          cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 ≤ cfg.wSlab := by
        unfold wSlab wCap; linarith only [hP_pre, hWall, hBlk, hSeam_j, hwTerm_nn]
      exact hslab.trans (le_max_left _ _)
    · have hWall : (if j = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
          else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) +
          cfg.c_w * cfg.hRMax + cfg.ov_w ≤ cfg.wWall := by
        unfold wWall; linarith only [hLWall_le, hV.hovw_nn]
      have hfix_if : (if j = 0 then (0 : ℝ) else cfg.wBlk0Fix - cfg.wTerm) ≤ cfg.wBlk0Fix := by
        split_ifs <;> linarith only [hwBlk0Fix_ge_wTerm, hwTerm_nn]
      have hP_le_w : cfg.cPart * (∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ)) ≤ cfg.cPart * (w : ℝ) :=
        mul_le_mul_of_nonneg_left (hSumP_le_sj.trans (by linarith only [hsj_le, hV.hχw_nn])) hcPart_nn
      have hbf : cfg.wBlk0Fix + cfg.wWall + cfg.wCap ≤ cfg.wFix := le_max_left _ _
      unfold wCap at hbf
      linarith only [hP_pre, hWall, hPre_lin, hfix_if, hP_le_w, hbf]
  push Not at hSub1
  -- Subcase 2: `s_j + P_j + Bj.c0 + χ_w ≤ w` (full block `j`, then straight right wall at `j + 1` with `Y_bot := Y_j`)
  by_cases hSub2 : cfg.s_seq hV χ' j + (cfg.P_seq hV χ' j : ℝ) + Bj.c0 + cfg.χ_w ≤ (w : ℝ)
  · have hP_le_MZ : (cfg.P_seq hV χ' j : ℝ) ≤ (cfg.M_seq hV χ' j : ℝ) * Bj.Z :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hZj_pos.le)
    rcases bentCutBlock_pack (cfg.clampT_pos hV Tj) (cfg.clampT_le Tj) hz0 hz1
      (cfg.Y_seq hV χ' j) (cfg.M_seq hV χ' j) (cfg.P_seq hV χ' j)
      hj_inv.hM_ge1 hj_inv.hP_ge1 hP_le_MZ hj_inv.hη_nn with ⟨P_blk, hPblk_card⟩
    have hTsucc_eq : cfg.T_seq hV χ' (j + 1) = Bj.T' := rfl
    have hCsucc_eq : cfg.C_seq hV χ' (j + 1) = cfg.s_seq hV χ' j + (cfg.P_seq hV χ' j : ℝ) +
        Bj.c0 + Bj.T' * (cfg.Y_seq hV χ' j : ℝ) := rfl
    have hH_le : (Nat.floor χ' : ℝ) ≤ χ' := Nat.floor_le hχ_nn
    have hH_gt : χ' - 1 < (Nat.floor χ' : ℝ) := by linarith only [Nat.lt_floor_add_one χ']
    have hC_pos_j := cfg.C_sub_TH_mono hV hInvj
    let Ω_pb : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 + cfg.T_seq hV χ' (j + 1) * x 1 ≤ cfg.C_seq hV χ' (j + 1) ∧
        (cfg.Y_seq hV χ' j : ℝ) ≤ x 1 ∧ x 1 ≤ χ' + cfg.z * x 0}
    let P_pb : RegionPacking Ω_pb :=
      P_pre.appendHalfspace P_blk
        (fun x hx => by
          refine ⟨hx.1, ?_, hx.2.2.1, hx.2.2.2⟩
          have hT'def : Bj.T' = cfg.clampT Tj - Bj.κ := rfl
          have hκ_nn : 0 ≤ Bj.κ := by
            have hid := (bentCutParams_identities (cfg.clampT_pos hV Tj) (cfg.clampT_le Tj) hz0 hz1).2.2.2.2.2.1
            change Bj.κ = Bj.q ^ 2 * Bj.d / cfg.z at hid; rw [hid]
            exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hdj_ge])) hz0.le
          have hsj_def : cfg.s_seq hV χ' j = cfg.C_seq hV χ' j - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
            change cfg.C_seq hV χ' j - cfg.clampT Tj * (cfg.Y_seq hV χ' j : ℝ) = _; rw [hTcj]
          have h1 : x 0 + cfg.T_seq hV χ' (j + 1) * x 1 = (x 0 + Tj * x 1) - Bj.κ * x 1 := by
            have hT't : Bj.T' = Tj - Bj.κ := by linarith only [hT'def, hTcj]
            have := congrArg (· * x 1) hT't
            rw [hTsucc_eq]; linarith only [this]
          have h2 : cfg.C_seq hV χ' (j + 1) = cfg.C_seq hV χ' j - Bj.κ * (cfg.Y_seq hV χ' j : ℝ) +
              (cfg.P_seq hV χ' j : ℝ) + Bj.c0 := by
            have hT't : Bj.T' = Tj - Bj.κ := by linarith only [hT'def, hTcj]
            have := congrArg (· * (cfg.Y_seq hV χ' j : ℝ)) hT't
            rw [hCsucc_eq]; linarith only [this, hsj_def]
          have hκy : Bj.κ * (cfg.Y_seq hV χ' j : ℝ) ≤ Bj.κ * x 1 := mul_le_mul_of_nonneg_left hx.2.2.1 hκ_nn
          have hc0p : 0 < Bj.c0 := hc0j_pos
          linarith only [h1, h2, hx.2.1, hκy, hc0p, Nat.cast_nonneg (α := ℝ) (cfg.P_seq hV χ' j)])
        (fun x hx => by
          have hsj_def : cfg.s_seq hV χ' j = cfg.C_seq hV χ' j - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
            change cfg.C_seq hV χ' j - cfg.clampT Tj * (cfg.Y_seq hV χ' j : ℝ) = _; rw [hTcj]
          have hx0_ge : 0 ≤ x 0 := by
            by_contra hneg; push Not at hneg
            have hx1_le : x 1 ≤ χ' := by nlinarith only [hx.2.1, hz0, hneg]
            have h := hx.2.2.1
            have hdist : cfg.clampT Tj * (x 1 - (cfg.Y_seq hV χ' j : ℝ)) = Tj * x 1 - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
              rw [hTcj]; ring
            have hx_line : cfg.C_seq hV χ' j ≤ x 0 + Tj * x 1 := by linarith only [h, hdist, hsj_def]
            have hTx : Tj * x 1 ≤ Tj * ((Nat.floor χ' : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [hx1_le, hH_gt]) hTj_pos.le
            linarith only [hC_pos_j, hx_line, hTx, hneg]
          refine ⟨hx0_ge, ?_, hx.1, hx.2.1⟩
          have h : x 0 + Bj.T' * (x 1 - (cfg.Y_seq hV χ' j : ℝ)) ≤
              cfg.s_seq hV χ' j + (cfg.P_seq hV χ' j : ℝ) + Bj.c0 := hx.2.2.2.1
          have hexp : Bj.T' * (x 1 - (cfg.Y_seq hV χ' j : ℝ)) = Bj.T' * x 1 - Bj.T' * (cfg.Y_seq hV χ' j : ℝ) := by ring
          rw [hTsucc_eq, hCsucc_eq]; linarith only [h, hexp])
        (u := vec2 1 Tj) (Or.inl one_ne_zero) (cfg.C_seq hV χ' j)
        (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]; exact hx.2.1)
        (fun x hx => by
          simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul]
          have hsj_def : cfg.s_seq hV χ' j = cfg.C_seq hV χ' j - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
            change cfg.C_seq hV χ' j - cfg.clampT Tj * (cfg.Y_seq hV χ' j : ℝ) = _; rw [hTcj]
          have h := hx.2.2.1
          have hdist : cfg.clampT Tj * (x 1 - (cfg.Y_seq hV χ' j : ℝ)) = Tj * x 1 - Tj * (cfg.Y_seq hV χ' j : ℝ) := by
            rw [hTcj]; ring
          change cfg.C_seq hV χ' j ≤ x 0 + Tj * x 1; linarith only [h, hdist, hsj_def])
    have hPpb_card : (P_pb.card : ℝ) = (P_pre.card : ℝ) + (cfg.M_seq hV χ' j : ℝ) * (cfg.P_seq hV χ' j : ℝ) := by
      change ((P_pre.card + P_blk.card : ℕ) : ℝ) = _; rw [hPblk_card]; push_cast; ring
    have hFull_sub : trapCutArea χ' cfg.z (cfg.C_seq hV χ' (j + 1)) (cfg.T_seq hV χ' (j + 1)) -
        trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
        (cfg.Y_seq hV χ' j : ℝ) * ((cfg.C_seq hV χ' (j + 1) - cfg.C_seq hV χ' j) -
          (1 / 2 : ℝ) * (cfg.T_seq hV χ' (j + 1) - Tj) * (cfg.Y_seq hV χ' j : ℝ)) -
        (cfg.M_seq hV χ' j : ℝ) * (cfg.P_seq hV χ' j : ℝ) = cfg.blkDeficit hV χ' j := by
      have hFull_id := trapCutArea_full_block_identity_general (cfg.clampT_pos hV Tj) (cfg.clampT_le Tj)
        hz0 hz1 (cfg.Y_seq hV χ' j) (cfg.M_seq hV χ' j) (cfg.P_seq hV χ' j) (χ := χ') (C := cfg.C_seq hV χ' j)
      dsimp only at hFull_id
      have hDef_id := (bentCutBlock_full_area_deficit_id (cfg.clampT_pos hV Tj) (cfg.clampT_le Tj)
        hz0 hz1 (cfg.M_seq hV χ' j) (cfg.P_seq hV χ' j) (η := cfg.η_seq hV χ' j)).2
      have hTca_eq : trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) (cfg.clampT Tj) =
          trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj := congrArg (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j)) hTcj
      have hTdiff_eq : Bj.T' - cfg.clampT Tj = cfg.T_seq hV χ' (j + 1) - Tj := by linarith only [hTsucc_eq, hTcj]
      have h1 : trapCutArea χ' cfg.z (cfg.C_seq hV χ' (j + 1)) (cfg.T_seq hV χ' (j + 1)) -
          trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
          (cfg.Y_seq hV χ' j : ℝ) * ((cfg.C_seq hV χ' (j + 1) - cfg.C_seq hV χ' j) -
            (1 / 2 : ℝ) * (cfg.T_seq hV χ' (j + 1) - Tj) * (cfg.Y_seq hV χ' j : ℝ)) =
          (cfg.M_seq hV χ' j : ℝ) * ((cfg.P_seq hV χ' j : ℝ) + Bj.c0) +
            (1 / 2 : ℝ) * Bj.κ * (cfg.M_seq hV χ' j : ℝ) ^ 2 -
            ((cfg.M_seq hV χ' j : ℝ) * Bj.q * Bj.d - Bj.w - cfg.η_seq hV χ' j) ^ 2 / (2 * cfg.z * Bj.d) +
            (cfg.z * ((cfg.P_seq hV χ' j : ℝ) - (cfg.M_seq hV χ' j : ℝ) * Bj.Z) + Bj.w + cfg.η_seq hV χ' j +
              cfg.z * Bj.c0) ^ 2 / (2 * cfg.z * Bj.d') := by
        rw [← hTca_eq, ← hTdiff_eq]; exact hFull_id
      have h2 : (cfg.M_seq hV χ' j : ℝ) * ((cfg.P_seq hV χ' j : ℝ) + Bj.c0) +
            (1 / 2 : ℝ) * Bj.κ * (cfg.M_seq hV χ' j : ℝ) ^ 2 -
            ((cfg.M_seq hV χ' j : ℝ) * Bj.q * Bj.d - Bj.w - cfg.η_seq hV χ' j) ^ 2 / (2 * cfg.z * Bj.d) +
            (cfg.z * ((cfg.P_seq hV χ' j : ℝ) - (cfg.M_seq hV χ' j : ℝ) * Bj.Z) + Bj.w + cfg.η_seq hV χ' j +
              cfg.z * Bj.c0) ^ 2 / (2 * cfg.z * Bj.d') -
            (cfg.M_seq hV χ' j : ℝ) * (cfg.P_seq hV χ' j : ℝ) = cfg.blkDeficit hV χ' j := hDef_id
      linarith only [h1, h2]
    have hYj_le_rsucc : (cfg.Y_seq hV χ' j : ℝ) ≤ cfg.r_seq hV χ' (j + 1) := by
      have hYj_cast : (cfg.Y_seq hV χ' j : ℝ) = (cfg.N_seq hV χ' j : ℝ) - (cfg.M_seq hV χ' j : ℝ) :=
        Nat.cast_sub hj_inv.hMN
      have hNsucc : (cfg.N_seq hV χ' (j + 1) : ℝ) = (cfg.N_seq hV χ' j : ℝ) + (cfg.nm : ℝ) := by
        change ((cfg.N_seq hV χ' j + cfg.nm : ℕ) : ℝ) = _; push_cast; rfl
      have hNr'_hi : (cfg.N_seq hV χ' (j + 1) : ℝ) - cfg.r_seq hV χ' (j + 1) ≤ cfg.nmHi := by
        have h := hsucc_inv.hNr_hi; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h; exact h
      have hMj1 : (1 : ℝ) ≤ (cfg.M_seq hV χ' j : ℝ) := by exact_mod_cast hj_inv.hM_ge1
      unfold nmHi at hNr'_hi; linarith only [hYj_cast, hNsucc, hNr'_hi, hMj1, hz1]
    have hBase_ge : cfg.χ_w ≤ (w : ℝ) - (cfg.C_seq hV χ' (j + 1) - cfg.T_seq hV χ' (j + 1) * (cfg.Y_seq hV χ' j : ℝ)) := by
      have h1 : cfg.C_seq hV χ' (j + 1) - cfg.T_seq hV χ' (j + 1) * (cfg.Y_seq hV χ' j : ℝ) =
          cfg.s_seq hV χ' j + (cfg.P_seq hV χ' j : ℝ) + Bj.c0 := by rw [hCsucc_eq, hTsucc_eq]; ring
      linarith only [hSub2, h1]
    have hCap_le : (w : ℝ) - cfg.s_seq hV χ' (j + 1) + cfg.T_seq hV χ' (j + 1) * cfg.hRMax ≤ cfg.wRCap := by
      unfold wRCap
      have hTmul : cfg.T_seq hV χ' (j + 1) * cfg.hRMax ≤ cfg.T0 * cfg.hRMax :=
        mul_le_mul_of_nonneg_right hsucc_inv.hT_hi hhR_nn
      nlinarith only [hw_lt_next, hTmul, hbeta_pos, hT0]
    rcases cfg.closeRightWall_straight_ode hV hO hsucc_inv hχ_nn hstep_j.1 hj_inv.hY_le_H hYj_le_rsucc
      (cfg.C_sub_TH_mono hV (fun m hm => hInvK m (by omega))) hBase_ge hCap_le P_pb with ⟨P_all, hPall⟩
    have hDef_pb : trapCutArea χ' cfg.z (cfg.C_seq hV χ' (j + 1)) (cfg.T_seq hV χ' (j + 1)) -
        (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' (j + 1) - (1 / 2 : ℝ) * cfg.T_seq hV χ' (j + 1) * (cfg.Y_seq hV χ' j : ℝ)) -
        (P_pb.card : ℝ) =
        (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) -
          (P_pre.card : ℝ)) + cfg.blkDeficit hV χ' j := by
      rw [hPpb_card]
      have halg : (cfg.Y_seq hV χ' j : ℝ) * ((cfg.C_seq hV χ' (j + 1) - cfg.C_seq hV χ' j) -
            (1 / 2 : ℝ) * (cfg.T_seq hV χ' (j + 1) - Tj) * (cfg.Y_seq hV χ' j : ℝ)) =
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' (j + 1) - (1 / 2 : ℝ) * cfg.T_seq hV χ' (j + 1) * (cfg.Y_seq hV χ' j : ℝ)) -
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) := by ring
      linarith only [hFull_sub, halg]
    rw [hDef_pb] at hPall
    have hWall : (if j = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
        else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) +
        cfg.c_w * cfg.hRMax + cfg.ov_w ≤ cfg.wWall := by
      unfold wWall; linarith only [hLWall_le, hV.hovw_nn]
    refine ⟨P_all, hPall.trans (le_min ?_ ?_)⟩
    · have hBlk := hPre_tele (j + 1) le_rfl
      rw [Finset.sum_range_succ] at hBlk
      have hslab : (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
          (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) -
          (P_pre.card : ℝ)) + cfg.blkDeficit hV χ' j + cfg.c_w * cfg.hRMax + cfg.ov_w +
          cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 ≤ cfg.wSlab := by
        unfold wSlab wCap; linarith only [hP_pre, hWall, hBlk, hSeam_j, hwTerm_nn]
      exact hslab.trans (le_max_left _ _)
    · have hBlkj_lin : cfg.blkDeficit hV χ' j + (if j = 0 then 0 else cfg.wBlk0Fix - cfg.wTerm) ≤
          cfg.cPart * (cfg.P_seq hV χ' j : ℝ) + cfg.wBlk0Fix := by
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte, add_zero]
          have h0p := cfg.blkDeficit_zero_le_part hV h0_inv
          linarith only [h0p, hwTerm_nn]
        · simp only [hj0, ↓reduceIte]
          have hT_sub : cfg.T_seq hV χ' (j + 1) = Tj - Bj.κ := by
            have hdef : Bj.T' = cfg.clampT Tj - Bj.κ := rfl
            change Bj.T' = _; linarith only [hdef, hTcj]
          obtain ⟨k', hk'⟩ : ∃ k', j = k' + 1 := ⟨j - 1, by omega⟩
          have hPj_ge : cfg.PzLo / cfg.z ≤ (cfg.P_seq hV χ' j : ℝ) := by
            rw [hk']; exact (hStepK k' (by omega)).2.2.2.2
          have hjp := cfg.blkDeficit_le_part hV (by omega : 1 ≤ j) hj_inv hsucc_inv
            hstep_j.2.1 hstep_j.2.2.1 hT_sub hstep_j.1 hPj_ge
          have hseam_nn : 0 ≤ (1 / 2 + cfg.T0) * ((cfg.Y_seq hV χ' j : ℝ) - (cfg.Y_seq hV χ' (j + 1) : ℝ)) +
              (1 + 1 / (8 * cfg.T_seq hV χ' (j + 1))) := by
            have hYd : (cfg.Y_seq hV χ' (j + 1) : ℝ) ≤ (cfg.Y_seq hV χ' j : ℝ) := by exact_mod_cast hstep_j.1
            have hTn_pos : 0 < cfg.T_seq hV χ' (j + 1) := lt_of_lt_of_le hTend_pos hsucc_inv.hT_lo
            have h18 : 0 ≤ 1 / (8 * cfg.T_seq hV χ' (j + 1)) := by positivity
            nlinarith only [hT0, hYd, h18]
          linarith only [hjp, hseam_nn, hwTerm_nn]
      have hP_le_w : cfg.cPart * ((∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ)) + (cfg.P_seq hV χ' j : ℝ)) ≤
          cfg.cPart * (w : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hcPart_nn
        have hc0p : 0 < Bj.c0 := hc0j_pos
        linarith only [hSumP_le_sj, hSub2, hc0p, hV.hχw_nn]
      have hbf : cfg.wBlk0Fix + cfg.wWall + cfg.wCap ≤ cfg.wFix := le_max_left _ _
      unfold wCap at hbf
      linarith only [hP_pre, hWall, hPre_lin, hBlkj_lin, hP_le_w, hbf]
  -- Subcase 3: `s_j + 1 + Bj.c0 + χ_w ≤ w < s_j + P_j + Bj.c0 + χ_w` (partial bent-cut block at step `j`)
  push Not at hSub2
  let P_term : ℕ := Nat.floor ((w : ℝ) - (cfg.s_seq hV χ' j + Bj.c0 + cfg.χ_w))
  have hP_ge1 : 1 ≤ P_term := Nat.le_floor (by push_cast; linarith only [hSub1])
  have hP_le_real : (P_term : ℝ) ≤ (w : ℝ) - (cfg.s_seq hV χ' j + Bj.c0 + cfg.χ_w) :=
    Nat.floor_le (by linarith only [hSub1])
  have hP_gt_real : (w : ℝ) - (cfg.s_seq hV χ' j + Bj.c0 + cfg.χ_w) - 1 < (P_term : ℝ) := by
    dsimp only [P_term]; linarith only [Nat.lt_floor_add_one ((w : ℝ) - (cfg.s_seq hV χ' j + Bj.c0 + cfg.χ_w))]
  have hP_le : P_term ≤ cfg.P_seq hV χ' j := by
    have hlt : (P_term : ℝ) < (cfg.P_seq hV χ' j : ℝ) := by linarith only [hP_le_real, hSub2]
    exact le_of_lt (by exact_mod_cast hlt)
  have hLo_ge : cfg.χ_w ≤ (w : ℝ) - (cfg.s_seq hV χ' j + (P_term : ℝ) + Bj.c0) := by linarith only [hP_le_real]
  have hLo_le : (w : ℝ) - (cfg.s_seq hV χ' j + (P_term : ℝ) + Bj.c0) ≤ cfg.χ_w + 2 := by linarith only [hP_gt_real]
  rcases cfg.closeRightWall_partial_ode hV hO hj_inv hsucc_inv hχ_nn hP_ge1 hP_le
    (cfg.C_sub_TH_mono hV hInvj) hLo_ge hLo_le P_pre with ⟨P_all, hPall⟩
  set J_s : ℕ := Nat.floor (((P_term : ℝ) - 1) / Bj.Z)
  have hPall' : rightTrapezoidArea χ' cfg.z (w : ℝ) - (P_all.card : ℝ) ≤
      (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
        (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) -
        (P_pre.card : ℝ)) +
      ((P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0 + cfg.wTerm) +
      cfg.c_w * cfg.hRMax + 2 * cfg.ov_w +
      cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 := hPall
  have hP1R : (1 : ℝ) ≤ (P_term : ℝ) := by exact_mod_cast hP_ge1
  have hJs_le_div : (J_s : ℝ) ≤ ((P_term : ℝ) - 1) / Bj.Z :=
    Nat.floor_le (div_nonneg (by linarith only [hP1R]) hZj_pos.le)
  have hJs_le_PZ : (J_s : ℝ) ≤ (P_term : ℝ) / Bj.Z :=
    hJs_le_div.trans (div_le_div_of_nonneg_right (by linarith only []) hZj_pos.le)
  have hWall : (if j = 0 then cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 0 : ℕ) : ℝ) + cfg.ov_w
      else cfg.c_w * ((Nat.floor χ' - cfg.Y_seq hV χ' 1 : ℕ) : ℝ) + 2 * cfg.ov_w) +
      cfg.c_w * cfg.hRMax + 2 * cfg.ov_w ≤ cfg.wWall := by
    unfold wWall; linarith only [hLWall_le]
  have hwη_j : Bj.w + cfg.η_seq hV χ' j ≤ Tj * cfg.wEtaT := (cfg.blkDeficit_wEta_eR hV hj_inv).1
  refine ⟨P_all, hPall'.trans (le_min ?_ ?_)⟩
  · -- Fixed-slab bound `≤ max wSlab wFix`
    have hP_le_MZ : (P_term : ℝ) ≤ (cfg.M_seq hV χ' j : ℝ) * Bj.Z := by
      have h1 : (P_term : ℝ) ≤ (cfg.P_seq hV χ' j : ℝ) := by exact_mod_cast hP_le
      exact h1.trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hZj_pos.le))
    have hJs_le_Mj : (J_s : ℝ) ≤ (cfg.M_seq hV χ' j : ℝ) := hJs_le_PZ.trans ((div_le_iff₀ hZj_pos).mpr hP_le_MZ)
    have hPlam_le : (P_term : ℝ) * Bj.lam / Bj.d ≤ (cfg.M_seq hV χ' j : ℝ) * Bj.q / cfg.z := by
      have hZ_def : Bj.Z = Bj.q * Bj.d / (cfg.z * Bj.lam) := rfl
      have hlam_pos : 0 < Bj.lam := by linarith only [hlamj_gt]
      have hd_pos : 0 < Bj.d := by linarith only [hdj_ge]
      have h1 : (P_term : ℝ) * Bj.lam / Bj.d ≤ ((cfg.M_seq hV χ' j : ℝ) * Bj.Z) * Bj.lam / Bj.d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP_le_MZ hlam_pos.le) hd_pos.le
      refine h1.trans_eq ?_
      rw [hZ_def]; field_simp [hz0.ne', hlam_pos.ne', hd_pos.ne']
    have hPart_le_lin : (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0 ≤
        (cfg.M_seq hV χ' j : ℝ) * Bj.c0 + ((cfg.M_seq hV χ' j : ℝ) * Bj.q / cfg.z) * (Bj.w + cfg.η_seq hV χ' j) := by
      have ht1 : (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d ≤
          ((cfg.M_seq hV χ' j : ℝ) * Bj.q / cfg.z) * (Bj.w + cfg.η_seq hV χ' j) := by
        rw [show (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d =
          ((P_term : ℝ) * Bj.lam / Bj.d) * (Bj.w + cfg.η_seq hV χ' j) by ring]
        exact mul_le_mul_of_nonneg_right hPlam_le (by linarith only [hwj_nn, hj_inv.hη_nn])
      have ht2 : (J_s : ℝ) * Bj.c0 ≤ (cfg.M_seq hV χ' j : ℝ) * Bj.c0 :=
        mul_le_mul_of_nonneg_right hJs_le_Mj hc0j_pos.le
      linarith only [ht1, ht2]
    have hBlk_tot : (∑ m ∈ Finset.range j, cfg.blkDeficit hV χ' m) +
        ((P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0) ≤
        cfg.wBlk0 + cfg.cI3 * cfg.I3 + cfg.cI5 * cfg.I5 := by
      have hI3 : ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 ≤ cfg.I3 := by
        have h := hTele_j1 3 (by norm_num)
        unfold I3; simpa only [show (3 : ℕ) - 1 = 2 by rfl, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using h
      have hI5 : ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 ≤ cfg.I5 := by
        have h := hTele_j1 5 (by norm_num)
        unfold I5; simpa only [show (5 : ℕ) - 1 = 4 by rfl, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num] using h
      have hI3_nn : 0 ≤ cfg.I3 := by
        unfold I3
        have h1 : 1 / cfg.T0 ^ 2 ≤ 1 / cfg.TendLo ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 2)
            (pow_le_pow_left₀ hTend_pos.le (by linarith only [hTend_lt, hTlo_lt]) 2)
        linarith only [h1]
      have hI5_nn : 0 ≤ cfg.I5 := by
        unfold I5
        have h1 : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
            (pow_le_pow_left₀ hTend_pos.le (by linarith only [hTend_lt, hTlo_lt]) 4)
        linarith only [h1]
      by_cases hj0 : j = 0
      · simp only [hj0, Finset.range_zero, Finset.sum_empty, zero_add]
        have h0_lin := (cfg.blkDeficit_zero_le hV h0_inv).2
        have hlin_eq : ∀ {j' : ℕ}, j' = 0 →
            (cfg.M_seq hV χ' j' : ℝ) * (cfg.B_seq hV χ' j').c0 +
              ((cfg.M_seq hV χ' j' : ℝ) * (cfg.B_seq hV χ' j').q / cfg.z) *
                ((cfg.B_seq hV χ' j').w + cfg.η_seq hV χ' j') =
            (cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).c0 +
              ((cfg.M_seq hV χ' 0 : ℝ) * (cfg.B_seq hV χ' 0).q / cfg.z) *
                ((cfg.B_seq hV χ' 0).w + cfg.η_seq hV χ' 0) := by
          rintro _ rfl; rfl
        have hlin_j : (cfg.M_seq hV χ' j : ℝ) * Bj.c0 +
            ((cfg.M_seq hV χ' j : ℝ) * Bj.q / cfg.z) * (Bj.w + cfg.η_seq hV χ' j) ≤ cfg.wBlk0 := by
          have heq := hlin_eq hj0
          change (cfg.M_seq hV χ' j : ℝ) * (cfg.B_seq hV χ' j).c0 +
              ((cfg.M_seq hV χ' j : ℝ) * (cfg.B_seq hV χ' j).q / cfg.z) *
                ((cfg.B_seq hV χ' j).w + cfg.η_seq hV χ' j) ≤ cfg.wBlk0
          linarith only [heq, h0_lin]
        have hPart_eq : (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' 0) / Bj.d + (J_s : ℝ) * Bj.c0 =
            (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0 := by
          simp only [hj0]
        nlinarith only [hPart_eq, hPart_le_lin, hlin_j, hcI3_nn, hI3_nn, hcI5_nn, hI5_nn]
      · have hsplit := sum_range_eq_bot_add_Ico (cfg.blkDeficit hV χ') (by omega : 0 < j)
        rw [hsplit]
        have h0_le := (cfg.blkDeficit_zero_le hV h0_inv).1
        have hrest : ∑ m ∈ Finset.Ico 1 j, cfg.blkDeficit hV χ' m ≤
            cfg.cI3 * (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
            cfg.cI5 * (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun m hm => by
            rw [Finset.mem_Ico] at hm; exact (cfg.blkDeficit_le_tele hV hm.1 (hInvK m (by omega))).1
        have hj_lin : (cfg.M_seq hV χ' j : ℝ) * Bj.c0 +
            ((cfg.M_seq hV χ' j : ℝ) * Bj.q / cfg.z) * (Bj.w + cfg.η_seq hV χ' j) ≤
            cfg.cI3 * (Bj.κ / Tj ^ 3) + cfg.cI5 * (Bj.κ / Tj ^ 5) :=
          (cfg.blkDeficit_le_tele hV (by omega : 1 ≤ j) hj_inv).2
        have hsum3 : (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
            Bj.κ / Tj ^ 3 = ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3 :=
          (Finset.sum_Ico_succ_top (by omega : 1 ≤ j) (fun m => (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3)).symm
        have hsum5 : (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) +
            Bj.κ / Tj ^ 5 = ∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5 :=
          (Finset.sum_Ico_succ_top (by omega : 1 ≤ j) (fun m => (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5)).symm
        have h3mul : cfg.cI3 * (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) +
            cfg.cI3 * (Bj.κ / Tj ^ 3) =
            cfg.cI3 * (∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 3) := by
          rw [← mul_add, hsum3]
        have h5mul : cfg.cI5 * (∑ m ∈ Finset.Ico 1 j, (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) +
            cfg.cI5 * (Bj.κ / Tj ^ 5) =
            cfg.cI5 * (∑ m ∈ Finset.Ico 1 (j + 1), (cfg.B_seq hV χ' m).κ / cfg.T_seq hV χ' m ^ 5) := by
          rw [← mul_add, hsum5]
        have h3m := mul_le_mul_of_nonneg_left hI3 hcI3_nn
        have h5m := mul_le_mul_of_nonneg_left hI5 hcI5_nn
        linarith only [h0_le, hrest, hPart_le_lin, hj_lin, h3mul, h5mul, h3m, h5m]
    have hslab : (trapCutArea χ' cfg.z (cfg.C_seq hV χ' j) Tj -
        (cfg.Y_seq hV χ' j : ℝ) * (cfg.C_seq hV χ' j - (1 / 2 : ℝ) * Tj * (cfg.Y_seq hV χ' j : ℝ)) -
        (P_pre.card : ℝ)) +
        ((P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0 + cfg.wTerm) +
        cfg.c_w * cfg.hRMax + 2 * cfg.ov_w +
        cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * cfg.z * cfg.wRCap) + cfg.T0 ≤ cfg.wSlab := by
      unfold wSlab wCap; linarith only [hP_pre, hWall, hBlk_tot, hSeam_j]
    exact hslab.trans (le_max_left _ _)
  · -- Width-conserved bound `≤ cPart * w + wFix`
    have hPart_lin : (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d + (J_s : ℝ) * Bj.c0 ≤
        cfg.cPart * (P_term : ℝ) := by
      have ht1 : (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d ≤
          (cfg.lam0 * cfg.wEtaT * cfg.T0) * (P_term : ℝ) := by
        have hwη_T0 : Bj.w + cfg.η_seq hV χ' j ≤ cfg.T0 * cfg.wEtaT :=
          hwη_j.trans (mul_le_mul_of_nonneg_right hj_inv.hT_hi hwEta_nn)
        have h1 : Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d ≤ cfg.lam0 * (cfg.T0 * cfg.wEtaT) :=
          (div_le_self (mul_nonneg (by linarith only [hlamj_gt]) (by linarith only [hwj_nn, hj_inv.hη_nn])) hdj_ge).trans
            (mul_le_mul hlamj_le hwη_T0 (by linarith only [hwj_nn, hj_inv.hη_nn]) hlam0_pos.le)
        rw [show (P_term : ℝ) * Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d =
          (Bj.lam * (Bj.w + cfg.η_seq hV χ' j) / Bj.d) * (P_term : ℝ) by ring]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) P_term)
        linarith only [h2, show cfg.lam0 * (cfg.T0 * cfg.wEtaT) * (P_term : ℝ) =
          (cfg.lam0 * cfg.wEtaT * cfg.T0) * (P_term : ℝ) by ring]
      have ht2 : (J_s : ℝ) * Bj.c0 ≤ ((cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z) * (P_term : ℝ) := by
        have hZ_def : Bj.Z = Bj.q * Bj.d / (cfg.z * Bj.lam) := rfl
        have h1 : Bj.c0 / Bj.Z ≤ (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z := by
          have hlam_pos : 0 < Bj.lam := by linarith only [hlamj_gt]
          have hd_pos : 0 < Bj.d := by linarith only [hdj_ge]
          have heq : Bj.c0 / Bj.Z = (Bj.c0 * Bj.lam / Bj.d) * cfg.z / Bj.q := by
            rw [hZ_def]; field_simp [hz0.ne', hlam_pos.ne', hqj_pos.ne', hd_pos.ne']
          rw [heq]
          have hnum : Bj.c0 * Bj.lam / Bj.d ≤ cfg.betaT * Tj * cfg.lam0 :=
            (div_le_self (mul_nonneg hc0j_pos.le hlam_pos.le) hdj_ge).trans
              (mul_le_mul hc0j_le hlamj_le hlam_pos.le (by positivity))
          calc (Bj.c0 * Bj.lam / Bj.d) * cfg.z / Bj.q
              ≤ (cfg.betaT * Tj * cfg.lam0) * cfg.z / (cfg.qLoC * Tj ^ 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum hz0.le) (by positivity) hqj_lo
            _ = (cfg.betaT * cfg.lam0 / (cfg.qLoC * Tj)) * cfg.z := by
                field_simp [hqLoC_pos.ne', hTj_pos.ne']
            _ ≤ (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hj_inv.hT_lo hqLoC_pos.le)) hz0.le
        calc (J_s : ℝ) * Bj.c0 ≤ ((P_term : ℝ) / Bj.Z) * Bj.c0 := mul_le_mul_of_nonneg_right hJs_le_PZ hc0j_pos.le
          _ = (Bj.c0 / Bj.Z) * (P_term : ℝ) := by ring
          _ ≤ ((cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo)) * cfg.z) * (P_term : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hcPart_ge_lin (Nat.cast_nonneg (α := ℝ) P_term)
      linarith only [ht1, ht2, hmul]
    have hfix_if : (if j = 0 then (0 : ℝ) else cfg.wBlk0Fix - cfg.wTerm) + cfg.wTerm ≤ cfg.wBlk0Fix := by
      split_ifs <;> linarith only [hwBlk0Fix_ge_wTerm]
    have hP_le_w : cfg.cPart * ((∑ m ∈ Finset.range j, (cfg.P_seq hV χ' m : ℝ)) + (P_term : ℝ)) ≤
        cfg.cPart * (w : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ hcPart_nn
      have hc0p : 0 < Bj.c0 := hc0j_pos
      linarith only [hSumP_le_sj, hLo_ge, hc0p, hV.hχw_nn]
    have hbf : cfg.wBlk0Fix + cfg.wWall + cfg.wCap ≤ cfg.wFix := le_max_left _ _
    unfold wCap at hbf
    linarith only [hP_pre, hWall, hPre_lin, hPart_lin, hfix_if, hP_le_w, hbf]

/-- Multi-slab integer-width trapezoid packer via strong induction on `W_int`, simultaneously
achieving both the sharp-slope bound `cFull * W_int + max wSlab wFix` and the small-width-safe
affine bound `max cFull cPart * W_int + wFix` for any `χ ≥ cfg.chiNeed`. -/
theorem packTrapezoidInt_ode {cfg : OdeCfg} (hV : cfg.Valid)
    (hO : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w)
    {χ : ℝ} (hχ : cfg.chiNeed ≤ χ) (W_int : ℕ) :
    ∃ P : RegionPacking (rightTrapezoid χ cfg.z (W_int : ℝ)),
      rightTrapezoidArea χ cfg.z (W_int : ℝ) - (P.card : ℝ) ≤
        min (cfg.cFull * (W_int : ℝ) + max cfg.wSlab cfg.wFix)
            (max cfg.cFull cfg.cPart * (W_int : ℝ) + cfg.wFix) := by
  induction W_int using Nat.strongRecOn generalizing χ with
  | ind W ih =>
    rcases cfg.chain_stop_exists hV hχ with ⟨K, hK_ge2, hTK_le, hRun⟩
    let w_seg : ℕ := Nat.ceil (cfg.s_seq hV χ K + cfg.χ_w)
    have hcFull_nn : 0 ≤ cfg.cFull := by
      have hV_L := hV.hLSeg_pos
      unfold cFull
      refine div_nonneg ?_ hV_L.le
      rcases hV.basics with ⟨⟨_, _, hqLoC_pos, _⟩, ⟨hd0_ge, _, _, hTlo_lt⟩, ⟨hkap_pos, hrho_pos, hsMin_gt, _⟩,
        ⟨hTend_pos, hTend_lt, _, _⟩⟩
      have hT0 := hV.hT0_pos; have hz0 := hV.hz_pos
      have hTend_le_T0 : cfg.TendLo ≤ cfg.T0 := by linarith only [hTend_lt, hTlo_lt]
      have hI3_nn : 0 ≤ cfg.I3 := by
        unfold I3
        have h1 : 1 / cfg.T0 ^ 2 ≤ 1 / cfg.TendLo ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 2) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 2)
        linarith only [h1]
      have hI4_nn : 0 ≤ cfg.I4 := by
        unfold I4
        have h1 : 1 / cfg.T0 ^ 3 ≤ 1 / cfg.TendLo ^ 3 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 3) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 3)
        linarith only [h1]
      have hI5_nn : 0 ≤ cfg.I5 := by
        unfold I5
        have h1 : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4) (pow_le_pow_left₀ hTend_pos.le hTend_le_T0 4)
        linarith only [h1]
      have hbeta_pos : 0 < cfg.betaT := by unfold betaT; linarith only [hT0, hrho_pos]
      have hnmHi_nn : 0 ≤ cfg.nmHi := by unfold nmHi; have := hV.hnm_ge2; positivity
      have hwBlk0_nn : 0 ≤ cfg.wBlk0 := by unfold wBlk0 M0Hi wEtaT; positivity
      have hcI3_nn : 0 ≤ cfg.cI3 := by unfold cI3 wEtaT; positivity
      have hcI5_nn : 0 ≤ cfg.cI5 := by unfold cI5; positivity
      have hwTerm_nn : 0 ≤ cfg.wTerm := by unfold wTerm; positivity
      have hM1Hi_nn : 0 ≤ cfg.M1Hi := by
        unfold M1Hi; have hT1_pos : 0 < cfg.T1Lo := lt_trans hV.basics.2.1.2.2.1 hV.hT1_gt; positivity
      have hhR_nn : 0 ≤ cfg.hRMax := by unfold hRMax MKHi; positivity
      have hwWall_nn : 0 ≤ cfg.wWall := by
        unfold wWall; have := hV.hcw_nn; have := hV.hovw_nn; positivity
      have hwCap_nn : 0 ≤ cfg.wCap := by
        unfold wCap wLCap wRCap; have := hV.hχw_nn; positivity
      have hwSeam_nn : 0 ≤ cfg.wSeam := by
        rcases cfg.packPrefix_ode hV hχ hO K hRun with ⟨hInvK, hStepK, h1_extraK, _, _⟩
        rcases h1_extraK (by omega) with ⟨_, hM1_lo, _⟩
        have h1 := (cfg.ode_tele_sum_le hV (by omega : 1 ≤ K) (by omega : 0 ≤ K) hInvK hStepK hM1_lo).2
        simp only [Finset.Ico_eq_empty (by omega : ¬ 1 < 0), Finset.sum_empty] at h1
        exact h1
      unfold wSlab; nlinarith only [hwBlk0_nn, hcI3_nn, hI3_nn, hcI5_nn, hI5_nn, hwSeam_nn, hwTerm_nn, hwWall_nn, hwCap_nn]
    by_cases hlt : W < w_seg
    · have hw_lt : (W : ℝ) < cfg.s_seq hV χ K + cfg.χ_w := Nat.lt_ceil.mp hlt
      rcases cfg.packPartialSlab_ode hV hχ hO hK_ge2 hRun W hw_lt with ⟨P, hP⟩
      refine ⟨P, hP.trans (le_min ?_ ?_)⟩
      · exact (min_le_left _ _).trans (by nlinarith only [hcFull_nn, Nat.cast_nonneg (α := ℝ) W])
      · have h1 := mul_le_mul_of_nonneg_right (le_max_right cfg.cFull cfg.cPart) (Nat.cast_nonneg (α := ℝ) W)
        exact (min_le_right _ _).trans (by linarith only [h1])
    · push Not at hlt
      rcases cfg.packFullSlab_at_K hV hχ hO hK_ge2 hTK_le hRun with ⟨hw_ge1, hw_ge_LSeg, P_left, hPleft⟩
      change rightTrapezoidArea χ cfg.z (w_seg : ℝ) - (P_left.card : ℝ) ≤ cfg.wSlab at hPleft
      have hWrem_lt : W - w_seg < W := by omega
      have hχ_next : cfg.chiNeed ≤ χ + cfg.z * (w_seg : ℝ) := by
        have : 0 ≤ cfg.z * (w_seg : ℝ) := mul_nonneg hV.hz_pos.le (Nat.cast_nonneg _)
        linarith only [hχ, this]
      rcases ih (W - w_seg) hWrem_lt hχ_next with ⟨P_right, hPright⟩
      let P_rsh := P_right.translate (vec2 (w_seg : ℝ) 0)
      let P_all : RegionPacking (rightTrapezoid χ cfg.z (W : ℝ)) :=
        P_left.appendHalfspace P_rsh
          (fun x hx => ⟨hx.1, hx.2.1.trans (by exact_mod_cast hlt), hx.2.2.1, hx.2.2.2⟩)
          (fun x hx => by
            simp only [Set.mem_preimage, rightTrapezoid, Set.mem_ofPred_eq,
              Pi.sub_apply, vec2_0, vec2_1, sub_zero] at hx
            have hsub : ((W - w_seg : ℕ) : ℝ) = (W : ℝ) - (w_seg : ℝ) := Nat.cast_sub hlt
            refine ⟨by linarith only [hx.1, Nat.cast_nonneg (α := ℝ) w_seg], by linarith only [hx.2.1, hsub],
              hx.2.2.1, by linarith only [hx.2.2.2, show χ + cfg.z * (w_seg : ℝ) + cfg.z * (x 0 - (w_seg : ℝ)) =
                χ + cfg.z * x 0 by ring]⟩)
          (u := vec2 1 0) (Or.inl one_ne_zero) (w_seg : ℝ)
          (fun x hx => by simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]; exact hx.2.1)
          (fun x hx => by
            simp only [Set.mem_preimage, rightTrapezoid, Set.mem_ofPred_eq,
              Pi.sub_apply, vec2_0, vec2_1, sub_zero] at hx
            simp only [Set.mem_ofPred_eq, dot2, vec2_0, vec2_1, one_mul, zero_mul, add_zero]
            linarith only [hx.1])
      refine ⟨P_all, ?_⟩
      have hcard : (P_all.card : ℝ) = (P_left.card : ℝ) + (P_right.card : ℝ) := by
        change ((P_left.card + P_right.card : ℕ) : ℝ) = _; push_cast; rfl
      have harea : rightTrapezoidArea χ cfg.z (W : ℝ) =
          rightTrapezoidArea χ cfg.z (w_seg : ℝ) +
            rightTrapezoidArea (χ + cfg.z * (w_seg : ℝ)) cfg.z ((W - w_seg : ℕ) : ℝ) := by
        unfold rightTrapezoidArea; rw [Nat.cast_sub hlt]; ring
      have hwSlab_le : cfg.wSlab ≤ cfg.cFull * (w_seg : ℝ) := by
        have h1 : cfg.cFull * cfg.LSegLo = cfg.wSlab := div_mul_cancel₀ _ hV.hLSeg_pos.ne'
        linarith only [h1, mul_le_mul_of_nonneg_left hw_ge_LSeg hcFull_nn]
      have hW_split : (w_seg : ℝ) + ((W - w_seg : ℕ) : ℝ) = (W : ℝ) := by rw [Nat.cast_sub hlt]; ring
      rw [harea, hcard]
      refine le_min ?_ ?_
      · have hR := hPright.trans (min_le_left _ _)
        have hcW : cfg.cFull * (W : ℝ) = cfg.cFull * (w_seg : ℝ) + cfg.cFull * ((W - w_seg : ℕ) : ℝ) := by
          rw [← hW_split]; ring
        linarith only [hPleft, hwSlab_le, hR, hcW]
      · have hR := hPright.trans (min_le_right _ _)
        have hL_max : cfg.wSlab ≤ max cfg.cFull cfg.cPart * (w_seg : ℝ) :=
          hwSlab_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
        have hmW : max cfg.cFull cfg.cPart * (W : ℝ) =
            max cfg.cFull cfg.cPart * (w_seg : ℝ) + max cfg.cFull cfg.cPart * ((W - w_seg : ℕ) : ℝ) := by
          rw [← hW_split]; ring
        linarith only [hPleft, hL_max, hR, hmW]

end OdeCfg

/-! ## Section 5: Affine Wall Oracles (`wallOracleLin_depth0`, `wallOracleLin_depth1`) -/

/-- Depth-0 deterministic Bernoulli affine wall oracle valid on any slope interval
`0 < s_lo ≤ s_hi ≤ 1`, with zero base-height threshold `χ_min = 0`. -/
theorem wallOracleLin_depth0 {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hhi : s_hi ≤ 1) :
    WallOracleLin s_lo s_hi 0 (1 / 2 + s_hi) (1 + 1 / (8 * s_lo)) := by
  intro χ_w z_w L_w hχ _ hz_lo hz_hi
  have hz0 : 0 < z_w := lt_of_lt_of_le hlo hz_lo
  have hz1 : z_w ≤ 1 := hz_hi.trans hhi
  rcases gridRightTrapezoid_pack_bernoulli χ_w z_w L_w hχ hz0 hz1 with ⟨P, hP⟩
  refine ⟨P, hP.trans ((min_le_right _ _).trans ?_)⟩
  have h1 : (1 / 2 + z_w) * (L_w : ℝ) ≤ (1 / 2 + s_hi) * (L_w : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hz_hi]) (Nat.cast_nonneg _)
  have h2 : 1 / (8 * z_w) ≤ 1 / (8 * s_lo) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hz_lo])
  linarith only [h1, h2]

end SquarePacking.UpperBound
