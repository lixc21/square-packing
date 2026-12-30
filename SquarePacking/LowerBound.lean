module

public import SquarePacking.CharacteristicFlow

/-!
# Matching Lower Bound Across All Three Regimes (`SquarePacking.LowerBound`)

Establishes the matching three-phase lower bound for unrestricted packings of rotated unit
squares inside `[0, k - δ]^2` (`k ≥ 2`, `δ ∈ (0, 1/2]`) with an explicit positive rational
constant `c_lb`:
1. `phase_I_lower_bound`: `c_phase1 * k^(3/8) ≤ wastedArea P` for all `k ≥ 2` and `δ ∈ (0, 1/2]`;
2. `phase_II_lower_bound`: `c_phase2 * min (k * δ) (k^(6/11) * δ^(3/11)) ≤ wastedArea P`
   for all `k ≥ 2` and `δ ∈ (0, 35/100]`;
3. `phase_III_lower_bound`: `c_phase3 * k^(3/5) * δ^(2/5) ≤ wastedArea P`
   for all `k ≥ 2` and `δ ∈ [k^(-3/7), 1/2]`;
4. `three_phase_lower_bound` and `minWastedArea_three_phase_lb`: uniform synthesis
   `c_lb * threePhaseEnvelope k δ ≤ minWastedArea (k - δ)`, together with the direct
   `k^(3/5) * δ^(2/5)` and `k^(3/8)` corollaries;
5. `standardDeficiency_plus_one_ge`, `standardDeficiency_ge_sub_one`, and
   `standardDeficiency_ge_half_of_pos`: explicit `k^(3/8)` deficiency bridge;
6. `wastedArea_half_int_three_fifths_lb` and `minWastedArea_half_int_three_fifths_lb`:
   uniform `c_half * k^(3/5)` lower bound on `[0, k + 1/2]^2` for all `k ≥ 1`.
-/

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section

namespace SquarePacking

open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal

private theorem lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ## Section 1: Explicit Universal Constants -/

/-- Explicit rational root bound for Phase I (`2.76e-7`). -/
def r_phase1 : ℝ := (276 : ℝ) / 10 ^ 9

/-- Explicit rational root bound for the nonlinear Phase II branches (`3.84e-9`). -/
def r_phase2 : ℝ := (384 : ℝ) / 10 ^ 11

/-- Explicit rational root bound for the nonlinear Phase III branch (`1.7e-7`). -/
def r_phase3_pow : ℝ := (17 : ℝ) / 10 ^ 8

/-- Explicit rational constant for the Phase I (`k^(3/8)`) lower bound (`= 2.76e-7`). -/
def c_phase1 : ℝ :=
  min (c_floor / 2)
    (min (1 / 112)
      (min (1 / (15 * C_con)) r_phase1))

/-- Explicit rational constant for the Phase II (`k^(6/11) δ^(3/11)`) lower bound (`= 3.84e-9`). -/
def c_phase2 : ℝ :=
  min (33 / (89600 * C_AS))
    (min (899 / (1600 * (1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con))) r_phase2)

/-- Explicit rational threshold for the Phase III lower-range check (`= 40`). -/
def K0_phase3 : ℝ := 40

/-- Explicit rational constant for the Phase III (`k^(3/5) δ^(2/5)`) lower bound (`≈ 1.230e-8`). -/
def c_phase3 : ℝ :=
  min (c_phase1 / 2)
    (min (395 / (1024000 * C_AS))
      (min (18 / (25 * (1 + C_rig1))) r_phase3_pow))

/-- Explicit universal lower-bound constant across all three regimes (`= 3.84e-9`). -/
def c_lb : ℝ :=
  min (c_phase1 / 3) (min c_phase2 c_phase3)

theorem r_phase1_pos : 0 < r_phase1 := by unfold r_phase1; positivity
theorem r_phase2_pos : 0 < r_phase2 := by unfold r_phase2; positivity
theorem r_phase3_pow_pos : 0 < r_phase3_pow := by unfold r_phase3_pow; positivity

theorem c_phase1_pos : 0 < c_phase1 := by
  unfold c_phase1
  have := c_floor_pos; have := C_con_pos; have := r_phase1_pos
  exact lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) this))

theorem c_phase2_pos : 0 < c_phase2 := by
  unfold c_phase2
  have := C_AS_pos; have := C_flux_pos; have := C_con_pos; have := r_phase2_pos
  exact lt_min (by positivity) (lt_min (by positivity) this)

theorem K0_phase3_pos : 0 < K0_phase3 := by unfold K0_phase3; norm_num

theorem c_phase3_pos : 0 < c_phase3 := by
  unfold c_phase3
  have := c_phase1_pos; have := C_AS_pos; have := C_rig1_pos; have := r_phase3_pow_pos
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) this))

/-! ### Explicit Numerical Bounds for Rational Root Verification -/

private theorem numeric_const_bounds :
    C_con = 7840 ∧
    C_AS = 31360 ∧
    C_sob = 15981056 ∧
    C_rig1 ≤ 570471 * (10 : ℝ) ^ (2 : ℕ) ∧
    C_rig2 ≤ 114262 * (10 : ℝ) ^ (7 : ℕ) ∧
    C_def_d2 = 1300 / 93 ∧
    C_def_1 ≤ 74162 * (10 : ℝ) ^ (4 : ℕ) ∧
    C_def_53 ≤ 114412 * (10 : ℝ) ^ (6 : ℕ) ∧
    C_A_d2 = 6500 / 31 ∧
    C_A_1 ≤ 11125 * (10 : ℝ) ^ (6 : ℕ) ∧
    C_A_53 ≤ 18760 * (10 : ℝ) ^ (8 : ℕ) := by
  have hCcon : C_con = 7840 := by unfold C_con K1_mol2D C_pair; norm_num
  have hCAS : C_AS = 31360 := by unfold C_AS; rw [hCcon]; norm_num
  have hCsob : C_sob = 15981056 := by unfold C_sob; rw [hCcon]; norm_num
  have hCrig1 : C_rig1 ≤ 570471 * (10 : ℝ) ^ (2 : ℕ) := by
    unfold C_rig1 C_mask_d1 C_mask_d2 C_mask_weighted C_mask_grad_w C_mask_tail
      C_mode1 K1_mol2D
    rw [hCcon]; norm_num
  have hCrig2 : C_rig2 ≤ 114262 * (10 : ℝ) ^ (7 : ℕ) := by
    unfold C_rig2 C_mask_inf C_mask_d2 C_mode C_pred C_sec_D K1_mol2D
    rw [hCcon, hCsob]; norm_num
  have hCdef_d2 : C_def_d2 = 1300 / 93 := by unfold C_def_d2 C_sec_S; norm_num
  have hCdef_1 : C_def_1 ≤ 74162 * (10 : ℝ) ^ (4 : ℕ) := by
    unfold C_def_1 C_sec_D C_sec_S; rw [hCcon]
    exact max_le (by norm_num) (by linarith only [hCrig1])
  have hCdef_53 : C_def_53 ≤ 114412 * (10 : ℝ) ^ (6 : ℕ) := by
    unfold C_def_53 beta_def C_sec_D C_sec_S; rw [hCcon, hCsob]
    exact max_le (by norm_num) (by linarith only [hCrig2])
  have hCA_d2 : C_A_d2 = 6500 / 31 := by unfold C_A_d2; rw [hCdef_d2]; norm_num
  have hCA_1 : C_A_1 ≤ 11125 * (10 : ℝ) ^ (6 : ℕ) := by unfold C_A_1; linarith only [hCdef_1]
  have hCA_53 : C_A_53 ≤ 18760 * (10 : ℝ) ^ (8 : ℕ) := by unfold C_A_53; rw [hCsob]; linarith only [hCdef_53]
  exact ⟨hCcon, hCAS, hCsob, hCrig1, hCrig2, hCdef_d2, hCdef_1, hCdef_53, hCA_d2, hCA_1, hCA_53⟩

private theorem c_phase1_eq_r : c_phase1 = r_phase1 := by
  rcases numeric_const_bounds with ⟨hCcon, _, _, _, _, _, _, _, _, _, _⟩
  unfold c_phase1 r_phase1; rw [c_floor_eq_val, hCcon]
  rw [min_eq_right (by norm_num : (276 : ℝ) / 10 ^ 9 ≤ 1 / (15 * 7840)),
      min_eq_right (by norm_num : (276 : ℝ) / 10 ^ 9 ≤ 1 / 112),
      min_eq_right (by norm_num : (276 : ℝ) / 10 ^ 9 ≤ (3 / 5017600) / 2)]

private theorem r_phase1_branch_bounds :
    r_phase1 ≤ 3 / (100 * ((7 / 8 : ℝ) * C_con * C_def_d2)) ∧
    r_phase1 ^ 2 ≤ 194 / (125 * (1120 * C_sob + (7 / 2 : ℝ) * C_con * C_def_1)) ∧
    r_phase1 ^ ((8 : ℝ) / 3) ≤ 1 / (50 * ((7 / 2 : ℝ) * C_con * C_def_53)) ∧
    r_phase1 ≤ 8 * beta_def ^ 3 := by
  rcases numeric_const_bounds with ⟨hCcon, _, hCsob, _, _, hCdef_d2, hCdef_1, hCdef_53, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold r_phase1; rw [hCcon, hCdef_d2]; norm_num
  · have hM2_pos : 0 < 1120 * C_sob + (7 / 2 : ℝ) * C_con * C_def_1 := by
      have := C_sob_pos; have := C_con_pos; have := C_def_1_pos; positivity
    have hM2_le : 1120 * C_sob + (7 / 2 : ℝ) * C_con * C_def_1 ≤ 20369 * (10 : ℝ) ^ (9 : ℕ) := by
      rw [hCsob, hCcon]; linarith only [hCdef_1]
    have h1 : r_phase1 ^ 2 ≤ 194 / (125 * (20369 * (10 : ℝ) ^ (9 : ℕ))) := by unfold r_phase1; norm_num
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hM2_le]))
  · have hM83_pos : 0 < (7 / 2 : ℝ) * C_con * C_def_53 := by have := C_con_pos; have := C_def_53_pos; positivity
    have hM83_le : (7 / 2 : ℝ) * C_con * C_def_53 ≤ 3140 * (10 : ℝ) ^ (12 : ℕ) := by
      rw [hCcon]; linarith only [hCdef_53]
    have hpow : r_phase1 ^ (8 : ℕ) * (50 * (3140 * (10 : ℝ) ^ (12 : ℕ))) ^ (3 : ℕ) ≤ 1 := by
      unfold r_phase1
      rw [div_pow, ← pow_mul, show 9 * 8 = 72 by norm_num,
        show 50 * (3140 * (10 : ℝ) ^ (12 : ℕ)) = 157 * (10 : ℝ) ^ (15 : ℕ) by
          rw [show (15 : ℕ) = 3 + 12 by norm_num, pow_add]; ring,
        mul_pow, ← pow_mul, show 15 * 3 = 45 by norm_num, div_mul_eq_mul_div, div_le_one (by positivity)]
      have h276_4 : (276 : ℝ) ^ (4 : ℕ) ≤ 5803 * (10 : ℝ) ^ (6 : ℕ) := by norm_num
      have h276_8 : (276 : ℝ) ^ (8 : ℕ) ≤ 3368 * (10 : ℝ) ^ (16 : ℕ) := by
        have hsq := pow_le_pow_left₀ (by positivity) h276_4 2
        rw [← pow_mul, mul_pow, ← pow_mul] at hsq
        exact hsq.trans (by norm_num)
      have h157_3 : (157 : ℝ) ^ (3 : ℕ) ≤ 387 * (10 : ℝ) ^ (4 : ℕ) := by norm_num
      have hprod : (276 : ℝ) ^ (8 : ℕ) * (157 : ℝ) ^ (3 : ℕ) ≤ (10 : ℝ) ^ (27 : ℕ) := by
        calc (276 : ℝ) ^ (8 : ℕ) * (157 : ℝ) ^ (3 : ℕ)
            ≤ (3368 * (10 : ℝ) ^ (16 : ℕ)) * (387 * (10 : ℝ) ^ (4 : ℕ)) :=
              mul_le_mul h276_8 h157_3 (by positivity) (by positivity)
          _ = (3368 * 387 : ℝ) * (10 : ℝ) ^ (20 : ℕ) := by
              rw [show (20 : ℕ) = 16 + 4 by norm_num, pow_add]; ring
          _ ≤ (10 : ℝ) ^ (7 : ℕ) * (10 : ℝ) ^ (20 : ℕ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (27 : ℕ) := by rw [← pow_add]
      calc (276 : ℝ) ^ (8 : ℕ) * ((157 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (45 : ℕ))
          = ((276 : ℝ) ^ (8 : ℕ) * (157 : ℝ) ^ (3 : ℕ)) * (10 : ℝ) ^ (45 : ℕ) := by ring
        _ ≤ (10 : ℝ) ^ (27 : ℕ) * (10 : ℝ) ^ (45 : ℕ) := mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (10 : ℝ) ^ (72 : ℕ) := by rw [← pow_add]
    have hpowM : r_phase1 ^ (8 : ℕ) ≤ (1 / (50 * ((7 / 2 : ℝ) * C_con * C_def_53))) ^ (3 : ℕ) := by
      rw [div_pow, one_pow, le_div_iff₀ (pow_pos (by positivity) 3)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hM83_le (by norm_num)) 3) (pow_nonneg r_phase1_pos.le 8)).trans hpow
    have hL : r_phase1 ^ ((8 : ℝ) / 3) = (r_phase1 ^ (8 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul r_phase1_pos.le]; norm_num
    have hR : 1 / (50 * ((7 / 2 : ℝ) * C_con * C_def_53)) =
        ((1 / (50 * ((7 / 2 : ℝ) * C_con * C_def_53))) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hL, hR]; exact Real.rpow_le_rpow (pow_nonneg r_phase1_pos.le 8) hpowM (by norm_num)
  · unfold r_phase1 beta_def; norm_num

private theorem r_phase2_branch_bounds :
    r_phase2 ^ 2 ≤ 23 / (100 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_d2)) ∧
    r_phase2 ^ 3 ≤ 37 / (800 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_1)) ∧
    r_phase2 ^ ((11 : ℝ) / 3) ≤ 1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53)) ∧
    r_phase2 ≤ 33 * beta_def ^ 3 := by
  rcases numeric_const_bounds with ⟨_, hCAS, _, _, _, _, _, _, hCA_d2, hCA_1, hCA_53⟩
  have hCAS_pos := C_AS_pos; have hCA1_pos := C_A_1_pos; have hCA53_pos := C_A_53_pos
  have hK2 : (819200 / 11 : ℝ) * (31360 : ℝ) ^ 2 ≤ 73241 * (10 : ℝ) ^ (9 : ℕ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold r_phase2; rw [hCAS, hCA_d2]; norm_num
  · have hB3_pos : 0 < (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_1 := by positivity
    have hB3_le : (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_1 ≤ 8149 * (10 : ℝ) ^ (20 : ℕ) := by
      have h1 : (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_1 ≤
          (819200 / 11 : ℝ) * (31360 : ℝ) ^ 2 * (11125 * (10 : ℝ) ^ (6 : ℕ)) := by
        rw [hCAS]; exact mul_le_mul_of_nonneg_left hCA_1 (by positivity)
      have h3 : (73241 * (10 : ℝ) ^ (9 : ℕ)) * (11125 * (10 : ℝ) ^ (6 : ℕ)) ≤ 8149 * (10 : ℝ) ^ (20 : ℕ) := by
        rw [show (73241 * (10 : ℝ) ^ (9 : ℕ)) * (11125 * (10 : ℝ) ^ (6 : ℕ)) =
          (73241 * 11125 : ℝ) * (10 : ℝ) ^ (15 : ℕ) by rw [show (15 : ℕ) = 9 + 6 by norm_num, pow_add]; ring,
          show (20 : ℕ) = 5 + 15 by norm_num, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_right hK2 (by positivity)).trans h3)
    have h1 : r_phase2 ^ 3 ≤ 37 / (800 * (8149 * (10 : ℝ) ^ (20 : ℕ))) := by
      unfold r_phase2; norm_num
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hB3_le]))
  · have hB113_pos : 0 < (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53 := by positivity
    have hB113_le : (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53 ≤ 1375 * (10 : ℝ) ^ (23 : ℕ) := by
      have h1 : (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53 ≤
          (819200 / 11 : ℝ) * (31360 : ℝ) ^ 2 * (18760 * (10 : ℝ) ^ (8 : ℕ)) := by
        rw [hCAS]; exact mul_le_mul_of_nonneg_left hCA_53 (by positivity)
      have h3 : (73241 * (10 : ℝ) ^ (9 : ℕ)) * (18760 * (10 : ℝ) ^ (8 : ℕ)) ≤ 1375 * (10 : ℝ) ^ (23 : ℕ) := by
        rw [show (73241 * (10 : ℝ) ^ (9 : ℕ)) * (18760 * (10 : ℝ) ^ (8 : ℕ)) =
          (73241 * 18760 : ℝ) * (10 : ℝ) ^ (17 : ℕ) by rw [show (17 : ℕ) = 9 + 8 by norm_num, pow_add]; ring,
          show (23 : ℕ) = 6 + 17 by norm_num, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_right hK2 (by positivity)).trans h3)
    have hpow : r_phase2 ^ (11 : ℕ) * (1600 * (1375 * (10 : ℝ) ^ (23 : ℕ))) ^ (3 : ℕ) ≤ 1 := by
      unfold r_phase2
      rw [div_pow, ← pow_mul, show 11 * 11 = 121 by norm_num,
        show 1600 * (1375 * (10 : ℝ) ^ (23 : ℕ)) = 22 * (10 : ℝ) ^ (28 : ℕ) by
          rw [show (28 : ℕ) = 5 + 23 by norm_num, pow_add]; ring,
        mul_pow, ← pow_mul, show 28 * 3 = 84 by norm_num, div_mul_eq_mul_div, div_le_one (by positivity)]
      have h384_5 : (384 : ℝ) ^ (5 : ℕ) ≤ 84 * (10 : ℝ) ^ (11 : ℕ) := by norm_num
      have h384_6 : (384 : ℝ) ^ (6 : ℕ) ≤ 33 * (10 : ℝ) ^ (14 : ℕ) := by norm_num
      have h384_11 : (384 : ℝ) ^ (11 : ℕ) ≤ 2772 * (10 : ℝ) ^ (25 : ℕ) := by
        rw [show (11 : ℕ) = 5 + 6 by norm_num, pow_add]
        calc (384 : ℝ) ^ (5 : ℕ) * (384 : ℝ) ^ (6 : ℕ)
            ≤ (84 * (10 : ℝ) ^ (11 : ℕ)) * (33 * (10 : ℝ) ^ (14 : ℕ)) :=
              mul_le_mul h384_5 h384_6 (by positivity) (by positivity)
          _ = 2772 * (10 : ℝ) ^ (25 : ℕ) := by rw [show (25 : ℕ) = 11 + 14 by norm_num, pow_add]; ring
      have h22_3 : (22 : ℝ) ^ (3 : ℕ) = 10648 := by norm_num
      have hprod : (384 : ℝ) ^ (11 : ℕ) * (22 : ℝ) ^ (3 : ℕ) ≤ (10 : ℝ) ^ (37 : ℕ) := by
        rw [h22_3]
        calc (384 : ℝ) ^ (11 : ℕ) * 10648
            ≤ (2772 * (10 : ℝ) ^ (25 : ℕ)) * 10648 := mul_le_mul_of_nonneg_right h384_11 (by norm_num)
          _ = (2772 * 10648 : ℝ) * (10 : ℝ) ^ (25 : ℕ) := by ring
          _ ≤ (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (25 : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (37 : ℕ) := by rw [← pow_add]
      calc (384 : ℝ) ^ (11 : ℕ) * ((22 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (84 : ℕ))
          = ((384 : ℝ) ^ (11 : ℕ) * (22 : ℝ) ^ (3 : ℕ)) * (10 : ℝ) ^ (84 : ℕ) := by ring
        _ ≤ (10 : ℝ) ^ (37 : ℕ) * (10 : ℝ) ^ (84 : ℕ) := mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (10 : ℝ) ^ (121 : ℕ) := by rw [← pow_add]
    have hpowB : r_phase2 ^ (11 : ℕ) ≤ (1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53))) ^ (3 : ℕ) := by
      rw [div_pow, one_pow, le_div_iff₀ (pow_pos (by positivity) 3)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hB113_le (by norm_num)) 3) (pow_nonneg r_phase2_pos.le 11)).trans hpow
    have hL : r_phase2 ^ ((11 : ℝ) / 3) = (r_phase2 ^ (11 : ℕ)) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul r_phase2_pos.le]; norm_num
    have hR : 1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53)) =
        ((1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53))) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
      have hnn : 0 ≤ 1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53)) := by positivity
      rw [← Real.rpow_natCast (1 / (1600 * ((819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53))), ← Real.rpow_mul hnn]; norm_num
    rw [hL, hR]; exact Real.rpow_le_rpow (pow_nonneg r_phase2_pos.le 11) hpowB (by norm_num)
  · unfold r_phase2 beta_def; norm_num

private theorem r_phase3_pow_rpow_le :
    r_phase3_pow ^ ((5 : ℝ) / 2) ≤ 7 / (1000 * (505 * C_rig2)) := by
  rcases numeric_const_bounds with ⟨_, _, _, _, hCrig2, _, _, _, _, _, _⟩
  have hCrig2_pos := C_rig2_pos
  have hB3_le : 505 * C_rig2 ≤ 5771 * (10 : ℝ) ^ (11 : ℕ) := by
    have h1 : 505 * C_rig2 ≤ 505 * (114262 * (10 : ℝ) ^ (7 : ℕ)) := mul_le_mul_of_nonneg_left hCrig2 (by norm_num)
    have h2 : 505 * (114262 * (10 : ℝ) ^ (7 : ℕ)) ≤ 5771 * (10 : ℝ) ^ (11 : ℕ) := by
      rw [show (11 : ℕ) = 4 + 7 by norm_num, pow_add]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) 7]
    exact h1.trans h2
  have hpow : r_phase3_pow ^ (5 : ℕ) * (1000 * (5771 * (10 : ℝ) ^ (11 : ℕ))) ^ (2 : ℕ) ≤ 49 := by
    unfold r_phase3_pow
    rw [div_pow, ← pow_mul, show 8 * 5 = 40 by norm_num,
      show 1000 * (5771 * (10 : ℝ) ^ (11 : ℕ)) = 5771 * (10 : ℝ) ^ (14 : ℕ) by
        rw [show (14 : ℕ) = 3 + 11 by norm_num, pow_add]; ring,
      mul_pow, ← pow_mul, show 14 * 2 = 28 by norm_num, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hprod : (17 : ℝ) ^ (5 : ℕ) * (5771 : ℝ) ^ (2 : ℕ) ≤ 49 * (10 : ℝ) ^ (12 : ℕ) := by norm_num
    calc (17 : ℝ) ^ (5 : ℕ) * ((5771 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (28 : ℕ))
        = ((17 : ℝ) ^ (5 : ℕ) * (5771 : ℝ) ^ (2 : ℕ)) * (10 : ℝ) ^ (28 : ℕ) := by ring
      _ ≤ (49 * (10 : ℝ) ^ (12 : ℕ)) * (10 : ℝ) ^ (28 : ℕ) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 49 * (10 : ℝ) ^ (40 : ℕ) := by rw [mul_assoc, ← pow_add]
  have hpowB : r_phase3_pow ^ (5 : ℕ) ≤ (7 / (1000 * (505 * C_rig2))) ^ (2 : ℕ) := by
    rw [div_pow, show (7 : ℝ) ^ (2 : ℕ) = 49 by norm_num, le_div_iff₀ (pow_pos (by positivity) 2)]
    have hmul : 1000 * (505 * C_rig2) ≤ 1000 * (5771 * (10 : ℝ) ^ (11 : ℕ)) := by linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmul 2) (pow_nonneg r_phase3_pow_pos.le 5)).trans hpow
  have hL : r_phase3_pow ^ ((5 : ℝ) / 2) = (r_phase3_pow ^ (5 : ℕ)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul r_phase3_pow_pos.le]; norm_num
  have hR : 7 / (1000 * (505 * C_rig2)) =
      ((7 / (1000 * (505 * C_rig2))) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [hL, hR]; exact Real.rpow_le_rpow (pow_nonneg r_phase3_pow_pos.le 5) hpowB (by norm_num)

theorem c_lb_pos : 0 < c_lb :=
  lt_min (by have := c_phase1_pos; positivity) (lt_min c_phase2_pos c_phase3_pos)

/-! ## Section 2: Phase I Lower Bound (`k^(3/8)`) -/

/-- **Phase I Lower Bound (`phase_I_lower_bound`)**: for every integer `k ≥ 2`, `δ ∈ (0, 1/2]`,
and packing `P : Packing (k - δ)`, `c_phase1 * k^(3/8) ≤ wastedArea P`. -/
theorem phase_I_lower_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) :
    c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ wastedArea P := by
  classical
  let L : ℝ := (k : ℝ) - δ
  let D : ℝ := wastedArea P
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hL : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hD_floor : c_floor ≤ D := wastedArea_pos_floor hk hδ0 hδ1 P
  have hD_pos : 0 < D := lt_of_lt_of_le c_floor_pos hD_floor
  -- Case 1: `k ≤ 6` (`6^3 = 216 ≤ 256 = 2^8 ⇒ k^(3/8) ≤ 2`)
  by_cases hk6 : k ≤ 6
  · have hk6R : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
    have hpow : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ 2 := by
      have h1 : (k : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) :=
        (pow_le_pow_left₀ hk_pos.le hk6R 3).trans (by norm_num)
      have hL : (k : ℝ) ^ ((3 : ℝ) / 8) = ((k : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      have hR : (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hL, hR]; exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hc1 : c_phase1 ≤ c_floor / 2 := min_le_left _ _
    calc c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)
        ≤ (c_floor / 2) * 2 := mul_le_mul hc1 hpow (Real.rpow_nonneg hk_pos.le _) (by have := c_floor_pos; positivity)
      _ = c_floor := by ring
      _ ≤ D := hD_floor
  push Not at hk6
  have hk7R : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
  -- Case 2: `2 * (D + 2 * C_sob * D^2) > k / 28`
  by_cases hbigD : (1 / 28 : ℝ) * (k : ℝ) < 2 * (D + 2 * C_sob * D ^ 2)
  · rcases lt_or_ge ((1 / 56 : ℝ) * (k : ℝ)) (2 * D) with hD_lin | hD_lin
    · have hc1 : c_phase1 ≤ 1 / 112 := (min_le_right _ _).trans (min_le_left _ _)
      have hpow : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      calc c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (1 / 112 : ℝ) * (k : ℝ) :=
            mul_le_mul hc1 hpow (Real.rpow_nonneg hk_pos.le _) (by norm_num)
        _ ≤ D := by linarith only [hD_lin]
    · have hD2_gt : (k : ℝ) / (224 * C_sob) < D ^ 2 := by
        rw [div_lt_iff₀ (mul_pos (by norm_num) C_sob_pos)]
        linarith only [hbigD, hD_lin]
      have hc1 : c_phase1 ≤ 1 / (15 * C_con) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hc1_sq : c_phase1 ^ 2 ≤ 1 / (224 * C_sob) := by
        have h1 : c_phase1 ^ 2 ≤ (1 / (15 * C_con)) ^ 2 := pow_le_pow_left₀ c_phase1_pos.le hc1 2
        have h2 : (1 / (15 * C_con)) ^ 2 ≤ 1 / (224 * C_sob) := by
          unfold C_sob
          rw [div_pow, one_pow, div_le_div_iff₀ (by have := C_con_pos; positivity) (by have := C_con_pos; positivity)]
          nlinarith only [sq_nonneg C_con]
        exact h1.trans h2
      have hk34 : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) := by
        calc (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num)
          _ = (k : ℝ) := Real.rpow_one _
      have hsq_le : (c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ D ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((3 : ℝ) / 8)) 2, ← Real.rpow_mul hk_pos.le]
        have h38 : (3 : ℝ) / 8 * (2 : ℕ) = 3 / 4 := by norm_num
        rw [h38]
        calc c_phase1 ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 4)
            ≤ (1 / (224 * C_sob)) * (k : ℝ) :=
              mul_le_mul hc1_sq hk34 (Real.rpow_nonneg hk_pos.le _) (by have := C_sob_pos; positivity)
          _ = (k : ℝ) / (224 * C_sob) := by ring
          _ ≤ D ^ 2 := hD2_gt.le
      nlinarith only [hsq_le, hD_pos, c_phase1_pos, Real.rpow_nonneg hk_pos.le ((3 : ℝ) / 8)]
  push Not at hbigD
  -- Case 3: Main horizontal-slice counting and corner-zone phase-defect argument
  let vSlice : ℝ → Set ℝ := fun y => {x ∈ Set.Icc (0 : ℝ) L | vec2 x y ∈ P.void}
  let hitSet : ℝ → Finset UnitSquare := fun y => P.squares.filter fun q => (horizSlice q y).Nonempty
  let badLow : Set ℝ := {y ∈ Set.Icc (0 : ℝ) L | (hitSet y).card ≤ k - 1}
  have hvec_c : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
  have hvoid_m : MeasurableSet P.void :=
    (box0L_measurableSet L).diff (Finset.measurableSet_biUnion P.squares fun q _ => q.openRegion_measurableSet)
  have hvSlice_m : ∀ y, MeasurableSet (vSlice y) := fun y =>
    measurableSet_Icc.inter (hvoid_m.preimage (hvec_c.comp (continuous_id.prodMk continuous_const)).measurable)
  have hhit_meas : ∀ q : UnitSquare, MeasurableSet {y : ℝ | (horizSlice q y).Nonempty} := fun q => by
    have hopen : IsOpen {y : ℝ | (horizSlice q y).Nonempty} := by
      rw [Metric.isOpen_iff]; intro y ⟨x, hx⟩
      rcases Metric.isOpen_iff.mp q.openRegion_isOpen (vec2 x y) hx with ⟨r, hr0, hball⟩
      refine ⟨r, hr0, fun y' hy' => ⟨x, hball ?_⟩⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr0]
      intro i; fin_cases i
      · simp [vec2, hr0]
      · simpa [vec2, Metric.mem_ball] using hy'
    exact hopen.measurableSet
  -- Measure bound on `badLow` via Fubini on `P.void` + vertical spans of tilted squares
  have hbadLow_meas : MeasurableSet badLow := by
    have hcard_m : Measurable (fun y : ℝ => ((hitSet y).card : ℝ)) := by
      have heq : (fun y : ℝ => ((hitSet y).card : ℝ)) =
          fun y => ∑ q ∈ P.squares, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => (1 : ℝ)) y := funext fun y => by
        simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [heq]; exact Finset.measurable_sum P.squares fun q _ => measurable_const.indicator (hhit_meas q)
    have hset_eq : badLow = {y ∈ Set.Icc (0 : ℝ) L | ((hitSet y).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ)} := by
      ext y; simp only [badLow, Set.mem_ofPred_eq, Nat.cast_le]
    rw [hset_eq]; exact measurableSet_Icc.inter (measurableSet_le hcard_m measurable_const)
  have hbadLow_pt : ∀ y ∈ badLow, ENNReal.ofReal (1 / 2) ≤
      volume (vSlice y) + ∑ q ∈ P.squares, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y := fun y hy => by
    have hcov : Set.Icc (0 : ℝ) L ⊆ vSlice y ∪ ⋃ q ∈ hitSet y, horizSlice q y := fun x hx => by
      by_cases hex : ∃ q ∈ P.squares, vec2 x y ∈ q.openRegion
      · rcases hex with ⟨q, hq, hxq⟩
        right; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, ⟨x, hxq⟩⟩, hxq⟩
      · left; refine ⟨hx, ⟨⟨hx.1, hx.2, hy.1.1, hy.1.2⟩, ?_⟩⟩
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]; exact fun q hq => fun h => hex ⟨q, hq, h⟩
    have hL_le : ENNReal.ofReal L ≤ volume (vSlice y) + ∑ q ∈ hitSet y, volume (horizSlice q y) := by
      calc ENNReal.ofReal L = volume (Set.Icc (0 : ℝ) L) := by rw [Real.volume_Icc, sub_zero]
        _ ≤ volume (vSlice y ∪ ⋃ q ∈ hitSet y, horizSlice q y) := measure_mono hcov
        _ ≤ volume (vSlice y) + volume (⋃ q ∈ hitSet y, horizSlice q y) := measure_union_le _ _
        _ ≤ volume (vSlice y) + ∑ q ∈ hitSet y, volume (horizSlice q y) :=
            add_le_add le_rfl (measure_biUnion_finset_le _ _)
    have hq_le : ∑ q ∈ hitSet y, volume (horizSlice q y) ≤
        ENNReal.ofReal ((hitSet y).card : ℝ) +
        ∑ q ∈ P.squares, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y := by
      have h1 : ∀ q ∈ hitSet y, volume (horizSlice q y) ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((sinTilt q.angle) ^ 2) := fun q _ => by
        have hsp := (openRegion_slice_props q).2.2.2.1 y
        rw [← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        exact hsp.1.trans (ENNReal.ofReal_le_ofReal hsp.2.1)
      calc ∑ q ∈ hitSet y, volume (horizSlice q y)
          ≤ ∑ q ∈ hitSet y, (ENNReal.ofReal 1 + ENNReal.ofReal ((sinTilt q.angle) ^ 2)) := Finset.sum_le_sum h1
        _ = ENNReal.ofReal ((hitSet y).card : ℝ) + ∑ q ∈ hitSet y, ENNReal.ofReal ((sinTilt q.angle) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((hitSet y).card : ℝ) +
              ∑ q ∈ P.squares, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y := by
            congr 1; simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
    have hcard_le : ENNReal.ofReal ((hitSet y).card : ℝ) ≤ ENNReal.ofReal ((k : ℝ) - 1) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((hitSet y).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hy.2
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1; exact h1
    have hL_split : ENNReal.ofReal ((k : ℝ) - 1) + ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_add (by linarith only [hkR]) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [L]; linarith only [hδ1])
    have htot : ENNReal.ofReal ((k : ℝ) - 1) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal ((k : ℝ) - 1) + (volume (vSlice y) +
          ∑ q ∈ P.squares, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y) := by
      calc _ ≤ ENNReal.ofReal L := hL_split
        _ ≤ volume (vSlice y) + (ENNReal.ofReal ((hitSet y).card : ℝ) + _) := hL_le.trans (add_le_add le_rfl hq_le)
        _ ≤ volume (vSlice y) + (ENNReal.ofReal ((k : ℝ) - 1) + _) := add_le_add le_rfl (add_le_add hcard_le le_rfl)
        _ = ENNReal.ofReal ((k : ℝ) - 1) + (volume (vSlice y) + _) := by ring
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htot
  have hbadLow_vol : volume badLow ≤ ENNReal.ofReal ((1 / 28 : ℝ) * (k : ℝ)) := by
    have hv_int : ∫⁻ y in Set.Icc (0 : ℝ) L, volume (vSlice y) ≤ ENNReal.ofReal D := by
      have hvoid_vol : volume P.void = ENNReal.ofReal D := (P.volume_void_eq_wastedArea hL.le).2
      have hcongr : ∫⁻ p : ℝ × ℝ, P.void.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2) = volume P.void := by
        rw [← lintegral_indicator_one hvoid_m]
        have h1 := fin2EquivProd_measurePreserving.lintegral_comp_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => P.void.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
        rw [← h1]; refine lintegral_congr fun z => ?_; rw [vec2_fin2EquivProd]
      rw [← hvoid_vol, ← hcongr, Measure.volume_eq_prod,
        lintegral_prod_symm (f := fun p : ℝ × ℝ => P.void.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
          ((measurable_const.indicator hvoid_m).comp hvec_c.measurable).aemeasurable]
      refine (setLIntegral_mono' measurableSet_Icc fun y _ => ?_).trans (setLIntegral_le_lintegral _ _)
      rw [← lintegral_indicator_one (hvSlice_m y)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ vSlice y
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.2]; rfl
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hs_int : ∀ q ∈ P.squares,
        ∫⁻ y in Set.Icc (0 : ℝ) L, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y ≤
        ENNReal.ofReal (2 * (sinTilt q.angle) ^ 2) := fun q _ => by
      have hsub : {y' : ℝ | (horizSlice q y').Nonempty} ⊆ Set.Icc (q.center 1 - 1) (q.center 1 + 1) := fun y ⟨x, hx⟩ => by
        have hb := q.openRegion_subset_ball hx; unfold normSq2 at hb; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hb
        have hsq : |y - q.center 1| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith only [hb, sq_nonneg (x - q.center 0)]
        have habs : |y - q.center 1| ≤ 1 := by nlinarith only [hsq, abs_nonneg (y - q.center 1)]
        rcases abs_le.mp habs with ⟨a1, a2⟩; exact ⟨by linarith, by linarith⟩
      calc _ ≤ ∫⁻ y : ℝ, ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((sinTilt q.angle) ^ 2) * volume {y' : ℝ | (horizSlice q y').Nonempty} := by
            rw [lintegral_indicator (hhit_meas q), setLIntegral_const]
        _ ≤ ENNReal.ofReal ((sinTilt q.angle) ^ 2) * volume (Set.Icc (q.center 1 - 1) (q.center 1 + 1)) :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le
        _ = ENNReal.ofReal (2 * (sinTilt q.angle) ^ 2) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
    have hv_m : Measurable (fun y : ℝ => volume (vSlice y)) := by
      let SV2 : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) L ×ˢ Set.univ) ∩ (fun p : ℝ × ℝ => vec2 p.1 p.2) ⁻¹' P.void
      have heq : (fun y : ℝ => volume (vSlice y)) = fun y => ∫⁻ x : ℝ, SV2.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) := funext fun y => by
        rw [← lintegral_indicator_one (hvSlice_m y)]
        refine lintegral_congr fun x => ?_
        by_cases hm : x ∈ vSlice y
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show (x, y) ∈ SV2 from ⟨⟨hm.1, Set.mem_univ y⟩, hm.2⟩)]; rfl
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun (h : (x, y) ∈ SV2) => hm ⟨h.1.1, h.2⟩)]
      rw [heq]
      exact Measurable.lintegral_prod_left' (measurable_const.indicator
        ((measurableSet_Icc.prod MeasurableSet.univ).inter (hvoid_m.preimage hvec_c.measurable)))
    have hhalf_mul : ENNReal.ofReal (1 / 2) * volume badLow ≤ ENNReal.ofReal (D + 2 * C_sob * D ^ 2) := by
      calc ENNReal.ofReal (1 / 2) * volume badLow
          = ∫⁻ _y in badLow, ENNReal.ofReal (1 / 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in badLow, (volume (vSlice y) + ∑ q ∈ P.squares,
              ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y) :=
            setLIntegral_mono' hbadLow_meas hbadLow_pt
        _ ≤ ∫⁻ y in Set.Icc (0 : ℝ) L, (volume (vSlice y) + ∑ q ∈ P.squares,
              ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y) :=
            lintegral_mono_set fun y hy => hy.1
        _ = (∫⁻ y in Set.Icc (0 : ℝ) L, volume (vSlice y)) +
              ∑ q ∈ P.squares, ∫⁻ y in Set.Icc (0 : ℝ) L,
                ({y' : ℝ | (horizSlice q y').Nonempty}).indicator (fun _ => ENNReal.ofReal ((sinTilt q.angle) ^ 2)) y := by
            rw [lintegral_add_left hv_m, lintegral_finset_sum_meas P.squares fun q _ => measurable_const.indicator (hhit_meas q)]
        _ ≤ ENNReal.ofReal D + ∑ q ∈ P.squares, ENNReal.ofReal (2 * (sinTilt q.angle) ^ 2) :=
            add_le_add hv_int (Finset.sum_le_sum hs_int)
        _ = ENNReal.ofReal (D + 2 * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum,
              ← ENNReal.ofReal_add hD_pos.le (by positivity)]
        _ ≤ ENNReal.ofReal (D + 2 * C_sob * D ^ 2) :=
            ENNReal.ofReal_le_ofReal (by linarith only [tilt_energy_bound hL P])
    have hmul2 := mul_le_mul_of_nonneg_left hhalf_mul (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal 2)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by norm_num)] at hmul2
    exact hmul2.trans (ENNReal.ofReal_le_ofReal (by linarith only [hbigD]))
  -- Define `M_mid = ⋃_{m < k - 1} [m + 3/8, m + 5/8]` and `G_mid = M_mid \ badLow`
  let M_mid : Set ℝ := ⋃ m ∈ Finset.range (k - 1), Set.Icc ((m : ℝ) + 3 / 8) ((m : ℝ) + 5 / 8)
  let G_mid : Set ℝ := M_mid \ badLow
  have hM_sub : M_mid ⊆ Set.Icc (0 : ℝ) L := fun y hy => by
    simp only [M_mid, Set.mem_iUnion, Finset.mem_range, exists_prop] at hy
    rcases hy with ⟨m, hm, hmy⟩
    have hm_le : (m : ℝ) + 1 ≤ (k : ℝ) - 1 := by
      have : m + 1 ≤ k - 1 := hm
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1; exact h1
    exact ⟨by linarith [hmy.1, Nat.cast_nonneg (α := ℝ) m], by dsimp only [L]; linarith [hmy.2, hm_le, hδ1]⟩
  have hM_disj : (Finset.range (k - 1) : Set ℕ).PairwiseDisjoint fun m => Set.Icc ((m : ℝ) + 3 / 8) ((m : ℝ) + 5 / 8) := by
    intro m1 _ m2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro y h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast hlt
      linarith only [h1.2, h2.1, this]
    · have : (m2 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast hgt
      linarith only [h2.2, h1.1, this]
  have hM_vol : volume M_mid = ENNReal.ofReal ((1 / 4 : ℝ) * ((k : ℝ) - 1)) := by
    rw [measure_biUnion_finset hM_disj fun _ _ => measurableSet_Icc]
    have h1 : ∀ m ∈ Finset.range (k - 1), volume (Set.Icc ((m : ℝ) + 3 / 8) ((m : ℝ) + 5 / 8)) = ENNReal.ofReal (1 / 4) := fun m _ => by
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; congr 1; ring
  have hG_vol_ge : ENNReal.ofReal ((5 / 28 : ℝ) * (k : ℝ)) ≤ volume G_mid := by
    have hsub : M_mid ⊆ G_mid ∪ badLow := fun y hy => by
      by_cases hb : y ∈ badLow; exact Or.inr hb; exact Or.inl ⟨hy, hb⟩
    have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le G_mid badLow)
    rw [hM_vol] at hle
    have hle2 : ENNReal.ofReal ((5 / 28 : ℝ) * (k : ℝ)) + ENNReal.ofReal ((1 / 28 : ℝ) * (k : ℝ)) ≤
        volume G_mid + ENNReal.ofReal ((1 / 28 : ℝ) * (k : ℝ)) := by
      have h1 : ENNReal.ofReal ((5 / 28 : ℝ) * (k : ℝ)) + ENNReal.ofReal ((1 / 28 : ℝ) * (k : ℝ)) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) * ((k : ℝ) - 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hk7R])
      exact (h1.trans hle).trans (add_le_add le_rfl hbadLow_vol)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle2
  -- Corner zone `C_q` covers `G_mid` via `Q_res`
  let cornerZone : UnitSquare → Set ℝ := fun q =>
    {y : ℝ | (cosTilt q.angle - sinTilt q.angle) / 2 ≤ |y - q.center 1| ∧
             |y - q.center 1| < (cosTilt q.angle + sinTilt q.angle) / 2}
  have hC_vol : ∀ q : UnitSquare, volume (cornerZone q) ≤ ENNReal.ofReal (2 * sinTilt q.angle) := fun q => by
    let a := (cosTilt q.angle - sinTilt q.angle) / 2
    let b := (cosTilt q.angle + sinTilt q.angle) / 2
    have hsub : cornerZone q ⊆ Set.Icc (q.center 1 + a) (q.center 1 + b) ∪ Set.Icc (q.center 1 - b) (q.center 1 - a) := fun y hy => by
      simp only [cornerZone, Set.mem_ofPred_eq] at hy
      dsimp only [a, b]
      rcases le_total (q.center 1) y with h | h
      · left; rw [abs_of_nonneg (by linarith)] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · right; rw [abs_of_nonpos (by linarith)] at hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    calc volume (cornerZone q)
        ≤ volume (Set.Icc (q.center 1 + a) (q.center 1 + b)) + volume (Set.Icc (q.center 1 - b) (q.center 1 - a)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ENNReal.ofReal (sinTilt q.angle) + ENNReal.ofReal (sinTilt q.angle) := by
          rw [Real.volume_Icc, Real.volume_Icc]; dsimp only [a, b]; congr 2 <;> ring
      _ = ENNReal.ofReal (2 * sinTilt q.angle) := by
          rw [← ENNReal.ofReal_add (sinTilt_bounds _).1 (sinTilt_bounds _).1]; congr 1; ring
  let Q_res : Finset UnitSquare := P.squares.filter fun q => (cornerZone q ∩ G_mid).Nonempty
  have hG_covered : G_mid ⊆ ⋃ q ∈ Q_res, cornerZone q := fun y hy => by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) L := hM_sub hy.1
    have hcard_ge : k ≤ (hitSet y).card := by
      have hnot : ¬ (hitSet y).card ≤ k - 1 := fun h => hy.2 ⟨hyIcc, h⟩
      omega
    have hdisj_h : (hitSet y : Set UnitSquare).PairwiseDisjoint fun q => horizSlice q y := fun q1 h1 q2 h2 hne => by
      change Disjoint _ _; rw [Set.disjoint_left]; intro x hx1 hx2
      exact Set.disjoint_left.mp (P.pairwiseDisjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne) hx1 hx2
    have hsum_le_L : ∑ q ∈ hitSet y, (volume (horizSlice q y)).toReal ≤ L := by
      have hsub_I : ⋃ q ∈ hitSet y, horizSlice q y ⊆ Set.Icc (0 : ℝ) L := fun x hx => by
        simp only [Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨q, hq, hxq⟩
        have hb := P.inBox q (Finset.mem_filter.mp hq).1 (vec2 x y) hxq
        exact ⟨hb.1, hb.2.1⟩
      have hmeas_sum : ∑ q ∈ hitSet y, volume (horizSlice q y) ≤ ENNReal.ofReal L := by
        rw [← measure_biUnion_finset hdisj_h fun q _ => (openRegion_slice_props q).1 y,
          show ENNReal.ofReal L = volume (Set.Icc (0 : ℝ) L) by rw [Real.volume_Icc, sub_zero]]
        exact measure_mono hsub_I
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_sum
      rw [ENNReal.toReal_ofReal hL.le, ENNReal.toReal_sum fun q _ => by
        have hv := ((openRegion_slice_props q).2.2.2.1 y).1
        exact (hv.trans_lt ENNReal.ofReal_lt_top).ne] at hto
      exact hto
    have hex_small : ∃ q ∈ hitSet y, (volume (horizSlice q y)).toReal < 1 := by
      by_contra hall; push Not at hall
      have hge : ((hitSet y).card : ℝ) ≤ ∑ q ∈ hitSet y, (volume (horizSlice q y)).toReal := by
        calc ((hitSet y).card : ℝ) = ∑ _q ∈ hitSet y, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ q ∈ hitSet y, (volume (horizSlice q y)).toReal := Finset.sum_le_sum hall
      have hk_le : (k : ℝ) ≤ ((hitSet y).card : ℝ) := by exact_mod_cast hcard_ge
      dsimp only [L] at hsum_le_L; linarith only [hk_le, hge, hsum_le_L, hδ0]
    rcases hex_small with ⟨q, hq, hq_lt1⟩
    have hqP : q ∈ P.squares := (Finset.mem_filter.mp hq).1
    have hq_ne : (horizSlice q y).Nonempty := (Finset.mem_filter.mp hq).2
    have hq_open : IsOpen (horizSlice q y) :=
      q.openRegion_isOpen.preimage (hvec_c.comp (continuous_id.prodMk continuous_const))
    have hq_vol_pos : 0 < (volume (horizSlice q y)).toReal := by
      have hpos : 0 < volume (horizSlice q y) := hq_open.measure_pos volume hq_ne
      have hfin : volume (horizSlice q y) ≠ ⊤ := (((openRegion_slice_props q).2.2.2.1 y).1.trans_lt ENNReal.ofReal_lt_top).ne
      exact ENNReal.toReal_pos hpos.ne' hfin
    have hcy : y ∈ cornerZone q := ((openRegion_slice_props q).2.2.2.1 y).2.2 hq_vol_pos hq_lt1
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨q, Finset.mem_filter.mpr ⟨hqP, ⟨y, hcy, hy⟩⟩, hcy⟩
  have hk_le_Qres : (5 / 28 : ℝ) * (k : ℝ) ≤ ∑ q ∈ Q_res, 2 * sinTilt q.angle := by
    have he : ENNReal.ofReal ((5 / 28 : ℝ) * (k : ℝ)) ≤ ENNReal.ofReal (∑ q ∈ Q_res, 2 * sinTilt q.angle) := by
      calc ENNReal.ofReal ((5 / 28 : ℝ) * (k : ℝ))
          ≤ volume G_mid := hG_vol_ge
        _ ≤ volume (⋃ q ∈ Q_res, cornerZone q) := measure_mono hG_covered
        _ ≤ ∑ q ∈ Q_res, volume (cornerZone q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ q ∈ Q_res, ENNReal.ofReal (2 * sinTilt q.angle) := Finset.sum_le_sum fun q _ => hC_vol q
        _ = ENNReal.ofReal (∑ q ∈ Q_res, 2 * sinTilt q.angle) :=
            (ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (by norm_num) (sinTilt_bounds _).1).symm
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun q _ => mul_nonneg (by norm_num) (sinTilt_bounds _).1)).mp he
  -- Split `Q_res` at `sinTilt q.angle ≤ 1 / 100`
  let Q_big := Q_res.filter fun q => 1 / 100 < sinTilt q.angle
  let Q_small := Q_res.filter fun q => sinTilt q.angle ≤ 1 / 100
  have hQ_split : ∑ q ∈ Q_res, 2 * sinTilt q.angle =
      (∑ q ∈ Q_big, 2 * sinTilt q.angle) + ∑ q ∈ Q_small, 2 * sinTilt q.angle := by
    rw [← Finset.sum_filter_add_sum_filter_not Q_res (fun q => 1 / 100 < sinTilt q.angle)]
    congr 2; ext q; simp only [Q_small, Finset.mem_filter, not_lt]
  have hQbig_le : ∑ q ∈ Q_big, 2 * sinTilt q.angle ≤ 200 * C_sob * D ^ 2 := by
    have h1 : ∑ q ∈ Q_big, 2 * sinTilt q.angle ≤ 200 * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ q ∈ Q_big, 2 * sinTilt q.angle
          ≤ ∑ q ∈ Q_big, 200 * (sinTilt q.angle) ^ 2 := Finset.sum_le_sum fun q hq => by
            have hgt := (Finset.mem_filter.mp hq).2; nlinarith only [hgt]
        _ ≤ ∑ q ∈ P.squares, 200 * (sinTilt q.angle) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun _ _ _ => by positivity
    have hsob := tilt_energy_bound hL P
    linarith only [h1, hsob]
  -- Dispatch the small-`L` branch of `phase_defect_area_bound` before bounding `Q_small`
  rcases phase_defect_area_bound hk hδ0 hδ1 P (by norm_num : (0 : ℝ) < 5 / 3) with hsmallL | hdef_both
  · have hD13_gt : beta_def * (k : ℝ) < D ^ ((1 : ℝ) / 3) := by
      have hL_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
      have hstep : (1 / 2 : ℝ) * (k : ℝ) < (1 / 2 / beta_def) * D ^ ((1 : ℝ) / 3) :=
        lt_of_le_of_lt hL_ge (hsmallL.trans_le (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hδ1 beta_def_pos.le) (Real.rpow_nonneg hD_pos.le _)))
      have hmul := mul_lt_mul_of_pos_left hstep (by have := beta_def_pos; positivity : 0 < 2 * beta_def)
      have heq : 2 * beta_def * ((1 / 2 / beta_def) * D ^ ((1 : ℝ) / 3)) = D ^ ((1 : ℝ) / 3) := by
        field_simp [beta_def_pos.ne']
      linarith only [hmul, heq]
    have hD_ge : beta_def ^ 3 * (k : ℝ) ^ 3 ≤ D := by
      have hpow := pow_le_pow_left₀ (by have := beta_def_pos; positivity) hD13_gt.le 3
      rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hD_pos.le,
        show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    have hk_pow : 8 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) ^ 3 := by
      have hk2 : (8 : ℝ) ≤ (k : ℝ) ^ ((21 : ℝ) / 8) := by
        calc (8 : ℝ) ≤ (7 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (k : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hk7R 2
          _ = (k : ℝ) ^ ((2 : ℝ)) := (Real.rpow_natCast (k : ℝ) 2).symm
          _ ≤ (k : ℝ) ^ ((21 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num)
      have h3 : (k : ℝ) ^ ((21 : ℝ) / 8) * (k : ℝ) ^ ((3 : ℝ) / 8) = (k : ℝ) ^ 3 := by
        rw [← Real.rpow_add hk_pos, show (21 : ℝ) / 8 + 3 / 8 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [← h3]; exact mul_le_mul_of_nonneg_right hk2 (Real.rpow_nonneg hk_pos.le _)
    have hc1_le_r : c_phase1 ≤ r_phase1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc1_le_b : c_phase1 ≤ 8 * beta_def ^ 3 := hc1_le_r.trans r_phase1_branch_bounds.2.2.2
    calc c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)
        ≤ (8 * beta_def ^ 3) * (k : ℝ) ^ ((3 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hc1_le_b (Real.rpow_nonneg hk_pos.le _)
      _ = beta_def ^ 3 * (8 * (k : ℝ) ^ ((3 : ℝ) / 8)) := by ring
      _ ≤ beta_def ^ 3 * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hk_pow (pow_nonneg beta_def_pos.le 3)
      _ ≤ D := hD_ge
  -- Bound `Q_small`: every `q ∈ Q_small` has `q.innerBox125 ⊆ {(x, y) ∈ box0L L | x ∈ Z_vert P y (5/3)}`
  let B_def_val : ℝ := C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ ((5 : ℝ) / 3)
  have hBdef_nn : 0 ≤ B_def_val := by
    dsimp only [B_def_val]; have := C_def_d2_pos; have := C_def_1_pos; have := C_def_53_pos; positivity
  have hQsmall_le : ∑ q ∈ Q_small, 2 * sinTilt q.angle ≤ (5 / 8 : ℝ) * C_con * B_def_val * D := by
    have hdef := hdef_both.2
    have hu_props := uHoriz_uVert_props P
    have hsT := sTilde_props hL P
    let supY_s : ℝ → ℝ := fun y => (1 / 2 : ℝ) * ∫ s : ℝ, |sTilde_d1 P 0 (vec2 s y)|
    have hsupY_nn : ∀ y, 0 ≤ supY_s y := fun y => mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
    have hdsT_prod : Integrable (fun p : ℝ × ℝ => |sTilde_d1 P 0 (vec2 p.1 p.2)|) volume := by
      have h := fin2EquivProd_measurePreserving.symm.integrable_comp_of_integrable (hsT.2.2.2.2.2.2.1 0).1.abs
      refine h.congr (Eventually.of_forall fun p => ?_)
      have heq : fin2EquivProd.symm p = vec2 p.1 p.2 := by ext i; fin_cases i <;> rfl
      rw [Function.comp_apply, heq]
    have hsupY_int : Integrable supY_s volume ∧ ∫ y, supY_s y ≤ (1 / 2 : ℝ) * C_con * D := by
      refine ⟨(Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdsT_prod).integral_prod_right.const_mul (1 / 2 : ℝ), ?_⟩
      dsimp only [supY_s]
      rw [integral_const_mul, ← integral_prod_symm (f := fun p : ℝ × ℝ => |sTilde_d1 P 0 (vec2 p.1 p.2)|)
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdsT_prod), ← Measure.volume_eq_prod,
        ← fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => |sTilde_d1 P 0 (vec2 p.1 p.2)|)]
      have heq : ∫ x : Fin 2 → ℝ, |sTilde_d1 P 0 (vec2 (fin2EquivProd x).1 (fin2EquivProd x).2)| = ∫ x, |sTilde_d1 P 0 x| :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
      rw [heq]; linarith only [(hsT.2.2.2.2.2.2.1 0).2]
    have hsT_le_supY : ∀ x y : ℝ, sTilde P (vec2 x y) ≤ supY_s y := fun x y => by
      have h1 := ftc_1d_abs_le_half_L1 (f := fun s => sTilde P (vec2 s y)) (f' := fun s => sTilde_d1 P 0 (vec2 s y))
        (R := L + 3) (by linarith)
        (fun s => by
          have h0 : HasDerivAt (fun r : ℝ => sTilde P (vec2 s y + r • stdBasis2 0)) (sTilde_d1 P 0 (vec2 s y)) (s - s) := by
            simpa only [sub_self] using hsT.2.2.2.2.2.1 0 (vec2 s y)
          have hg : HasDerivAt (fun r : ℝ => r - s) 1 s := by simpa using (hasDerivAt_id' s).sub_const s
          have hc := HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hg
          change HasDerivAt (fun r => sTilde P (vec2 s y + (r - s) • stdBasis2 0)) _ s at hc
          have hfn : (fun r => sTilde P (vec2 s y + (r - s) • stdBasis2 0)) = fun r => sTilde P (vec2 r y) := funext fun r => by
            congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn] at hc; exact hc.congr_deriv (mul_one _))
        ((hsT.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const)))
        (fun s hs => hsT.2.2.2.1 (vec2 s y) (le_trans (by rw [vec2_zero]; linarith) (le_max_left _ _))) x
      rw [abs_of_nonneg (hsT.2.2.1 _).1] at h1; exact h1
    have hQsmall_in_Z : ∀ q ∈ Q_small, ∀ p ∈ q.innerBox125, p 0 ∈ Z_vert P (p 1) (5 / 3) := fun q hq p hp125 => by
      have hp : p ∈ q.openRegion := q.innerBox125_props.2.1 hp125
      have hqR := (Finset.mem_filter.mp hq).1
      have hqP : q ∈ P.squares := (Finset.mem_filter.mp hqR).1
      have hqs : sinTilt q.angle ≤ 1 / 100 := (Finset.mem_filter.mp hq).2
      rcases (Finset.mem_filter.mp hqR).2 with ⟨y_star, hy_c, hy_g⟩
      have hbox := P.inBox q hqP p hp
      refine ⟨⟨hbox.1, hbox.2.1⟩, ?_⟩
      have hM : y_star ∈ M_mid := hy_g.1
      simp only [M_mid, Set.mem_iUnion, Finset.mem_range, exists_prop] at hM
      rcases hM with ⟨m, _, hmy⟩
      have hcs := cosTilt_sq_add_sinTilt_sq q.angle
      have hb := sinTilt_bounds q.angle
      have h1mc : 0 ≤ 1 - cosTilt q.angle ∧ 1 - cosTilt q.angle ≤ (sinTilt q.angle) ^ 2 := by
        have hnn : 0 ≤ cosTilt q.angle := le_trans (by positivity) hb.2.2.1
        exact ⟨by linarith only [hb.2.2.2], by nlinarith only [hcs, hnn]⟩
      have h1mc_num : 1 - cosTilt q.angle ≤ 1 / 10000 := by
        have hsq : (sinTilt q.angle) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hb.1 hqs 2
        linarith only [h1mc.2, hsq]
      have hdy_mid : 49 / 100 ≤ |y_star - q.center 1| ∧ |y_star - q.center 1| ≤ 51 / 100 := by
        constructor <;> linarith only [hy_c.1, hy_c.2, h1mc.1, h1mc_num, hqs, hb.1]
      have hc1_near_int : ∃ n0 : ℤ, |q.center 1 - (n0 : ℝ)| ≤ 27 / 200 := by
        rcases le_total (q.center 1) y_star with hle | hle
        · rw [abs_of_nonneg (by linarith)] at hdy_mid
          refine ⟨(m : ℤ), abs_le.mpr ⟨by push_cast; linarith [hmy.1, hdy_mid.2], by push_cast; linarith [hmy.2, hdy_mid.1]⟩⟩
        · rw [abs_of_nonpos (by linarith)] at hdy_mid
          refine ⟨(m : ℤ) + 1, abs_le.mpr ⟨by push_cast; linarith [hmy.1, hdy_mid.1], by push_cast; linarith [hmy.2, hdy_mid.2]⟩⟩
      rcases hc1_near_int with ⟨n0, hn0⟩
      have hdrift : |(p 1 - q.canonLocal p 1) - q.center 1| ≤ 1 / 100 := by
        have hball := q.openRegion_subset_ball hp; unfold normSq2 at hball; simp only [Pi.sub_apply] at hball
        have hp0 : |p 0 - q.center 0| ≤ 3 / 4 := by
          have hsq : |p 0 - q.center 0| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith only [hball, sq_nonneg (p 1 - q.center 1)]
          nlinarith only [hsq, abs_nonneg (p 0 - q.center 0)]
        have hp1 : |p 1 - q.center 1| ≤ 3 / 4 := by
          have hsq : |p 1 - q.center 1| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith only [hball, sq_nonneg (p 0 - q.center 0)]
          nlinarith only [hsq, abs_nonneg (p 1 - q.center 1)]
        have hform : (p 1 - q.canonLocal p 1) - q.center 1 =
            signedSin q.angle * (p 0 - q.center 0) + (1 - cosTilt q.angle) * (p 1 - q.center 1) := by
          unfold UnitSquare.canonLocal; simp [vec2]; ring
        rw [hform]
        have htri := abs_add_le (signedSin q.angle * (p 0 - q.center 0)) ((1 - cosTilt q.angle) * (p 1 - q.center 1))
        rw [abs_mul, abs_mul, abs_signedSin_eq, abs_of_nonneg h1mc.1] at htri
        have ha := mul_le_mul hqs hp0 (abs_nonneg _) (by norm_num)
        have hb' := mul_le_mul h1mc_num hp1 (abs_nonneg _) (by norm_num)
        linarith only [htri, ha, hb']
      have hsep : ∀ n : ℤ, (1 / 3 : ℝ) ≤ |(p 1 - q.canonLocal p 1 - 1 / 2) - (n : ℝ)| := fun n => by
        have hint : (1 / 2 : ℝ) ≤ |(n0 : ℝ) - ((n : ℝ) + 1 / 2)| := by
          rcases le_or_gt n0 n with hle | hgt
          · have hR : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonpos (by linarith)]; linarith
          · have hR : (n : ℝ) + 1 ≤ (n0 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        have htri1 := abs_add_le ((n0 : ℝ) - q.center 1) (q.center 1 - (p 1 - q.canonLocal p 1))
        have htri2 := abs_add_le ((n0 : ℝ) - (p 1 - q.canonLocal p 1)) ((p 1 - q.canonLocal p 1 - 1 / 2) - (n : ℝ))
        have heq1 : ((n0 : ℝ) - q.center 1) + (q.center 1 - (p 1 - q.canonLocal p 1)) = (n0 : ℝ) - (p 1 - q.canonLocal p 1) := by ring
        have heq2 : ((n0 : ℝ) - (p 1 - q.canonLocal p 1)) + ((p 1 - q.canonLocal p 1 - 1 / 2) - (n : ℝ)) = (n0 : ℝ) - ((n : ℝ) + 1 / 2) := by ring
        rw [heq1, abs_sub_comm (n0 : ℝ) (q.center 1), abs_sub_comm (q.center 1) (p 1 - q.canonLocal p 1)] at htri1
        rw [heq2] at htri2
        linarith only [hint, htri1, htri2, hn0, hdrift]
      have hp_eq : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
      rw [hp_eq, (hu_props.2.2.2.1 q hqP p hp).2]
      have hlb := norm_cexp_twoPi_sub_one_ge (d := 1 / 3) (by norm_num) (by norm_num) hsep
      have hnum : (5 / 3 : ℝ) ≤ 2 * (3 * (1 / 3 : ℝ) - (3 * (1 / 3 : ℝ)) ^ 3 / 6) := by norm_num
      simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hnum.trans hlb
    -- Integrate `(25 / 12) * supY_s (p 1)` over `⋃ q ∈ Q_small, q.innerBox125` via Tonelli
    let U : Set (Fin 2 → ℝ) := ⋃ q ∈ Q_small, q.innerBox125
    have hU_m : MeasurableSet U := Finset.measurableSet_biUnion Q_small fun q _ => q.innerBox125_props.1
    have hQsmall_disj : (Q_small : Set UnitSquare).PairwiseDisjoint UnitSquare.innerBox125 := fun q1 h1 q2 h2 hne =>
      (P.pairwiseDisjoint (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1 hne).mono q1.innerBox125_props.2.1 q2.innerBox125_props.2.1
    have hsum_e : ENNReal.ofReal (∑ q ∈ Q_small, 2 * sinTilt q.angle) ≤
        ENNReal.ofReal ((5 / 8 : ℝ) * C_con * B_def_val * D) := by
      have h1 : ENNReal.ofReal (∑ q ∈ Q_small, 2 * sinTilt q.angle) ≤ ∫⁻ p in U, ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (p 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (by norm_num) (sinTilt_bounds _).1,
          lintegral_biUnion_finset hQsmall_disj fun q _ => q.innerBox125_props.1]
        refine Finset.sum_le_sum fun q hq => ?_
        have hqP : q ∈ P.squares := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hvol_ge : ENNReal.ofReal (24 / 25 : ℝ) ≤ volume q.innerBox125 := by
          rw [q.innerBox125_props.2.2.1]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc ENNReal.ofReal (2 * sinTilt q.angle)
            = ENNReal.ofReal ((25 / 12 : ℝ) * sinTilt q.angle) * ENNReal.ofReal (24 / 25 : ℝ) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sinTilt_bounds _).1)]; congr 1; ring
          _ ≤ ENNReal.ofReal ((25 / 12 : ℝ) * sinTilt q.angle) * volume q.innerBox125 :=
              mul_le_mul_of_nonneg_left hvol_ge bot_le
          _ = ∫⁻ _p in q.innerBox125, ENNReal.ofReal ((25 / 12 : ℝ) * sinTilt q.angle) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ p in q.innerBox125, ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (p 1)) :=
              setLIntegral_mono' q.innerBox125_props.1 fun p hp => ENNReal.ofReal_le_ofReal (by
                have heq_s := sTilde_eq_on_innerBox125 P hqP hp
                have hsup := hsT_le_supY (p 0) (p 1)
                have hpeq : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
                rw [hpeq, heq_s] at hsup; linarith only [hsup])
      refine h1.trans ?_
      have hsupY_m : Measurable (fun p : Fin 2 → ℝ => U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) p) := by
        have hm1 : Measurable supY_s :=
          measurable_const.mul (StronglyMeasurable.integral_prod_right
            (f := fun y s => |sTilde_d1 P 0 (vec2 s y)|)
            ((hsT.2.1 0).comp (hvec_c.comp continuous_swap)).abs.stronglyMeasurable).measurable
        exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (hm1.comp (measurable_pi_apply 1)))).indicator hU_m
      rw [← lintegral_indicator hU_m]
      have hcongr : ∫⁻ p : ℝ × ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 p.1 p.2) =
          ∫⁻ p : Fin 2 → ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) p := by
        have hc := fin2EquivProd_measurePreserving.lintegral_comp_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 p.1 p.2))
        rw [← hc]; refine lintegral_congr fun p => ?_; rw [vec2_fin2EquivProd]
      rw [← hcongr, Measure.volume_eq_prod,
        lintegral_prod_symm (f := fun p : ℝ × ℝ => U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 p.1 p.2))
          (hsupY_m.comp hvec_c.measurable).aemeasurable]
      have hslice_y : ∀ y : ℝ, ∫⁻ x : ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 x y) ≤
          ENNReal.ofReal ((5 / 4 : ℝ) * B_def_val) * ENNReal.ofReal (supY_s y) := fun y => by
        by_cases hy : y ∈ Set.Icc (0 : ℝ) L
        · have hpt_x : ∀ x : ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 x y) ≤
              (Z_vert P y (5 / 3)).indicator (fun _ => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s y)) x := fun x => by
            by_cases hm : vec2 x y ∈ U
            · simp only [U, Set.mem_iUnion, exists_prop] at hm
              rcases hm with ⟨q, hq, hxq⟩
              have hz : x ∈ Z_vert P y (5 / 3) := by
                have h := hQsmall_in_Z q hq (vec2 x y) hxq; simpa only [vec2_zero, vec2_one] using h
              rw [Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨q, hq, hxq⟩), Set.indicator_of_mem hz, vec2_one]
            · rw [Set.indicator_of_notMem hm]; exact bot_le
          calc ∫⁻ x : ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 x y)
              ≤ ∫⁻ x : ℝ, (Z_vert P y (5 / 3)).indicator (fun _ => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s y)) x := lintegral_mono hpt_x
            _ = ENNReal.ofReal ((25 / 12 : ℝ) * supY_s y) * volume (Z_vert P y (5 / 3)) := by
                rw [lintegral_indicator (hdef y hy).1, setLIntegral_const]
            _ ≤ ENNReal.ofReal ((25 / 12 : ℝ) * supY_s y) * ENNReal.ofReal (B_def_val / (5 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left (hdef y hy).2 bot_le
            _ = ENNReal.ofReal ((5 / 4 : ℝ) * B_def_val) * ENNReal.ofReal (supY_s y) := by
                rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal (25 / 12 : ℝ)), mul_assoc,
                  ← ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal (supY_s y))]
                congr 2; ring
        · have hzero : ∀ x : ℝ, U.indicator (fun z => ENNReal.ofReal ((25 / 12 : ℝ) * supY_s (z 1))) (vec2 x y) = 0 := fun x =>
            Set.indicator_of_notMem (fun hm => by
              simp only [U, Set.mem_iUnion, exists_prop] at hm
              rcases hm with ⟨q, hq, hxq⟩
              have hqP : q ∈ P.squares := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              have hb := P.inBox q hqP (vec2 x y) (q.innerBox125_props.2.1 hxq)
              exact hy ⟨hb.2.2.1, hb.2.2.2⟩) _
          simp_rw [hzero]; simp
      calc _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal ((5 / 4 : ℝ) * B_def_val) * ENNReal.ofReal (supY_s y) := lintegral_mono hslice_y
        _ = ENNReal.ofReal ((5 / 4 : ℝ) * B_def_val) * ∫⁻ y : ℝ, ENNReal.ofReal (supY_s y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((5 / 4 : ℝ) * B_def_val) * ENNReal.ofReal ((1 / 2 : ℝ) * C_con * D) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hsupY_int.1 (Eventually.of_forall hsupY_nn)]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsupY_int.2) bot_le
        _ = ENNReal.ofReal ((5 / 8 : ℝ) * C_con * B_def_val * D) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by have := C_con_pos; positivity)).mp hsum_e
  -- Rearrange `k ≤ M1_1 * D + M1_2 * D^2 + M1_83 * D^(8/3)` via `(1/100, 97/100, 2/100)` split
  let M1_1 : ℝ := (7 / 8 : ℝ) * C_con * C_def_d2
  let M1_2 : ℝ := 1120 * C_sob + (7 / 2 : ℝ) * C_con * C_def_1
  let M1_83 : ℝ := (7 / 2 : ℝ) * C_con * C_def_53
  have hk_sum : (k : ℝ) ≤ M1_1 * D + M1_2 * D ^ 2 + M1_83 * D ^ ((8 : ℝ) / 3) := by
    have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith only [hδ0, hδ1]
    have hD83 : D ^ ((5 : ℝ) / 3) * D = D ^ ((8 : ℝ) / 3) := by
      conv_lhs => arg 2; rw [← Real.rpow_one D]
      rw [← Real.rpow_add hD_pos]; norm_num
    have hQsmall' : (28 / 5 : ℝ) * ((5 / 8 : ℝ) * C_con * B_def_val * D) ≤
        M1_1 * D + ((7 / 2 : ℝ) * C_con * C_def_1) * D ^ 2 + M1_83 * D ^ ((8 : ℝ) / 3) := by
      dsimp only [B_def_val, M1_1, M1_83]
      have h1 : (7 / 2 : ℝ) * C_con * C_def_d2 * δ ^ 2 * D ≤ (7 / 8 : ℝ) * C_con * C_def_d2 * D := by
        have hnn : 0 ≤ (7 / 2 : ℝ) * C_con * C_def_d2 * D := by have := C_con_pos; have := C_def_d2_pos; positivity
        nlinarith only [hδ2, hnn]
      have hexp : (28 / 5 : ℝ) * ((5 / 8 : ℝ) * C_con * (C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ ((5 : ℝ) / 3)) * D) =
          (7 / 2 : ℝ) * C_con * C_def_d2 * δ ^ 2 * D + ((7 / 2 : ℝ) * C_con * C_def_1) * D ^ 2 +
          (7 / 2 : ℝ) * C_con * C_def_53 * (D ^ ((5 : ℝ) / 3) * D) := by ring
      rw [hexp, hD83]; linarith only [h1]
    dsimp only [M1_2]
    linarith only [hk_le_Qres, hQ_split, hQbig_le, hQsmall_le, hQsmall']
  have hc1_le_r : c_phase1 ≤ r_phase1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases le_or_gt ((1 / 100 : ℝ) * (k : ℝ)) (M1_1 * D) with h1 | h1
  · have hM1_pos : 0 < M1_1 := by dsimp only [M1_1]; have := C_con_pos; have := C_def_d2_pos; positivity
    have hk58 : (3 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 8) := by
        have hpow : (3 : ℝ) ^ (8 : ℕ) ≤ (k : ℝ) ^ (5 : ℕ) :=
          (by norm_num : (3 : ℝ) ^ (8 : ℕ) ≤ (7 : ℝ) ^ (5 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hk7R 5)
        have hL : (3 : ℝ) = ((3 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hR : (k : ℝ) ^ ((5 : ℝ) / 8) = ((k : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        calc (3 : ℝ) = ((3 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := hL
          _ ≤ ((k : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
          _ = (k : ℝ) ^ ((5 : ℝ) / 8) := hR.symm
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hk_pos.le ((3 : ℝ) / 8))
      rw [← Real.rpow_add hk_pos, show (5 : ℝ) / 8 + 3 / 8 = 1 by norm_num, Real.rpow_one] at hmul
      exact hmul
    have hc_le : c_phase1 ≤ 3 / (100 * M1_1) := hc1_le_r.trans r_phase1_branch_bounds.1
    have hD_ge : (1 / (100 * M1_1)) * (k : ℝ) ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h1]
    calc c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)
        ≤ (3 / (100 * M1_1)) * (k : ℝ) ^ ((3 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hk_pos.le _)
      _ = (1 / (100 * M1_1)) * (3 * (k : ℝ) ^ ((3 : ℝ) / 8)) := by ring
      _ ≤ (1 / (100 * M1_1)) * (k : ℝ) := mul_le_mul_of_nonneg_left hk58 (by positivity)
      _ ≤ D := hD_ge
  rcases le_or_gt ((97 / 100 : ℝ) * (k : ℝ)) (M1_2 * D ^ 2) with h2 | h2
  · have hM2_pos : 0 < M1_2 := by dsimp only [M1_2]; have := C_sob_pos; have := C_con_pos; have := C_def_1_pos; positivity
    have hk14 : (8 / 5 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) := by
      have h85 : (8 / 5 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have hpow : (8 / 5 : ℝ) ^ (4 : ℕ) ≤ (k : ℝ) := by linarith only [hk7R, show (8 / 5 : ℝ) ^ (4 : ℕ) ≤ 7 by norm_num]
        have hL : (8 / 5 : ℝ) = ((8 / 5 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (8 / 5 : ℝ) = ((8 / 5 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := hL
          _ ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right h85 (Real.rpow_nonneg hk_pos.le ((3 : ℝ) / 4))
      rw [← Real.rpow_add hk_pos, show (1 : ℝ) / 4 + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
      exact hmul
    have hc_sq : c_phase1 ^ 2 ≤ 194 / (125 * M1_2) :=
      (pow_le_pow_left₀ c_phase1_pos.le hc1_le_r 2).trans r_phase1_branch_bounds.2.1
    have hD2_ge : (97 / (100 * M1_2)) * (k : ℝ) ≤ D ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h2]
    have hsq_le : (c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ D ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((3 : ℝ) / 8)) 2, ← Real.rpow_mul hk_pos.le,
        show (3 : ℝ) / 8 * (2 : ℕ) = 3 / 4 by norm_num]
      calc c_phase1 ^ 2 * (k : ℝ) ^ ((3 : ℝ) / 4)
          ≤ (194 / (125 * M1_2)) * (k : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hc_sq (Real.rpow_nonneg hk_pos.le _)
        _ = (97 / (100 * M1_2)) * ((8 / 5 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ (97 / (100 * M1_2)) * (k : ℝ) := mul_le_mul_of_nonneg_left hk14 (by positivity)
        _ ≤ D ^ 2 := hD2_ge
    nlinarith only [hsq_le, hD_pos, c_phase1_pos, Real.rpow_nonneg hk_pos.le ((3 : ℝ) / 8)]
  · have hM83_pos : 0 < M1_83 := by dsimp only [M1_83]; have := C_con_pos; have := C_def_53_pos; positivity
    have h3 : (1 / 50 : ℝ) * (k : ℝ) ≤ M1_83 * D ^ ((8 : ℝ) / 3) := by linarith only [hk_sum, h1, h2]
    have hD83_ge : (1 / (50 * M1_83)) * (k : ℝ) ≤ D ^ ((8 : ℝ) / 3) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h3]
    have hc_pow : c_phase1 ^ ((8 : ℝ) / 3) ≤ 1 / (50 * M1_83) :=
      (Real.rpow_le_rpow c_phase1_pos.le hc1_le_r (by norm_num)).trans r_phase1_branch_bounds.2.2.1
    have hpow_le : (c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)) ^ ((8 : ℝ) / 3) ≤ D ^ ((8 : ℝ) / 3) := by
      rw [Real.mul_rpow c_phase1_pos.le (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le,
        show (3 : ℝ) / 8 * (8 / 3) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hc_pow hk_pos.le).trans hD83_ge
    exact (Real.rpow_le_rpow_iff (mul_nonneg c_phase1_pos.le (Real.rpow_nonneg hk_pos.le _))
      hD_pos.le (by norm_num : (0 : ℝ) < 8 / 3)).mp hpow_le

/-! ## Section 3: Phase II Lower Bound (`min(k δ, k^(6/11) δ^(3/11))`) -/

/-- **Phase II Lower Bound (`phase_II_lower_bound`)**: for every integer `k ≥ 2`, `δ ∈ (0, 35/100]`,
and packing `P : Packing (k - δ)`, `c_phase2 * min (k * δ) (k^(6/11) * δ^(3/11)) ≤ wastedArea P`. -/
theorem phase_II_lower_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 35 / 100)
    (P : Packing ((k : ℝ) - δ)) :
    c_phase2 * min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) ≤ wastedArea P := by
  classical
  let L : ℝ := (k : ℝ) - δ
  let D : ℝ := wastedArea P
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hδhalf : δ ≤ 1 / 2 := hδ1.trans (by norm_num)
  have hL_ge : (33 / 40 : ℝ) * (k : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hL_ge_half : (1 / 2 : ℝ) * (k : ℝ) ≤ L := by linarith only [hL_ge, hk_pos]
  have hL : 0 < L := by linarith only [hL_ge, hk_pos]
  have hD_floor : c_floor ≤ D := wastedArea_pos_floor hk hδ0 hδhalf P
  have hD_pos : 0 < D := lt_of_lt_of_le c_floor_pos hD_floor
  let τ : ℝ := 4 * C_AS * D / L
  let a : ℝ := 16 * τ
  have hτ0 : 0 < τ := by dsimp only [τ]; have := C_AS_pos; positivity
  have ha0 : 0 < a := by dsimp only [a]; positivity
  -- Case 1: `a > 1 / 100`
  by_cases habig : (1 / 100 : ℝ) < a
  · have hD_big : (33 : ℝ) * (k : ℝ) / (256000 * C_AS) ≤ D := by
      have h1 : (1 / 100 : ℝ) * L < 64 * C_AS * D := by
        have h' : (1 / 100 : ℝ) < 64 * C_AS * D / L := by
          dsimp only [a, τ] at habig; linarith only [habig, show 16 * (4 * C_AS * D / L) = 64 * C_AS * D / L by ring]
        exact (lt_div_iff₀ hL).mp h'
      rw [div_le_iff₀ (mul_pos (by norm_num) C_AS_pos)]
      nlinarith only [h1, hL_ge]
    have hc2 : c_phase2 ≤ 33 / (89600 * C_AS) := min_le_left _ _
    have hmin_le : min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) ≤ (35 / 100 : ℝ) * (k : ℝ) :=
      (min_le_left _ _).trans (by nlinarith only [hk_pos, hδ1])
    have hmin_nn : 0 ≤ min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) :=
      le_min (mul_nonneg hk_pos.le hδ0.le) (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _))
    calc c_phase2 * min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))
        ≤ (33 / (89600 * C_AS)) * ((35 / 100 : ℝ) * (k : ℝ)) :=
          mul_le_mul hc2 hmin_le hmin_nn (by have := C_AS_pos; positivity)
      _ = 33 * (k : ℝ) / (256000 * C_AS) := by ring
      _ ≤ D := hD_big
  -- Case 2: `a ≤ 1 / 100`
  push Not at habig
  have hτ_small : τ ≤ 1 / 20 := by dsimp only [a] at habig; linarith only [habig]
  have ha1 : a ≤ 1 / 8 := habig.trans (by norm_num)
  have hps := projection_surplus_ineq hk hδ0 hδhalf P hD_pos hτ_small
  rcases fixed_phase_harmonic_flux hk hδ0 hδhalf ha0 ha1 P with ⟨b, hb_r, hb_z, hb_col, hb_flux⟩
  -- Dispatch the small-`L` branch of `A_003_card_bound`
  rcases A_003_card_bound hk hδ0 hδhalf P with hsmallL | hA_card
  · have hD13_gt : (beta_def / 2) * ((k : ℝ) / δ) < D ^ ((1 : ℝ) / 3) := by
      have hstep : (1 / 2 : ℝ) * (k : ℝ) < (δ / beta_def) * D ^ ((1 : ℝ) / 3) := lt_of_le_of_lt hL_ge_half hsmallL
      have hmul := mul_lt_mul_of_pos_left hstep (by have := beta_def_pos; positivity : 0 < beta_def / δ)
      have heq1 : beta_def / δ * ((1 / 2 : ℝ) * (k : ℝ)) = (beta_def / 2) * ((k : ℝ) / δ) := by ring
      have heq2 : beta_def / δ * ((δ / beta_def) * D ^ ((1 : ℝ) / 3)) = D ^ ((1 : ℝ) / 3) := by
        field_simp [beta_def_pos.ne', hδ0.ne']
      linarith only [hmul, heq1, heq2]
    have hD_ge : (beta_def / 2) ^ 3 * ((k : ℝ) / δ) ^ 3 ≤ D := by
      have hpow := pow_le_pow_left₀ (by have := beta_def_pos; positivity) hD13_gt.le 3
      rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hD_pos.le,
        show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    have hkd_ge : 264 * ((k : ℝ) * δ) ≤ ((k : ℝ) / δ) ^ 3 := by
      have hδ4 : δ ^ 4 ≤ (35 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hδ0.le hδ1 4
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
      rw [div_pow, le_div_iff₀ (pow_pos hδ0 3)]
      have hnum : (264 : ℝ) * (35 / 100 : ℝ) ^ 4 ≤ 4 := by norm_num
      have hprod : 264 * δ ^ 4 ≤ (k : ℝ) ^ 2 := by linarith only [hδ4, hnum, hk2]
      have hmul := mul_le_mul_of_nonneg_left hprod hk_pos.le
      nlinarith only [hmul, show (k : ℝ) * (264 * δ ^ 4) = 264 * ((k : ℝ) * δ) * δ ^ 3 by ring,
        show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
    have hc2_le : c_phase2 ≤ 33 * beta_def ^ 3 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans r_phase2_branch_bounds.2.2.2
    calc c_phase2 * min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))
        ≤ c_phase2 * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left (min_le_left _ _) c_phase2_pos.le
      _ ≤ (33 * beta_def ^ 3) * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_right hc2_le (mul_nonneg hk_pos.le hδ0.le)
      _ = (beta_def / 2) ^ 3 * (264 * ((k : ℝ) * δ)) := by ring
      _ ≤ (beta_def / 2) ^ 3 * ((k : ℝ) / δ) ^ 3 := mul_le_mul_of_nonneg_left hkd_ge (by have := beta_def_pos; positivity)
      _ ≤ D := hD_ge
  -- Bound `∑_{q ∉ A_003, unsignedTilt ≤ 2 τ} (unsignedTilt q.angle)^2` via `hb_flux` + `hb_col`
  let S_good := P.squares.filter fun q => q ∉ A_003 P ∧ unsignedTilt q.angle ≤ 2 * τ
  let S_bad := P.squares.filter fun q => q ∈ A_003 P ∧ unsignedTilt q.angle ≤ 2 * τ
  have hgood_flux : (3 / 40 : ℝ) * ∑ q ∈ S_good, b q * (unsignedTilt q.angle) ^ 2 ≤
      C_flux * D + (11 / 10 : ℝ) * a ^ 2 * ((A_003 P).card : ℝ) := by
    have htile : ∀ q ∈ P.squares,
        (if q ∈ S_good then (3 / 40 : ℝ) * b q * (unsignedTilt q.angle) ^ 2 else 0) ≤
        b q * (-(∫ x in q.openRegion, H12_kernel δ x)) +
        (if q ∈ A_003 P then (11 / 10 : ℝ) * a ^ 2 else 0) := fun q hq => by
      by_cases hqa : a ≤ sinTilt q.angle
      · have hbz : b q = 0 := hb_z q hq hqa
        rw [hbz]; simp only [mul_zero, zero_mul, ite_self, zero_add]
        split_ifs; positivity; rfl
      · push Not at hqa
        have hθ := unsignedTilt_bounds q.angle
        have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
        have hθ2s : unsignedTilt q.angle ≤ 2 * sinTilt q.angle := by nlinarith only [hθ.2.2.2.2.2, hpi, (sinTilt_bounds q.angle).1]
        have hθ_small : unsignedTilt q.angle ≤ 1 / 20 := by linarith only [hθ2s, hqa, habig]
        by_cases hA : q ∈ A_003 P
        · have hnotg : q ∉ S_good := fun h => (Finset.mem_filter.mp h).2.1 hA
          simp only [hnotg, hA, ↓reduceIte]
          have habs := H12_square_abs_sinTilt_le δ q
          have hsq : (sinTilt q.angle) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (sinTilt_bounds _).1 hqa.le 2
          have hneg : -(∫ x in q.openRegion, H12_kernel δ x) ≥ -((11 / 10 : ℝ) * a ^ 2) := by
            have := (abs_le.mp habs).2; linarith only [this, hsq]
          have hb1 := hb_r q hq
          nlinarith only [hb1.1, hb1.2, hneg, sq_nonneg a]
        · have hnear : nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1) := by
            by_contra hnot; exact hA (mem_A_003.mpr ⟨hq, hnot⟩)
          have hpos := H12_square_pos hδ0 hδ1 q hθ_small hnear.1 hnear.2
          have hb1 := hb_r q hq
          simp only [hA, ↓reduceIte, add_zero]
          split_ifs
          · have hm := mul_le_mul_of_nonneg_left hpos hb1.1; linarith only [hm]
          · exact mul_nonneg hb1.1 (le_trans (by positivity) hpos)
    have hsum := Finset.sum_le_sum htile
    rw [Finset.sum_add_distrib] at hsum
    have hL_eq : ∑ q ∈ P.squares, (if q ∈ S_good then (3 / 40 : ℝ) * b q * (unsignedTilt q.angle) ^ 2 else 0) =
        (3 / 40 : ℝ) * ∑ q ∈ S_good, b q * (unsignedTilt q.angle) ^ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      have hfilt : P.squares.filter (fun q => q ∈ S_good) = S_good := by
        ext q; simp only [S_good, Finset.mem_filter]; tauto
      rw [hfilt]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hR_eq : ∑ q ∈ P.squares, (if q ∈ A_003 P then (11 / 10 : ℝ) * a ^ 2 else 0) = (11 / 10 : ℝ) * a ^ 2 * ((A_003 P).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : P.squares.filter (fun q => q ∈ A_003 P) = A_003 P := by
        ext q; simp only [mem_A_003, Finset.mem_filter]; tauto
      rw [hfilt, mul_comm]
    rw [hL_eq, hR_eq] at hsum; linarith only [hsum, hb_flux]
  have hgood_tot : ∑ q ∈ S_good, (unsignedTilt q.angle) ^ 2 ≤
      ((40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con) * D + (44 / 3 : ℝ) * a ^ 2 * ((A_003 P).card : ℝ) := by
    have hsub_col : S_good ⊆ P.squares.filter (fun q => sinTilt q.angle ≤ a / 8) := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqP, _, hθ2τ⟩
      refine Finset.mem_filter.mpr ⟨hqP, ?_⟩
      have hs := (unsignedTilt_bounds q.angle).2.2.2.2.1
      dsimp only [a]; linarith only [hs, hθ2τ]
    have hcol_g : ∑ q ∈ S_good, (1 - b q) * (unsignedTilt q.angle) ^ 2 ≤ (1 / 64 : ℝ) * C_con * D :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_col fun q hq _ =>
        mul_nonneg (by linarith only [(hb_r q (Finset.mem_filter.mp hq).1).2]) (sq_nonneg _)).trans hb_col
    have hsplit : ∑ q ∈ S_good, (unsignedTilt q.angle) ^ 2 =
        (∑ q ∈ S_good, b q * (unsignedTilt q.angle) ^ 2) + ∑ q ∈ S_good, (1 - b q) * (unsignedTilt q.angle) ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hsplit, hgood_flux, hcol_g]
  have hbad_tot : ∑ q ∈ S_bad, (unsignedTilt q.angle) ^ 2 ≤ (1 / 64 : ℝ) * a ^ 2 * ((A_003 P).card : ℝ) := by
    calc ∑ q ∈ S_bad, (unsignedTilt q.angle) ^ 2
        ≤ ∑ _q ∈ S_bad, (1 / 64 : ℝ) * a ^ 2 := Finset.sum_le_sum fun q hq => by
          have hθ := (Finset.mem_filter.mp hq).2.2
          have h1 : unsignedTilt q.angle ≤ a / 8 := by dsimp only [a]; linarith only [hθ]
          have hsq := pow_le_pow_left₀ (unsignedTilt_bounds _).1 h1 2
          linarith only [hsq]
      _ = (S_bad.card : ℝ) * ((1 / 64 : ℝ) * a ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A_003 P).card : ℝ) * ((1 / 64 : ℝ) * a ^ 2) := by
          have hsub : S_bad ⊆ A_003 P := fun q hq => (Finset.mem_filter.mp hq).2.1
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ = (1 / 64 : ℝ) * a ^ 2 * ((A_003 P).card : ℝ) := by ring
  have hall_tot : ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 ≤
      ((40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con) * D + 15 * a ^ 2 * ((A_003 P).card : ℝ) := by
    have hpart : P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ) = S_good ∪ S_bad := by
      ext q; simp only [S_good, S_bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S_good S_bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
    have hnn_aA : 0 ≤ a ^ 2 * ((A_003 P).card : ℝ) := by positivity
    rw [hpart, Finset.sum_union hdisj]; linarith only [hgood_tot, hbad_tot, hnn_aA]
  let B_d2 : ℝ := (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_d2
  let B_3 : ℝ := (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_1
  let B_113 : ℝ := (819200 / 11 : ℝ) * C_AS ^ 2 * C_A_53
  have ha2A : 15 * a ^ 2 * ((A_003 P).card : ℝ) ≤
      B_d2 * D ^ 2 * δ ^ 2 / (k : ℝ) + B_3 * D ^ 3 / (k : ℝ) + B_113 * D ^ ((11 : ℝ) / 3) / (k : ℝ) := by
    have h1 : a ^ 2 * ((A_003 P).card : ℝ) ≤
        (64 * C_AS * D / L) ^ 2 * (L * (C_A_d2 * δ ^ 2 + C_A_1 * D + C_A_53 * D ^ ((5 : ℝ) / 3))) := by
      have ha_eq : a = 64 * C_AS * D / L := by dsimp only [a, τ]; ring
      rw [ha_eq]; exact mul_le_mul_of_nonneg_left hA_card (sq_nonneg _)
    have hD113 : D ^ 2 * D ^ ((5 : ℝ) / 3) = D ^ ((11 : ℝ) / 3) := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_add hD_pos]; norm_num
    have hsimp : (64 * C_AS * D / L) ^ 2 * (L * (C_A_d2 * δ ^ 2 + C_A_1 * D + C_A_53 * D ^ ((5 : ℝ) / 3))) =
        (4096 * C_AS ^ 2 * (C_A_d2 * D ^ 2 * δ ^ 2 + C_A_1 * D ^ 3 + C_A_53 * D ^ ((11 : ℝ) / 3))) * (1 / L) := by
      rw [div_pow, mul_pow, mul_pow]
      have hcalc : (64 ^ 2 * C_AS ^ 2 * D ^ 2 / L ^ 2) * (L * (C_A_d2 * δ ^ 2 + C_A_1 * D + C_A_53 * D ^ ((5 : ℝ) / 3))) =
          (4096 * C_AS ^ 2 * (C_A_d2 * D ^ 2 * δ ^ 2 + C_A_1 * D ^ 3 + C_A_53 * (D ^ 2 * D ^ ((5 : ℝ) / 3)))) * (1 / L) := by
        field_simp [hL.ne']; ring
      rw [hcalc, hD113]
    rw [hsimp] at h1
    have hL_inv : 1 / L ≤ (40 / 33 : ℝ) / (k : ℝ) := by rw [div_le_div_iff₀ hL hk_pos]; linarith only [hL_ge]
    have hnn : 0 ≤ 4096 * C_AS ^ 2 * (C_A_d2 * D ^ 2 * δ ^ 2 + C_A_1 * D ^ 3 + C_A_53 * D ^ ((11 : ℝ) / 3)) := by
      have := C_AS_pos; have := C_A_d2_pos; have := C_A_1_pos; have := C_A_53_pos; positivity
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hL_inv hnn)
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 15)
    calc 15 * a ^ 2 * ((A_003 P).card : ℝ)
        = 15 * (a ^ 2 * ((A_003 P).card : ℝ)) := by ring
      _ ≤ 15 * (4096 * C_AS ^ 2 * (C_A_d2 * D ^ 2 * δ ^ 2 + C_A_1 * D ^ 3 + C_A_53 * D ^ ((11 : ℝ) / 3)) * ((40 / 33 : ℝ) / (k : ℝ))) := h3
      _ = B_d2 * D ^ 2 * δ ^ 2 / (k : ℝ) + B_3 * D ^ 3 / (k : ℝ) + B_113 * D ^ ((11 : ℝ) / 3) / (k : ℝ) := by
          dsimp only [B_d2, B_3, B_113]; ring
  have hmain : (99 / 160 : ℝ) * (k : ℝ) * δ ≤ (1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con) * D +
      B_d2 * D ^ 2 * δ ^ 2 / (k : ℝ) + B_3 * D ^ 3 / (k : ℝ) + B_113 * D ^ ((11 : ℝ) / 3) / (k : ℝ) := by
    have h99 : (99 / 160 : ℝ) * (k : ℝ) * δ ≤ (3 / 4 : ℝ) * L * δ := by nlinarith only [hL_ge, hδ0]
    linarith only [h99, hps, hall_tot, ha2A]
  have hc2_le_r : c_phase2 ≤ r_phase2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Split `hmain` into `(899/1600, 1/100, 37/800, 1/1600)` across linear, `D^2 δ^2/k`, `D^3/k`, `D^(11/3)/k`
  rcases le_or_gt ((899 / 1600 : ℝ) * (k : ℝ) * δ) ((1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con) * D) with hlin | hlin
  · have hc2 : c_phase2 ≤ 899 / (1600 * (1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hD_lin : (899 / (1600 * (1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con))) * ((k : ℝ) * δ) ≤ D := by
      have hpos : 0 < 1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con := by have := C_flux_pos; have := C_con_pos; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hpos)]; linarith only [hlin]
    calc c_phase2 * min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))
        ≤ c_phase2 * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left (min_le_left _ _) c_phase2_pos.le
      _ ≤ (899 / (1600 * (1 + (40 / 3 : ℝ) * C_flux + (1 / 64 : ℝ) * C_con))) * ((k : ℝ) * δ) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg hk_pos.le hδ0.le)
      _ ≤ D := hD_lin
  rcases le_or_gt ((1 / 100 : ℝ) * (k : ℝ) * δ) (B_d2 * D ^ 2 * δ ^ 2 / (k : ℝ)) with hd2 | hd2
  · have hBd2_pos : 0 < B_d2 := by dsimp only [B_d2]; have := C_AS_pos; have := C_A_d2_pos; positivity
    have hD2_ge : (23 / (100 * B_d2)) * ((k : ℝ) * δ) ^ 2 ≤ D ^ 2 := by
      have h1 := (le_div_iff₀ hk_pos).mp hd2
      have hδ3 : 23 * δ ^ 3 ≤ 1 := by
        have h3 : δ ^ 3 ≤ (35 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0.le hδ1 3
        linarith only [h3, show (23 : ℝ) * (35 / 100 : ℝ) ^ 3 ≤ 1 by norm_num]
      have h2 : (23 / 100 : ℝ) * ((k : ℝ) * δ) ^ 2 * δ ^ 2 ≤ (1 / 100 : ℝ) * (k : ℝ) * δ * (k : ℝ) := by
        have hnn : 0 ≤ (1 / 100 : ℝ) * (k : ℝ) ^ 2 * δ := by positivity
        have hm := mul_le_mul_of_nonneg_left hδ3 hnn
        nlinarith only [hm, show (1 / 100 : ℝ) * (k : ℝ) ^ 2 * δ * (23 * δ ^ 3) = (23 / 100 : ℝ) * ((k : ℝ) * δ) ^ 2 * δ ^ 2 by ring,
          show (1 / 100 : ℝ) * (k : ℝ) ^ 2 * δ * 1 = (1 / 100 : ℝ) * (k : ℝ) * δ * (k : ℝ) by ring]
      have h3 : (23 / 100 : ℝ) * ((k : ℝ) * δ) ^ 2 ≤ B_d2 * D ^ 2 := by
        have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
        have hle := h2.trans h1
        nlinarith only [hle, hδ2_pos]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h3]
    have hc2_sq : c_phase2 ^ 2 ≤ 23 / (100 * B_d2) :=
      (pow_le_pow_left₀ c_phase2_pos.le hc2_le_r 2).trans r_phase2_branch_bounds.1
    have hsq_le : (c_phase2 * ((k : ℝ) * δ)) ^ 2 ≤ D ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hc2_sq (sq_nonneg _)).trans hD2_ge
    have hD_kδ : c_phase2 * ((k : ℝ) * δ) ≤ D := by
      nlinarith only [hsq_le, hD_pos, c_phase2_pos, hk_pos, hδ0]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) c_phase2_pos.le).trans hD_kδ
  rcases le_or_gt ((37 / 800 : ℝ) * (k : ℝ) * δ) (B_3 * D ^ 3 / (k : ℝ)) with hdeg3 | hdeg3
  · have hB3_pos : 0 < B_3 := by dsimp only [B_3]; have := C_AS_pos; have := C_A_1_pos; positivity
    have hD3_ge : (37 / (800 * B_3)) * ((k : ℝ) ^ 2 * δ) ≤ D ^ 3 := by
      have h1 := (le_div_iff₀ hk_pos).mp hdeg3
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h1]
    have hc2_cube : c_phase2 ^ 3 ≤ 37 / (800 * B_3) :=
      (pow_le_pow_left₀ c_phase2_pos.le hc2_le_r 3).trans r_phase2_branch_bounds.2.1
    have hmin_le : min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) ≤
        (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) := by
      rcases le_or_gt ((k : ℝ) * δ ^ 2) 1 with hkd2 | hkd2
      · refine (min_le_left _ _).trans ?_
        have h3 : ((k : ℝ) * δ) ^ (3 : ℕ) ≤ ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 3, ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_natCast (δ ^ _) 3, ← Real.rpow_mul hδ0.le,
            show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
            show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
          have hmul := mul_le_mul_of_nonneg_left hkd2 (by positivity : 0 ≤ (k : ℝ) ^ 2 * δ)
          linarith only [hmul, show (k : ℝ) ^ (3 : ℕ) * δ ^ (3 : ℕ) = (k : ℝ) ^ 2 * δ * ((k : ℝ) * δ ^ 2) by ring]
        have hL : (k : ℝ) * δ = (((k : ℝ) * δ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hR : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
            (((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hL, hR]; exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      · refine (min_le_right _ _).trans ?_
        have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (4 : ℕ) * δ ^ (2 : ℕ) := by
          have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hkR])
          have hmul := mul_le_mul hk3 hkd2.le (by positivity) (by positivity)
          linarith only [hmul, show (k : ℝ) ^ (3 : ℕ) * ((k : ℝ) * δ ^ 2) = (k : ℝ) ^ (4 : ℕ) * δ ^ (2 : ℕ) by ring]
        have h33 : ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) ^ (33 : ℕ) ≤
            ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) ^ (33 : ℕ) := by
          rw [mul_pow, mul_pow,
            ← Real.rpow_natCast ((k : ℝ) ^ ((6 : ℝ) / 11)) 33, ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_natCast (δ ^ ((3 : ℝ) / 11)) 33, ← Real.rpow_mul hδ0.le,
            ← Real.rpow_natCast ((k : ℝ) ^ ((2 : ℝ) / 3)) 33, ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_natCast (δ ^ ((1 : ℝ) / 3)) 33, ← Real.rpow_mul hδ0.le,
            show (6 : ℝ) / 11 * (33 : ℕ) = (18 : ℕ) by norm_num, Real.rpow_natCast,
            show (3 : ℝ) / 11 * (33 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) / 3 * (33 : ℕ) = (22 : ℕ) by norm_num, Real.rpow_natCast,
            show (1 : ℝ) / 3 * (33 : ℕ) = (11 : ℕ) by norm_num, Real.rpow_natCast]
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k : ℝ) ^ (18 : ℕ) * δ ^ (9 : ℕ))
          calc (k : ℝ) ^ (18 : ℕ) * δ ^ (9 : ℕ)
              = (k : ℝ) ^ (18 : ℕ) * δ ^ (9 : ℕ) * 1 := (mul_one _).symm
            _ ≤ (k : ℝ) ^ (18 : ℕ) * δ ^ (9 : ℕ) * ((k : ℝ) ^ (4 : ℕ) * δ ^ (2 : ℕ)) := hmul
            _ = (k : ℝ) ^ (22 : ℕ) * δ ^ (11 : ℕ) := by ring
        have hL : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) =
            (((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) ^ (33 : ℕ)) ^ ((1 : ℝ) / 33) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hR : (k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) =
            (((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) ^ (33 : ℕ)) ^ ((1 : ℝ) / 33) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hL, hR]; exact Real.rpow_le_rpow (by positivity) h33 (by norm_num)
    have hcube_le : (c_phase2 * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) ≤ D ^ (3 : ℕ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 3, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ _) 3, ← Real.rpow_mul hδ0.le,
        show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hc2_cube (by positivity)).trans hD3_ge
    have hD_k23 : c_phase2 * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) ≤ D := by
      have hL : c_phase2 * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3)) =
          ((c_phase2 * ((k : ℝ) ^ ((2 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3))) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := c_phase2_pos; positivity)]; norm_num
      have hR : D = (D ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      rw [hL, hR]; exact Real.rpow_le_rpow (by have := c_phase2_pos; positivity) hcube_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left hmin_le c_phase2_pos.le).trans hD_k23
  · have hB113_pos : 0 < B_113 := by dsimp only [B_113]; have := C_AS_pos; have := C_A_53_pos; positivity
    have hD113_ge : (1 / (1600 * B_113)) * ((k : ℝ) ^ 2 * δ) ≤ D ^ ((11 : ℝ) / 3) := by
      have h1 : (1 / 1600 : ℝ) * (k : ℝ) * δ ≤ B_113 * D ^ ((11 : ℝ) / 3) / (k : ℝ) := by
        linarith only [hmain, hlin, hd2, hdeg3]
      have h2 := (le_div_iff₀ hk_pos).mp h1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith only [h2]
    have hc2_pow : c_phase2 ^ ((11 : ℝ) / 3) ≤ 1 / (1600 * B_113) :=
      (Real.rpow_le_rpow c_phase2_pos.le hc2_le_r (by norm_num)).trans r_phase2_branch_bounds.2.2.1
    have hpow_le : (c_phase2 * ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) ^ ((11 : ℝ) / 3) ≤ D ^ ((11 : ℝ) / 3) := by
      rw [Real.mul_rpow c_phase2_pos.le (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)),
        Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hδ0.le,
        show (6 : ℝ) / 11 * (11 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        show (3 : ℝ) / 11 * (11 / 3) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hc2_pow (by positivity)).trans hD113_ge
    have hD_pow := (Real.rpow_le_rpow_iff
      (mul_nonneg c_phase2_pos.le (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)))
      hD_pos.le (by norm_num : (0 : ℝ) < 11 / 3)).mp hpow_le
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) c_phase2_pos.le).trans hD_pow

/-! ## Section 4: Phase III Lower Bound (`k^(3/5) δ^(2/5)`) -/

/-- **Phase III Lower Bound (`phase_III_lower_bound`)**: for every integer `k ≥ 2`,
`δ ∈ [k^(-3/7), 1/2]`, and packing `P : Packing (k - δ)`,
`c_phase3 * k^(3/5) * δ^(2/5) ≤ wastedArea P`. -/
theorem phase_III_lower_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_lo : (k : ℝ) ^ (-(3 : ℝ) / 7) ≤ δ) (P : Packing ((k : ℝ) - δ)) :
    c_phase3 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) ≤ wastedArea P := by
  classical
  let L : ℝ := (k : ℝ) - δ
  let D : ℝ := wastedArea P
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hL_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hL : 0 < L := by linarith only [hL_ge, hk_pos]
  have hD_p1 : c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ D := phase_I_lower_bound hk hδ0 hδ1 P
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos c_phase1_pos (Real.rpow_pos_of_pos hk_pos _)) hD_p1
  -- Case 1: `k < K0_phase3 = 40` (`k^(9/40) * δ^(2/5) ≤ 2`)
  by_cases hk_small : (k : ℝ) < K0_phase3
  · have hc3 : c_phase3 ≤ c_phase1 / 2 := min_le_left _ _
    have hfac : (k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5) ≤ 2 := by
      have hk40 : (k : ℝ) ≤ 40 := by unfold K0_phase3 at hk_small; exact hk_small.le
      have hpow40 : ((k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)) ^ (40 : ℕ) ≤ (2 : ℝ) ^ (40 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 40, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast (δ ^ _) 40, ← Real.rpow_mul hδ0.le,
          show (9 : ℝ) / 40 * (40 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) / 5 * (40 : ℕ) = (16 : ℕ) by norm_num, Real.rpow_natCast]
        have hk9 : (k : ℝ) ^ (9 : ℕ) ≤ (40 : ℝ) ^ (9 : ℕ) := pow_le_pow_left₀ hk_pos.le hk40 9
        have hδ16 : δ ^ (16 : ℕ) ≤ (1 / 2 : ℝ) ^ (16 : ℕ) := pow_le_pow_left₀ hδ0.le hδ1 16
        exact (mul_le_mul hk9 hδ16 (by positivity) (by positivity)).trans (by norm_num)
      have hL : (k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5) =
          (((k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hR : (2 : ℝ) = ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc (k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)
          = (((k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := hL
        _ ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow (by positivity) hpow40 (by norm_num)
        _ = 2 := hR.symm
    have hsplit : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) =
        ((k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((9 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      rw [h1]; ring
    rw [hsplit]
    calc c_phase3 * (((k : ℝ) ^ ((9 : ℝ) / 40) * δ ^ ((2 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 8))
        ≤ (c_phase1 / 2) * (2 * (k : ℝ) ^ ((3 : ℝ) / 8)) :=
          mul_le_mul hc3 (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hk_pos.le _))
            (by positivity) (by have := c_phase1_pos; positivity)
      _ = c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) := by ring
      _ ≤ D := hD_p1
  push Not at hk_small
  have hk40 : (40 : ℝ) ≤ (k : ℝ) := by unfold K0_phase3 at hk_small; exact hk_small
  have hL_ge79 : (79 / 80 : ℝ) * (k : ℝ) ≤ L := by dsimp only [L]; linarith only [hk40, hδ1]
  let τ : ℝ := 4 * C_AS * D / L
  let Λ : ℝ := 2 * τ
  -- Case 2: `Λ > 1 / 1600` (using `5 * k^(3/5) * δ^(2/5) ≤ k` for `k ≥ 40`, `δ ≤ 1/2`)
  by_cases hΛbig : (1 / 1600 : ℝ) < Λ
  · have hD_big : 79 * (k : ℝ) / (1024000 * C_AS) ≤ D := by
      have h1 : (1 / 1600 : ℝ) * L < 8 * C_AS * D := by
        have h' : (1 / 1600 : ℝ) < 8 * C_AS * D / L := by
          dsimp only [Λ, τ] at hΛbig; linarith only [hΛbig, show 2 * (4 * C_AS * D / L) = 8 * C_AS * D / L by ring]
        exact (lt_div_iff₀ hL).mp h'
      rw [div_le_iff₀ (mul_pos (by norm_num) C_AS_pos)]
      nlinarith only [h1, hL_ge79]
    have hc3 : c_phase3 ≤ 395 / (1024000 * C_AS) := (min_le_right _ _).trans (min_le_left _ _)
    have hpow_le : 5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) ≤ (k : ℝ) := by
      have h5 : (5 : ℝ) ^ (5 : ℕ) * δ ^ (2 : ℕ) ≤ (k : ℝ) ^ (2 : ℕ) := by
        have hδ2 : δ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hδ0.le hδ1 2
        have hk2 : (40 : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hk40 2
        nlinarith only [hδ2, hk2]
      have hpow5 : (5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))) ^ (5 : ℕ) ≤ (k : ℝ) ^ (5 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 5, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast (δ ^ _) 5, ← Real.rpow_mul hδ0.le,
          show (3 : ℝ) / 5 * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) / 5 * (5 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        have hm := mul_le_mul_of_nonneg_right h5 (pow_nonneg hk_pos.le 3)
        linarith only [hm,
          show (5 : ℝ) ^ (5 : ℕ) * ((k : ℝ) ^ (3 : ℕ) * δ ^ (2 : ℕ)) = (5 : ℝ) ^ (5 : ℕ) * δ ^ (2 : ℕ) * (k : ℝ) ^ (3 : ℕ) by ring,
          show (k : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (3 : ℕ) = (k : ℝ) ^ (5 : ℕ) by ring]
      have hL' : 5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) =
          ((5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hR' : (k : ℝ) = ((k : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      calc 5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))
          = ((5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := hL'
        _ ≤ ((k : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num)
        _ = (k : ℝ) := hR'.symm
    calc c_phase3 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))
        ≤ (395 / (1024000 * C_AS)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right hc3 (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _))
      _ = (79 / (1024000 * C_AS)) * (5 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))) := by ring
      _ ≤ (79 / (1024000 * C_AS)) * (k : ℝ) := mul_le_mul_of_nonneg_left hpow_le (by have := C_AS_pos; positivity)
      _ = 79 * (k : ℝ) / (1024000 * C_AS) := by ring
      _ ≤ D := hD_big
  -- Case 3: `δ^2 / L^2 ≤ Λ ≤ 1 / 1600` — apply `diagonal_rigidity` + `projection_surplus_ineq`
  push Not at hΛbig
  have hτ_small : τ ≤ 1 / 20 := by dsimp only [Λ] at hΛbig; linarith only [hΛbig]
  have hΛ_lo : δ ^ 2 / L ^ 2 ≤ Λ := by
    have hfac_ge : (1 : ℝ) ≤ 16 * C_AS * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8) := by
      rcases numeric_const_bounds with ⟨_, hCAS, _, _, _, _, _, _, _, _, _⟩
      have h16 : (1 : ℝ) / 10 ≤ 16 * C_AS * c_phase1 := by
        rw [hCAS, c_phase1_eq_r]; unfold r_phase1; norm_num
      have hpow8 : (1 : ℝ) ≤ ((1 : ℝ) / 10) ^ (8 : ℕ) * (40 : ℝ) ^ (11 : ℕ) := by norm_num
      have hpow_k : (1 : ℝ) ≤ (16 * C_AS * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8)) ^ (8 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 8, ← Real.rpow_mul hk_pos.le,
          show (11 : ℝ) / 8 * (8 : ℕ) = (11 : ℕ) by norm_num, Real.rpow_natCast]
        exact hpow8.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h16 8)
          (pow_le_pow_left₀ (by positivity) hk40 11) (by positivity) (by positivity))
      have hR : 16 * C_AS * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8) =
          ((16 * C_AS * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8)) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := C_AS_pos; have := c_phase1_pos; positivity)]; norm_num
      rw [hR]; calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 8) := (Real.one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow zero_le_one hpow_k (by norm_num)
    have hprod : δ ^ 2 ≤ 8 * C_AS * L * D := by
      have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith only [hδ0, hδ1]
      have hk118 : (k : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) = (k : ℝ) ^ ((11 : ℝ) / 8) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; norm_num
      have hLD : (1 / 2 : ℝ) * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8) ≤ L * D := by
        have h1 := mul_le_mul hL_ge hD_p1 (by have := c_phase1_pos; positivity) hL.le
        have h2 : (1 / 2 : ℝ) * (k : ℝ) * (c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8)) =
            (1 / 2 : ℝ) * c_phase1 * ((k : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8)) := by ring
        rw [h2, hk118] at h1; exact h1
      have h3 : (1 / 4 : ℝ) ≤ 8 * C_AS * ((1 / 2 : ℝ) * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8)) := by
        linarith only [hfac_ge,
          show 8 * C_AS * ((1 / 2 : ℝ) * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8)) =
            (1 / 4 : ℝ) * (16 * C_AS * c_phase1 * (k : ℝ) ^ ((11 : ℝ) / 8)) by ring]
      nlinarith only [hδ2, h3, hLD, C_AS_pos]
    rw [div_le_iff₀ (sq_pos_of_pos hL)]
    have hΛL2 : Λ * L ^ 2 = 8 * C_AS * L * D := by dsimp only [Λ, τ]; field_simp [hL.ne']; ring
    rw [hΛL2]; exact hprod
  have hps := projection_surplus_ineq hk hδ0 hδ1 P hD_pos hτ_small
  have hrig := diagonal_rigidity hk hδ0 hδ1 P hΛ_lo hΛbig
  have hfilt_sub : P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ) ⊆
      P.squares.filter (fun q => sinTilt q.angle ≤ Λ) := fun q hq => by
    rcases Finset.mem_filter.mp hq with ⟨hqP, hθ⟩
    exact Finset.mem_filter.mpr ⟨hqP, (unsignedTilt_bounds q.angle).2.2.2.2.1.trans hθ⟩
  have hsum_le : ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 ≤
      (100 / 93 : ℝ) * δ ^ 2 + C_rig1 * D + C_rig2 * Real.sqrt Λ * D ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ => sq_nonneg _).trans hrig
  have hsqrtΛ_le : Real.sqrt Λ ≤ 505 * D ^ ((1 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have hΛ_le : Λ ≤ (505 : ℝ) ^ 2 * (D / (k : ℝ)) := by
      have h1 : Λ ≤ (640 / 79 : ℝ) * C_AS * D / (k : ℝ) := by
        dsimp only [Λ, τ]
        have hinv : 1 / L ≤ (80 / 79 : ℝ) / (k : ℝ) := by rw [div_le_div_iff₀ hL hk_pos]; linarith only [hL_ge79]
        have hm := mul_le_mul_of_nonneg_left hinv (by have := C_AS_pos; positivity : (0 : ℝ) ≤ 8 * C_AS * D)
        linarith only [hm, show 2 * (4 * C_AS * D / L) = 8 * C_AS * D * (1 / L) by ring,
          show 8 * C_AS * D * ((80 / 79 : ℝ) / (k : ℝ)) = (640 / 79 : ℝ) * C_AS * D / (k : ℝ) by ring]
      have hsq : (640 / 79 : ℝ) * C_AS ≤ (505 : ℝ) ^ 2 := by
        rcases numeric_const_bounds with ⟨_, hCAS, _, _, _, _, _, _, _, _, _⟩
        rw [hCAS]; norm_num
      have hm := mul_le_mul_of_nonneg_right hsq (div_nonneg hD_pos.le hk_pos.le)
      linarith only [h1, hm, show (640 / 79 : ℝ) * C_AS * (D / (k : ℝ)) = (640 / 79 : ℝ) * C_AS * D / (k : ℝ) by ring]
    calc Real.sqrt Λ
        ≤ Real.sqrt ((505 : ℝ) ^ 2 * (D / (k : ℝ))) := Real.sqrt_le_sqrt hΛ_le
      _ = 505 * Real.sqrt (D / (k : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      _ = 505 * D ^ ((1 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.div_rpow hD_pos.le hk_pos.le, mul_div_assoc]
  have hmain : (727 / 1000 : ℝ) * (k : ℝ) * δ ≤ (1 + C_rig1) * D +
      (505 * C_rig2) * D ^ ((5 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h237 : (237 / 320 : ℝ) * (k : ℝ) * δ ≤ (3 / 4 : ℝ) * L * δ := by nlinarith only [hL_ge79, hδ0]
    have hδ2_le : (100 / 93 : ℝ) * δ ^ 2 ≤ (5 / 372 : ℝ) * (k : ℝ) * δ := by nlinarith only [hk40, hδ0, hδ1]
    have hD52 : D ^ ((1 : ℝ) / 2) * D ^ 2 = D ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_add hD_pos]; norm_num
    have hquad : C_rig2 * Real.sqrt Λ * D ^ 2 ≤
        (505 * C_rig2) * D ^ ((5 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtΛ_le C_rig2_pos.le) (sq_nonneg D)
      refine hm.trans_eq ?_
      rw [← hD52]; ring
    have hkd_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg hk_pos.le hδ0.le
    linarith only [h237, hδ2_le, hps, hsum_le, hquad, hkd_nn]
  rcases le_or_gt ((18 / 25 : ℝ) * (k : ℝ) * δ) ((1 + C_rig1) * D) with hlin | hlin
  · have hc3 : c_phase3 ≤ 18 / (25 * (1 + C_rig1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hD_lin : (18 / (25 * (1 + C_rig1))) * ((k : ℝ) * δ) ≤ D := by
      have hpos : 0 < 1 + C_rig1 := by have := C_rig1_pos; positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hpos)]; linarith only [hlin]
    have hpow_le_kδ : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ (k : ℝ) * δ := by
      have hδ_ge_k23 : (k : ℝ) ^ (-(2 : ℝ) / 3) ≤ δ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num)).trans hδ_lo
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) := by
        calc (1 : ℝ) = (k : ℝ) ^ ((2 : ℝ) / 5) * ((k : ℝ) ^ (-(2 : ℝ) / 3)) ^ ((3 : ℝ) / 5) := by
              rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
          _ ≤ (k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) hδ_ge_k23 (by norm_num))
                (Real.rpow_nonneg hk_pos.le _)
      calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
          ≤ ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) * ((k : ℝ) ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) :=
            le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)) h1
        _ = ((k : ℝ) ^ ((3 : ℝ) / 5) * (k : ℝ) ^ ((2 : ℝ) / 5)) * (δ ^ ((2 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) := by ring
        _ = (k : ℝ) * δ := by rw [← Real.rpow_add hk_pos, ← Real.rpow_add hδ0]; norm_num
    calc c_phase3 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))
        ≤ (18 / (25 * (1 + C_rig1))) * ((k : ℝ) * δ) :=
          mul_le_mul hc3 hpow_le_kδ (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _))
            (by have := C_rig1_pos; positivity)
      _ ≤ D := hD_lin
  · have hD52_ge : (7 / (1000 * (505 * C_rig2))) * ((k : ℝ) ^ ((3 : ℝ) / 2) * δ) ≤ D ^ ((5 : ℝ) / 2) := by
      have h1 : (7 / 1000 : ℝ) * (k : ℝ) * δ ≤
          (505 * C_rig2) * D ^ ((5 : ℝ) / 2) / (k : ℝ) ^ ((1 : ℝ) / 2) := by
        linarith only [hmain, hlin]
      have h2 := (le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp h1
      have hk32 : (k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) ^ ((3 : ℝ) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; norm_num
      rw [div_mul_eq_mul_div, div_le_iff₀ (by have := C_rig2_pos; positivity : 0 < 1000 * (505 * C_rig2))]
      have h2' : (7 / 1000 : ℝ) * ((k : ℝ) ^ ((3 : ℝ) / 2) * δ) ≤ (505 * C_rig2) * D ^ ((5 : ℝ) / 2) := by
        rw [← hk32]
        linarith only [h2, show (7 / 1000 : ℝ) * (k : ℝ) * δ * (k : ℝ) ^ ((1 : ℝ) / 2) =
          (7 / 1000 : ℝ) * ((k : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) * δ) by ring]
      linarith only [h2']
    have hc3_le_r : c_phase3 ≤ r_phase3_pow :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc3_pow : c_phase3 ^ ((5 : ℝ) / 2) ≤ 7 / (1000 * (505 * C_rig2)) :=
      (Real.rpow_le_rpow c_phase3_pos.le hc3_le_r (by norm_num)).trans r_phase3_pow_rpow_le
    have hpow_le : (c_phase3 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5))) ^ ((5 : ℝ) / 2) ≤ D ^ ((5 : ℝ) / 2) := by
      rw [Real.mul_rpow c_phase3_pos.le (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)),
        Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hδ0.le,
        show (3 : ℝ) / 5 * (5 / 2) = 3 / 2 by norm_num,
        show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right hc3_pow (by positivity)).trans hD52_ge
    exact (Real.rpow_le_rpow_iff
      (mul_nonneg c_phase3_pos.le (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)))
      hD_pos.le (by norm_num : (0 : ℝ) < 5 / 2)).mp hpow_le

/-! ## Section 5: Uniform Three-Phase Lower Bound and Corollaries -/

/-- **Matching Three-Phase Lower Bound (`three_phase_lower_bound`)**: for every integer `k ≥ 2`,
every `δ ∈ (0, 1/2]`, and every unrestricted packing `P` of `[0, k - δ]^2`,
`c_lb * threePhaseEnvelope k δ ≤ wastedArea P`. -/
theorem three_phase_lower_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) :
    c_lb * threePhaseEnvelope k δ ≤ wastedArea P := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hc_p1 : c_lb ≤ c_phase1 / 3 := min_le_left _ _
  have hc_p2 : c_lb ≤ c_phase2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_p3 : c_lb ≤ c_phase3 := (min_le_right _ _).trans (min_le_right _ _)
  -- Branch A: `δ ≤ k^(-5/8)` — Phase I dominates
  by_cases h1 : δ ≤ (k : ℝ) ^ (-(5 : ℝ) / 8)
  · have h2_le_1 : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) := by
      calc (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
          ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((3 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0.le h1 (by norm_num)) (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
    have h3_le_1 : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1' : δ ≤ (k : ℝ) ^ (-(9 : ℝ) / 16) :=
        h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num))
      calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
          ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * ((k : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0.le h1' (by norm_num)) (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ ((3 : ℝ) / 8) := by rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
    have henv : threePhaseEnvelope k δ ≤ (k : ℝ) ^ ((3 : ℝ) / 8) :=
      max_le le_rfl (max_le h2_le_1 h3_le_1)
    have hc1_le : c_lb ≤ c_phase1 := hc_p1.trans (by linarith only [c_phase1_pos])
    calc c_lb * threePhaseEnvelope k δ ≤ c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) :=
          mul_le_mul hc1_le henv (le_trans (Real.rpow_nonneg hk_pos.le _) (le_max_left _ _)) c_phase1_pos.le
      _ ≤ wastedArea P := phase_I_lower_bound hk hδ0 hδ1 P
  push Not at h1
  -- Branch B: `k^(-3/7) ≤ δ` — Phase III dominates
  by_cases h3 : (k : ℝ) ^ (-(3 : ℝ) / 7) ≤ δ
  · have h1_le_3 : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by
      have h3' : (k : ℝ) ^ (-(9 : ℝ) / 16) ≤ δ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hkR]) (by norm_num)).trans h3
      calc (k : ℝ) ^ ((3 : ℝ) / 8)
          = (k : ℝ) ^ ((3 : ℝ) / 5) * ((k : ℝ) ^ (-(9 : ℝ) / 16)) ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
        _ ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) h3' (by norm_num))
              (Real.rpow_nonneg hk_pos.le _)
    have h2_le_3 : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by
      have hpow : (1 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55) := by
        calc (1 : ℝ) = (k : ℝ) ^ ((3 : ℝ) / 55) * ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 55) := by
              rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
          _ ≤ (k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) h3 (by norm_num))
                (Real.rpow_nonneg hk_pos.le _)
      calc (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
          ≤ ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) * ((k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55)) :=
            le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)) hpow
        _ = ((k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ ((3 : ℝ) / 55)) * (δ ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 55)) := by ring
        _ = (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hδ0]; norm_num
    have henv : threePhaseEnvelope k δ ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) :=
      max_le h1_le_3 (max_le h2_le_3 le_rfl)
    calc c_lb * threePhaseEnvelope k δ ≤ c_phase3 * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) :=
          mul_le_mul hc_p3 henv (le_trans (Real.rpow_nonneg hk_pos.le _) (le_max_left _ _)) c_phase3_pos.le
      _ ≤ wastedArea P := phase_III_lower_bound hk hδ0 hδ1 h3 P
  push Not at h3
  -- Branch C: `δ ≤ 35 / 100` — Phase II dominates (`k^(-5/8) < δ < k^(-3/7)`)
  by_cases h2 : δ ≤ 35 / 100
  · have h1_le_2 : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) := by
      calc (k : ℝ) ^ ((3 : ℝ) / 8)
          = (k : ℝ) ^ ((6 : ℝ) / 11) * ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((3 : ℝ) / 11) := by
            rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
        _ ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) h1.le (by norm_num))
              (Real.rpow_nonneg hk_pos.le _)
    have h3_le_2 : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) := by
      have hpow : (k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55) ≤ 1 := by
        calc (k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55)
            ≤ (k : ℝ) ^ ((3 : ℝ) / 55) * ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 55) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ0.le h3.le (by norm_num)) (Real.rpow_nonneg hk_pos.le _)
          _ = 1 := by rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
      calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
          = ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) * ((k : ℝ) ^ ((3 : ℝ) / 55) * δ ^ ((7 : ℝ) / 55)) := by
            have h1' : (k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ ((3 : ℝ) / 55) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
              rw [← Real.rpow_add hk_pos]; norm_num
            have h2' : δ ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 55) = δ ^ ((2 : ℝ) / 5) := by
              rw [← Real.rpow_add hδ0]; norm_num
            calc _ = ((k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ ((3 : ℝ) / 55)) * (δ ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 55)) := by rw [h1', h2']
              _ = _ := by ring
        _ ≤ ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) * 1 :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _))
        _ = (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) := mul_one _
    have h2_le_kδ : (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ (k : ℝ) * δ := by
      have hpow : (1 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11) := by
        calc (1 : ℝ) = (k : ℝ) ^ ((5 : ℝ) / 11) * ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((8 : ℝ) / 11) := by
              rw [← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]; norm_num
          _ ≤ (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hk_pos.le _) h1.le (by norm_num))
                (Real.rpow_nonneg hk_pos.le _)
      calc (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
          ≤ ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) * ((k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11)) :=
            le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hδ0.le _)) hpow
        _ = ((k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ ((5 : ℝ) / 11)) * (δ ^ ((3 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11)) := by ring
        _ = (k : ℝ) * δ := by rw [← Real.rpow_add hk_pos, ← Real.rpow_add hδ0]; norm_num
    have henv : threePhaseEnvelope k δ ≤ min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
      rw [min_eq_right h2_le_kδ]; exact max_le h1_le_2 (max_le le_rfl h3_le_2)
    calc c_lb * threePhaseEnvelope k δ
        ≤ c_phase2 * min ((k : ℝ) * δ) ((k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) :=
          mul_le_mul hc_p2 henv (le_trans (Real.rpow_nonneg hk_pos.le _) (le_max_left _ _)) c_phase2_pos.le
      _ ≤ wastedArea P := phase_II_lower_bound hk hδ0 h2 P
  -- Branch D: `35 / 100 < δ < k^(-3/7)` — forces `k ≤ 16`, covered by `c_phase1 / 3`
  push Not at h2
  have hk_le16 : (k : ℝ) ≤ 16 := by
    have hlt : (35 / 100 : ℝ) < (k : ℝ) ^ (-(3 : ℝ) / 7) := h2.trans h3
    have hpow : (35 / 100 : ℝ) ^ (7 : ℕ) < ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast ((k : ℝ) ^ (-(3 : ℝ) / 7)) 7, ← Real.rpow_mul hk_pos.le,
      show -(3 : ℝ) / 7 * (7 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le, Real.rpow_natCast,
      ← one_div, lt_div_iff₀ (pow_pos hk_pos 3)] at hpow
    have h16_3 : (1 : ℝ) < (35 / 100 : ℝ) ^ 7 * (16 : ℝ) ^ 3 := by norm_num
    by_contra hgt; push Not at hgt
    have : (16 : ℝ) ^ 3 < (k : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    nlinarith only [hpow, h16_3, this]
  have henv_le3 : threePhaseEnvelope k δ ≤ 3 * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
    have h16_pow : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 4 → (k : ℝ) ^ e ≤ 3 := fun e he0 he1 => by
      calc (k : ℝ) ^ e ≤ (16 : ℝ) ^ e := Real.rpow_le_rpow hk_pos.le hk_le16 he0
        _ ≤ (16 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
        _ = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ 3 := by norm_num
    refine max_le (by linarith only [Real.rpow_nonneg hk_pos.le ((3 : ℝ) / 8)]) (max_le ?_ ?_)
    · have h1' : (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((15 : ℝ) / 88) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2' : δ ^ ((3 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ_le1 (by norm_num)
      calc (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
          ≤ (k : ℝ) ^ ((6 : ℝ) / 11) * 1 := mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ ((15 : ℝ) / 88) * (k : ℝ) ^ ((3 : ℝ) / 8) := by rw [mul_one, h1']
        _ ≤ 3 * (k : ℝ) ^ ((3 : ℝ) / 8) := mul_le_mul_of_nonneg_right (h16_pow _ (by norm_num) (by norm_num)) (Real.rpow_nonneg hk_pos.le _)
    · have h1' : (k : ℝ) ^ ((3 : ℝ) / 5) = (k : ℝ) ^ ((9 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2' : δ ^ ((2 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ0.le hδ_le1 (by norm_num)
      calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
          ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * 1 := mul_le_mul_of_nonneg_left h2' (Real.rpow_nonneg hk_pos.le _)
        _ = (k : ℝ) ^ ((9 : ℝ) / 40) * (k : ℝ) ^ ((3 : ℝ) / 8) := by rw [mul_one, h1']
        _ ≤ 3 * (k : ℝ) ^ ((3 : ℝ) / 8) := mul_le_mul_of_nonneg_right (h16_pow _ (by norm_num) (by norm_num)) (Real.rpow_nonneg hk_pos.le _)
  calc c_lb * threePhaseEnvelope k δ
      ≤ (c_phase1 / 3) * (3 * (k : ℝ) ^ ((3 : ℝ) / 8)) :=
        mul_le_mul hc_p1 henv_le3 (le_trans (Real.rpow_nonneg hk_pos.le _) (le_max_left _ _)) (by have := c_phase1_pos; positivity)
    _ = c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) := by ring
    _ ≤ wastedArea P := phase_I_lower_bound hk hδ0 hδ1 P

/-- **Infimal Three-Phase Lower Bound (`minWastedArea_three_phase_lb`)**: for every integer `k ≥ 2`
and every `δ ∈ (0, 1/2]`, `c_lb * threePhaseEnvelope k δ ≤ minWastedArea (k - δ)`. -/
theorem minWastedArea_three_phase_lb {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    c_lb * threePhaseEnvelope k δ ≤ minWastedArea ((k : ℝ) - δ) := by
  unfold minWastedArea
  refine le_csInf ?_ ?_
  · let P0 : Packing ((k : ℝ) - δ) :=
      { squares := ∅
        inBox := fun _ h => absurd h (Finset.notMem_empty _)
        pairwiseDisjoint := fun _ h => absurd h (by simp) }
    exact ⟨wastedArea P0, P0, rfl⟩
  · rintro _ ⟨P, rfl⟩
    exact three_phase_lower_bound hk hδ0 hδ1 P

/-- **Explicit `k^(3/5) δ^(2/5)` Lower Bound (`explicit_three_fifths_lb`)**: for every `k ≥ 2`,
`δ ∈ (0, 1/2]`, and packing `P : Packing (k - δ)`, `c_lb * (k^(3/5) * δ^(2/5)) ≤ wastedArea P`. -/
theorem explicit_three_fifths_lb {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) :
    c_lb * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) ≤ wastedArea P :=
  (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) c_lb_pos.le).trans
    (three_phase_lower_bound hk hδ0 hδ1 P)

/-- Infimal `k^(3/5) δ^(2/5)` lower bound for `minWastedArea (k - δ)`. -/
theorem minWastedArea_three_fifths_lb {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    c_lb * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) ≤ minWastedArea ((k : ℝ) - δ) :=
  (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) c_lb_pos.le).trans
    (minWastedArea_three_phase_lb hk hδ0 hδ1)

/-- **Explicit `k^(3/8)` Lower Bound (`explicit_three_eighths_lb`)**: for every `k ≥ 2`,
`δ ∈ (0, 1/2]`, and packing `P : Packing (k - δ)`, `c_lb * k^(3/8) ≤ wastedArea P`. -/
theorem explicit_three_eighths_lb {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) :
    c_lb * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ wastedArea P :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) c_lb_pos.le).trans
    (three_phase_lower_bound hk hδ0 hδ1 P)

/-- Infimal `k^(3/8)` lower bound for `minWastedArea (k - δ)`. -/
theorem minWastedArea_three_eighths_lb {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    c_lb * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ minWastedArea ((k : ℝ) - δ) :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) c_lb_pos.le).trans
    (minWastedArea_three_phase_lb hk hδ0 hδ1)

/-! ## Section 5: Standard Integer-Grid Deficiency Bridge (`c*(k)`) -/

/-- Unconditional lower bound relating the standard integer-grid deficiency `c*(k)` to the
Phase I lower bound: `c_phase1 * k^(3/8) ≤ c*(k) + 1` for every `k ≥ 2`. -/
theorem standardDeficiency_plus_one_ge (k : ℕ) (hk : 2 ≤ k) :
    c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (standardDeficiency k : ℝ) + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hlt : minBoxSide (k ^ 2 - (standardDeficiency k + 1)) < (k : ℝ) :=
    minBoxSide_sub_standardDeficiency_succ_lt hk1
  rcases minBoxSide_lt_iff.mp hlt with ⟨L, _, hLk, P, hPcard⟩
  let L' : ℝ := max L ((k : ℝ) - 1 / 2)
  let δ : ℝ := (k : ℝ) - L'
  have hδ0 : 0 < δ := by
    dsimp only [δ, L']
    have : max L ((k : ℝ) - 1 / 2) < (k : ℝ) := max_lt hLk (by linarith)
    linarith
  have hδ1 : δ ≤ 1 / 2 := by
    dsimp only [δ, L']
    linarith [le_max_right L ((k : ℝ) - 1 / 2)]
  have hL_le : L ≤ (k : ℝ) - δ := by
    dsimp only [δ, L']
    linarith [le_max_left L ((k : ℝ) - 1 / 2)]
  let P' : Packing ((k : ℝ) - δ) := P.mono hL_le
  have hlb : c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ wastedArea P' :=
    phase_I_lower_bound hk hδ0 hδ1 P'
  have hsub_le : standardDeficiency k + 1 ≤ k ^ 2 :=
    Nat.succ_le_of_lt (standardDeficiency_lt_sq hk1)
  have hcard_ge : (k : ℝ) ^ 2 - ((standardDeficiency k : ℝ) + 1) ≤ (P'.squares.card : ℝ) := by
    have h1 : ((k ^ 2 - (standardDeficiency k + 1) : ℕ) : ℝ) ≤ (P'.squares.card : ℝ) := by
      rw [Packing.mono_card]
      exact_mod_cast hPcard
    rw [Nat.cast_sub hsub_le] at h1
    push_cast at h1
    linarith
  have hsq_le : ((k : ℝ) - δ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hw_le : wastedArea P' ≤ (standardDeficiency k : ℝ) + 1 := by
    unfold wastedArea
    linarith
  exact hlb.trans hw_le

/-- Direct lower bound `c_phase1 * k^(3/8) - 1 ≤ c*(k)` for every `k ≥ 2`. -/
theorem standardDeficiency_ge_sub_one (k : ℕ) (hk : 2 ≤ k) :
    c_phase1 * (k : ℝ) ^ ((3 : ℝ) / 8) - 1 ≤ (standardDeficiency k : ℝ) := by
  linarith [standardDeficiency_plus_one_ge k hk]

/-- Multiplicative lower bound `(c_phase1 / 2) * k^(3/8) ≤ c*(k)` for every `k ≥ 2` with
`1 ≤ standardDeficiency k` (equivalently `s(k² - 1) = k`). -/
theorem standardDeficiency_ge_half_of_pos (k : ℕ) (hk : 2 ≤ k) (hpos : 1 ≤ standardDeficiency k) :
    (c_phase1 / 2) * (k : ℝ) ^ ((3 : ℝ) / 8) ≤ (standardDeficiency k : ℝ) := by
  have h1 : (1 : ℝ) ≤ (standardDeficiency k : ℝ) := by exact_mod_cast hpos
  have h2 := standardDeficiency_plus_one_ge k hk
  linarith

/-! ## Section 6: Half-Integer Three-Fifths Lower Bound (`W₂(k + 1/2) ≥ c_half * k^(3/5)`) -/

/-- Explicit rational constant for the uniform half-integer `k^(3/5)` lower bound (`9.3e-9`). -/
def c_half : ℝ := (93 : ℝ) / 10 ^ 10

theorem c_half_pos : 0 < c_half := by unfold c_half; positivity

/-- Elementary fractional-part floor for half-integer boxes: every packing of `[0, k + 1/2]^2`
wastes area at least `1 / 4`. -/
theorem wastedArea_half_int_ge_quarter (k : ℕ) (P : Packing ((k : ℝ) + 1 / 2)) :
    (1 / 4 : ℝ) ≤ wastedArea P := by
  have hnn : 0 ≤ wastedArea P := wastedArea_nonneg P
  have hcard : P.squares.card ≤ k ^ 2 + k := by
    by_contra hgt; push Not at hgt
    have hge : ((k ^ 2 + k + 1 : ℕ) : ℝ) ≤ (P.squares.card : ℝ) := by exact_mod_cast hgt
    unfold wastedArea at hnn
    push_cast at hge
    nlinarith only [hnn, hge]
  have hcardR : (P.squares.card : ℝ) ≤ ((k ^ 2 + k : ℕ) : ℝ) := by exact_mod_cast hcard
  unfold wastedArea
  push_cast at hcardR
  nlinarith only [hcardR]

/-- **Half-Integer `k^(3/5)` Lower Bound (`wastedArea_half_int_three_fifths_lb`)**: for every
integer `k ≥ 1` and every packing `P : Packing (k + 1/2)`,
`c_half * k^(3/5) ≤ wastedArea P`. -/
theorem wastedArea_half_int_three_fifths_lb {k : ℕ} (hk : 1 ≤ k) (P : Packing ((k : ℝ) + 1 / 2)) :
    c_half * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ wastedArea P := by
  have hq : (1 / 4 : ℝ) ≤ wastedArea P := wastedArea_half_int_ge_quarter k P
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hk5 : k ≤ 5
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_le5 : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
    have hrpow : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ 5 :=
      calc (k : ℝ) ^ ((3 : ℝ) / 5)
          ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
        _ ≤ 5 := hk_le5
    calc c_half * (k : ℝ) ^ ((3 : ℝ) / 5)
        ≤ c_half * 5 := mul_le_mul_of_nonneg_left hrpow c_half_pos.le
      _ ≤ 1 / 4 := by unfold c_half; norm_num
      _ ≤ wastedArea P := hq
  push Not at hk5
  have heq_L : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  let P' : Packing (((k + 1 : ℕ) : ℝ) - 1 / 2) := heq_L.symm ▸ P
  have hW_cast : ∀ {L₁ L₂ : ℝ} (h : L₁ = L₂) (Q : Packing L₁), wastedArea (h ▸ Q) = wastedArea Q := by
    intro L₁ L₂ h Q; subst h; rfl
  have hW_eq : wastedArea P' = wastedArea P := hW_cast heq_L.symm P
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hδ_lo : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 7) ≤ 1 / 2 := by
    have hk7 : (7 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ k + 1)
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
      (by norm_num : (2 : ℝ) ^ (7 : ℕ) ≤ (7 : ℝ) ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hk7 3)
    have h7 : (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 7)) ^ (7 : ℕ) ≤ (1 / 2 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ _) 7, ← Real.rpow_mul hk1_pos.le,
        show -(3 : ℝ) / 7 * (7 : ℕ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk1_pos.le, Real.rpow_natCast,
        div_pow, one_pow, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hpow
    have hL' : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 7) =
        ((((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 7)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hk1_pos.le _)]; norm_num
    have hR' : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hL', hR']; exact Real.rpow_le_rpow (by positivity) h7 (by norm_num)
  have hp3 : c_phase3 * (((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) * (1 / 2 : ℝ) ^ ((2 : ℝ) / 5)) ≤ wastedArea P := by
    rw [← hW_eq]
    exact phase_III_lower_bound (k := k + 1) (by omega) (by norm_num) le_rfl hδ_lo P'
  have hc3_ge : (123 : ℝ) / 10 ^ 10 ≤ c_phase3 := by
    rcases numeric_const_bounds with ⟨_, hCAS, _, hCrig1, _, _, _, _, _, _, _⟩
    unfold c_phase3
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [c_phase1_eq_r]; unfold r_phase1; norm_num
    · rw [hCAS]; norm_num
    · have h1 : (123 : ℝ) / 10 ^ 10 ≤ 18 / (25 * (1 + 570471 * (10 : ℝ) ^ (2 : ℕ))) := by norm_num
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by have := C_rig1_pos; positivity) (by linarith only [hCrig1]))
    · unfold r_phase3_pow; norm_num
  have hp3' : ((123 : ℝ) / 10 ^ 10) * ((k : ℝ) ^ ((3 : ℝ) / 5) * (1 / 2 : ℝ) ^ ((2 : ℝ) / 5)) ≤ wastedArea P := by
    have hk_le : (k : ℝ) ^ ((3 : ℝ) / 5) ≤ ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ k) (by norm_num)
    exact (mul_le_mul hc3_ge (mul_le_mul_of_nonneg_right hk_le (by positivity)) (by positivity) c_phase3_pos.le).trans hp3
  have hpow5 : (c_half * (k : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) ≤ (wastedArea P) ^ (5 : ℕ) := by
    have hD5 := pow_le_pow_left₀ (by positivity) hp3' 5
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 5, ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ _) 5, ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) / 5 * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) / 5 * (5 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hD5
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 5, ← Real.rpow_mul hk_pos.le,
      show (3 : ℝ) / 5 * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hnum : c_half ^ (5 : ℕ) ≤ ((123 : ℝ) / 10 ^ 10) ^ (5 : ℕ) * (1 / 2 : ℝ) ^ (2 : ℕ) := by
      unfold c_half; norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (pow_nonneg hk_pos.le 3)
    have hrew : ((123 : ℝ) / 10 ^ 10) ^ (5 : ℕ) * (1 / 2 : ℝ) ^ (2 : ℕ) * (k : ℝ) ^ (3 : ℕ) =
        ((123 : ℝ) / 10 ^ 10) ^ (5 : ℕ) * ((k : ℝ) ^ (3 : ℕ) * (1 / 2 : ℝ) ^ (2 : ℕ)) := by ring
    linarith only [hmul, hD5, hrew]
  have hL' : c_half * (k : ℝ) ^ ((3 : ℝ) / 5) =
      ((c_half * (k : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := c_half_pos; positivity)]; norm_num
  have hR' : wastedArea P = ((wastedArea P) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hq])]; norm_num
  rw [hL', hR']; exact Real.rpow_le_rpow (by have := c_half_pos; positivity) hpow5 (by norm_num)

/-- Infimal half-integer `k^(3/5)` lower bound: `c_half * k^(3/5) ≤ minWastedArea (k + 1/2)`
for every integer `k ≥ 1`. -/
theorem minWastedArea_half_int_three_fifths_lb {k : ℕ} (hk : 1 ≤ k) :
    c_half * (k : ℝ) ^ ((3 : ℝ) / 5) ≤ minWastedArea ((k : ℝ) + 1 / 2) := by
  unfold minWastedArea
  refine le_csInf ?_ ?_
  · let P0 : Packing ((k : ℝ) + 1 / 2) :=
      { squares := ∅
        inBox := fun _ h => absurd h (Finset.notMem_empty _)
        pairwiseDisjoint := fun _ h => absurd h (by simp) }
    exact ⟨wastedArea P0, P0, rfl⟩
  · rintro _ ⟨P, rfl⟩
    exact wastedArea_half_int_three_fifths_lb hk P

end SquarePacking
