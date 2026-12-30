module

public import SquarePacking.UpperBound.Depth2Engine
public import SquarePacking.UpperBound.ThreeFifths

/-!
# Large-Scale Three-Phase Upper Bound (`SquarePacking.UpperBound.ThreePhaseLarge`)

Proves `wastedArea P ≤ 52 * threePhaseEnvelope k δ` for all `k ≥ 2^64` and `δ ∈ (0, 1/2]`
with `k * δ^5 < 22 * 10^6`, using the uniform depth-2 ODE-glide engine (`packTrapezoidInt_depth2_ode`)
combined with right-strip peeling (`packTrapezoidReal_peel`):
1. `packSquare_depth2_peel`: general square-packing wrapper yielding
   `wastedArea P ≤ 2 * k * A.s + (924/100 + (124/10) * (A.z / T0^2)) * T0 * b + 256 / (T0 * √T0)`;
2. `three_phase_d2_phase1`: phase I (`δ ≤ k^(-5/8)`);
3. `three_phase_d2_phase2`: phase II (`k^(-5/8) < δ ≤ k^(-3/7)`);
4. `three_phase_d2_phase3`: phase III (`k^(-3/7) < δ`, `k * δ^5 < 22 * 10^6`).
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-- General depth-2 ODE-glide plus right-strip peel square packer for `δ ≤ 1/100` and
`T0 ≤ 1/2500`. -/
theorem packSquare_depth2_peel {k b : ℕ} (hb : 6 ≤ b) (hbk : b ≤ k / 2)
    {δ T0 : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 100)
    (hT0_pos : 0 < T0) (hT0_le : T0 ≤ 1 / 2500)
    (hz_le : (mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ_le])).z ≤ T0 ^ 2 / 9)
    (hT3_le : T0 ^ 3 ≤ (mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ_le])).z / 10)
    (hbm : 4 / T0 ≤ (b : ℝ))
    (hH_ge : 14 / T0 ^ 2 +
      (mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ_le])).z * ((b : ℝ) - δ) ≤
        (k : ℝ) - (b : ℝ)) :
    let A := mkTiltedRowAngle_all hb hδ0 (by linarith only [hδ_le])
    ∃ P : Packing ((k : ℝ) - δ),
      wastedArea P ≤
        2 * (k : ℝ) * A.s +
          ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
          256 / (T0 * Real.sqrt T0) := by
  have hδ1 : δ < 1 := by linarith only [hδ_le]
  intro A
  have hsqT0_pos : 0 < Real.sqrt T0 := Real.sqrt_pos.mpr hT0_pos
  have hsqT0_sq : Real.sqrt T0 ^ 2 = T0 := Real.sq_sqrt hT0_pos.le
  have hsqT0_le : Real.sqrt T0 ≤ 1 / 50 := by
    calc Real.sqrt T0 ≤ Real.sqrt ((1 / 50 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hT0_le])
      _ = 1 / 50 := Real.sqrt_sq (by norm_num)
  have hT0_sqT0 : T0 ≤ (1 / 50 : ℝ) * Real.sqrt T0 := by
    have h1 := mul_le_mul_of_nonneg_right hsqT0_le hsqT0_pos.le
    nlinarith only [h1, hsqT0_sq]
  have hT0_prod_le : T0 * Real.sqrt T0 ≤ 1 / 125000 := by
    calc T0 * Real.sqrt T0 ≤ (1 / 2500 : ℝ) * (1 / 50 : ℝ) :=
          mul_le_mul hT0_le hsqT0_le hsqT0_pos.le (by norm_num)
      _ = 1 / 125000 := by norm_num
  have hinv_ge : (125000 : ℝ) ≤ 1 / (T0 * Real.sqrt T0) := by
    rw [le_div_iff₀ (mul_pos hT0_pos hsqT0_pos)]
    linarith only [hT0_prod_le]
  let m_s : ℕ := Nat.floor (4 / T0)
  have hm_le : (m_s : ℝ) ≤ 4 / T0 := Nat.floor_le (by positivity)
  have hm_gt : 4 / T0 - 1 < (m_s : ℝ) := by
    dsimp only [m_s]; linarith only [Nat.lt_floor_add_one (4 / T0)]
  have h4T0_ge : (10000 : ℝ) ≤ 4 / T0 := by
    rw [le_div_iff₀ hT0_pos]; linarith only [hT0_le]
  have hm_ge6 : 6 ≤ m_s := by
    have : (6 : ℝ) ≤ (m_s : ℝ) := by linarith only [hm_gt, h4T0_ge]
    exact_mod_cast this
  have hmb : m_s ≤ b := by
    have : (m_s : ℝ) ≤ (b : ℝ) := hm_le.trans hbm
    exact_mod_cast this
  let A_p := mkTiltedRowAngle_all hm_ge6 hδ0 hδ1
  have htb_p := tiltedRowAngle_bounds hm_ge6 hδ0 hδ1
  let D_p : ℝ := 2 * (m_s : ℝ) - δ
  have hDp_ge : (7999 / 1000 : ℝ) / T0 ≤ D_p := by
    have h1 : (201 / 100 : ℝ) ≤ (1 / 1000 : ℝ) / T0 := by
      rw [le_div_iff₀ hT0_pos]; linarith only [hT0_le]
    have heq : 2 * (4 / T0 - 1) - 1 / 100 = 8 / T0 - 201 / 100 := by ring
    have heq2 : 8 / T0 - (1 / 1000 : ℝ) / T0 = (7999 / 1000 : ℝ) / T0 := by ring
    dsimp only [D_p]; linarith only [hm_gt, hδ_le, h1, heq, heq2]
  have hDp_le : D_p ≤ 8 / T0 := by
    dsimp only [D_p]; linarith only [hm_le, hδ0, show 2 * (4 / T0) = 8 / T0 by ring]
  have hDp_pos : 0 < D_p := htb_p.1.1
  have hAp_s_le : A_p.s ≤ (501 / 1000 : ℝ) * T0 + (71 / 1000 : ℝ) * Real.sqrt T0 := by
    have hup_le : δ * D_p ≤ 8 * δ / T0 := by
      calc δ * D_p ≤ δ * (8 / T0) := mul_le_mul_of_nonneg_left hDp_le hδ0.le
        _ = 8 * δ / T0 := by ring
    have hRp_le : Real.sqrt (1 + δ * D_p) ≤ 1 + Real.sqrt (8 * δ / T0) := by
      have h1 : 1 + δ * D_p ≤ (1 + Real.sqrt (8 * δ / T0)) ^ 2 := by
        have hsq : Real.sqrt (8 * δ / T0) ^ 2 = 8 * δ / T0 := Real.sq_sqrt (by positivity)
        have hnn : 0 ≤ Real.sqrt (8 * δ / T0) := Real.sqrt_nonneg _
        nlinarith only [hup_le, hsq, hnn]
      calc Real.sqrt (1 + δ * D_p) ≤ Real.sqrt ((1 + Real.sqrt (8 * δ / T0)) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = 1 + Real.sqrt (8 * δ / T0) := Real.sqrt_sq (by positivity)
    have hsq_8d : Real.sqrt (8 * δ / T0) ≤ (283 / 1000 : ℝ) / Real.sqrt T0 := by
      have hbd : 8 * δ / T0 ≤ ((283 / 1000 : ℝ) / Real.sqrt T0) ^ 2 := by
        rw [div_pow, hsqT0_sq]
        exact div_le_div_of_nonneg_right (by linarith only [hδ_le]) hT0_pos.le
      calc Real.sqrt (8 * δ / T0) ≤ Real.sqrt (((283 / 1000 : ℝ) / Real.sqrt T0) ^ 2) :=
            Real.sqrt_le_sqrt hbd
        _ = (283 / 1000 : ℝ) / Real.sqrt T0 := Real.sqrt_sq (by positivity)
    have h1 : A_p.s ≤ 2 * ((2 + (283 / 1000 : ℝ) / Real.sqrt T0) / ((7999 / 1000 : ℝ) / T0)) := by
      have ht : (1 + Real.sqrt (1 + δ * D_p)) / D_p ≤
          (2 + (283 / 1000 : ℝ) / Real.sqrt T0) / ((7999 / 1000 : ℝ) / T0) :=
        div_le_div₀ (by positivity) (by linarith only [hRp_le, hsq_8d]) (by positivity) hDp_ge
      linarith only [htb_p.2.2.1.1, ht]
    have heq : 2 * ((2 + (283 / 1000 : ℝ) / Real.sqrt T0) / ((7999 / 1000 : ℝ) / T0)) =
        (4000 / 7999 : ℝ) * T0 + (566 / 7999 : ℝ) * Real.sqrt T0 := by
      have hT : T0 / Real.sqrt T0 = Real.sqrt T0 := by
        rw [div_eq_iff hsqT0_pos.ne']; linarith only [hsqT0_sq]
      calc 2 * ((2 + (283 / 1000 : ℝ) / Real.sqrt T0) / ((7999 / 1000 : ℝ) / T0))
          = (4000 / 7999 : ℝ) * T0 + (566 / 7999 : ℝ) * (T0 / Real.sqrt T0) := by
              field_simp [hT0_pos.ne', hsqT0_pos.ne']; ring
        _ = (4000 / 7999 : ℝ) * T0 + (566 / 7999 : ℝ) * Real.sqrt T0 := by rw [hT]
    rw [heq] at h1
    nlinarith only [h1, hT0_pos, hsqT0_pos]
  have hAp_s_sq : A_p.s ≤ (9 / 100 : ℝ) * Real.sqrt T0 := by
    nlinarith only [hAp_s_le, hT0_sqT0, hsqT0_pos]
  have hχ_min_nn : (0 : ℝ) ≤ 7 / T0 ^ 2 := by positivity
  have hH_ge' : 2 * (7 / T0 ^ 2) + A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    linarith only [hH_ge, show 2 * (7 / T0 ^ 2) = 14 / T0 ^ 2 by ring]
  have hTrap : ∀ χ : ℝ, 7 / T0 ^ 2 ≤ χ → χ ≤ 7 / T0 ^ 2 + 2 →
      ∃ P : RegionPacking (rightTrapezoid χ A.z ((b : ℝ) - δ)),
        rightTrapezoidArea χ A.z ((b : ℝ) - δ) - (P.card : ℝ) ≤
          ((231 / 100 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
            64 / (T0 * Real.sqrt T0) := by
    intro χ hχ_lo hχ_hi
    have hχ_nn : 0 ≤ χ := hχ_min_nn.trans hχ_lo
    rcases packTrapezoidInt_depth2_ode (b - m_s) hT0_pos hT0_le A.hz_pos hz_le hT3_le hχ_lo with
      ⟨P_L, hPL⟩
    rcases packTrapezoidReal_peel hχ_nn A.hz_pos.le hδ0 hδ1 hm_ge6 hmb P_L with ⟨Q, hQ⟩
    refine ⟨Q, hQ.trans ?_⟩
    have hWint_le : ((b - m_s : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b m_s
    have hWs_le : (m_s : ℝ) - δ ≤ 4 / T0 := by linarith only [hm_le, hδ0]
    have hWs_nn : 0 ≤ (m_s : ℝ) - δ := by
      have : (6 : ℝ) ≤ (m_s : ℝ) := by exact_mod_cast hm_ge6
      linarith only [this, hδ1]
    have hPL' : rightTrapezoidArea χ A.z ((b - m_s : ℕ) : ℝ) - (P_L.card : ℝ) ≤
        ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
          62 / (T0 * Real.sqrt T0) := by
      have h1 : ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * ((b - m_s : ℕ) : ℝ) ≤
          ((23 / 10 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hWint_le (by have := A.hz_pos; positivity)
      linarith only [hPL, h1]
    have hHs_le : χ + A.z * ((b - m_s : ℕ) : ℝ) ≤ 7 / T0 ^ 2 + 2 + A.z * (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hWint_le A.hz_pos.le
      linarith only [hχ_hi, this]
    have hHs_Ap : (χ + A.z * ((b - m_s : ℕ) : ℝ)) * A_p.s ≤
        (1 / 100 : ℝ) * T0 * (b : ℝ) + (58 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
      have h1 := mul_le_mul_of_nonneg_right hHs_le A_p.hs_pos.le
      have ht1 : (7 / T0 ^ 2) * A_p.s ≤ (57 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
        have ha := mul_le_mul_of_nonneg_left hAp_s_le (by positivity : (0 : ℝ) ≤ 7 / T0 ^ 2)
        have heq : 7 / T0 ^ 2 * ((501 / 1000 : ℝ) * T0 + (71 / 1000 : ℝ) * Real.sqrt T0) =
            (3507 / 1000 : ℝ) * Real.sqrt T0 / (T0 * Real.sqrt T0) +
              (497 / 1000 : ℝ) / (T0 * Real.sqrt T0) := by
          have hT : T0 = Real.sqrt T0 * Real.sqrt T0 := by linarith only [hsqT0_sq]
          field_simp [hT0_pos.ne', hsqT0_pos.ne']
          nlinarith only [hT]
        rw [heq] at ha
        have hb : (3507 / 1000 : ℝ) * Real.sqrt T0 / (T0 * Real.sqrt T0) ≤
            (73 / 1000 : ℝ) / (T0 * Real.sqrt T0) :=
          div_le_div_of_nonneg_right (by linarith only [hsqT0_le]) (mul_pos hT0_pos hsqT0_pos).le
        have hc : (73 / 1000 : ℝ) / (T0 * Real.sqrt T0) + (497 / 1000 : ℝ) / (T0 * Real.sqrt T0) =
            (57 / 100 : ℝ) / (T0 * Real.sqrt T0) := by ring
        linarith only [ha, hb, hc]
      have ht2 : 2 * A_p.s ≤ (1 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
        have ha : 2 * A_p.s ≤ 1 := by nlinarith only [hAp_s_sq, hsqT0_le]
        linarith only [ha, hinv_ge, show (1 / 100 : ℝ) / (T0 * Real.sqrt T0) = (1 / 100 : ℝ) * (1 / (T0 * Real.sqrt T0)) by ring]
      have ht3 : A.z * (b : ℝ) * A_p.s ≤ (1 / 100 : ℝ) * T0 * (b : ℝ) := by
        have ha := mul_le_mul (mul_le_mul_of_nonneg_right hz_le (Nat.cast_nonneg b)) hAp_s_sq
          A_p.hs_pos.le (by positivity)
        have heq : T0 ^ 2 / 9 * (b : ℝ) * ((9 / 100 : ℝ) * Real.sqrt T0) =
            (1 / 100 : ℝ) * (T0 * Real.sqrt T0) * (T0 * (b : ℝ)) := by ring
        rw [heq] at ha
        have hb : (1 / 100 : ℝ) * (T0 * Real.sqrt T0) ≤ 1 / 100 := by linarith only [hT0_prod_le]
        have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg hT0_pos.le (Nat.cast_nonneg b))
        linarith only [ha, hc]
      linarith only [h1, ht1, ht2, ht3,
        show (7 / T0 ^ 2 + 2 + A.z * (b : ℝ)) * A_p.s =
          (7 / T0 ^ 2) * A_p.s + 2 * A_p.s + A.z * (b : ℝ) * A_p.s by ring,
        show (57 / 100 : ℝ) / (T0 * Real.sqrt T0) + (1 / 100 : ℝ) / (T0 * Real.sqrt T0) =
          (58 / 100 : ℝ) / (T0 * Real.sqrt T0) by ring]
    have hms_term : (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) ≤
        (140 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
      have ha : (m_s : ℝ) ≤ (8 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
        have h1 : 4 / T0 = 4 * Real.sqrt T0 / (T0 * Real.sqrt T0) := by
          field_simp [hT0_pos.ne', hsqT0_pos.ne']
        have h2 : 4 * Real.sqrt T0 / (T0 * Real.sqrt T0) ≤ (8 / 100 : ℝ) / (T0 * Real.sqrt T0) :=
          div_le_div_of_nonneg_right (by linarith only [hsqT0_le]) (mul_pos hT0_pos hsqT0_pos).le
        linarith only [hm_le, h1, h2]
      have hb : (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) ≤ (132 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
        have h1 : (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) ≤ (16 / T0 ^ 2) * A_p.s := by
          have h1' := mul_le_mul hm_le hWs_le hWs_nn (by positivity)
          have h2' := mul_le_mul_of_nonneg_right h1' A_p.hs_pos.le
          linarith only [h2',
            show (4 / T0) * (4 / T0) * A_p.s = (16 / T0 ^ 2) * A_p.s by ring,
            show (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) = (m_s : ℝ) * ((m_s : ℝ) - δ) * A_p.s by ring]
        have h2 := mul_le_mul_of_nonneg_left hAp_s_le (by positivity : (0 : ℝ) ≤ 16 / T0 ^ 2)
        have heq : 16 / T0 ^ 2 * ((501 / 1000 : ℝ) * T0 + (71 / 1000 : ℝ) * Real.sqrt T0) =
            (8016 / 1000 : ℝ) * Real.sqrt T0 / (T0 * Real.sqrt T0) +
              (1136 / 1000 : ℝ) / (T0 * Real.sqrt T0) := by
          have hT : T0 = Real.sqrt T0 * Real.sqrt T0 := by linarith only [hsqT0_sq]
          field_simp [hT0_pos.ne', hsqT0_pos.ne']
          nlinarith only [hT]
        rw [heq] at h2
        have h3 : (8016 / 1000 : ℝ) * Real.sqrt T0 / (T0 * Real.sqrt T0) ≤
            (184 / 1000 : ℝ) / (T0 * Real.sqrt T0) :=
          div_le_div_of_nonneg_right (by linarith only [hsqT0_le]) (mul_pos hT0_pos hsqT0_pos).le
        have h4 : (184 / 1000 : ℝ) / (T0 * Real.sqrt T0) + (1136 / 1000 : ℝ) / (T0 * Real.sqrt T0) =
            (132 / 100 : ℝ) / (T0 * Real.sqrt T0) := by ring
        linarith only [h1, h2, h3, h4]
      linarith only [ha, hb,
        show (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) = (m_s : ℝ) + (m_s : ℝ) * (((m_s : ℝ) - δ) * A_p.s) by ring,
        show (8 / 100 : ℝ) / (T0 * Real.sqrt T0) + (132 / 100 : ℝ) / (T0 * Real.sqrt T0) =
          (140 / 100 : ℝ) / (T0 * Real.sqrt T0) by ring]
    have htri : (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ (2 / 100 : ℝ) / (T0 * Real.sqrt T0) := by
      have h1 : (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ (1 / 2 : ℝ) * (T0 ^ 2 / 9) * (4 / T0) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by norm_num))
          (pow_le_pow_left₀ hWs_nn hWs_le 2) (sq_nonneg _) (by positivity)
      have h2 : (1 / 2 : ℝ) * (T0 ^ 2 / 9) * (4 / T0) ^ 2 = 8 / 9 := by field_simp [hT0_pos.ne']; ring
      linarith only [h1, h2, hinv_ge, show (2 / 100 : ℝ) / (T0 * Real.sqrt T0) = (2 / 100 : ℝ) * (1 / (T0 * Real.sqrt T0)) by ring]
    show (rightTrapezoidArea χ A.z ((b - m_s : ℕ) : ℝ) - (P_L.card : ℝ)) +
      (χ + A.z * ((b - m_s : ℕ) : ℝ)) * A_p.s +
      (m_s : ℝ) * (1 + ((m_s : ℝ) - δ) * A_p.s) + (1 / 2 : ℝ) * A.z * ((m_s : ℝ) - δ) ^ 2 ≤ _
    have hsum_inv : 62 / (T0 * Real.sqrt T0) + (58 / 100 : ℝ) / (T0 * Real.sqrt T0) +
        (140 / 100 : ℝ) / (T0 * Real.sqrt T0) + (2 / 100 : ℝ) / (T0 * Real.sqrt T0) =
        64 / (T0 * Real.sqrt T0) := by ring
    linarith only [hPL', hHs_Ap, hms_term, htri, hsum_inv]
  rcases packSquare_of_trapezoid hb hbk hδ0 hδ1 hχ_min_nn hH_ge' hTrap with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show (2 * (k : ℝ) - (b : ℝ) - δ) * A.s +
    4 * (((231 / 100 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
      64 / (T0 * Real.sqrt T0)) ≤ _
  have hdrop : (2 * (k : ℝ) - (b : ℝ) - δ) * A.s ≤ 2 * (k : ℝ) * A.s := by
    have hbR : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith only [hbR, hδ0, A.hs_pos]
  have h4mul : 4 * (((231 / 100 : ℝ) + (31 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
      64 / (T0 * Real.sqrt T0)) =
      ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
        256 / (T0 * Real.sqrt T0) := by ring
  linarith only [hdrop, h4mul]

/-- Phase I (`2^64 ≤ k`, `0 < δ ≤ k^(-5/8)`): `wastedArea P ≤ 52 * threePhaseEnvelope k δ`. -/
theorem three_phase_d2_phase1 {k : ℕ} {δ : ℝ}
    (hk : (2 : ℝ) ^ (64 : ℕ) ≤ (k : ℝ)) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ (k : ℝ) ^ (-(5 : ℝ) / 8)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk
  have hk18_ge : (256 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num : (256 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk14_ge : (65536 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
    (le_rpow_div_of_pow_le 1 4 (by norm_num) (by positivity) (by norm_num) (by norm_num : (65536 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk38_ge : (2 : ℝ) ^ (24 : ℕ) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 3 8 (by positivity) (by positivity) (by norm_num) (by norm_num : ((2 : ℝ) ^ (24 : ℕ)) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk58_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) ^ ((5 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 5 8 (by positivity) (by positivity) (by norm_num) (by norm_num : ((2 : ℝ) ^ (40 : ℕ)) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 5)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hδ_100 : δ ≤ 1 / 100 := by
    have h1 : (k : ℝ) ^ (-(5 : ℝ) / 8) = 1 / (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    calc δ ≤ 1 / (k : ℝ) ^ ((5 : ℝ) / 8) := by rwa [← h1]
      _ ≤ 1 / (2 : ℝ) ^ (40 : ℕ) := div_le_div_of_nonneg_left zero_le_one (by positivity) hk58_ge
      _ ≤ 1 / 100 := by norm_num
  have hδ1 : δ < 1 := by linarith only [hδ_100]
  let b0 : ℝ := (24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8)
  have hb0_ge : (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ b0 := by dsimp only [b0]; linarith only [hk58_ge]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hk_58_le : (k : ℝ) ^ ((5 : ℝ) / 8) ≤ (k : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) (by norm_num)).trans (Real.rpow_one _).le
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; dsimp only [b0] at hb_le; linarith only [hb_le, hk_58_le]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (19999 / 10000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ_100]
  have hD_le : D ≤ 2 * b0 := by dsimp only [D]; linarith only [hb_le, hδ0]
  have hD_pos : 0 < D := htb.1.1
  have hu_le : δ * D ≤ 48 / 100 := by
    have h1 : δ * D ≤ (k : ℝ) ^ (-(5 : ℝ) / 8) * (2 * b0) :=
      mul_le_mul hδ_le hD_le hD_pos.le (by positivity)
    have heq : (k : ℝ) ^ (-(5 : ℝ) / 8) * (2 * b0) = 48 / 100 := by
      dsimp only [b0]
      have hmul : (k : ℝ) ^ (-(5 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (k : ℝ) ^ (-(5 : ℝ) / 8) * (2 * ((24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8)))
          = (48 / 100 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8)) := by ring
        _ = 48 / 100 := by rw [hmul, mul_one]
    linarith only [h1, heq]
  have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤ (4667 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
    have h1R : 1 + Real.sqrt (1 + δ * D) ≤ 224 / 100 := by linarith only [htb.2.1.1, hu_le]
    have hinv : (k : ℝ) ^ (-(5 : ℝ) / 8) = 1 / (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    calc (1 + Real.sqrt (1 + δ * D)) / D ≤ (224 / 100 : ℝ) / ((19999 / 10000 : ℝ) * b0) :=
          div_le_div₀ (by norm_num) h1R (by positivity) hD_ge
      _ = ((224 / 100 : ℝ) / ((19999 / 10000 : ℝ) * (24 / 100 : ℝ))) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
          dsimp only [b0]; rw [hinv]; field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
      _ ≤ (4667 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 1000 := by
    have hk_inv : (k : ℝ) ^ (-(5 : ℝ) / 8) ≤ 1 / (2 : ℝ) ^ (40 : ℕ) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hk58_ge
    exact ht_le.trans ((mul_le_mul_of_nonneg_left hk_inv (by norm_num)).trans (by norm_num))
  have hs_le : A.s ≤ (9334 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
    linarith only [htb.2.2.1.1, ht_le]
  have hz_le_k : A.z ≤ (9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
    rw [htb.2.2.1.2.1]
    have hden : (999999 / 1000000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
      nlinarith only [htb.1.2.2.1, ht_c]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((4667 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8))) / (999999 / 1000000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
      _ ≤ (9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
          nlinarith only [Real.rpow_pos_of_pos hk_pos (-(5 : ℝ) / 8)]
  have hz_ge_k : (25 / 3 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) ≤ A.z := by
    have h1 : 2 / b0 ≤ 2 / (b : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < b)) hb_le
    have h2 : 2 / b0 = (25 / 3 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
      dsimp only [b0]; rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']; ring
    linarith only [h1, h2, htb.2.2.2.1]
  let T0 : ℝ := (59 / 10 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 4)
  have hT0_pos : 0 < T0 := by dsimp only [T0]; positivity
  have hT0_le : T0 ≤ 1 / 2500 := by
    have hk_inv : (k : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 65536 := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk14_ge
    dsimp only [T0]; linarith only [hk_inv]
  have hT02_eq : T0 ^ 2 = (3481 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp only [T0]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]; norm_num
  have hT03_eq : T0 ^ 3 = (205379 / 1000 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4) := by
    dsimp only [T0]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]; norm_num
  have hz_div_T02 : A.z / T0 ^ 2 ≤ 2 / 1000 := by
    rw [hT02_eq]
    have hrat : (k : ℝ) ^ (-(5 : ℝ) / 8) / (k : ℝ) ^ (-(1 : ℝ) / 2) = (k : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_sub hk_pos]; norm_num
    have hk_m18 : (k : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 / 256 := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk18_ge
    calc A.z / ((3481 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2))
        ≤ ((9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) / ((3481 / 100 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hz_le_k (by positivity)
      _ = ((9335 / 1000 : ℝ) / (3481 / 100 : ℝ)) * (k : ℝ) ^ (-(1 : ℝ) / 8) := by rw [← hrat]; ring
      _ ≤ ((9335 / 1000 : ℝ) / (3481 / 100 : ℝ)) * (1 / 256 : ℝ) :=
          mul_le_mul_of_nonneg_left hk_m18 (by norm_num)
      _ ≤ 2 / 1000 := by norm_num
  have hz_le_T29 : A.z ≤ T0 ^ 2 / 9 := by
    have := (div_le_iff₀ (sq_pos_of_pos hT0_pos)).mp hz_div_T02
    nlinarith only [this, sq_pos_of_pos hT0_pos]
  have hT3_le : T0 ^ 3 ≤ A.z / 10 := by
    rw [hT03_eq]
    have hsplit : (k : ℝ) ^ (-(3 : ℝ) / 4) = (k : ℝ) ^ (-(1 : ℝ) / 8) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hk_m18 : (k : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 / 256 := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk18_ge
    rw [hsplit]
    calc (205379 / 1000 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 8) * (k : ℝ) ^ (-(5 : ℝ) / 8))
        ≤ (205379 / 1000 : ℝ) * ((1 / 256 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_m18 (by positivity)) (by norm_num)
      _ ≤ (25 / 30 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) := by
          nlinarith only [Real.rpow_pos_of_pos hk_pos (-(5 : ℝ) / 8)]
      _ ≤ A.z / 10 := by linarith only [hz_ge_k]
  have hbm : 4 / T0 ≤ (b : ℝ) := by
    have h1 : 4 / T0 = (40 / 59 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      dsimp only [T0]; rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]; field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']; ring
    have h2 : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 8) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h3 : (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (24 : ℕ) ≤ (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left hk38_ge (by positivity)
    rw [h1]; dsimp only [b0] at hb_gt hb0_ge; linarith only [hb_gt, hb0_ge, h3]
  have hH_ge : 14 / T0 ^ 2 + A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have ht1 : 14 / T0 ^ 2 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hT02_eq, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      have heq : 14 / ((3481 / 100 : ℝ) * (1 / (k : ℝ) ^ ((1 : ℝ) / 2))) =
          (1400 / 3481 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
        field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']; ring
      rw [heq]; linarith only [Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 2)]
    have hk12_le : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) / 4 := by
      have h1 : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2 : (4 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
        have := mul_le_mul hk14_ge hk14_ge (by norm_num) (by positivity)
        have heq : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [this, heq]
      nlinarith only [h1, h2, Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 2)]
    have ht2 : A.z * ((b : ℝ) - δ) ≤ 3 := by
      have hb_nn : 0 ≤ (b : ℝ) - δ := by
        have h6 : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
        linarith only [h6, hδ1]
      have ha : A.z * ((b : ℝ) - δ) ≤ ((9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) * b0 :=
        mul_le_mul hz_le_k (by linarith only [hb_le, hδ0]) hb_nn (by positivity)
      have heq : (9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) * b0 = (9335 / 1000 : ℝ) * (24 / 100 : ℝ) := by
        dsimp only [b0]
        have hmul : (k : ℝ) ^ (-(5 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        calc (9335 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) * ((24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8))
            = (9335 / 1000 : ℝ) * (24 / 100 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 8) * (k : ℝ) ^ ((5 : ℝ) / 8)) := by ring
          _ = (9335 / 1000 : ℝ) * (24 / 100 : ℝ) := by rw [hmul, mul_one]
      linarith only [ha, heq]
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      push_cast at this; linarith only [this]
    linarith only [ht1, hk12_le, ht2, hb_half, hk]
  rcases packSquare_depth2_peel hb_ge6 hbk hδ0 hδ_100 hT0_pos hT0_le hz_le_T29 hT3_le hbm hH_ge with
    ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
    256 / (T0 * Real.sqrt T0) ≤ _
  have h1 : 2 * (k : ℝ) * A.s ≤ (18668 / 1000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have ha := mul_le_mul_of_nonneg_left hs_le (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have heq : 2 * (k : ℝ) * ((9334 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) =
        (18668 / 1000 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      have hm : (k : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8) = (k : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [mul_rpow_self hk_pos]; norm_num
      linarith only [hm, show 2 * (k : ℝ) * ((9334 / 1000 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) =
        (18668 / 1000 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 8)) by ring]
    linarith only [ha, heq]
  have h2 : ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) ≤
      (1313 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have hT0b : T0 * (b : ℝ) ≤ (59 / 10 : ℝ) * (24 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
      have ha := mul_le_mul_of_nonneg_left hb_le hT0_pos.le
      have heq : T0 * b0 = (59 / 10 : ℝ) * (24 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
        dsimp only [T0, b0]
        have hm : (k : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((5 : ℝ) / 8) = (k : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        calc (59 / 10 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 4) * ((24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8))
            = (59 / 10 : ℝ) * (24 / 100 : ℝ) * ((k : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((5 : ℝ) / 8)) := by ring
          _ = (59 / 10 : ℝ) * (24 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by rw [hm]
      linarith only [ha, heq]
    have hc : (924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2) ≤ 927 / 100 := by
      linarith only [hz_div_T02]
    have ha := mul_le_mul hc hT0b (mul_nonneg hT0_pos.le (Nat.cast_nonneg b)) (by norm_num)
    have h38_nn : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 8) := by positivity
    nlinarith only [ha, h38_nn,
      show ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) =
        ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * (T0 * (b : ℝ)) by ring]
  have h3 : 256 / (T0 * Real.sqrt T0) ≤ (1788 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
    have hT15 : (1432 / 100 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 8) ≤ T0 * Real.sqrt T0 := by
      have hsq : Real.sqrt T0 = Real.sqrt (59 / 10) * (k : ℝ) ^ (-(1 : ℝ) / 8) := by
        dsimp only [T0]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 59 / 10), Real.sqrt_eq_rpow ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]; norm_num
      have hsq59 : (2428 / 1000 : ℝ) ≤ Real.sqrt (59 / 10) := by
        calc (2428 / 1000 : ℝ) = Real.sqrt ((2428 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (59 / 10) := Real.sqrt_le_sqrt (by norm_num)
      rw [hsq]
      dsimp only [T0]
      have hm : (k : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ (-(1 : ℝ) / 8) = (k : ℝ) ^ (-(3 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have heq : (59 / 10 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 4) * (Real.sqrt (59 / 10) * (k : ℝ) ^ (-(1 : ℝ) / 8)) =
          (59 / 10 : ℝ) * Real.sqrt (59 / 10) * (k : ℝ) ^ (-(3 : ℝ) / 8) := by rw [← hm]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsq59]) (by positivity)
    calc 256 / (T0 * Real.sqrt T0)
        ≤ 256 / ((1432 / 100 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 8)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hT15
      _ = (256 / (1432 / 100 : ℝ)) * (k : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
          field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
      _ ≤ (1788 / 100 : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have henv : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ threePhaseEnvelope k δ := le_max_left _ _
  have h38_nn : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 8) := by positivity
  linarith only [h1, h2, h3, henv, h38_nn]

/-- Phase II (`2^64 ≤ k`, `k^(-5/8) < δ ≤ k^(-3/7)`): `wastedArea P ≤ 52 * threePhaseEnvelope k δ`. -/
theorem three_phase_d2_phase2 {k : ℕ} {δ : ℝ}
    (hk : (2 : ℝ) ^ (64 : ℕ) ≤ (k : ℝ))
    (hδ_gt : (k : ℝ) ^ (-(5 : ℝ) / 8) < δ)
    (hδ_le : δ ≤ (k : ℝ) ^ (-(3 : ℝ) / 7)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk
  have hδ0 : 0 < δ := lt_trans (Real.rpow_pos_of_pos hk_pos _) hδ_gt
  have hk18_ge : (256 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 1 8 (by norm_num) (by positivity) (by norm_num) (by norm_num : (256 : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk14_ge : (65536 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) :=
    (le_rpow_div_of_pow_le 1 4 (by norm_num) (by positivity) (by norm_num) (by norm_num : (65536 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 1)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk38_ge : (2 : ℝ) ^ (24 : ℕ) ≤ (k : ℝ) ^ ((3 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 3 8 (by positivity) (by positivity) (by norm_num) (by norm_num : ((2 : ℝ) ^ (24 : ℕ)) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk58_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) ^ ((5 : ℝ) / 8) :=
    (le_rpow_div_of_pow_le 5 8 (by positivity) (by positivity) (by norm_num) (by norm_num : ((2 : ℝ) ^ (40 : ℕ)) ^ 8 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 5)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hδ_100 : δ ≤ 1 / 100 := by
    have hk37 : (100 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 7) :=
      (le_rpow_div_of_pow_le 3 7 (by norm_num) (by positivity) (by norm_num) (by norm_num : (100 : ℝ) ^ 7 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
        (Real.rpow_le_rpow (by positivity) hk (by norm_num))
    have h1 : (k : ℝ) ^ (-(3 : ℝ) / 7) = 1 / (k : ℝ) ^ ((3 : ℝ) / 7) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    calc δ ≤ 1 / (k : ℝ) ^ ((3 : ℝ) / 7) := by rwa [← h1]
      _ ≤ 1 / 100 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hk37
  have hδ1 : δ < 1 := by linarith only [hδ_100]
  let E2 : ℝ := (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
  let w : ℝ := (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11)
  have hE2_pos : 0 < E2 := by dsimp only [E2]; positivity
  have hw_gt1 : 1 < w := by
    have h1 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((8 : ℝ) / 11) < δ ^ ((8 : ℝ) / 11) :=
      Real.rpow_lt_rpow (by positivity) hδ_gt (by norm_num)
    have h2 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((8 : ℝ) / 11) = (k : ℝ) ^ (-(5 : ℝ) / 11) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hk_pos ((5 : ℝ) / 11))
    have h4 : (k : ℝ) ^ ((5 : ℝ) / 11) * (k : ℝ) ^ (-(5 : ℝ) / 11) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [w]; linarith only [h3, h4]
  have hw_pos : 0 < w := lt_trans zero_lt_one hw_gt1
  have hk3d7_le1 : (k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11) ≤ 1 := by
    have h1 : δ ^ ((7 : ℝ) / 11) ≤ ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 11) :=
      Real.rpow_le_rpow hδ0.le hδ_le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 11) = (k : ℝ) ^ (-(3 : ℝ) / 11) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 11))
    have h4 : (k : ℝ) ^ ((3 : ℝ) / 11) * (k : ℝ) ^ (-(3 : ℝ) / 11) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [h3, h4]
  have hE2_ge_k38 : (k : ℝ) ^ ((3 : ℝ) / 8) ≤ E2 := by
    have h1 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((3 : ℝ) / 11) ≤ δ ^ ((3 : ℝ) / 11) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((3 : ℝ) / 11) = (k : ℝ) ^ (-(15 : ℝ) / 88) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((6 : ℝ) / 11))
    have h4 : (k : ℝ) ^ ((6 : ℝ) / 11) * (k : ℝ) ^ (-(15 : ℝ) / 88) = (k : ℝ) ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [E2]; linarith only [h3, h4]
  let b0 : ℝ := (24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11)
  have hb0_ge_k58 : (24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8) ≤ b0 := by
    have h1 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((5 : ℝ) / 11) ≤ δ ^ ((5 : ℝ) / 11) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ ((5 : ℝ) / 11) = (k : ℝ) ^ (-(25 : ℝ) / 88) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 : (k : ℝ) ^ ((10 : ℝ) / 11) * (k : ℝ) ^ (-(25 : ℝ) / 88) = (k : ℝ) ^ ((5 : ℝ) / 8) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [b0]
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11))
    linarith only [h4, show (24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * (k : ℝ) ^ (-(25 : ℝ) / 88) =
      (24 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 8) by rw [← h3]; ring]
  have hb0_ge : (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ b0 := by linarith only [hb0_ge_k58, hk58_ge]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb0_le_k : b0 ≤ (24 / 100 : ℝ) * (k : ℝ) := by
      have hk10 : (k : ℝ) ^ ((10 : ℝ) / 11) ≤ (k : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) (by norm_num)).trans (Real.rpow_one _).le
      have hδ5 : δ ^ ((5 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      dsimp only [b0]
      calc (24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11)
          ≤ (24 / 100 : ℝ) * (k : ℝ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk10 (by norm_num)) hδ5 (by positivity) (by positivity)
        _ = (24 / 100 : ℝ) * (k : ℝ) := mul_one _
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le_k]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (19999 / 10000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ_100]
  have hD_le : D ≤ 2 * b0 := by dsimp only [D]; linarith only [hb_le, hδ0]
  have hD_pos : 0 < D := htb.1.1
  have hu_le : δ * D ≤ (48 / 100 : ℝ) * w ^ 2 := by
    have h1 : δ * D ≤ δ * (2 * b0) := mul_le_mul_of_nonneg_left hD_le hδ0.le
    have hw2 : w ^ 2 = (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((16 : ℝ) / 11) := by
      dsimp only [w]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
    have heq : δ * (2 * b0) = (48 / 100 : ℝ) * w ^ 2 := by
      dsimp only [b0]; rw [hw2]
      have hd : δ * δ ^ ((5 : ℝ) / 11) = δ ^ ((16 : ℝ) / 11) := by rw [mul_rpow_self hδ0]; norm_num
      calc δ * (2 * ((24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11)))
          = (48 / 100 : ℝ) * ((k : ℝ) ^ ((10 : ℝ) / 11) * (δ * δ ^ ((5 : ℝ) / 11))) := by ring
        _ = (48 / 100 : ℝ) * ((k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((16 : ℝ) / 11)) := by rw [hd]
    linarith only [h1, heq]
  -- Useful ratios of `w / b0` and `A.z`
  have hw_div_b0 : w / b0 = (1 / (24 / 100 : ℝ)) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
    dsimp only [w, b0]
    have hk_d : (k : ℝ) ^ ((5 : ℝ) / 11) / (k : ℝ) ^ ((10 : ℝ) / 11) = (k : ℝ) ^ (-(5 : ℝ) / 11) := by
      rw [← Real.rpow_sub hk_pos]; norm_num
    have hδ_d : δ ^ ((8 : ℝ) / 11) / δ ^ ((5 : ℝ) / 11) = δ ^ ((3 : ℝ) / 11) := by
      rw [← Real.rpow_sub hδ0]; norm_num
    calc (k : ℝ) ^ ((5 : ℝ) / 11) * δ ^ ((8 : ℝ) / 11) /
            ((24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11))
        = (1 / (24 / 100 : ℝ)) * (((k : ℝ) ^ ((5 : ℝ) / 11) / (k : ℝ) ^ ((10 : ℝ) / 11)) *
            (δ ^ ((8 : ℝ) / 11) / δ ^ ((5 : ℝ) / 11))) := by ring
      _ = (1 / (24 / 100 : ℝ)) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by rw [hk_d, hδ_d]
  have hk_m5_d3_le : (k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ 1 / 100000 := by
    have hk5 : (100000 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 11) :=
      (le_rpow_div_of_pow_le 5 11 (by norm_num) (by positivity) (by norm_num)
        (by norm_num : (100000 : ℝ) ^ 11 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 5)).trans
        (Real.rpow_le_rpow (by positivity) hk (by norm_num))
    have h1 : (k : ℝ) ^ (-(5 : ℝ) / 11) ≤ 1 / 100000 := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk5
    have h2 : δ ^ ((3 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
    calc (k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) ≤ (1 / 100000 : ℝ) * 1 :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100000 := mul_one _
  let T0 : ℝ := (59 / 10 : ℝ) * (k : ℝ) ^ (-(4 : ℝ) / 11) * δ ^ (-(2 : ℝ) / 11)
  have hT0_pos : 0 < T0 := by dsimp only [T0]; positivity
  have hT0_le_k14 : T0 ≤ (59 / 10 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h1 : δ ^ (-(2 : ℝ) / 11) ≤ ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ (-(2 : ℝ) / 11) := by
      rw [show -(2 : ℝ) / 11 = -((2 : ℝ) / 11) by ring, Real.rpow_neg hδ0.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num))
    have h2 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ (-(2 : ℝ) / 11) = (k : ℝ) ^ ((5 : ℝ) / 44) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    dsimp only [T0]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (59 / 10 : ℝ) * (k : ℝ) ^ (-(4 : ℝ) / 11))
    have h4 : (k : ℝ) ^ (-(4 : ℝ) / 11) * (k : ℝ) ^ ((5 : ℝ) / 44) = (k : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    linarith only [h3, show (59 / 10 : ℝ) * (k : ℝ) ^ (-(4 : ℝ) / 11) * (k : ℝ) ^ ((5 : ℝ) / 44) =
      (59 / 10 : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 4) by rw [← h4]; ring]
  have hT0_le : T0 ≤ 1 / 2500 := by
    have hk_inv : (k : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 65536 := by
      rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk14_ge
    linarith only [hT0_le_k14, hk_inv]
  have hT02_eq : T0 ^ 2 = (3481 / 100 : ℝ) * (k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11) := by
    dsimp only [T0]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hT03_eq : T0 ^ 3 = (205379 / 1000 : ℝ) * (k : ℝ) ^ (-(12 : ℝ) / 11) * δ ^ (-(6 : ℝ) / 11) := by
    dsimp only [T0]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hT3_le : T0 ^ 3 ≤ A.z / 10 := by
    have hz_ge : (25 / 3 : ℝ) * ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11)) ≤ A.z := by
      have h1 : 2 / b0 ≤ 2 / (b : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0 < b)) hb_le
      have h2 : 2 / b0 = (25 / 3 : ℝ) * ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11)) := by
        dsimp only [b0]; rw [neg_div, Real.rpow_neg hk_pos.le, neg_div, Real.rpow_neg hδ0.le,
          inv_eq_one_div, inv_eq_one_div]
        field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']; ring
      linarith only [h1, h2, htb.2.2.2.1]
    have hfac : (k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11) ≤ 1 / 256 := by
      have h1 : δ ^ (-(1 : ℝ) / 11) ≤ ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ (-(1 : ℝ) / 11) := by
        rw [show -(1 : ℝ) / 11 = -((1 : ℝ) / 11) by ring, Real.rpow_neg hδ0.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num))
      have h2 : ((k : ℝ) ^ (-(5 : ℝ) / 8)) ^ (-(1 : ℝ) / 11) = (k : ℝ) ^ ((5 : ℝ) / 88) := by
        rw [← Real.rpow_mul hk_pos.le]; norm_num
      rw [h2] at h1
      have h3 : (k : ℝ) ^ (-(2 : ℝ) / 11) * (k : ℝ) ^ ((5 : ℝ) / 88) = (k : ℝ) ^ (-(1 : ℝ) / 8) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h4 : (k : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 / 256 := by
        rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk18_ge
      calc (k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11)
          ≤ (k : ℝ) ^ (-(2 : ℝ) / 11) * (k : ℝ) ^ ((5 : ℝ) / 88) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (k : ℝ) ^ (-(1 : ℝ) / 8) := h3
        _ ≤ 1 / 256 := h4
    have hsplit : (k : ℝ) ^ (-(12 : ℝ) / 11) * δ ^ (-(6 : ℝ) / 11) =
        ((k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11)) *
          ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11)) := by
      have hk1 : (k : ℝ) ^ (-(2 : ℝ) / 11) * (k : ℝ) ^ (-(10 : ℝ) / 11) = (k : ℝ) ^ (-(12 : ℝ) / 11) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ (-(1 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11) = δ ^ (-(6 : ℝ) / 11) := by
        rw [← Real.rpow_add hδ0]; norm_num
      rw [← hk1, ← hδ1']; ring
    rw [hT03_eq, mul_assoc, hsplit]
    calc (205379 / 1000 : ℝ) * (((k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11)) *
            ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11)))
        ≤ (205379 / 1000 : ℝ) * ((1 / 256 : ℝ) * ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity)) (by norm_num)
      _ ≤ (25 / 30 : ℝ) * ((k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11)) := by
          nlinarith only [show (0 : ℝ) ≤ (k : ℝ) ^ (-(10 : ℝ) / 11) * δ ^ (-(5 : ℝ) / 11) by positivity]
      _ ≤ A.z / 10 := by linarith only [hz_ge]
  have hbm : 4 / T0 ≤ (b : ℝ) := by
    have h1 : 4 / T0 = (40 / 59 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 11) * δ ^ ((2 : ℝ) / 11)) := by
      dsimp only [T0]; rw [neg_div, Real.rpow_neg hk_pos.le, neg_div, Real.rpow_neg hδ0.le,
        inv_eq_one_div, inv_eq_one_div]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']; ring
    have h2 : ((k : ℝ) ^ ((4 : ℝ) / 11) * δ ^ ((2 : ℝ) / 11)) * E2 =
        (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11) := by
      dsimp only [E2]
      have hk1 : (k : ℝ) ^ ((4 : ℝ) / 11) * (k : ℝ) ^ ((6 : ℝ) / 11) = (k : ℝ) ^ ((10 : ℝ) / 11) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ ((2 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) = δ ^ ((5 : ℝ) / 11) := by
        rw [← Real.rpow_add hδ0]; norm_num
      rw [← hk1, ← hδ1']; ring
    have h3 : ((k : ℝ) ^ ((4 : ℝ) / 11) * δ ^ ((2 : ℝ) / 11)) * (2 : ℝ) ^ (24 : ℕ) ≤
        (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left (hk38_ge.trans hE2_ge_k38) (by positivity)
    rw [h1]; dsimp only [b0] at hb_gt hb0_ge; linarith only [hb_gt, hb0_ge, h3]
  -- Bound `2 * k * A.s` and `A.z / T0^2` by splitting on `w ≤ 10` vs `10 < w`
  have hcase_bd :
      A.z / T0 ^ 2 ≤ 1 / 9 ∧
      2 * (k : ℝ) * A.s + ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) ≤
        (33 * E2) := by
    have hT0b : T0 * (b : ℝ) ≤ (59 / 10 : ℝ) * (24 / 100 : ℝ) * E2 := by
      have ha := mul_le_mul_of_nonneg_left hb_le hT0_pos.le
      have heq : T0 * b0 = (59 / 10 : ℝ) * (24 / 100 : ℝ) * E2 := by
        dsimp only [T0, b0, E2]
        have hk1 : (k : ℝ) ^ (-(4 : ℝ) / 11) * (k : ℝ) ^ ((10 : ℝ) / 11) = (k : ℝ) ^ ((6 : ℝ) / 11) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ (-(2 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11) = δ ^ ((3 : ℝ) / 11) := by
          rw [← Real.rpow_add hδ0]; norm_num
        rw [← hk1, ← hδ1']; ring
      linarith only [ha, heq]
    have hratio : ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) /
        ((k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11)) =
        (k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11) := by
      have hk1 : (k : ℝ) ^ (-(5 : ℝ) / 11) / (k : ℝ) ^ (-(8 : ℝ) / 11) = (k : ℝ) ^ ((3 : ℝ) / 11) := by
        rw [← Real.rpow_sub hk_pos]; norm_num
      have hδ1' : δ ^ ((3 : ℝ) / 11) / δ ^ (-(4 : ℝ) / 11) = δ ^ ((7 : ℝ) / 11) := by
        rw [← Real.rpow_sub hδ0]; norm_num
      rw [← hk1, ← hδ1']; ring
    have hk_prod : (k : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) = E2 := by
      dsimp only [E2]
      have hk1 : (k : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 11) = (k : ℝ) ^ ((6 : ℝ) / 11) := by
        rw [mul_rpow_self hk_pos]; norm_num
      rw [← hk1]; ring
    by_cases hw10 : w ≤ 10
    · have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (222 / 100 : ℝ) * w := by
        have hsq : 1 + δ * D ≤ ((222 / 100 : ℝ) * w - 1) ^ 2 := by nlinarith only [hu_le, hw_gt1]
        have hrt : Real.sqrt (1 + δ * D) ≤ (222 / 100 : ℝ) * w - 1 :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [hw_gt1]))
        linarith only [hrt]
      have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤
          (4626 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        calc (1 + Real.sqrt (1 + δ * D)) / D
            ≤ ((222 / 100 : ℝ) * w) / ((19999 / 10000 : ℝ) * b0) :=
              div_le_div₀ (by positivity) h1R (by positivity) hD_ge
          _ = ((222 / 100 : ℝ) / (19999 / 10000 : ℝ)) * (w / b0) := by ring
          _ = ((222 / 100 : ℝ) / ((19999 / 10000 : ℝ) * (24 / 100 : ℝ))) *
                ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by rw [hw_div_b0]; ring
          _ ≤ (4626 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 1000 :=
        ht_le.trans ((mul_le_mul_of_nonneg_left hk_m5_d3_le (by norm_num)).trans (by norm_num))
      have hz_le : A.z ≤ (9253 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        rw [htb.2.2.1.2.1]
        have hden : (999999 / 1000000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
          nlinarith only [htb.1.2.2.1, ht_c]
        calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
            ≤ (2 * ((4626 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)))) /
                (999999 / 1000000 : ℝ) :=
              div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
          _ ≤ (9253 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
              nlinarith only [show (0 : ℝ) ≤ (k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) by positivity]
      have hk3d7_sm : (k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11) ≤ 10 / 256 := by
        have heq : (k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11) =
            w ^ ((7 : ℝ) / 8) * (k : ℝ) ^ (-(1 : ℝ) / 8) := by
          dsimp only [w]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk_pos.le,
            ← Real.rpow_mul hδ0.le]
          have hk1 : (k : ℝ) ^ ((5 : ℝ) / 11 * ((7 : ℝ) / 8)) * (k : ℝ) ^ (-(1 : ℝ) / 8) =
              (k : ℝ) ^ ((3 : ℝ) / 11) := by rw [← Real.rpow_add hk_pos]; norm_num
          have hδ1' : (8 : ℝ) / 11 * ((7 : ℝ) / 8) = (7 : ℝ) / 11 := by norm_num
          rw [hδ1', ← hk1]; ring
        have hw78 : w ^ ((7 : ℝ) / 8) ≤ 10 := by
          calc w ^ ((7 : ℝ) / 8) ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hw_gt1.le (by norm_num)
            _ = w := Real.rpow_one _
            _ ≤ 10 := hw10
        have hk_m18 : (k : ℝ) ^ (-(1 : ℝ) / 8) ≤ 1 / 256 := by
          rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hk18_ge
        rw [heq]
        calc w ^ ((7 : ℝ) / 8) * (k : ℝ) ^ (-(1 : ℝ) / 8) ≤ 10 * (1 / 256 : ℝ) :=
              mul_le_mul hw78 hk_m18 (by positivity) (by norm_num)
          _ = 10 / 256 := by ring
      have hzT2 : A.z / T0 ^ 2 ≤ 11 / 1000 := by
        rw [hT02_eq, mul_assoc]
        calc A.z / ((3481 / 100 : ℝ) * ((k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11)))
            ≤ ((9253 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) /
                ((3481 / 100 : ℝ) * ((k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11))) :=
              div_le_div_of_nonneg_right hz_le (by positivity)
          _ = ((9253 / 1000 : ℝ) / (3481 / 100 : ℝ)) *
                ((k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11)) := by rw [← hratio]; ring
          _ ≤ ((9253 / 1000 : ℝ) / (3481 / 100 : ℝ)) * (10 / 256 : ℝ) :=
              mul_le_mul_of_nonneg_left hk3d7_sm (by norm_num)
          _ ≤ 11 / 1000 := by norm_num
      refine ⟨by linarith only [hzT2], ?_⟩
      have hband : 2 * (k : ℝ) * A.s ≤ (18504 / 1000 : ℝ) * E2 := by
        have h1 : A.s ≤ (9252 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
          linarith only [htb.2.2.1.1, ht_le]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
        linarith only [h2, hk_prod,
          show 2 * (k : ℝ) * ((9252 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) =
            (18504 / 1000 : ℝ) * ((k : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) by ring]
      have htrap : ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) ≤
          (1329 / 100 : ℝ) * E2 := by
        have hc : (924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2) ≤ 938 / 100 := by linarith only [hzT2]
        have ha := mul_le_mul hc hT0b (mul_nonneg hT0_pos.le (Nat.cast_nonneg b)) (by norm_num)
        nlinarith only [ha, hE2_pos,
          show ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) =
            ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * (T0 * (b : ℝ)) by ring]
      linarith only [hband, htrap, hE2_pos]
    · push Not at hw10
      have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (81 / 100 : ℝ) * w := by
        have hsq : 1 + δ * D ≤ ((81 / 100 : ℝ) * w - 1) ^ 2 := by nlinarith only [hu_le, hw10]
        have hrt : Real.sqrt (1 + δ * D) ≤ (81 / 100 : ℝ) * w - 1 :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [hw10]))
        linarith only [hrt]
      have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤
          (1688 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        calc (1 + Real.sqrt (1 + δ * D)) / D
            ≤ ((81 / 100 : ℝ) * w) / ((19999 / 10000 : ℝ) * b0) :=
              div_le_div₀ (by positivity) h1R (by positivity) hD_ge
          _ = ((81 / 100 : ℝ) / (19999 / 10000 : ℝ)) * (w / b0) := by ring
          _ = ((81 / 100 : ℝ) / ((19999 / 10000 : ℝ) * (24 / 100 : ℝ))) *
                ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by rw [hw_div_b0]; ring
          _ ≤ (1688 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 1000 :=
        ht_le.trans ((mul_le_mul_of_nonneg_left hk_m5_d3_le (by norm_num)).trans (by norm_num))
      have hz_le : A.z ≤ (3377 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
        rw [htb.2.2.1.2.1]
        have hden : (999999 / 1000000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
          nlinarith only [htb.1.2.2.1, ht_c]
        calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
            ≤ (2 * ((1688 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)))) /
                (999999 / 1000000 : ℝ) :=
              div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
          _ ≤ (3377 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
              nlinarith only [show (0 : ℝ) ≤ (k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11) by positivity]
      have hzT2 : A.z / T0 ^ 2 ≤ 1 / 9 := by
        rw [hT02_eq, mul_assoc]
        calc A.z / ((3481 / 100 : ℝ) * ((k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11)))
            ≤ ((3377 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) /
                ((3481 / 100 : ℝ) * ((k : ℝ) ^ (-(8 : ℝ) / 11) * δ ^ (-(4 : ℝ) / 11))) :=
              div_le_div_of_nonneg_right hz_le (by positivity)
          _ = ((3377 / 1000 : ℝ) / (3481 / 100 : ℝ)) *
                ((k : ℝ) ^ ((3 : ℝ) / 11) * δ ^ ((7 : ℝ) / 11)) := by rw [← hratio]; ring
          _ ≤ ((3377 / 1000 : ℝ) / (3481 / 100 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hk3d7_le1 (by norm_num)
          _ ≤ 1 / 9 := by norm_num
      refine ⟨hzT2, ?_⟩
      have hband : 2 * (k : ℝ) * A.s ≤ (6752 / 1000 : ℝ) * E2 := by
        have h1 : A.s ≤ (3376 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)) := by
          linarith only [htb.2.2.1.1, ht_le]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
        linarith only [h2, hk_prod,
          show 2 * (k : ℝ) * ((3376 / 1000 : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) =
            (6752 / 1000 : ℝ) * ((k : ℝ) * ((k : ℝ) ^ (-(5 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11))) by ring]
      have htrap : ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) ≤
          (1504 / 100 : ℝ) * E2 := by
        have hc : (924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2) ≤ 1062 / 100 := by linarith only [hzT2]
        have ha := mul_le_mul hc hT0b (mul_nonneg hT0_pos.le (Nat.cast_nonneg b)) (by norm_num)
        nlinarith only [ha, hE2_pos,
          show ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) =
            ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * (T0 * (b : ℝ)) by ring]
      linarith only [hband, htrap, hE2_pos]
  have hz_le_T29 : A.z ≤ T0 ^ 2 / 9 := by
    have := (div_le_iff₀ (sq_pos_of_pos hT0_pos)).mp hcase_bd.1
    linarith only [this, show (1 / 9 : ℝ) * T0 ^ 2 = T0 ^ 2 / 9 by ring]
  have hH_ge : 14 / T0 ^ 2 + A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have ht1 : 14 / T0 ^ 2 ≤ (k : ℝ) ^ ((8 : ℝ) / 11) := by
      rw [hT02_eq, mul_assoc, neg_div, Real.rpow_neg hk_pos.le, neg_div, Real.rpow_neg hδ0.le,
        inv_eq_one_div, inv_eq_one_div]
      have heq : 14 / ((3481 / 100 : ℝ) * (1 / (k : ℝ) ^ ((8 : ℝ) / 11) * (1 / δ ^ ((4 : ℝ) / 11)))) =
          (1400 / 3481 : ℝ) * ((k : ℝ) ^ ((8 : ℝ) / 11) * δ ^ ((4 : ℝ) / 11)) := by
        field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']; ring
      rw [heq]
      have hδ4 : δ ^ ((4 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hδ4 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((8 : ℝ) / 11))
      linarith only [h1, Real.rpow_pos_of_pos hk_pos ((8 : ℝ) / 11)]
    have hk811 : (k : ℝ) ^ ((8 : ℝ) / 11) ≤ (k : ℝ) / 4 := by
      have hk311 : (4 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 11) :=
        (le_rpow_div_of_pow_le 3 11 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (4 : ℝ) ^ 11 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
          (Real.rpow_le_rpow (by positivity) hk (by norm_num))
      have h1 : (k : ℝ) ^ ((8 : ℝ) / 11) * (k : ℝ) ^ ((3 : ℝ) / 11) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_left hk311 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((8 : ℝ) / 11))
      linarith only [h1, h2]
    have ht2 : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) / 4 := by
      have hz1 : A.z ≤ 1 := by
        have hT2 : T0 ^ 2 ≤ 1 := by nlinarith only [hT0_pos, hT0_le]
        linarith only [hz_le_T29, hT2]
      have hb_le_k4 : (b : ℝ) ≤ (24 / 100 : ℝ) * (k : ℝ) := by
        have hk10 : (k : ℝ) ^ ((10 : ℝ) / 11) ≤ (k : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) (by norm_num)).trans (Real.rpow_one _).le
        have hδ5 : δ ^ ((5 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
        dsimp only [b0] at hb_le
        calc (b : ℝ) ≤ (24 / 100 : ℝ) * (k : ℝ) ^ ((10 : ℝ) / 11) * δ ^ ((5 : ℝ) / 11) := hb_le
          _ ≤ (24 / 100 : ℝ) * (k : ℝ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk10 (by norm_num)) hδ5 (by positivity) (by positivity)
          _ = (24 / 100 : ℝ) * (k : ℝ) := mul_one _
      have hb_nn : 0 ≤ (b : ℝ) - δ := by
        have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
        linarith only [this, hδ1]
      calc A.z * ((b : ℝ) - δ) ≤ 1 * ((b : ℝ) - δ) := mul_le_mul_of_nonneg_right hz1 hb_nn
        _ ≤ (k : ℝ) / 4 := by linarith only [hb_le_k4, hδ0, hk_pos]
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      push_cast at this; linarith only [this]
    linarith only [ht1, hk811, ht2, hb_half]
  rcases packSquare_depth2_peel hb_ge6 hbk hδ0 hδ_100 hT0_pos hT0_le hz_le_T29 hT3_le hbm hH_ge with
    ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
    256 / (T0 * Real.sqrt T0) ≤ _
  have h3 : 256 / (T0 * Real.sqrt T0) ≤ (1788 / 100 : ℝ) * E2 := by
    have hT15 : (1432 / 100 : ℝ) * ((k : ℝ) ^ (-(6 : ℝ) / 11) * δ ^ (-(3 : ℝ) / 11)) ≤ T0 * Real.sqrt T0 := by
      have hsq : Real.sqrt T0 = Real.sqrt (59 / 10) * ((k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11)) := by
        dsimp only [T0]
        rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 59 / 10),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(4 : ℝ) / 11)),
          Real.sqrt_eq_rpow ((k : ℝ) ^ _), Real.sqrt_eq_rpow (δ ^ _), ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hδ0.le]
        norm_num
      have hsq59 : (2428 / 1000 : ℝ) ≤ Real.sqrt (59 / 10) := by
        calc (2428 / 1000 : ℝ) = Real.sqrt ((2428 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (59 / 10) := Real.sqrt_le_sqrt (by norm_num)
      rw [hsq]; dsimp only [T0]
      have hk1 : (k : ℝ) ^ (-(4 : ℝ) / 11) * (k : ℝ) ^ (-(2 : ℝ) / 11) = (k : ℝ) ^ (-(6 : ℝ) / 11) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have hδ1' : δ ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11) = δ ^ (-(3 : ℝ) / 11) := by
        rw [← Real.rpow_add hδ0]; norm_num
      have heq : (59 / 10 : ℝ) * (k : ℝ) ^ (-(4 : ℝ) / 11) * δ ^ (-(2 : ℝ) / 11) *
            (Real.sqrt (59 / 10) * ((k : ℝ) ^ (-(2 : ℝ) / 11) * δ ^ (-(1 : ℝ) / 11))) =
          (59 / 10 : ℝ) * Real.sqrt (59 / 10) * ((k : ℝ) ^ (-(6 : ℝ) / 11) * δ ^ (-(3 : ℝ) / 11)) := by
        rw [← hk1, ← hδ1']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsq59]) (by positivity)
    calc 256 / (T0 * Real.sqrt T0)
        ≤ 256 / ((1432 / 100 : ℝ) * ((k : ℝ) ^ (-(6 : ℝ) / 11) * δ ^ (-(3 : ℝ) / 11))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hT15
      _ = (256 / (1432 / 100 : ℝ)) * E2 := by
          dsimp only [E2]; rw [neg_div, Real.rpow_neg hk_pos.le, neg_div, Real.rpow_neg hδ0.le,
            inv_eq_one_div, inv_eq_one_div]
          field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', (Real.rpow_pos_of_pos hδ0 _).ne']
      _ ≤ (1788 / 100 : ℝ) * E2 := mul_le_mul_of_nonneg_right (by norm_num) hE2_pos.le
  have henv : E2 ≤ threePhaseEnvelope k δ := (le_max_left _ _).trans (le_max_right _ _)
  linarith only [hcase_bd.2, h3, henv, hE2_pos]

/-- Phase III (`2^64 ≤ k`, `k^(-3/7) < δ`, `k * δ^5 < 22 * 10^6`):
`wastedArea P ≤ 52 * threePhaseEnvelope k δ`. -/
theorem three_phase_d2_phase3 {k : ℕ} {δ : ℝ}
    (hk : (2 : ℝ) ^ (64 : ℕ) ≤ (k : ℝ))
    (hδ_gt : (k : ℝ) ^ (-(3 : ℝ) / 7) < δ)
    (hKd : (k : ℝ) * δ ^ (5 : ℕ) < 22 * (10 : ℝ) ^ (6 : ℕ)) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ 52 * threePhaseEnvelope k δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) hk
  have hδ0 : 0 < δ := lt_trans (Real.rpow_pos_of_pos hk_pos _) hδ_gt
  have hδ_100 : δ ≤ 1 / 100 := by
    by_contra hgt; push Not at hgt
    have h1 : (1 / 100 : ℝ) ^ (5 : ℕ) < δ ^ (5 : ℕ) := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (64 : ℕ) * (1 / 100 : ℝ) ^ (5 : ℕ) < (k : ℝ) * δ ^ (5 : ℕ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (by positivity)) (mul_lt_mul_of_pos_left h1 hk_pos)
    linarith only [h2, hKd, show (22 : ℝ) * (10 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) * (1 / 100 : ℝ) ^ (5 : ℕ) by norm_num]
  have hδ1 : δ < 1 := by linarith only [hδ_100]
  have hk27_ge : (2 : ℝ) ^ (18 : ℕ) ≤ (k : ℝ) ^ ((2 : ℝ) / 7) :=
    (le_rpow_div_of_pow_le 2 7 (by positivity) (by positivity) (by norm_num)
      (by norm_num : ((2 : ℝ) ^ (18 : ℕ)) ^ 7 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 2)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk57_ge : (2 : ℝ) ^ (45 : ℕ) ≤ (k : ℝ) ^ ((5 : ℝ) / 7) :=
    (le_rpow_div_of_pow_le 5 7 (by positivity) (by positivity) (by norm_num)
      (by norm_num : ((2 : ℝ) ^ (45 : ℕ)) ^ 7 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 5)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  have hk1532_ge : (2 : ℝ) ^ (30 : ℕ) ≤ (k : ℝ) ^ ((15 : ℝ) / 32) :=
    (le_rpow_div_of_pow_le 15 32 (by positivity) (by positivity) (by norm_num)
      (by norm_num : ((2 : ℝ) ^ (30 : ℕ)) ^ 32 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 15)).trans
      (Real.rpow_le_rpow (by positivity) hk (by norm_num))
  let E3 : ℝ := (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
  let Q : ℝ := (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
  have hE3_pos : 0 < E3 := by dsimp only [E3]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  let b0 : ℝ := (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)
  have hb0_ge_k57 : (14 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 7) ≤ b0 := by
    have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 5) ≤ δ ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((1 : ℝ) / 5) = (k : ℝ) ^ (-(3 : ℝ) / 35) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 : (k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ (-(3 : ℝ) / 35) = (k : ℝ) ^ ((5 : ℝ) / 7) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [b0]
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5))
    linarith only [h4, show (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ (-(3 : ℝ) / 35) =
      (14 / 100 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 7) by rw [← h3]; ring]
  have hb0_ge : (10 : ℝ) ^ (12 : ℕ) ≤ b0 := by linarith only [hb0_ge_k57, hk57_ge]
  let b : ℕ := Nat.floor b0
  have hb_le : (b : ℝ) ≤ b0 := Nat.floor_le (by linarith only [hb0_ge])
  have hb_gt : b0 - 1 < (b : ℝ) := by dsimp only [b]; linarith only [Nat.lt_floor_add_one b0]
  have hb_ge6 : 6 ≤ b := by
    have : (6 : ℝ) ≤ (b : ℝ) := by linarith only [hb_gt, hb0_ge]
    exact_mod_cast this
  have hbk : b ≤ k / 2 := by
    have hb0_le : b0 ≤ (14 / 100 : ℝ) * (k : ℝ) := by
      have hk4 : (k : ℝ) ^ ((4 : ℝ) / 5) ≤ (k : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) (by norm_num)).trans (Real.rpow_one _).le
      have hδ5 : δ ^ ((1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le (by norm_num)
      dsimp only [b0]
      calc (14 / 100 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)
          ≤ (14 / 100 : ℝ) * (k : ℝ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk4 (by norm_num)) hδ5 (by positivity) (by positivity)
        _ = (14 / 100 : ℝ) * (k : ℝ) := mul_one _
    have h1 : (2 * b : ℕ) ≤ k := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [hb_le, hb0_le]
      exact_mod_cast this
    omega
  let A := mkTiltedRowAngle_all hb_ge6 hδ0 hδ1
  have htb := tiltedRowAngle_bounds hb_ge6 hδ0 hδ1
  let D : ℝ := 2 * (b : ℝ) - δ
  have hD_ge : (19999 / 10000 : ℝ) * b0 ≤ D := by dsimp only [D]; linarith only [hb_gt, hb0_ge, hδ_100]
  have hD_pos : 0 < D := htb.1.1
  have hu_ge : (70000 : ℝ) ≤ δ * D := by
    have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((6 : ℝ) / 5) ≤ δ ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((6 : ℝ) / 5) = (k : ℝ) ^ (-(18 : ℝ) / 35) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 : (k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ (-(18 : ℝ) / 35) = (k : ℝ) ^ ((2 : ℝ) / 7) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h4 : δ * b0 = (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5)) := by
      dsimp only [b0]
      have hd : δ * δ ^ ((1 : ℝ) / 5) = δ ^ ((6 : ℝ) / 5) := by rw [mul_rpow_self hδ0]; norm_num
      rw [← hd]; ring
    have h5 : (27 / 100 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 7) ≤ δ * D := by
      calc (27 / 100 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 7)
          ≤ (19999 / 10000 : ℝ) * (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ (-(18 : ℝ) / 35)) := by
            rw [h3]; nlinarith only [Real.rpow_pos_of_pos hk_pos ((2 : ℝ) / 7)]
        _ ≤ (19999 / 10000 : ℝ) * (14 / 100 : ℝ) * ((k : ℝ) ^ ((4 : ℝ) / 5) * δ ^ ((6 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
        _ = (19999 / 10000 : ℝ) * (δ * b0) := by rw [h4]; ring
        _ = δ * ((19999 / 10000 : ℝ) * b0) := by ring
        _ ≤ δ * D := mul_le_mul_of_nonneg_left hD_ge hδ0.le
    linarith only [h5, hk27_ge]
  have hsu_ge : (250 : ℝ) ≤ Real.sqrt (δ * D) := by
    calc (250 : ℝ) = Real.sqrt (250 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (δ * D) := Real.sqrt_le_sqrt (by linarith only [hu_ge])
  have hQ2 : Q ^ 2 = (k : ℝ) ^ (-(4 : ℝ) / 5) * δ ^ ((4 : ℝ) / 5) := by
    dsimp only [Q]; rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le]; norm_num
  have hδ_b0 : δ / b0 = (100 / 14 : ℝ) * Q ^ 2 := by
    dsimp only [b0]; rw [hQ2, neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
    have hdd : δ / δ ^ ((1 : ℝ) / 5) = δ ^ ((4 : ℝ) / 5) := by rw [div_rpow_self hδ0]; norm_num
    rw [← hdd]; ring
  have hQ_le : Q ≤ 4 / (2 : ℝ) ^ (30 : ℕ) := by
    have hδ_le_30 : δ ≤ 30 * (k : ℝ) ^ (-(1 : ℝ) / 5) := by
      have h5 : δ ^ (5 : ℕ) ≤ (30 * (k : ℝ) ^ (-(1 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
        have h1 : -((1 : ℝ) / 5) * (5 : ℕ) = -1 := by norm_num
        rw [neg_div, h1, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hk_pos]
        have h2 : δ ^ (5 : ℕ) * (k : ℝ) = (k : ℝ) * δ ^ (5 : ℕ) := mul_comm _ _
        linarith only [hKd, h2, show (22 : ℝ) * (10 : ℝ) ^ (6 : ℕ) ≤ 30 ^ (5 : ℕ) by norm_num]
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
      linarith only [this, h5]
    have h30_25 : (30 : ℝ) ^ ((2 : ℝ) / 5) ≤ 4 :=
      rpow_div_le_of_le_pow 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hQ1 : Q ≤ 4 * (k : ℝ) ^ (-(12 : ℝ) / 25) := by
      dsimp only [Q]
      have h1 : δ ^ ((2 : ℝ) / 5) ≤ (30 * (k : ℝ) ^ (-(1 : ℝ) / 5)) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow hδ0.le hδ_le_30 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(2 : ℝ) / 5))
      have hk1 : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ (-(1 : ℝ) / 5 * ((2 : ℝ) / 5)) =
          (k : ℝ) ^ (-(12 : ℝ) / 25) := by rw [← Real.rpow_add hk_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_right h30_25 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(12 : ℝ) / 25))
      calc (k : ℝ) ^ (-(2 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
          ≤ (30 : ℝ) ^ ((2 : ℝ) / 5) * ((k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ (-(1 : ℝ) / 5 * ((2 : ℝ) / 5))) := by
            linarith only [h2]
        _ = (30 : ℝ) ^ ((2 : ℝ) / 5) * (k : ℝ) ^ (-(12 : ℝ) / 25) := by rw [hk1]
        _ ≤ 4 * (k : ℝ) ^ (-(12 : ℝ) / 25) := h3
    have hkm : (k : ℝ) ^ (-(12 : ℝ) / 25) ≤ 1 / (2 : ℝ) ^ (30 : ℕ) := by
      have h1 : (k : ℝ) ^ (-(12 : ℝ) / 25) ≤ (k : ℝ) ^ (-(15 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) (by norm_num)
      have h2 : (k : ℝ) ^ (-(15 : ℝ) / 32) ≤ 1 / (2 : ℝ) ^ (30 : ℕ) := by
        rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hk1532_ge
      exact h1.trans h2
    calc Q ≤ 4 * (1 / (2 : ℝ) ^ (30 : ℕ)) := hQ1.trans (mul_le_mul_of_nonneg_left hkm (by norm_num))
      _ = 4 / (2 : ℝ) ^ (30 : ℕ) := by ring
  have hQ_ge : (k : ℝ) ^ (-(4 : ℝ) / 7) ≤ Q := by
    have h1 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((2 : ℝ) / 5) ≤ δ ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
    have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((2 : ℝ) / 5) = (k : ℝ) ^ (-(6 : ℝ) / 35) := by
      rw [← Real.rpow_mul hk_pos.le]; norm_num
    rw [h2] at h1
    have h3 : (k : ℝ) ^ (-(2 : ℝ) / 5) * (k : ℝ) ^ (-(6 : ℝ) / 35) = (k : ℝ) ^ (-(4 : ℝ) / 7) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    dsimp only [Q]
    rw [← h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsq_uD : Real.sqrt (δ * D) / D ≤ (1891 / 1000 : ℝ) * Q := by
    have hsq_eq : (Real.sqrt (δ * D) / D) ^ 2 = δ / D := by
      rw [div_pow, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; field_simp [hD_pos.ne']
    have hbd : δ / D ≤ ((1891 / 1000 : ℝ) * Q) ^ 2 := by
      have h1 : δ / D ≤ δ / ((19999 / 10000 : ℝ) * b0) :=
        div_le_div_of_nonneg_left hδ0.le (by positivity) hD_ge
      have h2 : δ / ((19999 / 10000 : ℝ) * b0) = (1 / (19999 / 10000 : ℝ)) * (δ / b0) := by ring
      rw [h2, hδ_b0] at h1
      have hc : (1 / (19999 / 10000 : ℝ)) * (100 / 14 : ℝ) ≤ (1891 / 1000 : ℝ) ^ 2 := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc Real.sqrt (δ * D) / D = Real.sqrt ((Real.sqrt (δ * D) / D) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((1891 / 1000 : ℝ) * Q) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hbd)
      _ = (1891 / 1000 : ℝ) * Q := Real.sqrt_sq (by positivity)
  have ht_le : (1 + Real.sqrt (1 + δ * D)) / D ≤ (1901 / 1000 : ℝ) * Q := by
    have h1R : 1 + Real.sqrt (1 + δ * D) ≤ (1005 / 1000 : ℝ) * Real.sqrt (δ * D) := by
      have h1 : 1 ≤ (1 / 250 : ℝ) * Real.sqrt (δ * D) := by linarith only [hsu_ge]
      have h2 : 1 / (2 * Real.sqrt (δ * D)) ≤ (1 / 140000 : ℝ) * Real.sqrt (δ * D) := by
        rw [div_le_iff₀ (by linarith only [hsu_ge])]
        have heq : (1 / 140000 : ℝ) * Real.sqrt (δ * D) * (2 * Real.sqrt (δ * D)) =
            (1 / 70000 : ℝ) * Real.sqrt (δ * D) ^ 2 := by ring
        rw [heq, Real.sq_sqrt (mul_pos hδ0 hD_pos).le]; linarith only [hu_ge]
      linarith only [htb.2.1.2, h1, h2, hsu_ge]
    calc (1 + Real.sqrt (1 + δ * D)) / D
        ≤ ((1005 / 1000 : ℝ) * Real.sqrt (δ * D)) / D := div_le_div_of_nonneg_right h1R hD_pos.le
      _ = (1005 / 1000 : ℝ) * (Real.sqrt (δ * D) / D) := by ring
      _ ≤ (1005 / 1000 : ℝ) * ((1891 / 1000 : ℝ) * Q) := mul_le_mul_of_nonneg_left hsq_uD (by norm_num)
      _ ≤ (1901 / 1000 : ℝ) * Q := by nlinarith only [hQ_pos]
  have ht_c : (1 + Real.sqrt (1 + δ * D)) / D ≤ 1 / 1000 :=
    ht_le.trans ((mul_le_mul_of_nonneg_left hQ_le (by norm_num)).trans (by norm_num))
  have hz_le_Q : A.z ≤ (3803 / 1000 : ℝ) * Q := by
    rw [htb.2.2.1.2.1]
    have hden : (999999 / 1000000 : ℝ) ≤ 1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2 := by
      nlinarith only [htb.1.2.2.1, ht_c]
    calc 2 * ((1 + Real.sqrt (1 + δ * D)) / D) / (1 - ((1 + Real.sqrt (1 + δ * D)) / D) ^ 2)
        ≤ (2 * ((1901 / 1000 : ℝ) * Q)) / (999999 / 1000000 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith only [ht_le]) (by norm_num) hden
      _ ≤ (3803 / 1000 : ℝ) * Q := by nlinarith only [hQ_pos]
  have hz_ge_Q : (377 / 100 : ℝ) * Q ≤ A.z := by
    have hbd : ((377 / 100 : ℝ) * Q) ^ 2 ≤ 2 * δ / (b : ℝ) := by
      have h1 : 2 * δ / b0 ≤ 2 * δ / (b : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < b)) hb_le
      have h2 : 2 * δ / b0 = 2 * (δ / b0) := by ring
      rw [h2, hδ_b0] at h1
      have hc : (377 / 100 : ℝ) ^ 2 ≤ 2 * (100 / 14 : ℝ) := by norm_num
      nlinarith only [h1, hc, sq_nonneg Q]
    calc (377 / 100 : ℝ) * Q = Real.sqrt (((377 / 100 : ℝ) * Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * δ / (b : ℝ)) := Real.sqrt_le_sqrt hbd
      _ ≤ A.z := htb.2.2.2.2
  have hz_le_26 : A.z ≤ 1 / (2 : ℝ) ^ (26 : ℕ) :=
    hz_le_Q.trans ((mul_le_mul_of_nonneg_left hQ_le (by norm_num)).trans (by norm_num))
  have hsqz_le : Real.sqrt A.z ≤ 1 / (2 : ℝ) ^ (13 : ℕ) := by
    calc Real.sqrt A.z ≤ Real.sqrt ((1 / (2 : ℝ) ^ (13 : ℕ)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [hz_le_26, show (1 / (2 : ℝ) ^ (13 : ℕ)) ^ 2 = 1 / (2 : ℝ) ^ (26 : ℕ) by norm_num])
      _ = 1 / (2 : ℝ) ^ (13 : ℕ) := Real.sqrt_sq (by positivity)
  let T0 : ℝ := (301 / 100 : ℝ) * Real.sqrt A.z
  have hT0_pos : 0 < T0 := by dsimp only [T0]; have := A.hz_pos; positivity
  have hT0_le : T0 ≤ 1 / 2500 := by dsimp only [T0]; linarith only [hsqz_le]
  have hT02_eq : T0 ^ 2 = (90601 / 10000 : ℝ) * A.z := by
    dsimp only [T0]; rw [mul_pow, Real.sq_sqrt A.hz_pos.le]; norm_num
  have hz_le_T29 : A.z ≤ T0 ^ 2 / 9 := by rw [hT02_eq]; linarith only [A.hz_pos]
  have hT3_le : T0 ^ 3 ≤ A.z / 10 := by
    have h1 : T0 ^ 3 = T0 ^ 2 * T0 := by ring
    rw [h1, hT02_eq]
    have h2 : (90601 / 10000 : ℝ) * A.z * T0 ≤ (90601 / 10000 : ℝ) * A.z * (1 / 2500 : ℝ) :=
      mul_le_mul_of_nonneg_left hT0_le (by have := A.hz_pos; positivity)
    linarith only [h2, A.hz_pos]
  have hT0_ge_sqQ : (584 / 100 : ℝ) * Real.sqrt Q ≤ T0 := by
    have h1 : (584 / 100 : ℝ) ^ 2 * Q ≤ (301 / 100 : ℝ) ^ 2 * A.z := by nlinarith only [hz_ge_Q, hQ_pos]
    calc (584 / 100 : ℝ) * Real.sqrt Q = Real.sqrt ((584 / 100 : ℝ) ^ 2 * Q) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (584 / 100 : ℝ) ^ 2), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ((301 / 100 : ℝ) ^ 2 * A.z) := Real.sqrt_le_sqrt h1
      _ = T0 := by dsimp only [T0]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (301 / 100 : ℝ) ^ 2), Real.sqrt_sq (by norm_num)]
  have hT0_le_sqQ : T0 ≤ (588 / 100 : ℝ) * Real.sqrt Q := by
    have h1 : (301 / 100 : ℝ) ^ 2 * A.z ≤ (588 / 100 : ℝ) ^ 2 * Q := by nlinarith only [hz_le_Q, hQ_pos]
    calc T0 = Real.sqrt ((301 / 100 : ℝ) ^ 2 * A.z) := by
          dsimp only [T0]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (301 / 100 : ℝ) ^ 2), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ((588 / 100 : ℝ) ^ 2 * Q) := Real.sqrt_le_sqrt h1
      _ = (588 / 100 : ℝ) * Real.sqrt Q := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (588 / 100 : ℝ) ^ 2), Real.sqrt_sq (by norm_num)]
  have hsqQ_ge : (k : ℝ) ^ (-(2 : ℝ) / 7) ≤ Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow]
    calc (k : ℝ) ^ (-(2 : ℝ) / 7) = ((k : ℝ) ^ (-(4 : ℝ) / 7)) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hk_pos.le]; norm_num
      _ ≤ Q ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hQ_ge (by norm_num)
  have hbm : 4 / T0 ≤ (b : ℝ) := by
    have h1 : 4 / T0 ≤ (k : ℝ) ^ ((2 : ℝ) / 7) := by
      have ha : (k : ℝ) ^ (-(2 : ℝ) / 7) ≤ T0 / 4 := by linarith only [hT0_ge_sqQ, hsqQ_ge, Real.rpow_pos_of_pos hk_pos (-(2 : ℝ) / 7)]
      calc 4 / T0 = 1 / (T0 / 4) := by field_simp [hT0_pos.ne']
        _ ≤ 1 / (k : ℝ) ^ (-(2 : ℝ) / 7) := div_le_div_of_nonneg_left zero_le_one (by positivity) ha
        _ = (k : ℝ) ^ ((2 : ℝ) / 7) := by rw [neg_div, Real.rpow_neg hk_pos.le, one_div, inv_inv]
    have h2 : (k : ℝ) ^ ((2 : ℝ) / 7) ≤ (1 / 10 : ℝ) * (k : ℝ) ^ ((5 : ℝ) / 7) := by
      have hk37 : (10 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 7) :=
        (le_rpow_div_of_pow_le 3 7 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (10 : ℝ) ^ 7 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
          (Real.rpow_le_rpow (by positivity) hk (by norm_num))
      have hm : (k : ℝ) ^ ((2 : ℝ) / 7) * (k : ℝ) ^ ((3 : ℝ) / 7) = (k : ℝ) ^ ((5 : ℝ) / 7) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hk37 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 7))
      linarith only [h3, hm]
    linarith only [h1, h2, hb0_ge_k57, hb_gt, hb0_ge]
  have hH_ge : 14 / T0 ^ 2 + A.z * ((b : ℝ) - δ) ≤ (k : ℝ) - (b : ℝ) := by
    have ht1 : 14 / T0 ^ 2 ≤ (k : ℝ) ^ ((4 : ℝ) / 7) := by
      have ha : (34 : ℝ) * (k : ℝ) ^ (-(4 : ℝ) / 7) ≤ T0 ^ 2 := by
        rw [hT02_eq]; nlinarith only [hz_ge_Q, hQ_ge, hQ_pos]
      calc 14 / T0 ^ 2 ≤ 14 / (34 * (k : ℝ) ^ (-(4 : ℝ) / 7)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) ha
        _ = (14 / 34 : ℝ) * (k : ℝ) ^ ((4 : ℝ) / 7) := by
            rw [neg_div, Real.rpow_neg hk_pos.le, inv_eq_one_div]; field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
        _ ≤ (k : ℝ) ^ ((4 : ℝ) / 7) := by linarith only [Real.rpow_pos_of_pos hk_pos ((4 : ℝ) / 7)]
    have hk47 : (k : ℝ) ^ ((4 : ℝ) / 7) ≤ (k : ℝ) / 4 := by
      have hk37 : (4 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 7) :=
        (le_rpow_div_of_pow_le 3 7 (by norm_num) (by positivity) (by norm_num)
          (by norm_num : (4 : ℝ) ^ 7 ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 3)).trans
          (Real.rpow_le_rpow (by positivity) hk (by norm_num))
      have hm : (k : ℝ) ^ ((4 : ℝ) / 7) * (k : ℝ) ^ ((3 : ℝ) / 7) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hk37 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((4 : ℝ) / 7))
      linarith only [h3, hm]
    have ht2 : A.z * ((b : ℝ) - δ) ≤ (k : ℝ) / 4 := by
      have hz1 : A.z ≤ 1 / 2 := by linarith only [hz_le_26]
      have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
        have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
        push_cast at this; linarith only [this]
      have hb_nn : 0 ≤ (b : ℝ) - δ := by
        have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge6
        linarith only [this, hδ1]
      calc A.z * ((b : ℝ) - δ) ≤ (1 / 2 : ℝ) * ((b : ℝ) - δ) := mul_le_mul_of_nonneg_right hz1 hb_nn
        _ ≤ (k : ℝ) / 4 := by linarith only [hb_half, hδ0]
    have hb_half : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : ((2 * b : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ k)
      push_cast at this; linarith only [this]
    linarith only [ht1, hk47, ht2, hb_half]
  rcases packSquare_depth2_peel hb_ge6 hbk hδ0 hδ_100 hT0_pos hT0_le hz_le_T29 hT3_le hbm hH_ge with
    ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  show 2 * (k : ℝ) * A.s + ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) +
    256 / (T0 * Real.sqrt T0) ≤ _
  have h1 : 2 * (k : ℝ) * A.s ≤ (7604 / 1000 : ℝ) * E3 := by
    have hs : A.s ≤ (3802 / 1000 : ℝ) * Q := by linarith only [htb.2.2.1.1, ht_le]
    have ha := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hkQ : (k : ℝ) * Q = E3 := by
      dsimp only [Q, E3]
      have hm : (k : ℝ) * (k : ℝ) ^ (-(2 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [mul_rpow_self hk_pos]; norm_num
      rw [← hm]; ring
    linarith only [ha, hkQ, show 2 * (k : ℝ) * ((3802 / 1000 : ℝ) * Q) = (7604 / 1000 : ℝ) * ((k : ℝ) * Q) by ring]
  have h2 : ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) ≤ (875 / 100 : ℝ) * E3 := by
    have hzT2 : A.z / T0 ^ 2 ≤ 1 / 9 := (div_le_iff₀ (sq_pos_of_pos hT0_pos)).mpr (by linarith only [hz_le_T29])
    have hc : (924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2) ≤ 1062 / 100 := by linarith only [hzT2]
    have hT0b : T0 * (b : ℝ) ≤ (588 / 100 : ℝ) * (14 / 100 : ℝ) * E3 := by
      have ha := mul_le_mul hT0_le_sqQ hb_le (Nat.cast_nonneg b) (by positivity)
      have heq : Real.sqrt Q * b0 = (14 / 100 : ℝ) * E3 := by
        dsimp only [Q, b0, E3]
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hδ0.le]
        have hk1 : (k : ℝ) ^ (-(2 : ℝ) / 5 * ((1 : ℝ) / 2)) * (k : ℝ) ^ ((4 : ℝ) / 5) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ ((2 : ℝ) / 5 * ((1 : ℝ) / 2)) * δ ^ ((1 : ℝ) / 5) = δ ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_add hδ0]; norm_num
        rw [← hk1, ← hδ1']; ring
      linarith only [ha, heq, show (588 / 100 : ℝ) * Real.sqrt Q * b0 = (588 / 100 : ℝ) * (Real.sqrt Q * b0) by ring]
    have ha := mul_le_mul hc hT0b (mul_nonneg hT0_pos.le (Nat.cast_nonneg b)) (by norm_num)
    nlinarith only [ha, hE3_pos,
      show ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * T0 * (b : ℝ) =
        ((924 / 100 : ℝ) + (124 / 10 : ℝ) * (A.z / T0 ^ 2)) * (T0 * (b : ℝ)) by ring]
  have h3 : 256 / (T0 * Real.sqrt T0) ≤ (19 : ℝ) * E3 := by
    have hT15 : 14 * Q ^ ((3 : ℝ) / 4) ≤ T0 * Real.sqrt T0 := by
      have h1 : Real.sqrt ((584 / 100 : ℝ) * Real.sqrt Q) ≤ Real.sqrt T0 := Real.sqrt_le_sqrt hT0_ge_sqQ
      have h2 := mul_le_mul hT0_ge_sqQ h1 (Real.sqrt_nonneg _) (by positivity)
      have hsq : Real.sqrt Q * Real.sqrt (Real.sqrt Q) = Q ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow Q, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le,
          ← Real.rpow_add hQ_pos]; norm_num
      have h584 : (14 : ℝ) ≤ (584 / 100 : ℝ) * Real.sqrt (584 / 100) := by
        have hsq' : (14 : ℝ) ^ 2 ≤ ((584 / 100 : ℝ) * Real.sqrt (584 / 100)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq', Real.sqrt_nonneg (584 / 100 : ℝ)]
      have heq : (584 / 100 : ℝ) * Real.sqrt Q * Real.sqrt ((584 / 100 : ℝ) * Real.sqrt Q) =
          ((584 / 100 : ℝ) * Real.sqrt (584 / 100)) * Q ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 584 / 100), ← hsq]; ring
      rw [heq] at h2
      exact (mul_le_mul_of_nonneg_right h584 (by positivity)).trans h2
    have hQm34 : Q ^ (-(3 : ℝ) / 4) ≤ E3 := by
      have h1 : (k : ℝ) ^ ((3 : ℝ) / 10) * δ ^ (-(3 : ℝ) / 10) = Q ^ (-(3 : ℝ) / 4) := by
        dsimp only [Q]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_mul hδ0.le]; norm_num
      have h2 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 10) ≤ δ ^ ((7 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) hδ_gt.le (by norm_num)
      have h3 : ((k : ℝ) ^ (-(3 : ℝ) / 7)) ^ ((7 : ℝ) / 10) = (k : ℝ) ^ (-(3 : ℝ) / 10) := by
        rw [← Real.rpow_mul hk_pos.le]; norm_num
      rw [h3] at h2
      have h4 : 1 ≤ (k : ℝ) ^ ((3 : ℝ) / 10) * δ ^ ((7 : ℝ) / 10) := by
        have ha := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 10))
        have hb : (k : ℝ) ^ ((3 : ℝ) / 10) * (k : ℝ) ^ (-(3 : ℝ) / 10) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        linarith only [ha, hb]
      have h5 : Q ^ (-(3 : ℝ) / 4) * ((k : ℝ) ^ ((3 : ℝ) / 10) * δ ^ ((7 : ℝ) / 10)) = E3 := by
        rw [← h1]; dsimp only [E3]
        have hk1 : (k : ℝ) ^ ((3 : ℝ) / 10) * (k : ℝ) ^ ((3 : ℝ) / 10) = (k : ℝ) ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have hδ1' : δ ^ (-(3 : ℝ) / 10) * δ ^ ((7 : ℝ) / 10) = δ ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_add hδ0]; norm_num
        rw [← hk1, ← hδ1']; ring
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Q ^ (-(3 : ℝ) / 4))
      linarith only [h5, h6]
    calc 256 / (T0 * Real.sqrt T0) ≤ 256 / (14 * Q ^ ((3 : ℝ) / 4)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hT15
      _ = (256 / 14 : ℝ) * Q ^ (-(3 : ℝ) / 4) := by
          rw [neg_div, Real.rpow_neg hQ_pos.le, inv_eq_one_div]; field_simp [(Real.rpow_pos_of_pos hQ_pos _).ne']
      _ ≤ (256 / 14 : ℝ) * E3 := mul_le_mul_of_nonneg_left hQm34 (by norm_num)
      _ ≤ 19 * E3 := by linarith only [hE3_pos]
  have henv : E3 ≤ threePhaseEnvelope k δ := (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h1, h2, h3, henv, hE3_pos]

end SquarePacking.UpperBound
