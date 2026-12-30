module

public import SquarePacking.UpperBound.ThreePhaseMid
public import SquarePacking.UpperBound.ThreePhaseLarge

/-!
# Constructive Upper Bounds for 2D Unit-Square Packing (`SquarePacking.UpperBound`)

Assembles the sharp all-real `O(x^{3/5})` upper bound (`C_three_fifths = 15`) and the global
three-phase upper bound (`C_ub = 52`) across all `k ≥ 2` and `δ ∈ (0, 1/2]`:

## Main Declarations in `namespace SquarePacking`

- `C_three_fifths` (`= 15`) and `C_three_fifths_pos`;
- `explicit_three_fifths_ub_all_real` and `minWastedArea_three_fifths_ub_all_real`:
  `W₂(x) ≤ 15 * x^{3/5}` for every real `x ≥ 1`;
- `C_ub` (`= 52`) and `C_ub_pos`;
- `three_phase_upper_bound` and `minWastedArea_three_phase_ub`:
  `W₂(k - δ) ≤ 52 * max(k^{3/8}, k^{6/11} δ^{3/11}, k^{3/5} δ^{2/5})` for all `k ≥ 2` and
  `δ ∈ (0, 1/2]`;
- `explicit_three_fifths_ub`: `∃ P : Packing (k - δ), wastedArea P ≤ C_ub * k^{3/5}` for all
  `k ≥ 2` and `δ ∈ (0, 1/2]`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

open UpperBound

/-! ## All-Real `O(x^{3/5})` Upper Bound -/

/-- Explicit constant `C_{3/5} = 15` for the all-real `O(x^{3/5})` upper bound. -/
def C_three_fifths : ℝ := 15

theorem C_three_fifths_pos : 0 < C_three_fifths := by
  unfold C_three_fifths; norm_num

/-- Constructive `O(x^{3/5})` upper bound for every real box side `x ≥ 1`. -/
theorem explicit_three_fifths_ub_all_real (x : ℝ) (hx : 1 ≤ x) :
    ∃ P : Packing x, wastedArea P ≤ C_three_fifths * x ^ ((3 : ℝ) / 5) :=
  explicit_three_fifths_ub_all_real_core x hx

/-- Infimal `O(x^{3/5})` upper bound `minWastedArea x ≤ C_three_fifths * x^{3/5}` for every
real `x ≥ 1`. -/
theorem minWastedArea_three_fifths_ub_all_real (x : ℝ) (hx : 1 ≤ x) :
    minWastedArea x ≤ C_three_fifths * x ^ ((3 : ℝ) / 5) := by
  rcases explicit_three_fifths_ub_all_real x hx with ⟨P, hP⟩
  exact (minWastedArea_le P).trans hP

/-! ## Global Three-Phase Upper Bound -/

/-- Explicit constant `C_ub = 52` for the global three-phase upper bound across all `k ≥ 2` and
`δ ∈ (0, 1/2]`. -/
def C_ub : ℝ := 52

theorem C_ub_pos : 0 < C_ub := by
  unfold C_ub; norm_num

private theorem threePhaseEnvelope_le_three_fifths {k : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    threePhaseEnvelope k δ ≤ (k : ℝ) ^ ((3 : ℝ) / 5) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hδ_le1 : δ ≤ 1 := by linarith only [hδ1]
  unfold threePhaseEnvelope
  refine max_le (Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)) (max_le ?_ ?_)
  · have hk6 : (k : ℝ) ^ ((6 : ℝ) / 11) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have hδ3 : δ ^ ((3 : ℝ) / 11) ≤ 1 := Real.rpow_le_one hδ0.le hδ_le1 (by norm_num)
    calc (k : ℝ) ^ ((6 : ℝ) / 11) * δ ^ ((3 : ℝ) / 11)
        ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * 1 := mul_le_mul hk6 hδ3 (by positivity) (by positivity)
      _ = (k : ℝ) ^ ((3 : ℝ) / 5) := mul_one _
  · have hδ2 : δ ^ ((2 : ℝ) / 5) ≤ 1 := Real.rpow_le_one hδ0.le hδ_le1 (by norm_num)
    calc (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)
        ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * 1 := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = (k : ℝ) ^ ((3 : ℝ) / 5) := mul_one _

/-- **Constructive Three-Phase Upper Bound**: for every integer `k ≥ 2` and every shortfall
`δ ∈ (0, 1/2]`, there exists an explicit unrestricted packing `P : Packing (k - δ)` with
`wastedArea P ≤ C_ub * threePhaseEnvelope k δ`. -/
theorem three_phase_upper_bound (k : ℕ) (hk : 2 ≤ k) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ C_ub * threePhaseEnvelope k δ := by
  unfold C_ub
  by_cases hk128 : k ≤ 128
  · exact three_phase_grid_small hk hk128 hδ0 hδ1
  push Not at hk128
  by_cases hKd : 22 * (10 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) * δ ^ (5 : ℕ)
  · rcases packSquare_depth1_mid hδ0 (by linarith only [hδ1]) hKd with ⟨P, hP⟩
    refine ⟨P, hP.trans ?_⟩
    have hδ32 : δ ^ ((3 : ℝ) / 5) ≤ δ ^ ((2 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith only [hδ1]) (by norm_num)
    have h1md : 1 - δ ≤ 1 := by linarith only [hδ0]
    have hE3_nn : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) := by positivity
    have h2 : ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) ≤
        ((51 / 100 : ℝ) + (66 / 100 : ℝ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5)) := by
      have ha : (51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ) ≤ (51 / 100 : ℝ) + (66 / 100 : ℝ) := by
        linarith only [h1md]
      have hb : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) ≤ (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_left hδ32 (by positivity)
      have hc := mul_le_mul ha hb (by positivity) (by norm_num)
      linarith only [hc, show ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5) =
        ((51 / 100 : ℝ) + (66 / 100 : ℝ) * (1 - δ)) * ((k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) by ring]
    have henv : (k : ℝ) ^ ((3 : ℝ) / 5) * δ ^ ((2 : ℝ) / 5) ≤ threePhaseEnvelope k δ :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith only [h2, henv, hE3_nn]
  push Not at hKd
  by_cases hk20 : (k : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ)
  · exact three_phase_bernoulli_mid (by omega) hk20 hδ0 hδ1
  push Not at hk20
  by_cases hk64 : (k : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ)
  · by_cases hδ_sm : δ ≤ 10 * (k : ℝ) ^ (-(3 : ℝ) / 5)
    · exact three_phase_svb_small hk20.le hk64 hδ0 hδ1 hδ_sm
    · push Not at hδ_sm
      exact three_phase_svb_large hk20.le hk64 hδ_sm hδ1 hKd
  push Not at hk64
  by_cases hp1 : δ ≤ (k : ℝ) ^ (-(5 : ℝ) / 8)
  · exact three_phase_d2_phase1 hk64.le hδ0 hp1
  push Not at hp1
  by_cases hp2 : δ ≤ (k : ℝ) ^ (-(3 : ℝ) / 7)
  · exact three_phase_d2_phase2 hk64.le hp1 hp2
  push Not at hp2
  exact three_phase_d2_phase3 hk64.le hp2 hKd

/-- Infimal three-phase upper bound `minWastedArea (k - δ) ≤ C_ub * threePhaseEnvelope k δ`. -/
theorem minWastedArea_three_phase_ub (k : ℕ) (hk : 2 ≤ k) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    minWastedArea ((k : ℝ) - δ) ≤ C_ub * threePhaseEnvelope k δ := by
  rcases three_phase_upper_bound k hk δ hδ0 hδ1 with ⟨P, hP⟩
  exact (minWastedArea_le P).trans hP

/-- Constructive `O(k^{3/5})` upper bound across all `k ≥ 2` and `δ ∈ (0, 1/2]`. -/
theorem explicit_three_fifths_ub (k : ℕ) (hk : 2 ≤ k) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ P : Packing ((k : ℝ) - δ), wastedArea P ≤ C_ub * (k : ℝ) ^ ((3 : ℝ) / 5) := by
  rcases three_phase_upper_bound k hk δ hδ0 hδ1 with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (threePhaseEnvelope_le_three_fifths hk hδ0 hδ1) C_ub_pos.le

end SquarePacking
