module

public import SquarePacking.Lower.RigidityHelpers

/-!
# Characteristic-Flow Diagonal Rigidity and Phase-Defect Bounds (`SquarePacking.CharacteristicFlow`)

Establishes the characteristic-flow rigidity estimate and its phase-defect corollaries
for unrestricted packings of unit squares in `[0, k - δ]^2`:
1. `diagonal_rigidity`: for `k ≥ 2`, `δ ∈ (0, 1/2]`, and `δ^2 / (k - δ)^2 ≤ Λ ≤ 1/1600`,
   the small-tilt squared energy satisfies
   `∑_{sinTilt q.angle ≤ Λ} (unsignedTilt q.angle)^2 ≤ (100/93) * δ^2 + C_rig1 * D + C_rig2 * √Λ * D^2`;
2. `phase_defect_area_bound`: optimizing `Λ` against `D = wastedArea P` yields the uniform
   slice measure bound `volume (Z_horiz P x ε), volume (Z_vert P y ε) ≤ (C_def / ε) * D^(5/3)`;
3. `A_003_card_bound`: the count of tiles whose center lies more than `3/100` from the
   half-integer lattice `(ℤ + 1/2)^2` is bounded by `C_A * L * D^(5/3)`.
-/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section

namespace SquarePacking

open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal

private theorem ofReal_integral_le_lintegral_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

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

/-! ## Section 1: Explicit Universal Constants and Off-Lattice Tile Set -/

/-- Explicit linear-in-waste constant in `diagonal_rigidity`. -/
def C_rig1 : ℝ :=
  (100 / 93 : ℝ) * (1 + (1 / 64 : ℝ) * C_con +
    ((2 / 5 : ℝ) + 2583 / 800) * C_mask_d1 +
    ((5 / 18 : ℝ) + 2 + 4 + (3 / 40 : ℝ) * K1_mol2D) * C_mask_d2 +
    ((1 / 90 : ℝ) + 9 / 40) * C_mode1 +
    (11 / 10 : ℝ) * C_mask_weighted + (5 / 4 : ℝ) * C_mask_grad_w + 44 * C_mask_tail)

/-- Explicit quadratic-in-waste constant in `diagonal_rigidity`. -/
def C_rig2 : ℝ :=
  (100 / 93 : ℝ) * ((21 / 5 : ℝ) * C_con ^ 2 * C_mask_inf + (7 / 5 : ℝ) * C_con * C_mask_d2 +
    (7 / 9 : ℝ) * C_mode +
    (63 / 5 : ℝ) * (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) +
    9 * C_mode + 138 * C_sob + 8168 * C_con ^ 2 +
    (11 / 10 : ℝ) * C_mode + (22 / 5 : ℝ) * C_pred)

/-- Explicit rational balancing parameter `β_def` for `Λ = β_def^2 / D^(2/3)` in `phase_defect_area_bound`. -/
def beta_def : ℝ := (1 : ℝ) / 200

theorem beta_def_pos : 0 < beta_def := by unfold beta_def; positivity

/-- Exact closed form `c_floor = 3 / (160 * C_AS) = 3 / 5017600`. -/
theorem c_floor_eq_val : c_floor = 3 / 5017600 := by
  have hCcon : C_con = 7840 := by unfold C_con K1_mol2D C_pair; norm_num
  have hCAS : C_AS = 31360 := by unfold C_AS; rw [hCcon]; norm_num
  unfold c_floor; rw [hCcon, hCAS]
  rw [min_eq_right (by norm_num : (1 : ℝ) / (5 * 7840) ≤ 1 / 16),
      min_eq_left (by norm_num : (3 : ℝ) / (160 * 31360) ≤ 1 / (5 * 7840)),
      min_eq_right (by norm_num : (3 : ℝ) / (160 * 31360) ≤ 1 / 2)]
  norm_num

/-- Explicit `δ^2` constant in `phase_defect_area_bound`. -/
def C_def_d2 : ℝ := (100 / 93 : ℝ) * C_sec_S

/-- Explicit linear-in-`D` constant in `phase_defect_area_bound`. -/
def C_def_1 : ℝ := max (32 * C_sec_D) (C_sec_S * C_rig1)

/-- Explicit `D^(5/3)` constant in `phase_defect_area_bound`. -/
def C_def_53 : ℝ :=
  max (40 * beta_def * C_sec_S * C_sob)
    (2 * C_sec_D / beta_def ^ 2 + C_sec_S * C_rig2 * beta_def)

/-- Explicit `δ^2` constant in `A_003_card_bound`. -/
def C_A_d2 : ℝ := 15 * C_def_d2

/-- Explicit linear-in-`D` constant in `A_003_card_bound`. -/
def C_A_1 : ℝ := 15 * C_def_1

/-- Explicit `D^(5/3)` constant in `A_003_card_bound`. -/
def C_A_53 : ℝ := 10000 * C_sob + 15 * C_def_53

theorem C_rig1_pos : 0 < C_rig1 := by
  unfold C_rig1 K1_mol2D
  have := C_con_pos; have := C_mask_d1_pos; have := C_mask_d2_pos
  have := C_mask_weighted_pos; have := C_mask_grad_w_pos; have := C_mask_tail_pos; have := C_mode1_pos
  positivity

theorem C_rig2_pos : 0 < C_rig2 := by
  unfold C_rig2
  have := C_con_pos; have := C_mask_inf_pos; have := C_mask_d2_pos
  have := C_mode_pos; have := C_pred_pos; have := C_sob_pos
  positivity

theorem C_def_d2_pos : 0 < C_def_d2 := by unfold C_def_d2; have := C_sec_S_pos; positivity
theorem C_def_1_pos : 0 < C_def_1 := by
  unfold C_def_1; have := C_sec_D_pos; exact lt_max_of_lt_left (by positivity)
theorem C_def_53_pos : 0 < C_def_53 := by
  unfold C_def_53; have := beta_def_pos; have := C_sec_S_pos; have := C_sob_pos
  exact lt_max_of_lt_left (by positivity)

theorem C_A_d2_pos : 0 < C_A_d2 := by unfold C_A_d2; have := C_def_d2_pos; positivity
theorem C_A_1_pos : 0 < C_A_1 := by unfold C_A_1; have := C_def_1_pos; positivity
theorem C_A_53_pos : 0 < C_A_53 := by unfold C_A_53; have := C_sob_pos; have := C_def_53_pos; positivity

/-- Predicate asserting that `t` lies within `3/100` of a half-integer `m + 1/2`. -/
def nearHalfInt (t : ℝ) : Prop :=
  ∃ m : ℤ, |t - ((m : ℝ) + 1 / 2)| ≤ 3 / 100

/-- Tiles in `P` whose center does not lie within `3/100` of `(ℤ + 1/2)^2` in both coordinates. -/
def A_003 {L : ℝ} (P : Packing L) : Finset UnitSquare :=
  letI := Classical.decPred (fun q : UnitSquare => ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1)))
  P.squares.filter fun q => ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1))

theorem mem_A_003 {L : ℝ} {P : Packing L} {q : UnitSquare} :
    q ∈ A_003 P ↔ q ∈ P.squares ∧ ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1)) := by
  let _ := Classical.decPred (fun q : UnitSquare => ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1)))
  unfold A_003; exact Finset.mem_filter

theorem A_003_subset {L : ℝ} (P : Packing L) : A_003 P ⊆ P.squares := by
  let _ := Classical.decPred (fun q : UnitSquare => ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1)))
  unfold A_003; exact Finset.filter_subset _ _

/-! ## Section 2: Geometric and Analytic Helpers for Diagonal Rigidity -/

private theorem squareBox_eq_univ_pi (c : Fin 2 → ℝ) (r : ℝ) :
    squareBox c r = Set.pi Set.univ fun i : Fin 2 => Set.Icc (c i - r) (c i + r) := by
  ext y; simp only [squareBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · rcases abs_le.mp h0 with ⟨a, b⟩; simp only [Fin.zero_eta, Fin.isValue]; exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp h1 with ⟨a, b⟩; simp only [Fin.mk_one, Fin.isValue]; exact ⟨by linarith, by linarith⟩
  · intro h
    exact ⟨abs_le.mpr ⟨by linarith [(h 0).1], by linarith [(h 0).2]⟩,
      abs_le.mpr ⟨by linarith [(h 1).1], by linarith [(h 1).2]⟩⟩

private theorem squareBox_isCompact (c : Fin 2 → ℝ) (r : ℝ) : IsCompact (squareBox c r) :=
  squareBox_eq_univ_pi c r ▸ isCompact_univ_pi fun _ => isCompact_Icc

private theorem squareBox_volume (c : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (squareBox c r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [squareBox_eq_univ_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- The axis-aligned box `squareBox q.center (1/4)` is contained in `q.innerBox`
(since `(|cos α| + |sin α|) / 4 ≤ √2 / 4 < 2 / 5`). -/
private theorem squareBox_quarter_subset_innerBox (q : UnitSquare) :
    squareBox q.center (1 / 4) ⊆ q.innerBox := by
  intro y hy
  simp only [UnitSquare.innerBox, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  have hcs : |Real.cos q.angle| + |Real.sin q.angle| ≤ 8 / 5 := by
    have hsq : (|Real.cos q.angle| + |Real.sin q.angle|) ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq q.angle
      have h1 : |Real.cos q.angle| ^ 2 = (Real.cos q.angle) ^ 2 := sq_abs _
      have h2 : |Real.sin q.angle| ^ 2 = (Real.sin q.angle) ^ 2 := sq_abs _
      nlinarith only [hsc, h1, h2, sq_nonneg (|Real.cos q.angle| - |Real.sin q.angle|)]
    nlinarith only [hsq, abs_nonneg (Real.cos q.angle), abs_nonneg (Real.sin q.angle)]
  intro i
  rw [rigidEquiv_symm_apply]
  fin_cases i
  · have habs : |Real.cos q.angle * (y 0 - q.center 0) + Real.sin q.angle * (y 1 - q.center 1)| ≤ 2 / 5 := by
      have htri := abs_add_le (Real.cos q.angle * (y 0 - q.center 0)) (Real.sin q.angle * (y 1 - q.center 1))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul_of_nonneg_left hy.1 (abs_nonneg (Real.cos q.angle))
      have h2 := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg (Real.sin q.angle))
      linarith only [htri, h1, h2, hcs]
    exact abs_le.mp habs
  · have habs : |-Real.sin q.angle * (y 0 - q.center 0) + Real.cos q.angle * (y 1 - q.center 1)| ≤ 2 / 5 := by
      have htri := abs_add_le (-Real.sin q.angle * (y 0 - q.center 0)) (Real.cos q.angle * (y 1 - q.center 1))
      rw [abs_mul, abs_neg, abs_mul] at htri
      have h1 := mul_le_mul_of_nonneg_left hy.1 (abs_nonneg (Real.sin q.angle))
      have h2 := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg (Real.cos q.angle))
      linarith only [htri, h1, h2, hcs]
    exact abs_le.mp habs

/-- Every point `x ∈ q.openRegion` lies in `squareBox q.center (3/4)` (since `√(1/2) < 3/4`). -/
private theorem openRegion_subset_squareBox_threeQuarters (q : UnitSquare) :
    q.openRegion ⊆ squareBox q.center (3 / 4) := fun x hx => by
  have hb := q.openRegion_subset_ball hx; unfold normSq2 at hb; simp only [Pi.sub_apply] at hb
  exact ⟨by have hsq : |x 0 - q.center 0| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
              rw [sq_abs]; nlinarith only [hb, sq_nonneg (x 1 - q.center 1)]
            nlinarith only [hsq, abs_nonneg (x 0 - q.center 0)],
         by have hsq : |x 1 - q.center 1| ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
              rw [sq_abs]; nlinarith only [hb, sq_nonneg (x 0 - q.center 0)]
            nlinarith only [hsq, abs_nonneg (x 1 - q.center 1)]⟩

/-- At most `9` tiles `q ∈ P.squares` have `z ∈ squareBox q.center (3/4)`, since all such tiles
lie disjointly inside `squareBox z (3/2)` of volume `9`. -/
private theorem overlap_cap_squareBox_threeQuarters {L : ℝ} (P : Packing L) (z : Fin 2 → ℝ)
    [DecidablePred fun q : UnitSquare => z ∈ squareBox q.center (3 / 4)] :
    ((P.squares.filter fun q : UnitSquare => z ∈ squareBox q.center (3 / 4)).card : ℝ) ≤ 9 := by
  let S := P.squares.filter fun q : UnitSquare => z ∈ squareBox q.center (3 / 4)
  have hsub : ⋃ q ∈ S, q.openRegion ⊆ squareBox z (3 / 2) := fun x hx => by
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨q, hq, hxq⟩
    have hz := (Finset.mem_filter.mp hq).2
    have hxq' := openRegion_subset_squareBox_threeQuarters q hxq
    exact ⟨by have h := abs_add_le (x 0 - q.center 0) (q.center 0 - z 0)
              rw [sub_add_sub_cancel, abs_sub_comm (q.center 0) (z 0)] at h; linarith only [h, hxq'.1, hz.1],
           by have h := abs_add_le (x 1 - q.center 1) (q.center 1 - z 1)
              rw [sub_add_sub_cancel, abs_sub_comm (q.center 1) (z 1)] at h; linarith only [h, hxq'.2, hz.2]⟩
  have hdisj : (S : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion :=
    P.pairwiseDisjoint.subset (Finset.filter_subset _ _)
  have hmeas : ENNReal.ofReal (S.card : ℝ) ≤ ENNReal.ofReal 9 := by
    calc ENNReal.ofReal (S.card : ℝ)
        = ∑ q ∈ S, volume q.openRegion := by
          simp_rw [UnitSquare.volume_openRegion, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
      _ = volume (⋃ q ∈ S, q.openRegion) :=
          (measure_biUnion_finset hdisj fun q _ => q.openRegion_measurableSet).symm
      _ ≤ volume (squareBox z (3 / 2)) := measure_mono hsub
      _ = ENNReal.ofReal 9 := by rw [squareBox_volume z (by norm_num)]; norm_num
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hmeas

/-- If `f` is constant outside `symBox R` and has axial derivative `df`, then `df = 0` outside
`symBox (R + 1)`. -/
private theorem deriv_zero_outside_symBox {f df : (Fin 2 → ℝ) → ℝ} {C R : ℝ} {a : Fin 2}
    (hconst : ∀ x, x ∉ symBox R → f x = C)
    (hderiv : ∀ x, HasDerivAt (fun s : ℝ => f (x + s • stdBasis2 a)) (df x) 0) :
    ∀ x, x ∉ symBox (R + 1) → df x = 0 := fun x hx => by
  have hev : (fun s : ℝ => f (x + s • stdBasis2 a)) =ᶠ[𝓝 0] (fun _ : ℝ => C) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    have hs1 : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    apply hconst; intro hm; apply hx
    simp only [symBox, Set.mem_ofPred_eq] at hm ⊢
    fin_cases a
    · have h0 : |x 0 + s| ≤ R := by simpa [stdBasis2] using hm.1
      have h1 : |x 1| ≤ R := by simpa [stdBasis2] using hm.2
      have hx0 : |x 0| ≤ R + 1 := by
        have htri := abs_add_le (x 0 + s) (-s); rw [add_neg_cancel_right, abs_neg] at htri; linarith only [htri, h0, hs1]
      exact ⟨hx0, by linarith only [h1]⟩
    · have h0 : |x 0| ≤ R := by simpa [stdBasis2] using hm.1
      have h1 : |x 1 + s| ≤ R := by simpa [stdBasis2] using hm.2
      have hx1 : |x 1| ≤ R + 1 := by
        have htri := abs_add_le (x 1 + s) (-s); rw [add_neg_cancel_right, abs_neg] at htri; linarith only [htri, h1, hs1]
      exact ⟨by linarith only [h0], hx1⟩
  exact (hderiv x).unique ((hasDerivAt_const (0 : ℝ) C).congr_of_eventuallyEq hev)

/-- 1D FTC slice-supremum bound for a `C¹` function `f` vanishing outside `symBox R` with axial
derivative `df` along coordinate `a`: `|f (vec2 x y)| ≤ (1/2) * ∫ |df|` along that line,
and `∫_{box0L L} |f| ≤ (1/2) * L * ∫ |df|`. -/
private theorem slice_sup_and_box_L1 {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {f df : (Fin 2 → ℝ) → ℝ} (a : Fin 2)
    (hfc : Continuous f) (hdfc : Continuous df)
    (hsupp : ∀ x, x ∉ symBox R → f x = 0)
    (hderiv : ∀ x, HasDerivAt (fun s : ℝ => f (x + s • stdBasis2 a)) (df x) 0)
    (hdf_int : Integrable df volume) :
    let supT : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |df (if a = 0 then vec2 s t else vec2 t s)|
    (∀ t, 0 ≤ supT t) ∧ Integrable supT volume ∧
    (∫ t, supT t = (1 / 2 : ℝ) * ∫ z, |df z|) ∧
    (∀ x y, |f (vec2 x y)| ≤ if a = 0 then supT y else supT x) ∧
    (∫ z in box0L L, |f z| ≤ (1 / 2 : ℝ) * L * ∫ z, |df z|) := by
  intro supT
  have hvec_c : Continuous (fun q : ℝ × ℝ => vec2 q.1 q.2) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
  have hdf_prod : Integrable (fun q : ℝ × ℝ => |df (vec2 q.1 q.2)|) volume := by
    have h := fin2EquivProd_measurePreserving.symm.integrable_comp_of_integrable hdf_int.abs
    refine h.congr (Eventually.of_forall fun q => ?_)
    have heq : fin2EquivProd.symm q = vec2 q.1 q.2 := by ext i; fin_cases i <;> rfl
    rw [Function.comp_apply, heq]
  have hsup_nn : ∀ t, 0 ≤ supT t := fun t => mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have hsup_int_val : Integrable supT volume ∧ ∫ t, supT t = (1 / 2 : ℝ) * ∫ z, |df z| := by
    fin_cases a
    · simp only [supT, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have hi := (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdf_prod).integral_prod_right
      refine ⟨hi.const_mul (1 / 2 : ℝ), ?_⟩
      rw [integral_const_mul, ← integral_prod_symm (f := fun q : ℝ × ℝ => |df (vec2 q.1 q.2)|)
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdf_prod), ← Measure.volume_eq_prod,
        ← fin2EquivProd_measurePreserving.integral_comp' (g := fun q : ℝ × ℝ => |df (vec2 q.1 q.2)|)]
      congr 2; funext z; rw [vec2_fin2EquivProd]
    · simp only [supT, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have hi := (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdf_prod).integral_prod_left
      refine ⟨hi.const_mul (1 / 2 : ℝ), ?_⟩
      rw [integral_const_mul, ← integral_prod (f := fun q : ℝ × ℝ => |df (vec2 q.1 q.2)|)
        (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hdf_prod), ← Measure.volume_eq_prod,
        ← fin2EquivProd_measurePreserving.integral_comp' (g := fun q : ℝ × ℝ => |df (vec2 q.1 q.2)|)]
      congr 2; funext z; rw [vec2_fin2EquivProd]
  have hpt : ∀ x y, |f (vec2 x y)| ≤ if a = 0 then supT y else supT x := fun x y => by
    fin_cases a
    · simp only [supT, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact ftc_1d_abs_le_half_L1 (f := fun s => f (vec2 s y)) (f' := fun s => df (vec2 s y)) (R := R + 1) (by linarith)
        (fun s => by
          have h0 : HasDerivAt (fun r : ℝ => f (vec2 s y + r • stdBasis2 0)) (df (vec2 s y)) (s - s) := by
            simpa only [sub_self, Fin.zero_eta, Fin.isValue] using hderiv (vec2 s y)
          have hg : HasDerivAt (fun r : ℝ => r - s) 1 s := by simpa using (hasDerivAt_id' s).sub_const s
          have hc := HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hg
          change HasDerivAt (fun r => f (vec2 s y + (r - s) • stdBasis2 0)) _ s at hc
          have hfn : (fun r => f (vec2 s y + (r - s) • stdBasis2 0)) = fun r => f (vec2 r y) := funext fun r => by
            congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn] at hc; exact hc.congr_deriv (mul_one _))
        (hdfc.comp (hvec_c.comp (continuous_id.prodMk continuous_const)))
        (fun s hs => hsupp (vec2 s y) fun hm => by simp only [symBox, Set.mem_ofPred_eq, vec2_zero] at hm; linarith only [hs, hm.1]) x
    · simp only [supT, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ftc_1d_abs_le_half_L1 (f := fun s => f (vec2 x s)) (f' := fun s => df (vec2 x s)) (R := R + 1) (by linarith)
        (fun s => by
          have h0 : HasDerivAt (fun r : ℝ => f (vec2 x s + r • stdBasis2 1)) (df (vec2 x s)) (s - s) := by
            simpa only [sub_self, Fin.mk_one, Fin.isValue] using hderiv (vec2 x s)
          have hg : HasDerivAt (fun r : ℝ => r - s) 1 s := by simpa using (hasDerivAt_id' s).sub_const s
          have hc := HasDerivAt.comp (h := fun r : ℝ => r - s) s h0 hg
          change HasDerivAt (fun r => f (vec2 x s + (r - s) • stdBasis2 1)) _ s at hc
          have hfn : (fun r => f (vec2 x s + (r - s) • stdBasis2 1)) = fun r => f (vec2 x r) := funext fun r => by
            congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn] at hc; exact hc.congr_deriv (mul_one _))
        (hdfc.comp (hvec_c.comp (continuous_const.prodMk continuous_id)))
        (fun s hs => hsupp (vec2 x s) fun hm => by simp only [symBox, Set.mem_ofPred_eq, vec2_one] at hm; linarith only [hs, hm.2]) y
  have hbox : ∫ z in box0L L, |f z| ≤ (1 / 2 : ℝ) * L * ∫ z, |df z| := by
    have hpre := preimage_Icc_prod_eq_box0L L
    have h1 : ∫ z in box0L L, |f z| = ∫ q in Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L, |f (vec2 q.1 q.2)| := by
      rw [← hpre, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
        (fun q : ℝ × ℝ => |f (vec2 q.1 q.2)|) (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L)]
      refine setIntegral_congr_fun (hpre ▸ box0L_measurableSet L) fun p _ => by rw [vec2_fin2EquivProd]
    have hi_box : Integrable (fun q : ℝ × ℝ => |f (vec2 q.1 q.2)|)
        ((volume.restrict (Set.Icc (0 : ℝ) L)).prod (volume.restrict (Set.Icc (0 : ℝ) L))) := by
      rw [Measure.prod_restrict]; exact (hfc.comp hvec_c).abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hvolL : (volume (Set.Icc (0 : ℝ) L)).toReal = L := by rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL.le]
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
    fin_cases a
    · rw [integral_prod_symm _ hi_box]
      calc ∫ y in Set.Icc (0 : ℝ) L, ∫ x in Set.Icc (0 : ℝ) L, |f (vec2 x y)|
          ≤ ∫ y in Set.Icc (0 : ℝ) L, L * supT y := by
            refine setIntegral_mono_on hi_box.integral_prod_right (hsup_int_val.1.const_mul L).integrableOn measurableSet_Icc fun y _ => ?_
            have hi_x : IntegrableOn (fun x => |f (vec2 x y)|) (Set.Icc (0 : ℝ) L) volume :=
              (hfc.comp (hvec_c.comp (continuous_id.prodMk continuous_const))).abs.integrableOn_Icc
            calc ∫ x in Set.Icc (0 : ℝ) L, |f (vec2 x y)|
                ≤ ∫ _x in Set.Icc (0 : ℝ) L, supT y :=
                  setIntegral_mono_on hi_x (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                    measurableSet_Icc fun x _ => by simpa using hpt x y
              _ = L * supT y := by rw [setIntegral_const, Measure.real, hvolL, smul_eq_mul]
        _ = L * ∫ y in Set.Icc (0 : ℝ) L, supT y := integral_const_mul _ _
        _ ≤ L * ∫ y : ℝ, supT y := mul_le_mul_of_nonneg_left (setIntegral_le_integral hsup_int_val.1 (Eventually.of_forall hsup_nn)) hL.le
        _ = (1 / 2 : ℝ) * L * ∫ z, |df z| := by rw [hsup_int_val.2]; ring
    · rw [integral_prod _ hi_box]
      calc ∫ x in Set.Icc (0 : ℝ) L, ∫ y in Set.Icc (0 : ℝ) L, |f (vec2 x y)|
          ≤ ∫ x in Set.Icc (0 : ℝ) L, L * supT x := by
            refine setIntegral_mono_on hi_box.integral_prod_left (hsup_int_val.1.const_mul L).integrableOn measurableSet_Icc fun x _ => ?_
            have hi_y : IntegrableOn (fun y => |f (vec2 x y)|) (Set.Icc (0 : ℝ) L) volume :=
              (hfc.comp (hvec_c.comp (continuous_const.prodMk continuous_id))).abs.integrableOn_Icc
            calc ∫ y in Set.Icc (0 : ℝ) L, |f (vec2 x y)|
                ≤ ∫ _y in Set.Icc (0 : ℝ) L, supT x :=
                  setIntegral_mono_on hi_y (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                    measurableSet_Icc fun y _ => by simpa using hpt x y
              _ = L * supT x := by rw [setIntegral_const, Measure.real, hvolL, smul_eq_mul]
        _ = L * ∫ x in Set.Icc (0 : ℝ) L, supT x := integral_const_mul _ _
        _ ≤ L * ∫ x : ℝ, supT x := mul_le_mul_of_nonneg_left (setIntegral_le_integral hsup_int_val.1 (Eventually.of_forall hsup_nn)) hL.le
        _ = (1 / 2 : ℝ) * L * ∫ z, |df z| := by rw [hsup_int_val.2]; ring
  exact ⟨hsup_nn, hsup_int_val.1, hsup_int_val.2, hpt, hbox⟩

/-- Step A of `diagonal_rigidity`: upper bound on the box oscillatory integral via double
zero-endpoint integration by parts. -/
private theorem diag_rigidity_ibp_upper {k : ℕ} (hk : 2 ≤ k) {δ Λ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ))
    (hΛ_lo : δ ^ 2 / ((k : ℝ) - δ) ^ 2 ≤ Λ) (hΛ_hi : Λ ≤ 1 / 1600)
    {G : (Fin 2 → ℝ) → ℝ} {d1 : Fin 2 → (Fin 2 → ℝ) → ℝ} {d2 : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hGc : Continuous G) (hd1c : ∀ i, Continuous (d1 i)) (hd2c : ∀ i j, Continuous (d2 i j))
    (hGr : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hGsupp : ∀ x, x ∉ symBox ((k : ℝ) - δ + 3 + 1 / (8 * Λ)) → G x = 1)
    (hGd1 : ∀ i x, HasDerivAt (fun s : ℝ => G (x + s • stdBasis2 i)) (d1 i x) 0)
    (hGd2 : ∀ i j x, HasDerivAt (fun s : ℝ => d1 i (x + s • stdBasis2 j)) (d2 i j x) 0)
    (hd1_inf : ∀ i x, |d1 i x| ≤ C_mask_inf)
    (hd1_L1 : ∀ i, Integrable (d1 i) volume ∧ ∫ x, |d1 i x| ≤ (C_mask_d1 / (8 * Λ)) * wastedArea P)
    (hd2_L1 : ∀ i j, Integrable (d2 i j) volume ∧ ∫ x, |d2 i j x| ≤ C_mask_d2 * wastedArea P) :
    let L := (k : ℝ) - δ
    let D := wastedArea P
    let τ := Real.sqrt Λ
    ‖∫ x in box0L L, (G x : ℂ) * psiMode P τ x * Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      δ ^ 2 + ((2 / 5 : ℝ) * C_mask_d1 + (5 / 18 : ℝ) * C_mask_d2 + (1 / 90 : ℝ) * C_mode1) * D +
      ((21 / 5 : ℝ) * C_con ^ 2 * C_mask_inf + (7 / 5 : ℝ) * C_con * C_mask_d2 + (7 / 9 : ℝ) * C_mode) * τ * D ^ 2 := by
  intro L D τ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_lo
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr hΛ0
  have hτ_sq : τ ^ 2 = Λ := Real.sq_sqrt hΛ0.le
  have hτ_le40 : τ ≤ 1 / 40 := by
    calc τ = Real.sqrt Λ := rfl
      _ ≤ Real.sqrt ((1 / 40 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hΛ_hi])
      _ = 1 / 40 := Real.sqrt_sq (by norm_num)
  have hτ1 : τ ≤ 1 / 32 := hτ_le40.trans (by norm_num)
  have hδL_le_τ : δ / L ≤ τ := by
    have hsq : (δ / L) ^ 2 ≤ τ ^ 2 := by rw [div_pow, hτ_sq]; exact hΛ_lo
    nlinarith only [hsq, div_nonneg hδ0.le hL.le, hτ0]
  have hΛ'0 : 0 < 4 * Λ := by positivity
  have hΛ'_le_τ : 4 * Λ ≤ τ := by nlinarith only [hτ_sq, hτ_le40, hτ0]
  have hsm := smoothed_mode_bounds hL hτ0 hτ1 hΛ'0 hΛ'_le_τ P
  have hreg := hsm.1
  have hibp := zero_endpoint_ibp_box_2D (k := k) (δ := δ) hk hδ0 hδ1 hGc (hd1c 0) (hd1c 1) (hd2c 0 1)
    hreg.1 (hreg.2.1 0) (hreg.2.1 1) (hreg.2.2.1 0 1)
    (fun x => abs_le.mpr ⟨by linarith only [(hGr x).1], (hGr x).2⟩) hreg.2.2.2.1
    (hGd1 0) (hGd1 1) (hGd2 0 1) (hreg.2.2.2.2.2.1 0) (hreg.2.2.2.2.2.1 1) (hreg.2.2.2.2.2.2 0 1)
  have hR_pos : 0 < L + 3 + 1 / (8 * Λ) + 1 := by positivity
  have hd1_supp : ∀ i x, x ∉ symBox (L + 3 + 1 / (8 * Λ) + 1) → d1 i x = 0 := fun i =>
    deriv_zero_outside_symBox hGsupp (hGd1 i)
  have hs0 := slice_sup_and_box_L1 hL hR_pos 1 (hd1c 0) (hd2c 0 1) (hd1_supp 0) (hGd2 0 1) (hd2_L1 0 1).1
  have hs1 := slice_sup_and_box_L1 hL hR_pos 0 (hd1c 1) (hd2c 1 0) (hd1_supp 1) (hGd2 1 0) (hd2_L1 1 0).1
  have hpair01 : ∫ x in box0L L, |d1 0 x| * ‖psiMode_d1 P τ 1 x‖ ≤
      (63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2) := by
    have hhi := (pair_psiMode_d1_lintegral hL hτ0 hτ1 P 1 (W := fun x => |d1 0 x|)
      (supT := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |d2 0 1 (vec2 t s)|)
      (B_inf := C_mask_inf) (A_sup := (1 / 2 : ℝ) * C_mask_d2 * D)
      (hd1c 0).abs.measurable (fun _ => abs_nonneg _) (hd1_inf 0) C_mask_inf_pos.le
      hs0.1 hs0.2.1 (by
        have h := hs0.2.2.1
        rw [show (∫ t, (1 / 2 : ℝ) * ∫ s, |d2 0 1 (vec2 t s)|) = (1 / 2 : ℝ) * ∫ z, |d2 0 1 z| from h]
        linarith only [(hd2_L1 0 1).2])
      (by have := C_mask_d2_pos; positivity)
      (fun x y => by simpa using hs0.2.2.2.1 x y)).1 ((C_mask_d1 / (8 * Λ)) * D) (by have := C_mask_d1_pos; positivity)
      (by rw [← ofReal_integral_eq_lintegral_ofReal (hd1_L1 0).1.abs (Eventually.of_forall fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hd1_L1 0).2)
    have hbi : IntegrableOn (fun x => |d1 0 x| * ‖psiMode_d1 P τ 1 x‖) (box0L L) volume :=
      ((hd1c 0).abs.mul (hreg.2.1 1).norm).continuousOn.integrableOn_compact (box0L_isCompact L)
    have hlin : ENNReal.ofReal (∫ x in box0L L, |d1 0 x| * ‖psiMode_d1 P τ 1 x‖) ≤
        ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 20 : ℝ) * τ ^ 2 * ((C_mask_d1 / (8 * Λ)) * D) +
          3 * C_con ^ 2 * τ * D ^ 2 * C_mask_inf + 2 * C_con * τ * D * ((1 / 2 : ℝ) * C_mask_d2 * D))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact (setLIntegral_le_lintegral _ _).trans hhi
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := C_mask_d1_pos; have := C_mask_inf_pos; have := C_mask_d2_pos; have := C_con_pos; positivity)).mp hlin
    have hcancel : (41 / 20 : ℝ) * τ ^ 2 * ((C_mask_d1 / (8 * Λ)) * D) = (41 / 160 : ℝ) * C_mask_d1 * D := by
      rw [hτ_sq]; field_simp [hΛ0.ne']; ring
    rw [hcancel] at hreal; linarith only [hreal]
  have hpair10 : ∫ x in box0L L, |d1 1 x| * ‖psiMode_d1 P τ 0 x‖ ≤
      (63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2) := by
    have hhi := (pair_psiMode_d1_lintegral hL hτ0 hτ1 P 0 (W := fun x => |d1 1 x|)
      (supT := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |d2 1 0 (vec2 s t)|)
      (B_inf := C_mask_inf) (A_sup := (1 / 2 : ℝ) * C_mask_d2 * D)
      (hd1c 1).abs.measurable (fun _ => abs_nonneg _) (hd1_inf 1) C_mask_inf_pos.le
      hs1.1 hs1.2.1 (by
        have h := hs1.2.2.1
        rw [show (∫ t, (1 / 2 : ℝ) * ∫ s, |d2 1 0 (vec2 s t)|) = (1 / 2 : ℝ) * ∫ z, |d2 1 0 z| from h]
        linarith only [(hd2_L1 1 0).2])
      (by have := C_mask_d2_pos; positivity)
      (fun x y => by simpa using hs1.2.2.2.1 x y)).1 ((C_mask_d1 / (8 * Λ)) * D) (by have := C_mask_d1_pos; positivity)
      (by rw [← ofReal_integral_eq_lintegral_ofReal (hd1_L1 1).1.abs (Eventually.of_forall fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hd1_L1 1).2)
    have hbi : IntegrableOn (fun x => |d1 1 x| * ‖psiMode_d1 P τ 0 x‖) (box0L L) volume :=
      ((hd1c 1).abs.mul (hreg.2.1 0).norm).continuousOn.integrableOn_compact (box0L_isCompact L)
    have hlin : ENNReal.ofReal (∫ x in box0L L, |d1 1 x| * ‖psiMode_d1 P τ 0 x‖) ≤
        ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 20 : ℝ) * τ ^ 2 * ((C_mask_d1 / (8 * Λ)) * D) +
          3 * C_con ^ 2 * τ * D ^ 2 * C_mask_inf + 2 * C_con * τ * D * ((1 / 2 : ℝ) * C_mask_d2 * D))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact (setLIntegral_le_lintegral _ _).trans hhi
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := C_mask_d1_pos; have := C_mask_inf_pos; have := C_mask_d2_pos; have := C_con_pos; positivity)).mp hlin
    have hcancel : (41 / 20 : ℝ) * τ ^ 2 * ((C_mask_d1 / (8 * Λ)) * D) = (41 / 160 : ℝ) * C_mask_d1 * D := by
      rw [hτ_sq]; field_simp [hΛ0.ne']; ring
    rw [hcancel] at hreal; linarith only [hreal]
  have h1 : ∫ x in box0L L, |d2 0 1 x| ≤ C_mask_d2 * D :=
    (setIntegral_le_integral (hd2_L1 0 1).1.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans (hd2_L1 0 1).2
  have h2 : ∫ x in box0L L, ‖psiMode_d2 P τ 0 1 x‖ ≤ (1 / 40 : ℝ) * C_mode1 * D + C_mode * τ * D ^ 2 := by
    have hle := (setIntegral_le_integral (s := box0L L) hsm.2.1.1 (Eventually.of_forall fun _ => norm_nonneg _)).trans hsm.2.1.2
    have hCD : 0 ≤ C_mode1 * D := mul_nonneg C_mode1_pos.le hD_nn
    have hτle : C_mode1 * τ * D ≤ (1 / 40 : ℝ) * C_mode1 * D := by
      rw [show C_mode1 * τ * D = τ * (C_mode1 * D) by ring]; nlinarith only [hτ_le40, hCD]
    dsimp only [D] at hle hτle ⊢
    linarith only [hle, hτle]
  have h3_0 : (δ / L) * ∫ x in box0L L, |d1 0 x| ≤ (1 / 4 : ℝ) * C_mask_d2 * D := by
    have hb := hs0.2.2.2.2.trans (mul_le_mul_of_nonneg_left (hd2_L1 0 1).2 (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ δ / L)
    have hcalc : δ / L * (1 / 2 * L * (C_mask_d2 * D)) = (δ / 2) * (C_mask_d2 * D) := by field_simp [hL.ne']
    rw [hcalc] at hmul
    have hCD : 0 ≤ C_mask_d2 * D := mul_nonneg C_mask_d2_pos.le hD_nn
    nlinarith only [hmul, hδ1, hCD]
  have h3_1 : (δ / L) * ∫ x in box0L L, |d1 1 x| ≤ (1 / 4 : ℝ) * C_mask_d2 * D := by
    have hb := hs1.2.2.2.2.trans (mul_le_mul_of_nonneg_left (hd2_L1 1 0).2 (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ δ / L)
    have hcalc : δ / L * (1 / 2 * L * (C_mask_d2 * D)) = (δ / 2) * (C_mask_d2 * D) := by field_simp [hL.ne']
    rw [hcalc] at hmul
    have hCD : 0 ≤ C_mask_d2 * D := mul_nonneg C_mask_d2_pos.le hD_nn
    nlinarith only [hmul, hδ1, hCD]
  have h4 : ∀ i : Fin 2, (δ / L) * ∫ x in box0L L, ‖psiMode_d1 P τ i x‖ ≤
      (1 / 80 : ℝ) * C_mode1 * D + C_mode * τ * D ^ 2 := fun i => by
    have hmul := mul_le_mul_of_nonneg_left (hsm.2.2.2.2.2 i).2 (by positivity : (0 : ℝ) ≤ δ / L)
    have hcalc : δ / L * (C_mode1 * L * τ * D + C_mode * D ^ 2) =
        (δ * τ) * (C_mode1 * D) + (δ / L) * (C_mode * D ^ 2) := by field_simp [hL.ne']
    rw [hcalc] at hmul
    have hCD : 0 ≤ C_mode1 * D := mul_nonneg C_mode1_pos.le hD_nn
    have hCD2 : 0 ≤ C_mode * D ^ 2 := mul_nonneg C_mode_pos.le (sq_nonneg D)
    have hδτ : δ * τ ≤ 1 / 80 := by nlinarith only [hδ0, hδ1, hτ0, hτ_le40]
    have ha : (δ * τ) * (C_mode1 * D) ≤ (1 / 80 : ℝ) * C_mode1 * D := by nlinarith only [hδτ, hCD]
    have hb : (δ / L) * (C_mode * D ^ 2) ≤ τ * (C_mode * D ^ 2) := by nlinarith only [hδL_le_τ, hCD2]
    linarith only [hmul, ha, hb]
  have hA1 : ∫ x in box0L L, (|d2 0 1 x| + |d1 0 x| * ‖psiMode_d1 P τ 1 x‖ +
      |d1 1 x| * ‖psiMode_d1 P τ 0 x‖ + ‖psiMode_d2 P τ 0 1 x‖) =
      (∫ x in box0L L, |d2 0 1 x|) + (∫ x in box0L L, |d1 0 x| * ‖psiMode_d1 P τ 1 x‖) +
      (∫ x in box0L L, |d1 1 x| * ‖psiMode_d1 P τ 0 x‖) + (∫ x in box0L L, ‖psiMode_d2 P τ 0 1 x‖) := by
    have i1 : IntegrableOn (fun x => |d2 0 1 x|) (box0L L) volume :=
      (hd2c 0 1).abs.continuousOn.integrableOn_compact (box0L_isCompact L)
    have i2 : IntegrableOn (fun x => |d1 0 x| * ‖psiMode_d1 P τ 1 x‖) (box0L L) volume :=
      ((hd1c 0).abs.mul (hreg.2.1 1).norm).continuousOn.integrableOn_compact (box0L_isCompact L)
    have i3 : IntegrableOn (fun x => |d1 1 x| * ‖psiMode_d1 P τ 0 x‖) (box0L L) volume :=
      ((hd1c 1).abs.mul (hreg.2.1 0).norm).continuousOn.integrableOn_compact (box0L_isCompact L)
    have i4 : IntegrableOn (fun x => ‖psiMode_d2 P τ 0 1 x‖) (box0L L) volume :=
      (hreg.2.2.1 0 1).norm.continuousOn.integrableOn_compact (box0L_isCompact L)
    have i12 : IntegrableOn (fun x => |d2 0 1 x| + |d1 0 x| * ‖psiMode_d1 P τ 1 x‖) (box0L L) volume := i1.add i2
    have i123 : IntegrableOn (fun x => |d2 0 1 x| + |d1 0 x| * ‖psiMode_d1 P τ 1 x‖ +
        |d1 1 x| * ‖psiMode_d1 P τ 0 x‖) (box0L L) volume := i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  have hA2 : ∫ x in box0L L, (|d1 0 x| + ‖psiMode_d1 P τ 0 x‖ + |d1 1 x| + ‖psiMode_d1 P τ 1 x‖) =
      (∫ x in box0L L, |d1 0 x|) + (∫ x in box0L L, ‖psiMode_d1 P τ 0 x‖) +
      (∫ x in box0L L, |d1 1 x|) + (∫ x in box0L L, ‖psiMode_d1 P τ 1 x‖) := by
    have j1 : IntegrableOn (fun x => |d1 0 x|) (box0L L) volume :=
      (hd1c 0).abs.continuousOn.integrableOn_compact (box0L_isCompact L)
    have j2 : IntegrableOn (fun x => ‖psiMode_d1 P τ 0 x‖) (box0L L) volume :=
      (hreg.2.1 0).norm.continuousOn.integrableOn_compact (box0L_isCompact L)
    have j3 : IntegrableOn (fun x => |d1 1 x|) (box0L L) volume :=
      (hd1c 1).abs.continuousOn.integrableOn_compact (box0L_isCompact L)
    have j4 : IntegrableOn (fun x => ‖psiMode_d1 P τ 1 x‖) (box0L L) volume :=
      (hreg.2.1 1).norm.continuousOn.integrableOn_compact (box0L_isCompact L)
    have j12 : IntegrableOn (fun x => |d1 0 x| + ‖psiMode_d1 P τ 0 x‖) (box0L L) volume := j1.add j2
    have j123 : IntegrableOn (fun x => |d1 0 x| + ‖psiMode_d1 P τ 0 x‖ + |d1 1 x|) (box0L L) volume := j12.add j3
    rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2]
  dsimp only [L] at hA1 hA2
  dsimp only at hibp
  rw [hA1, hA2] at hibp
  have hC1 : 0 ≤ C_mask_d1 * D := mul_nonneg C_mask_d1_pos.le hD_nn
  have hCM1 : 0 ≤ C_mode1 * D := mul_nonneg C_mode1_pos.le hD_nn
  linarith only [hibp, h1, hpair01, hpair10, h2, h3_0, h3_1, h4 0, h4 1, hC1, hCM1]

/-- Term 4A of `diagonal_rigidity`: direct Poincaré Taylor split of `(G x - G_avg)(ψ x - ψ_Q)` on
each tile, eliminating all 2D FTC supremum majorants and third derivatives of `G`. -/
private theorem diag_rigidity_term4A {L τ Λ : ℝ}
    (hL : 0 < L) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 32) (hΛ0 : 0 < Λ) (hΛ_hi : Λ ≤ 1 / 1600) (hτ_sq : τ ^ 2 = Λ)
    (P : Packing L)
    {G : (Fin 2 → ℝ) → ℝ} {d1 : Fin 2 → (Fin 2 → ℝ) → ℝ} {d2 : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hGc : Continuous G) (hd1c : ∀ i, Continuous (d1 i)) (hd2c : ∀ i j, Continuous (d2 i j))
    (hGsupp : ∀ x, x ∉ symBox (L + 3 + 1 / (8 * Λ)) → G x = 1)
    (hGd1 : ∀ i x, HasDerivAt (fun s : ℝ => G (x + s • stdBasis2 i)) (d1 i x) 0)
    (hGd2 : ∀ i j x, HasDerivAt (fun s : ℝ => d1 i (x + s • stdBasis2 j)) (d2 i j x) 0)
    (hd1_inf : ∀ i x, |d1 i x| ≤ C_mask_inf)
    (hd1_L1 : ∀ i, Integrable (d1 i) volume ∧ ∫ x, |d1 i x| ≤ (C_mask_d1 / (8 * Λ)) * wastedArea P)
    (hd2_L1 : ∀ i j, Integrable (d2 i j) volume ∧ ∫ x, |d2 i j x| ≤ C_mask_d2 * wastedArea P) :
    let D := wastedArea P
    ∑ q ∈ P.squares, ‖∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) *
        Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      ((4 + (3 / 40 : ℝ) * K1_mol2D) * C_mask_d2 + (2583 / 800 : ℝ) * C_mask_d1) * D +
      (63 / 5 : ℝ) * (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2 := by
  intro D
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  have hτ_le40 : τ ≤ 1 / 40 := by
    calc τ = Real.sqrt Λ := by rw [← hτ_sq, Real.sqrt_sq hτ0.le]
      _ ≤ Real.sqrt ((1 / 40 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hΛ_hi])
      _ = 1 / 40 := Real.sqrt_sq (by norm_num)
  have hΛ'0 : 0 < 4 * Λ := by positivity
  have hΛ'_le_τ : 4 * Λ ≤ τ := by nlinarith only [hτ_sq, hτ_le40, hτ0]
  have hreg := (smoothed_mode_bounds hL hτ0 hτ1 hΛ'0 hΛ'_le_τ P).1
  have hR_pos : 0 < L + 3 + 1 / (8 * Λ) + 1 := by positivity
  have hd1_supp : ∀ i x, x ∉ symBox (L + 3 + 1 / (8 * Λ) + 1) → d1 i x = 0 := fun i =>
    deriv_zero_outside_symBox hGsupp (hGd1 i)
  -- Direct pairings of `|d1 a|` with `‖psiMode_d1 P τ j‖` for all `a, j ∈ Fin 2`
  have hpair_aj : ∀ a j : Fin 2,
      ∫⁻ z : Fin 2 → ℝ, ENNReal.ofReal (|d1 a z| * ‖psiMode_d1 P τ j z‖) ≤
        ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D +
          (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) := fun a j => by
    have hs := slice_sup_and_box_L1 hL hR_pos j (hd1c a) (hd2c a j) (hd1_supp a) (hGd2 a j) (hd2_L1 a j).1
    let supT : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |d2 a j (if j = 0 then vec2 s t else vec2 t s)|
    have hhi := (pair_psiMode_d1_lintegral hL hτ0 hτ1 P j (W := fun x => |d1 a x|)
      (supT := supT) (B_inf := C_mask_inf) (A_sup := (1 / 2 : ℝ) * C_mask_d2 * D)
      (hd1c a).abs.measurable (fun _ => abs_nonneg _) (hd1_inf a) C_mask_inf_pos.le
      hs.1 hs.2.1 (by
        have h := hs.2.2.1
        change (∫ t, supT t) ≤ _
        rw [show (∫ t, supT t) = (1 / 2 : ℝ) * ∫ z, |d2 a j z| from h]
        linarith only [(hd2_L1 a j).2])
      (by have := C_mask_d2_pos; positivity)
      (fun x y => hs.2.2.2.1 x y)).1 ((C_mask_d1 / (8 * Λ)) * D) (by have := C_mask_d1_pos; positivity)
      (by rw [← ofReal_integral_eq_lintegral_ofReal (hd1_L1 a).1.abs (Eventually.of_forall fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hd1_L1 a).2)
    refine hhi.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcancel : (41 / 20 : ℝ) * τ ^ 2 * ((C_mask_d1 / (8 * Λ)) * D) = (41 / 160 : ℝ) * C_mask_d1 * D := by
      rw [hτ_sq]; field_simp [hΛ0.ne']; ring
    rw [hcancel]; linarith
  -- Per-tile bound via `poincare2D_L1_openRegion` + `poincare1_L1_openRegion_complex` + `poincare1_L1_openRegion`
  have hrt2_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith only [this]
  have htile : ∀ q ∈ P.squares,
      ‖∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) *
        Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 + (Real.sqrt 2 / 2) * K1_mol2D * τ) *
        (∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|)) +
      (1 / 2 : ℝ) * ∫ z in q.openRegion, (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) := fun q _ => by
    let G_avg : ℝ := ∫ y in q.openRegion, G y
    let ψ_Q : ℂ := ∫ y in q.openRegion, psiMode P τ y
    let d0_avg : ℝ := ∫ y in q.openRegion, d1 0 y
    let d1_avg : ℝ := ∫ y in q.openRegion, d1 1 y
    let A_Q : (Fin 2 → ℝ) → ℝ := fun x => G_avg + d0_avg * (x 0 - q.center 0) + d1_avg * (x 1 - q.center 1)
    have hAc : Continuous A_Q :=
      (continuous_const.add (continuous_const.mul ((continuous_apply 0).sub continuous_const))).add
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))
    have hi_r : ∀ f : (Fin 2 → ℝ) → ℝ, Continuous f → IntegrableOn f q.openRegion volume := fun f hf =>
      (hf.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
    have hψQ_le1 : ‖ψ_Q‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans (by
        calc ∫ y in q.openRegion, ‖psiMode P τ y‖
            ≤ ∫ _y in q.openRegion, (1 : ℝ) :=
              setIntegral_mono_on (hi_r _ hreg.1.norm)
                (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
                q.openRegion_measurableSet fun y _ => hreg.2.2.2.1 y
          _ = 1 := by rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, smul_eq_mul, one_mul])
    have hψ_diff2 : ∀ x, ‖psiMode P τ x - ψ_Q‖ ≤ 2 := fun x =>
      (norm_sub_le _ _).trans (by linarith only [hreg.2.2.2.1 x, hψQ_le1])
    have hx_le : ∀ x ∈ q.openRegion, |x 0 - q.center 0| ≤ Real.sqrt 2 / 2 ∧ |x 1 - q.center 1| ≤ Real.sqrt 2 / 2 := fun x hx => by
      have hb := q.openRegion_subset_ball hx; unfold normSq2 at hb; simp only [Pi.sub_apply] at hb
      exact ⟨by have hsq : |x 0 - q.center 0| ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
                  rw [sq_abs, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [sq, hrt2_sq]]; nlinarith only [hb, sq_nonneg (x 1 - q.center 1)]
                nlinarith only [hsq, abs_nonneg (x 0 - q.center 0), Real.sqrt_nonneg 2],
             by have hsq : |x 1 - q.center 1| ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
                  rw [sq_abs, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [sq, hrt2_sq]]; nlinarith only [hb, sq_nonneg (x 0 - q.center 0)]
                nlinarith only [hsq, abs_nonneg (x 1 - q.center 1), Real.sqrt_nonneg 2]⟩
    have hnorm_e : ∀ x : Fin 2 → ℝ, ‖Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ = 1 := fun x => by
      rw [show (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * (x 0 + x 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hstep1 : ‖∫ x in q.openRegion, ((G x - G_avg : ℝ) : ℂ) * (psiMode P τ x - ψ_Q) *
          Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * (∫ x in q.openRegion, |G x - A_Q x|) +
        (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ∫ x in q.openRegion, ‖psiMode P τ x - ψ_Q‖ := by
      calc ‖∫ x in q.openRegion, _‖
          ≤ ∫ x in q.openRegion, ‖((G x - G_avg : ℝ) : ℂ) * (psiMode P τ x - ψ_Q) *
              Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
        _ = ∫ x in q.openRegion, |G x - G_avg| * ‖psiMode P τ x - ψ_Q‖ :=
            setIntegral_congr_fun q.openRegion_measurableSet fun x _ => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one]
        _ ≤ ∫ x in q.openRegion, (2 * |G x - A_Q x| +
              (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ‖psiMode P τ x - ψ_Q‖) := by
            refine setIntegral_mono_on (hi_r _ ((hGc.sub continuous_const).abs.mul (hreg.1.sub continuous_const).norm))
              (hi_r _ ((continuous_const.mul (hGc.sub hAc).abs).add (continuous_const.mul (hreg.1.sub continuous_const).norm)))
              q.openRegion_measurableSet fun x hx => ?_
            have hdecomp : G x - G_avg = (G x - A_Q x) + d0_avg * (x 0 - q.center 0) + d1_avg * (x 1 - q.center 1) := by
              dsimp only [A_Q]; ring
            have htri : |G x - G_avg| ≤ |G x - A_Q x| + (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) := by
              rw [hdecomp]
              have t1 := abs_add_le ((G x - A_Q x) + d0_avg * (x 0 - q.center 0)) (d1_avg * (x 1 - q.center 1))
              have t2 := abs_add_le (G x - A_Q x) (d0_avg * (x 0 - q.center 0))
              rw [abs_mul] at t1 t2
              have m0 := mul_le_mul_of_nonneg_left (hx_le x hx).1 (abs_nonneg d0_avg)
              have m1 := mul_le_mul_of_nonneg_left (hx_le x hx).2 (abs_nonneg d1_avg)
              linarith only [t1, t2, m0, m1]
            have hmul := mul_le_mul_of_nonneg_right htri (norm_nonneg (psiMode P τ x - ψ_Q))
            have h2 := mul_le_mul_of_nonneg_left (hψ_diff2 x) (abs_nonneg (G x - A_Q x))
            linarith only [hmul, h2]
        _ = 2 * (∫ x in q.openRegion, |G x - A_Q x|) +
              (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ∫ x in q.openRegion, ‖psiMode P τ x - ψ_Q‖ := by
            rw [integral_add
              (hi_r (fun x => 2 * |G x - A_Q x|) (continuous_const.mul (hGc.sub hAc).abs))
              (hi_r (fun x => (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ‖psiMode P τ x - ψ_Q‖)
                (continuous_const.mul (hreg.1.sub continuous_const).norm)),
              integral_const_mul, integral_const_mul]
    have hpoinc2 := poincare2D_L1_openRegion q hGc (hd1c 0) (hd1c 1)
      (hd2c 0 0) (hd2c 0 1) (hd2c 1 0) (hd2c 1 1)
      (hGd1 0) (hGd1 1) (hGd2 0 0) (hGd2 0 1) (hGd2 1 0) (hGd2 1 1)
    have hpoinc_ψ := poincare1_L1_openRegion_complex q hreg.1 (hreg.2.1 0) (hreg.2.1 1)
      (hreg.2.2.2.2.2.1 0) (hreg.2.2.2.2.2.1 1)
    have hpoinc_d0 := poincare1_L1_openRegion q (hd1c 0) (hd2c 0 0) (hd2c 0 1) (hGd2 0 0) (hGd2 0 1)
    have hpoinc_d1 := poincare1_L1_openRegion q (hd1c 1) (hd2c 1 0) (hd2c 1 1) (hGd2 1 0) (hGd2 1 1)
    have hpart2 : (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ∫ x in q.openRegion, ‖psiMode P τ x - ψ_Q‖ ≤
        (Real.sqrt 2 / 2) * K1_mol2D * τ *
          (∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|)) +
        (1 / 2 : ℝ) * ∫ z in q.openRegion, (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) := by
      have h1 : (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) * ∫ x in q.openRegion, ‖psiMode P τ x - ψ_Q‖ ≤
          (1 / 2 : ℝ) * ((|d0_avg| + |d1_avg|) * ∫ z in q.openRegion, (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) := by
        have hm := mul_le_mul_of_nonneg_left hpoinc_ψ (mul_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2) (add_nonneg (abs_nonneg d0_avg) (abs_nonneg d1_avg)))
        have heq : (Real.sqrt 2 / 2) * (|d0_avg| + |d1_avg|) *
            ((Real.sqrt 2 / 2) * ∫ z in q.openRegion, (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) =
            (1 / 2 : ℝ) * ((|d0_avg| + |d1_avg|) * ∫ z in q.openRegion, (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) := by
          calc _ = ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) * ((|d0_avg| + |d1_avg|) *
                ∫ z in q.openRegion, (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) := by ring
            _ = _ := by rw [hrt2_sq]
        dsimp only [ψ_Q]; linarith only [hm, heq]
      have h2 : (|d0_avg| + |d1_avg|) * ∫ z in q.openRegion, (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) ≤
          (∫ z in q.openRegion, (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) +
          (2 * K1_mol2D * τ) * ((∫ z in q.openRegion, |d1 0 z - d0_avg|) + ∫ z in q.openRegion, |d1 1 z - d1_avg|) := by
        rw [← integral_const_mul]
        have hiL : IntegrableOn (fun z => (|d0_avg| + |d1_avg|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) q.openRegion volume :=
          hi_r _ (continuous_const.mul ((hreg.2.1 0).norm.add (hreg.2.1 1).norm))
        have hiR1 : IntegrableOn (fun z => (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) q.openRegion volume :=
          hi_r _ (((hd1c 0).abs.add (hd1c 1).abs).mul ((hreg.2.1 0).norm.add (hreg.2.1 1).norm))
        have hiR2 : IntegrableOn (fun z => (2 * K1_mol2D * τ) * |d1 0 z - d0_avg|) q.openRegion volume :=
          hi_r _ (continuous_const.mul ((hd1c 0).sub continuous_const).abs)
        have hiR3 : IntegrableOn (fun z => (2 * K1_mol2D * τ) * |d1 1 z - d1_avg|) q.openRegion volume :=
          hi_r _ (continuous_const.mul ((hd1c 1).sub continuous_const).abs)
        have hiR12 : IntegrableOn (fun z => (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) +
            (2 * K1_mol2D * τ) * |d1 0 z - d0_avg|) q.openRegion volume := hiR1.add hiR2
        calc ∫ z in q.openRegion, (|d0_avg| + |d1_avg|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)
            ≤ ∫ z in q.openRegion, ((|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) +
                (2 * K1_mol2D * τ) * |d1 0 z - d0_avg| + (2 * K1_mol2D * τ) * |d1 1 z - d1_avg|) := by
              refine setIntegral_mono_on hiL (hiR12.add hiR3) q.openRegion_measurableSet fun z _ => ?_
              have h0 : |d0_avg| ≤ |d1 0 z| + |d1 0 z - d0_avg| := by
                have h := abs_sub (d1 0 z) (d1 0 z - d0_avg); rw [sub_sub_cancel] at h; exact h
              have h1' : |d1_avg| ≤ |d1 1 z| + |d1 1 z - d1_avg| := by
                have h := abs_sub (d1 1 z) (d1 1 z - d1_avg); rw [sub_sub_cancel] at h; exact h
              have hψ_bd : ‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖ ≤ 2 * K1_mol2D * τ := by
                linarith only [hreg.2.2.2.2.1 0 z, hreg.2.2.2.2.1 1 z]
              have hmul1 := mul_le_mul_of_nonneg_right (add_le_add h0 h1') (by positivity : 0 ≤ ‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)
              have hmul2 := mul_le_mul_of_nonneg_left hψ_bd (add_nonneg (abs_nonneg (d1 0 z - d0_avg)) (abs_nonneg (d1 1 z - d1_avg)))
              linarith only [hmul1, hmul2]
          _ = (∫ z in q.openRegion, (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)) +
              (2 * K1_mol2D * τ) * ((∫ z in q.openRegion, |d1 0 z - d0_avg|) + ∫ z in q.openRegion, |d1 1 z - d1_avg|) := by
              rw [integral_add hiR12 hiR3, integral_add hiR1 hiR2, integral_const_mul, integral_const_mul]; ring
      have hadd_H : (∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z|)) +
          (∫ z in q.openRegion, (|d2 1 0 z| + |d2 1 1 z|)) =
          ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) := by
        rw [← integral_add (hi_r (fun z => |d2 0 0 z| + |d2 0 1 z|) ((hd2c 0 0).abs.add (hd2c 0 1).abs))
          (hi_r (fun z => |d2 1 0 z| + |d2 1 1 z|) ((hd2c 1 0).abs.add (hd2c 1 1).abs))]
        exact setIntegral_congr_fun q.openRegion_measurableSet fun z _ => by ring
      have h3 : (∫ z in q.openRegion, |d1 0 z - d0_avg|) + (∫ z in q.openRegion, |d1 1 z - d1_avg|) ≤
          (Real.sqrt 2 / 2) * ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) := by
        rw [← hadd_H]; dsimp only [d0_avg, d1_avg]; linarith only [hpoinc_d0, hpoinc_d1]
      have hK1_nn : 0 ≤ K1_mol2D * τ := by unfold K1_mol2D; positivity
      have hm3 := mul_le_mul_of_nonneg_left h3 hK1_nn
      linarith only [h1, h2, hm3]
    linarith only [hstep1, hpoinc2, hpart2]
  -- Sum `htile` over `q ∈ P.squares`
  have hsum_d2 : ∑ q ∈ P.squares, ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) ≤
      4 * C_mask_d2 * D := by
    have hi00 : Integrable (fun z => |d2 0 0 z|) volume := (hd2_L1 0 0).1.abs
    have hi01 : Integrable (fun z => |d2 0 1 z|) volume := (hd2_L1 0 1).1.abs
    have hi10 : Integrable (fun z => |d2 1 0 z|) volume := (hd2_L1 1 0).1.abs
    have hi11 : Integrable (fun z => |d2 1 1 z|) volume := (hd2_L1 1 1).1.abs
    have hi00_01 : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z|) volume := hi00.add hi01
    have hi00_10 : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z|) volume := hi00_01.add hi10
    have hH_int : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) volume := hi00_10.add hi11
    rw [← integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint (fun _ _ => hH_int.integrableOn)]
    calc ∫ z in ⋃ q ∈ P.squares, q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|)
        ≤ ∫ z, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) :=
          setIntegral_le_integral hH_int (Eventually.of_forall fun _ => by positivity)
      _ = (∫ z, |d2 0 0 z|) + (∫ z, |d2 0 1 z|) + (∫ z, |d2 1 0 z|) + (∫ z, |d2 1 1 z|) := by
          rw [integral_add hi00_10 hi11, integral_add hi00_01 hi10, integral_add hi00 hi01]
      _ ≤ 4 * C_mask_d2 * D := by linarith only [(hd2_L1 0 0).2, (hd2_L1 0 1).2, (hd2_L1 1 0).2, (hd2_L1 1 1).2]
  have hsum_dir : (1 / 2 : ℝ) * ∑ q ∈ P.squares, ∫ z in q.openRegion,
        (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖) ≤
      (2583 / 800 : ℝ) * C_mask_d1 * D +
      (63 / 5 : ℝ) * (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2 := by
    let F : (Fin 2 → ℝ) → ℝ := fun z => (|d1 0 z| + |d1 1 z|) * (‖psiMode_d1 P τ 0 z‖ + ‖psiMode_d1 P τ 1 z‖)
    have hFc : Continuous F := ((hd1c 0).abs.add (hd1c 1).abs).mul ((hreg.2.1 0).norm.add (hreg.2.1 1).norm)
    have hFnn : ∀ z, 0 ≤ F z := fun z => by dsimp only [F]; positivity
    have hF_lin : ∫⁻ z : Fin 2 → ℝ, ENNReal.ofReal (F z) ≤
        ENNReal.ofReal ((126 / 5 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D +
          (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) := by
      have hsp : ∀ z, ENNReal.ofReal (F z) =
          ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 0 z‖) + ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 1 z‖) +
          ENNReal.ofReal (|d1 1 z| * ‖psiMode_d1 P τ 0 z‖) + ENNReal.ofReal (|d1 1 z| * ‖psiMode_d1 P τ 1 z‖) := fun z => by
        have hF_eq : F z = |d1 0 z| * ‖psiMode_d1 P τ 0 z‖ + |d1 0 z| * ‖psiMode_d1 P τ 1 z‖ +
            |d1 1 z| * ‖psiMode_d1 P τ 0 z‖ + |d1 1 z| * ‖psiMode_d1 P τ 1 z‖ := by dsimp only [F]; ring
        rw [hF_eq,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      simp_rw [hsp]
      have hm : ∀ a j : Fin 2, Measurable (fun z => ENNReal.ofReal (|d1 a z| * ‖psiMode_d1 P τ j z‖)) := fun a j =>
        ENNReal.measurable_ofReal.comp ((hd1c a).abs.measurable.mul (hreg.2.1 j).norm.measurable)
      have hm00_01 : Measurable (fun z => ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 0 z‖) +
          ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 1 z‖)) := (hm 0 0).add (hm 0 1)
      have hm00_10 : Measurable (fun z => ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 0 z‖) +
          ENNReal.ofReal (|d1 0 z| * ‖psiMode_d1 P τ 1 z‖) + ENNReal.ofReal (|d1 1 z| * ‖psiMode_d1 P τ 0 z‖)) :=
        hm00_01.add (hm 1 0)
      rw [lintegral_add_left hm00_10, lintegral_add_left hm00_01, lintegral_add_left (hm 0 0)]
      have hB_nn : 0 ≤ (63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D +
          (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2) := by
        have := C_mask_d1_pos; have := C_con_pos; have := C_mask_inf_pos; have := C_mask_d2_pos; positivity
      calc _ ≤ ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) +
              ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) +
              ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) +
              ENNReal.ofReal ((63 / 10 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D + (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) :=
            add_le_add (add_le_add (add_le_add (hpair_aj 0 0) (hpair_aj 0 1)) (hpair_aj 1 0)) (hpair_aj 1 1)
        _ = ENNReal.ofReal ((126 / 5 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D +
              (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) := by
            rw [← ENNReal.ofReal_add hB_nn hB_nn, ← ENNReal.ofReal_add (by positivity) hB_nn,
              ← ENNReal.ofReal_add (by positivity) hB_nn]; congr 1; ring
    have he : ENNReal.ofReal (∑ q ∈ P.squares, ∫ z in q.openRegion, F z) ≤
        ENNReal.ofReal ((126 / 5 : ℝ) * ((41 / 160 : ℝ) * C_mask_d1 * D +
          (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun q _ => setIntegral_nonneg q.openRegion_measurableSet fun z _ => hFnn z]
      calc ∑ q ∈ P.squares, ENNReal.ofReal (∫ z in q.openRegion, F z)
          ≤ ∑ q ∈ P.squares, ∫⁻ z in q.openRegion, ENNReal.ofReal (F z) :=
            Finset.sum_le_sum fun q _ => ofReal_integral_le_lintegral_ofReal' hFnn
        _ = ∫⁻ z in ⋃ q ∈ P.squares, q.openRegion, ENNReal.ofReal (F z) :=
            (lintegral_biUnion_finset P.pairwiseDisjoint (fun _ _ => UnitSquare.openRegion_measurableSet _) (fun z => ENNReal.ofReal (F z))).symm
        _ ≤ ∫⁻ z, ENNReal.ofReal (F z) := setLIntegral_le_lintegral _ _
        _ ≤ _ := hF_lin
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by have := C_mask_d1_pos; have := C_con_pos; have := C_mask_inf_pos; have := C_mask_d2_pos; positivity)).mp he
    linarith only [hreal]
  have hsum := Finset.sum_le_sum htile
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  have hcoef_le : (1 + (Real.sqrt 2 / 2) * K1_mol2D * τ) * (4 * C_mask_d2 * D) ≤
      (4 + (3 / 40 : ℝ) * K1_mol2D) * C_mask_d2 * D := by
    have hK1_nn : 0 ≤ K1_mol2D := by unfold K1_mol2D; positivity
    have hCD2_nn : 0 ≤ C_mask_d2 * D := mul_nonneg C_mask_d2_pos.le hD_nn
    have h1 : (Real.sqrt 2 / 2) * τ ≤ 3 / 160 := by nlinarith only [hrt2_le, hτ_le40, hτ0, Real.sqrt_nonneg 2]
    have h2 : 4 * (1 + (Real.sqrt 2 / 2) * K1_mol2D * τ) ≤ 4 + (3 / 40 : ℝ) * K1_mol2D := by nlinarith only [h1, hK1_nn]
    nlinarith only [h2, hCD2_nn]
  have hmul_d2 := mul_le_mul_of_nonneg_left hsum_d2 (by unfold K1_mol2D; positivity : 0 ≤ 1 + (Real.sqrt 2 / 2) * K1_mol2D * τ)
  linarith only [hsum, hmul_d2, hcoef_le, hsum_dir]

/-- Term 4B of `diagonal_rigidity`: 2D FTC rectangle decomposition of `psiMode x - psiMode y`
with tile average `G_avg` factored outside, using `overlap_cap_squareBox_threeQuarters (≤ 9)`
and 3-shift slice majorants for `sTilde`. -/
private theorem diag_rigidity_term4B {L τ Λ : ℝ}
    (hL : 0 < L) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 32) (hΛ0 : 0 < Λ) (hΛ_hi : Λ ≤ 1 / 1600) (hτ_sq : τ ^ 2 = Λ)
    (P : Packing L)
    {G : (Fin 2 → ℝ) → ℝ}
    (hGc : Continuous G)
    (hGr : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hI4 : ∑ q ∈ P.squares.filter (fun q => 2 * (8 * Λ) < sinTilt q.angle),
      sinTilt q.angle * ∫ x in q.openRegion, G x ≤ (C_mask_tail / (8 * Λ)) * wastedArea P) :
    let D := wastedArea P
    ∑ q ∈ P.squares, ‖((∫ y in q.openRegion, G y : ℝ) : ℂ) *
        ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) *
        Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      ((9 / 40 : ℝ) * C_mode1 + 44 * C_mask_tail) * D +
      (9 * C_mode + 138 * C_sob + 8168 * C_con ^ 2) * τ * D ^ 2 := by
  intro D
  classical
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  have hτ_le40 : τ ≤ 1 / 40 := by
    calc τ = Real.sqrt Λ := by rw [← hτ_sq, Real.sqrt_sq hτ0.le]
      _ ≤ Real.sqrt ((1 / 40 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hΛ_hi])
      _ = 1 / 40 := Real.sqrt_sq (by norm_num)
  have hΛ'0 : 0 < 4 * Λ := by positivity
  have hΛ'_le_τ : 4 * Λ ≤ τ := by nlinarith only [hτ_sq, hτ_le40, hτ0]
  have hsm := smoothed_mode_bounds hL hτ0 hτ1 hΛ'0 hΛ'_le_τ P
  have hreg := hsm.1
  have hsT := sTilde_props hL P
  have hvec_c : Continuous (fun q : ℝ × ℝ => vec2 q.1 q.2) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
  -- 1D slice supremum majorants for `sTilde`
  have hsT_supp : ∀ x, x ∉ symBox (L + 2) → sTilde P x = 0 := fun x hx =>
    hsT.2.2.2.1 x (by
      simp only [symBox, Set.mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with h | h
      · exact le_trans h.le (le_max_left _ _)
      · exact le_trans h.le (le_max_right _ _))
  have hsT_supY := slice_sup_and_box_L1 hL (by linarith : 0 < L + 2) 0 hsT.1 (hsT.2.1 0) hsT_supp (hsT.2.2.2.2.2.1 0) (hsT.2.2.2.2.2.2.1 0).1
  have hsT_supX := slice_sup_and_box_L1 hL (by linarith : 0 < L + 2) 1 hsT.1 (hsT.2.1 1) hsT_supp (hsT.2.2.2.2.2.1 1) (hsT.2.2.2.2.2.2.1 1).1
  -- 2D FTC rectangle decomposition of `psiMode x - psiMode y`
  have hshift_c : ∀ (f df : (Fin 2 → ℝ) → ℂ) (a : Fin 2),
      (∀ p, HasDerivAt (fun s : ℝ => f (p + s • stdBasis2 a)) (df p) 0) →
      ∀ (p : Fin 2 → ℝ) (t : ℝ), HasDerivAt (fun s : ℝ => f (if a = 0 then vec2 s (p 1) else vec2 (p 0) s))
        (df (if a = 0 then vec2 t (p 1) else vec2 (p 0) t)) t := fun f df a hd p t => by
    let q0 : Fin 2 → ℝ := if a = 0 then vec2 t (p 1) else vec2 (p 0) t
    have h0 : HasDerivAt (fun s : ℝ => f (q0 + s • stdBasis2 a)) (df q0) (t - t) := by simpa only [sub_self] using hd q0
    have hg : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id' t).sub_const t
    have hc := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h0 hg
    change HasDerivAt (fun s : ℝ => f (q0 + (s - t) • stdBasis2 a)) _ t at hc
    have hfn : (fun s : ℝ => f (q0 + (s - t) • stdBasis2 a)) =
        fun s => f (if a = 0 then vec2 s (p 1) else vec2 (p 0) s) := funext fun s => by
      congr 1; fin_cases a <;> ext i <;> fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue, q0, vec2, stdBasis2]
    rw [hfn] at hc; exact hc.congr_deriv (one_smul ℝ (df q0))
  have hrect_psi : ∀ x y : Fin 2 → ℝ,
      psiMode P τ x - psiMode P τ y =
      (psiMode P τ (vec2 (x 0) (y 1)) - psiMode P τ y) +
      (psiMode P τ (vec2 (y 0) (x 1)) - psiMode P τ y) +
      ∫ u in (y 0)..(x 0), ∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v) := fun x y => by
    have hinner : ∀ u : ℝ, ∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v) =
        psiMode_d1 P τ 0 (vec2 u (x 1)) - psiMode_d1 P τ 0 (vec2 u (y 1)) := fun u => by
      have hc_v : Continuous (fun v : ℝ => psiMode_d2 P τ 0 1 (vec2 u v)) :=
        (hreg.2.2.1 0 1).comp (hvec_c.comp (continuous_const.prodMk continuous_id))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 1) (b := x 1)
        (f := fun v => psiMode_d1 P τ 0 (vec2 u v)) (f' := fun v => psiMode_d2 P τ 0 1 (vec2 u v))
        (fun v _ => by simpa using hshift_c (psiMode_d1 P τ 0) (psiMode_d2 P τ 0 1) 1 (hreg.2.2.2.2.2.2 0 1) (vec2 u 0) v)
        (hc_v.intervalIntegrable _ _)
    simp_rw [hinner]
    have hc1 : Continuous (fun u => psiMode_d1 P τ 0 (vec2 u (x 1))) := (hreg.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const))
    have hc2 : Continuous (fun u => psiMode_d1 P τ 0 (vec2 u (y 1))) := (hreg.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hf1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 0) (b := x 0)
      (f := fun u => psiMode P τ (vec2 u (x 1))) (f' := fun u => psiMode_d1 P τ 0 (vec2 u (x 1)))
      (fun u _ => by simpa using hshift_c (psiMode P τ) (psiMode_d1 P τ 0) 0 (hreg.2.2.2.2.2.1 0) (vec2 0 (x 1)) u)
      (hc1.intervalIntegrable _ _)
    have hf2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 0) (b := x 0)
      (f := fun u => psiMode P τ (vec2 u (y 1))) (f' := fun u => psiMode_d1 P τ 0 (vec2 u (y 1)))
      (fun u _ => by simpa using hshift_c (psiMode P τ) (psiMode_d1 P τ 0) 0 (hreg.2.2.2.2.2.1 0) (vec2 0 (y 1)) u)
      (hc2.intervalIntegrable _ _)
    have hx_eq : vec2 (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl
    have hy_eq : vec2 (y 0) (y 1) = y := by ext i; fin_cases i <;> rfl
    rw [hf1, hf2, hx_eq, hy_eq]; ring
  let G_avg : UnitSquare → ℝ := fun q => ∫ y in q.openRegion, G y
  have hGavg_r : ∀ q, 0 ≤ G_avg q ∧ G_avg q ≤ 1 := fun q =>
    ⟨setIntegral_nonneg q.openRegion_measurableSet fun _ _ => (hGr _).1,
     by calc ∫ y in q.openRegion, G y ≤ ∫ _y in q.openRegion, (1 : ℝ) :=
              setIntegral_mono_on ((hGc.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion)
                (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
                q.openRegion_measurableSet fun _ _ => (hGr _).2
          _ = 1 := by rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul]⟩
  -- Per-tile Term 4B bound on `B34 q := squareBox q.center (3/4)`
  have htile_4B : ∀ q ∈ P.squares,
      ‖((G_avg q : ℝ) : ℂ) * ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) *
          Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      (∫ z in squareBox q.center (3 / 4), ‖psiMode_d2 P τ 0 1 z‖) +
      (6 * sinTilt q.angle * G_avg q * ∫ z in squareBox q.center (3 / 4), ‖psiMode_d1 P τ 0 z‖) +
      (6 * sinTilt q.angle * G_avg q * ∫ z in squareBox q.center (3 / 4), ‖psiMode_d1 P τ 1 z‖) := by
    intro q _
    let B34 := squareBox q.center (3 / 4)
    have hQ_sub : q.openRegion ⊆ B34 := openRegion_subset_squareBox_threeQuarters q
    let e : (Fin 2 → ℝ) → ℂ := fun x => Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)
    have hec : Continuous e := Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 0).add (continuous_apply 1)))).mul continuous_const)
    have hen : ∀ x, ‖e x‖ = 1 := fun x => by
      dsimp only [e]
      rw [show (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * (x 0 + x 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hdiff_eq : ∀ x, psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y =
        ∫ y in q.openRegion, (psiMode P τ x - psiMode P τ y) := fun x => by
      rw [integral_sub (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
        ((hreg.1.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion),
        setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul]
    have hprod_xy : Integrable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (psiMode P τ p.1 - psiMode P τ p.2) * e p.1)
        ((volume.restrict q.openRegion).prod (volume.restrict q.openRegion)) := by
      rw [Measure.prod_restrict]
      have hcont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (psiMode P τ p.1 - psiMode P τ p.2) * e p.1) :=
        ((hreg.1.comp continuous_fst).sub (hreg.1.comp continuous_snd)).mul (hec.comp continuous_fst)
      exact (hcont.continuousOn.integrableOn_compact (q.closedRegion_isCompact.prod q.closedRegion_isCompact)).mono_set
        (Set.prod_mono q.openRegion_subset_closedRegion q.openRegion_subset_closedRegion)
    have hswap : ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x =
        ∫ y in q.openRegion, ∫ x in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x := by
      simp_rw [hdiff_eq]
      have h1 : (fun x => (∫ y in q.openRegion, (psiMode P τ x - psiMode P τ y)) * e x) =
          fun x => ∫ y in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x := funext fun x => (integral_mul_const _ _).symm
      rw [h1, integral_integral_swap hprod_xy]
    rw [hswap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hGavg_r q).1]
    have hinner_bd : ∀ y ∈ q.openRegion, ‖∫ x in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x‖ ≤
        (∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖) +
        (4 * sinTilt q.angle * ∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖) +
        (4 * sinTilt q.angle * ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖) := fun y hy => by
      have hyb := hQ_sub hy
      let f0 : (Fin 2 → ℝ) → ℂ := fun x => (psiMode P τ (vec2 (x 0) (y 1)) - psiMode P τ y) * e x
      let f1 : (Fin 2 → ℝ) → ℂ := fun x => (psiMode P τ (vec2 (y 0) (x 1)) - psiMode P τ y) * e x
      let fM : (Fin 2 → ℝ) → ℂ := fun x => (∫ u in (y 0)..(x 0), ∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)) * e x
      have hsp_x : ∀ x, (psiMode P τ x - psiMode P τ y) * e x = f0 x + f1 x + fM x := fun x => by
        dsimp only [f0, f1, fM]; rw [hrect_psi x y]; ring
      have hc0 : Continuous (fun x : Fin 2 → ℝ => psiMode P τ (vec2 (x 0) (y 1))) :=
        hreg.1.comp (continuous_pi fun i => by fin_cases i; exact continuous_apply 0; exact continuous_const)
      have hc1 : Continuous (fun x : Fin 2 → ℝ => psiMode P τ (vec2 (y 0) (x 1))) :=
        hreg.1.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_apply 1)
      have hf0_i : IntegrableOn f0 q.openRegion volume :=
        (((hc0.sub continuous_const).mul hec).continuousOn.integrableOn_compact
          q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
      have hf1_i : IntegrableOn f1 q.openRegion volume :=
        (((hc1.sub continuous_const).mul hec).continuousOn.integrableOn_compact
          q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
      have htot_i : IntegrableOn (fun x => (psiMode P τ x - psiMode P τ y) * e x) q.openRegion volume :=
        (((hreg.1.sub continuous_const).mul hec).continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
      have hf01_i : IntegrableOn (fun x => f0 x + f1 x) q.openRegion volume := hf0_i.add hf1_i
      have hfM_i : IntegrableOn fM q.openRegion volume := by
        have hrew : fM = fun x => (psiMode P τ x - psiMode P τ y) * e x - (f0 x + f1 x) := funext fun x => by
          have := hsp_x x; linear_combination -this
        rw [hrew]; exact htot_i.sub hf01_i
      rw [setIntegral_congr_fun q.openRegion_measurableSet fun x _ => hsp_x x,
        integral_add hf01_i hfM_i, integral_add hf0_i hf1_i]
      have hM_bd : ‖∫ x in q.openRegion, fM x‖ ≤ ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖ := by
        have hptM : ∀ x ∈ q.openRegion, ‖fM x‖ ≤ ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖ := fun x hx => by
          dsimp only [fM]; rw [norm_mul, hen, mul_one]
          have hxb := hQ_sub hx
          have hsub0 : Set.uIcc (y 0) (x 0) ⊆ Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4) := fun u hu => by
            rcases abs_le.mp hyb.1 with ⟨a1, a2⟩; rcases abs_le.mp hxb.1 with ⟨b1, b2⟩
            rcases le_total (y 0) (x 0) with h | h <;> [rw [Set.uIcc_of_le h] at hu; rw [Set.uIcc_of_ge h] at hu] <;>
              exact ⟨by linarith [hu.1, a1, b1], by linarith [hu.2, a2, b2]⟩
          have hsub1 : Set.uIcc (y 1) (x 1) ⊆ Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4) := fun v hv => by
            rcases abs_le.mp hyb.2 with ⟨a1, a2⟩; rcases abs_le.mp hxb.2 with ⟨b1, b2⟩
            rcases le_total (y 1) (x 1) with h | h <;> [rw [Set.uIcc_of_le h] at hv; rw [Set.uIcc_of_ge h] at hv] <;>
              exact ⟨by linarith [hv.1, a1, b1], by linarith [hv.2, a2, b2]⟩
          have hbd_in : ∀ u : ℝ, ‖∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)‖ ≤
              ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d2 P τ 0 1 (vec2 u v)‖ := fun u => by
            have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume) (f := fun v => psiMode_d2 P τ 0 1 (vec2 u v)) (a := y 1) (b := x 1)
            have hi : IntegrableOn (fun v : ℝ => ‖psiMode_d2 P τ 0 1 (vec2 u v)‖)
                (Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4)) volume :=
              ((hreg.2.2.1 0 1).comp (hvec_c.comp (continuous_const.prodMk continuous_id))).norm.integrableOn_Icc
            exact h1.trans (setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
              (Eventually.of_forall fun v hv => hsub1 (Set.uIoc_subset_uIcc hv)))
          have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume) (f := fun u => ∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)) (a := y 0) (b := x 0)
          have hprod01 : Integrable (fun p : ℝ × ℝ => ‖psiMode_d2 P τ 0 1 (vec2 p.1 p.2)‖)
              ((volume.restrict (Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4))).prod (volume.restrict (Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4)))) := by
            rw [Measure.prod_restrict]; exact ((hreg.2.2.1 0 1).comp hvec_c).norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          have h2 : ∫ u in Set.uIoc (y 0) (x 0), ‖∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)‖ ≤
              ∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d2 P τ 0 1 (vec2 u v)‖ := by
            have hiu : IntegrableOn (fun u => ‖∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)‖) (Set.uIoc (y 0) (x 0)) volume := by
              have hc_in : Continuous (fun u => psiMode_d1 P τ 0 (vec2 u (x 1)) - psiMode_d1 P τ 0 (vec2 u (y 1))) :=
                ((hreg.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const))).sub
                  ((hreg.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const)))
              have heq_in : (fun u => ‖∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)‖) =
                  fun u => ‖psiMode_d1 P τ 0 (vec2 u (x 1)) - psiMode_d1 P τ 0 (vec2 u (y 1))‖ := funext fun u => by
                have hcv : Continuous (fun v : ℝ => psiMode_d2 P τ 0 1 (vec2 u v)) :=
                  (hreg.2.2.1 0 1).comp (hvec_c.comp (continuous_const.prodMk continuous_id))
                congr 1; exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 1) (b := x 1)
                  (f := fun v => psiMode_d1 P τ 0 (vec2 u v)) (f' := fun v => psiMode_d2 P τ 0 1 (vec2 u v))
                  (fun v _ => by simpa using hshift_c (psiMode_d1 P τ 0) (psiMode_d2 P τ 0 1) 1 (hreg.2.2.2.2.2.2 0 1) (vec2 u 0) v)
                  (hcv.intervalIntegrable _ _)
              rw [heq_in]; exact (hc_in.norm.continuousOn.integrableOn_compact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
            calc ∫ u in Set.uIoc (y 0) (x 0), ‖∫ v in (y 1)..(x 1), psiMode_d2 P τ 0 1 (vec2 u v)‖
                ≤ ∫ u in Set.uIoc (y 0) (x 0), ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d2 P τ 0 1 (vec2 u v)‖ :=
                  setIntegral_mono_on hiu (IntegrableOn.mono_set hprod01.integral_prod_left fun u hu => hsub0 (Set.uIoc_subset_uIcc hu)) measurableSet_uIoc fun u _ => hbd_in u
              _ ≤ ∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d2 P τ 0 1 (vec2 u v)‖ :=
                  setIntegral_mono_set hprod01.integral_prod_left (Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
                    (Eventually.of_forall fun u hu => hsub0 (Set.uIoc_subset_uIcc hu))
          have h3 : (∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d2 P τ 0 1 (vec2 u v)‖) =
              ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖ := by
            rw [← integral_prod _ hprod01, Measure.prod_restrict, ← Measure.volume_eq_prod]
            have hpre1 : fin2EquivProd ⁻¹' (Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4) ×ˢ Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4)) = B34 := by
              ext z; simp only [Set.mem_preimage, Set.mem_prod, B34, squareBox_eq_univ_pi, Set.mem_univ_pi, fin2EquivProd]
              exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
            rw [← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
              (fun p : ℝ × ℝ => ‖psiMode_d2 P τ 0 1 (vec2 p.1 p.2)‖) _, hpre1]
            refine setIntegral_congr_fun (squareBox_measurableSet _ _) fun z _ => by rw [vec2_fin2EquivProd]
          exact h1.trans (h2.trans_eq h3)
        calc ‖∫ x in q.openRegion, fM x‖ ≤ ∫ x in q.openRegion, ‖fM x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _x in q.openRegion, ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖ :=
              setIntegral_mono_on hfM_i.norm (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
                q.openRegion_measurableSet hptM
          _ = ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖ := by
              rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul]
      have h0_bd : ‖∫ x in q.openRegion, f0 x‖ ≤
          4 * sinTilt q.angle * ∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖ := by
        have hosc := (openRegion_osc_slice_le q).2
        have hprod0 : Integrable (fun p : ℝ × ℝ => q.openRegion.indicator f0 (vec2 p.1 p.2)) volume := by
          have h := fin2EquivProd_measurePreserving.symm.integrable_comp_of_integrable (hf0_i.integrable_indicator q.openRegion_measurableSet)
          refine h.congr (Eventually.of_forall fun p => ?_)
          have heq : fin2EquivProd.symm p = vec2 p.1 p.2 := by ext i; fin_cases i <;> rfl
          rw [Function.comp_apply, heq]
        have hrew : ∫ x in q.openRegion, f0 x =
            ∫ x0 : ℝ, (psiMode P τ (vec2 x0 (y 1)) - psiMode P τ y) * Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I) *
              ∫ x1 in vertSlice q x0, Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I) := by
          rw [← integral_indicator q.openRegion_measurableSet]
          have heq1 : ∫ x : Fin 2 → ℝ, q.openRegion.indicator f0 (vec2 (fin2EquivProd x).1 (fin2EquivProd x).2) =
              ∫ x : Fin 2 → ℝ, q.openRegion.indicator f0 x :=
            integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
          rw [← heq1, fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => q.openRegion.indicator f0 (vec2 p.1 p.2)),
            Measure.volume_eq_prod, integral_prod _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hprod0)]
          refine integral_congr_ae (Eventually.of_forall fun x0 => ?_)
          dsimp only
          rw [← integral_const_mul, ← integral_indicator ((openRegion_slice_props q).2.2.2.2.1 x0)]
          congr 1; funext x1
          by_cases hm : vec2 x0 x1 ∈ q.openRegion
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show x1 ∈ vertSlice q x0 from hm)]
            dsimp only [f0, e]
            rw [vec2_zero, vec2_one, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
            congr 2; push_cast; ring
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show x1 ∉ vertSlice q x0 from hm)]
        rw [hrew]
        have hdiff_le : ∀ x0 : ℝ, vertSlice q x0 ≠ ∅ →
            ‖psiMode P τ (vec2 x0 (y 1)) - psiMode P τ y‖ ≤
              ∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖ := fun x0 hne => by
          rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x1, hx1⟩
          have hx0 : |x0 - q.center 0| ≤ 3 / 4 := (hQ_sub hx1).1
          have hy_eq : vec2 (y 0) (y 1) = y := by ext i; fin_cases i <;> rfl
          have hcu : Continuous (fun u : ℝ => psiMode_d1 P τ 0 (vec2 u (y 1))) :=
            (hreg.2.1 0).comp (hvec_c.comp (continuous_id.prodMk continuous_const))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 0) (b := x0)
            (f := fun u => psiMode P τ (vec2 u (y 1))) (f' := fun u => psiMode_d1 P τ 0 (vec2 u (y 1)))
            (fun u _ => by simpa using hshift_c (psiMode P τ) (psiMode_d1 P τ 0) 0 (hreg.2.2.2.2.2.1 0) (vec2 0 (y 1)) u)
            (hcu.intervalIntegrable _ _)
          rw [hy_eq] at hftc; rw [← hftc]
          have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume) (f := fun u => psiMode_d1 P τ 0 (vec2 u (y 1))) (a := y 0) (b := x0)
          have hsub : Set.uIoc (y 0) x0 ⊆ Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4) := fun u hu => by
            have hu' := Set.uIoc_subset_uIcc hu
            rcases abs_le.mp hyb.1 with ⟨a1, a2⟩; rcases abs_le.mp hx0 with ⟨b1, b2⟩
            rcases le_total (y 0) x0 with h | h <;> [rw [Set.uIcc_of_le h] at hu'; rw [Set.uIcc_of_ge h] at hu'] <;>
              exact ⟨by linarith [hu'.1, a1, b1], by linarith [hu'.2, a2, b2]⟩
          exact h1.trans (setIntegral_mono_set hcu.norm.integrableOn_Icc
            (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub))
        have hcexp_n : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)‖ = 1 := fun t => by
          rw [show (2 * Real.pi * (t : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hi_out : Integrable (fun x0 : ℝ => ‖(psiMode P τ (vec2 x0 (y 1)) - psiMode P τ y) * Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I) *
            ∫ x1 in vertSlice q x0, Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I)‖) volume := by
          have hi_L := (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hprod0).integral_prod_left.norm
          refine hi_L.congr (Eventually.of_forall fun x0 => ?_)
          dsimp only; congr 1
          rw [← integral_const_mul, ← integral_indicator ((openRegion_slice_props q).2.2.2.2.1 x0)]
          congr 1; funext x1
          by_cases hm : vec2 x0 x1 ∈ q.openRegion
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show x1 ∈ vertSlice q x0 from hm)]
            dsimp only [f0, e]
            rw [vec2_zero, vec2_one, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
            congr 2; push_cast; ring
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show x1 ∉ vertSlice q x0 from hm)]
        calc ‖∫ x0 : ℝ, _‖ ≤ ∫ x0 : ℝ, ‖_‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x0 : ℝ, (∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖) *
                ‖∫ x1 in vertSlice q x0, Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I)‖ := by
              refine integral_mono hi_out (hosc.1.const_mul _) fun x0 => ?_
              by_cases hemp : vertSlice q x0 = ∅
              · rw [hemp, Measure.restrict_empty, integral_zero_measure, mul_zero, norm_zero, mul_zero]
              · rw [norm_mul, norm_mul, hcexp_n, mul_one]
                exact mul_le_mul_of_nonneg_right (hdiff_le x0 hemp) (norm_nonneg _)
          _ = (∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖) *
                ∫ x0 : ℝ, ‖∫ x1 in vertSlice q x0, Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I)‖ := integral_const_mul _ _
          _ ≤ (∫ u in Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4), ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖) * (4 * sinTilt q.angle) :=
              mul_le_mul_of_nonneg_left hosc.2 (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
          _ = _ := by ring
      have h1_bd : ‖∫ x in q.openRegion, f1 x‖ ≤
          4 * sinTilt q.angle * ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖ := by
        have hosc := (openRegion_osc_slice_le q).1
        have hprod1 : Integrable (fun p : ℝ × ℝ => q.openRegion.indicator f1 (vec2 p.1 p.2)) volume := by
          have h := fin2EquivProd_measurePreserving.symm.integrable_comp_of_integrable (hf1_i.integrable_indicator q.openRegion_measurableSet)
          refine h.congr (Eventually.of_forall fun p => ?_)
          have heq : fin2EquivProd.symm p = vec2 p.1 p.2 := by ext i; fin_cases i <;> rfl
          rw [Function.comp_apply, heq]
        have hrew : ∫ x in q.openRegion, f1 x =
            ∫ x1 : ℝ, (psiMode P τ (vec2 (y 0) x1) - psiMode P τ y) * Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I) *
              ∫ x0 in horizSlice q x1, Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I) := by
          rw [← integral_indicator q.openRegion_measurableSet]
          have heq1 : ∫ x : Fin 2 → ℝ, q.openRegion.indicator f1 (vec2 (fin2EquivProd x).1 (fin2EquivProd x).2) =
              ∫ x : Fin 2 → ℝ, q.openRegion.indicator f1 x :=
            integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
          rw [← heq1, fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => q.openRegion.indicator f1 (vec2 p.1 p.2)),
            Measure.volume_eq_prod, integral_prod_symm _ (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hprod1)]
          refine integral_congr_ae (Eventually.of_forall fun x1 => ?_)
          dsimp only
          rw [← integral_const_mul, ← integral_indicator ((openRegion_slice_props q).1 x1)]
          congr 1; funext x0
          by_cases hm : vec2 x0 x1 ∈ q.openRegion
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show x0 ∈ horizSlice q x1 from hm)]
            dsimp only [f1, e]
            rw [vec2_zero, vec2_one, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
            congr 2; push_cast; ring
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show x0 ∉ horizSlice q x1 from hm)]
        rw [hrew]
        have hdiff_le : ∀ x1 : ℝ, horizSlice q x1 ≠ ∅ →
            ‖psiMode P τ (vec2 (y 0) x1) - psiMode P τ y‖ ≤
              ∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖ := fun x1 hne => by
          rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨x0, hx0⟩
          have hx1 : |x1 - q.center 1| ≤ 3 / 4 := (hQ_sub hx0).2
          have hy_eq : vec2 (y 0) (y 1) = y := by ext i; fin_cases i <;> rfl
          have hcv : Continuous (fun v : ℝ => psiMode_d1 P τ 1 (vec2 (y 0) v)) :=
            (hreg.2.1 1).comp (hvec_c.comp (continuous_const.prodMk continuous_id))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y 1) (b := x1)
            (f := fun v => psiMode P τ (vec2 (y 0) v)) (f' := fun v => psiMode_d1 P τ 1 (vec2 (y 0) v))
            (fun v _ => by simpa using hshift_c (psiMode P τ) (psiMode_d1 P τ 1) 1 (hreg.2.2.2.2.2.1 1) (vec2 (y 0) 0) v)
            (hcv.intervalIntegrable _ _)
          rw [hy_eq] at hftc; rw [← hftc]
          have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (μ := volume) (f := fun v => psiMode_d1 P τ 1 (vec2 (y 0) v)) (a := y 1) (b := x1)
          have hsub : Set.uIoc (y 1) x1 ⊆ Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4) := fun v hv => by
            have hv' := Set.uIoc_subset_uIcc hv
            rcases abs_le.mp hyb.2 with ⟨a1, a2⟩; rcases abs_le.mp hx1 with ⟨b1, b2⟩
            rcases le_total (y 1) x1 with h | h <;> [rw [Set.uIcc_of_le h] at hv'; rw [Set.uIcc_of_ge h] at hv'] <;>
              exact ⟨by linarith [hv'.1, a1, b1], by linarith [hv'.2, a2, b2]⟩
          exact h1.trans (setIntegral_mono_set hcv.norm.integrableOn_Icc
            (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub))
        have hcexp_n : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)‖ = 1 := fun t => by
          rw [show (2 * Real.pi * (t : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hi_out : Integrable (fun x1 : ℝ => ‖(psiMode P τ (vec2 (y 0) x1) - psiMode P τ y) * Complex.exp (2 * Real.pi * (x1 : ℂ) * Complex.I) *
            ∫ x0 in horizSlice q x1, Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I)‖) volume := by
          have hi_L := (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hprod1).integral_prod_right.norm
          refine hi_L.congr (Eventually.of_forall fun x1 => ?_)
          dsimp only; congr 1
          rw [← integral_const_mul, ← integral_indicator ((openRegion_slice_props q).1 x1)]
          congr 1; funext x0
          by_cases hm : vec2 x0 x1 ∈ q.openRegion
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show x0 ∈ horizSlice q x1 from hm)]
            dsimp only [f1, e]
            rw [vec2_zero, vec2_one, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
            congr 2; push_cast; ring
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show x0 ∉ horizSlice q x1 from hm)]
        calc ‖∫ x1 : ℝ, _‖ ≤ ∫ x1 : ℝ, ‖_‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x1 : ℝ, (∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖) *
                ‖∫ x0 in horizSlice q x1, Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I)‖ := by
              refine integral_mono hi_out (hosc.1.const_mul _) fun x1 => ?_
              by_cases hemp : horizSlice q x1 = ∅
              · rw [hemp, Measure.restrict_empty, integral_zero_measure, mul_zero, norm_zero, mul_zero]
              · rw [norm_mul, norm_mul, hcexp_n, mul_one]
                exact mul_le_mul_of_nonneg_right (hdiff_le x1 hemp) (norm_nonneg _)
          _ = (∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖) *
                ∫ x1 : ℝ, ‖∫ x0 in horizSlice q x1, Complex.exp (2 * Real.pi * (x0 : ℂ) * Complex.I)‖ := integral_const_mul _ _
          _ ≤ (∫ v in Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4), ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖) * (4 * sinTilt q.angle) :=
              mul_le_mul_of_nonneg_left hosc.2 (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
          _ = _ := by ring
      have htri1 := norm_add_le ((∫ x in q.openRegion, f0 x) + (∫ x in q.openRegion, f1 x)) (∫ x in q.openRegion, fM x)
      have htri2 := norm_add_le (∫ x in q.openRegion, f0 x) (∫ x in q.openRegion, f1 x)
      linarith only [htri1, htri2, hM_bd, h0_bd, h1_bd]
    -- Integrate `hinner_bd` over `y ∈ q.openRegion ⊆ B34`
    let M_mix : ℝ := ∫ z in B34, ‖psiMode_d2 P τ 0 1 z‖
    let I0 : Set ℝ := Set.Icc (q.center 0 - 3 / 4) (q.center 0 + 3 / 4)
    let I1 : Set ℝ := Set.Icc (q.center 1 - 3 / 4) (q.center 1 + 3 / 4)
    let F0 : (Fin 2 → ℝ) → ℝ := fun y => ∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u (y 1))‖
    let F1 : (Fin 2 → ℝ) → ℝ := fun y => ∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 (y 0) v)‖
    have hpreB34 : fin2EquivProd ⁻¹' (I0 ×ˢ I1) = B34 := by
      ext z; simp only [Set.mem_preimage, Set.mem_prod, I0, I1, B34, squareBox_eq_univ_pi, Set.mem_univ_pi, fin2EquivProd]
      exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
    have hF0_B34 : IntegrableOn F0 B34 volume ∧ ∫ y in B34, F0 y = (3 / 2 : ℝ) * ∫ z in B34, ‖psiMode_d1 P τ 0 z‖ := by
      have hp0 : Integrable (fun p : ℝ × ℝ => ‖psiMode_d1 P τ 0 (vec2 p.1 p.2)‖)
          ((volume.restrict I0).prod (volume.restrict I1)) := by
        rw [Measure.prod_restrict]; exact ((hreg.2.1 0).comp hvec_c).norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hF0_prod : Integrable (fun p : ℝ × ℝ => ∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u p.2)‖)
          ((volume.restrict I0).prod (volume.restrict I1)) := by
        have hi_y := hp0.integral_prod_right
        have hc1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I0) :=
          integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        exact (hc1.mul_prod hi_y).congr (Eventually.of_forall fun _ => by simp)
      have hF0_int : IntegrableOn F0 B34 volume := by
        rw [← hpreB34]
        have h := fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding
          (f := fun p : ℝ × ℝ => ∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u p.2)‖) (s := I0 ×ˢ I1)
        exact h.mpr (by unfold IntegrableOn; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hF0_prod)
      refine ⟨hF0_int, ?_⟩
      have h1 : ∫ y in B34, F0 y = ∫ p in I0 ×ˢ I1, ∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u p.2)‖ := by
        rw [← hpreB34, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => ∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u p.2)‖) (I0 ×ˢ I1)]; rfl
      have hvol0 : (volume I0).toReal = 3 / 2 := by
        dsimp only [I0]; rw [Real.volume_Icc, show q.center 0 + 3 / 4 - (q.center 0 - 3 / 4) = 3 / 2 by ring,
          ENNReal.toReal_ofReal (by norm_num)]
      have h2 : ∫ p in I0 ×ˢ I1, (∫ u in I0, ‖psiMode_d1 P τ 0 (vec2 u p.2)‖) =
          (3 / 2 : ℝ) * ∫ p in I0 ×ˢ I1, ‖psiMode_d1 P τ 0 (vec2 p.1 p.2)‖ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hF0_prod, integral_prod_symm _ hp0,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun y1 _ => ?_
        dsimp only; rw [setIntegral_const, Measure.real, hvol0, smul_eq_mul]
      have h3 : ∫ p in I0 ×ˢ I1, ‖psiMode_d1 P τ 0 (vec2 p.1 p.2)‖ = ∫ z in B34, ‖psiMode_d1 P τ 0 z‖ := by
        rw [← hpreB34, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => ‖psiMode_d1 P τ 0 (vec2 p.1 p.2)‖) (I0 ×ˢ I1)]
        refine setIntegral_congr_fun (hpreB34 ▸ squareBox_measurableSet _ _) fun z _ => by rw [vec2_fin2EquivProd]
      rw [h1, h2, h3]
    have hF1_B34 : IntegrableOn F1 B34 volume ∧ ∫ y in B34, F1 y = (3 / 2 : ℝ) * ∫ z in B34, ‖psiMode_d1 P τ 1 z‖ := by
      have hp1 : Integrable (fun p : ℝ × ℝ => ‖psiMode_d1 P τ 1 (vec2 p.1 p.2)‖)
          ((volume.restrict I0).prod (volume.restrict I1)) := by
        rw [Measure.prod_restrict]; exact ((hreg.2.1 1).comp hvec_c).norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hF1_prod : Integrable (fun p : ℝ × ℝ => ∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 p.1 v)‖)
          ((volume.restrict I0).prod (volume.restrict I1)) := by
        have hi_x := hp1.integral_prod_left
        have hc1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I1) :=
          integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        exact (hi_x.mul_prod hc1).congr (Eventually.of_forall fun _ => by simp)
      have hF1_int : IntegrableOn F1 B34 volume := by
        rw [← hpreB34]
        have h := fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding
          (f := fun p : ℝ × ℝ => ∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 p.1 v)‖) (s := I0 ×ˢ I1)
        exact h.mpr (by unfold IntegrableOn; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hF1_prod)
      refine ⟨hF1_int, ?_⟩
      have h1 : ∫ y in B34, F1 y = ∫ p in I0 ×ˢ I1, ∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 p.1 v)‖ := by
        rw [← hpreB34, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => ∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 p.1 v)‖) (I0 ×ˢ I1)]; rfl
      have hvol1 : (volume I1).toReal = 3 / 2 := by
        dsimp only [I1]; rw [Real.volume_Icc, show q.center 1 + 3 / 4 - (q.center 1 - 3 / 4) = 3 / 2 by ring,
          ENNReal.toReal_ofReal (by norm_num)]
      have h2 : ∫ p in I0 ×ˢ I1, (∫ v in I1, ‖psiMode_d1 P τ 1 (vec2 p.1 v)‖) =
          (3 / 2 : ℝ) * ∫ p in I0 ×ˢ I1, ‖psiMode_d1 P τ 1 (vec2 p.1 p.2)‖ := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hF1_prod, integral_prod _ hp1,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun y0 _ => ?_
        dsimp only; rw [setIntegral_const, Measure.real, hvol1, smul_eq_mul]
      have h3 : ∫ p in I0 ×ˢ I1, ‖psiMode_d1 P τ 1 (vec2 p.1 p.2)‖ = ∫ z in B34, ‖psiMode_d1 P τ 1 z‖ := by
        rw [← hpreB34, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => ‖psiMode_d1 P τ 1 (vec2 p.1 p.2)‖) (I0 ×ˢ I1)]
        refine setIntegral_congr_fun (hpreB34 ▸ squareBox_measurableSet _ _) fun z _ => by rw [vec2_fin2EquivProd]
      rw [h1, h2, h3]
    have hM_i : IntegrableOn (fun _ : Fin 2 → ℝ => M_mix) q.openRegion volume :=
      integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top)
    have hF0_q : IntegrableOn (fun y => 4 * sinTilt q.angle * F0 y) q.openRegion volume :=
      (hF0_B34.1.mono_set hQ_sub).const_mul _
    have hF1_q : IntegrableOn (fun y => 4 * sinTilt q.angle * F1 y) q.openRegion volume :=
      (hF1_B34.1.mono_set hQ_sub).const_mul _
    have houter_i : IntegrableOn (fun y => ‖∫ x in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x‖) q.openRegion volume :=
      hprod_xy.integral_prod_right.norm
    have hMF0 : IntegrableOn (fun y => M_mix + 4 * sinTilt q.angle * F0 y) q.openRegion volume := hM_i.add hF0_q
    have hQ_le : ‖∫ y in q.openRegion, ∫ x in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x‖ ≤
        M_mix + 6 * sinTilt q.angle * (∫ z in B34, ‖psiMode_d1 P τ 0 z‖) +
        6 * sinTilt q.angle * (∫ z in B34, ‖psiMode_d1 P τ 1 z‖) := by
      calc ‖∫ y in q.openRegion, _‖
          ≤ ∫ y in q.openRegion, ‖∫ x in q.openRegion, (psiMode P τ x - psiMode P τ y) * e x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in q.openRegion, (M_mix + 4 * sinTilt q.angle * F0 y + 4 * sinTilt q.angle * F1 y) :=
            setIntegral_mono_on houter_i (hMF0.add hF1_q) q.openRegion_measurableSet hinner_bd
        _ = (∫ _y in q.openRegion, M_mix) + 4 * sinTilt q.angle * (∫ y in q.openRegion, F0 y) +
            4 * sinTilt q.angle * (∫ y in q.openRegion, F1 y) := by
            rw [integral_add hMF0 hF1_q, integral_add hM_i hF0_q, integral_const_mul, integral_const_mul]
        _ ≤ M_mix + 4 * sinTilt q.angle * (∫ y in B34, F0 y) + 4 * sinTilt q.angle * (∫ y in B34, F1 y) := by
            rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul]
            have m0 := setIntegral_mono_set hF0_B34.1 (Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) (Eventually.of_forall hQ_sub)
            have m1 := setIntegral_mono_set hF1_B34.1 (Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) (Eventually.of_forall hQ_sub)
            have hs_nn : 0 ≤ 4 * sinTilt q.angle := mul_nonneg (by norm_num) (sinTilt_bounds _).1
            linarith only [mul_le_mul_of_nonneg_left m0 hs_nn, mul_le_mul_of_nonneg_left m1 hs_nn]
        _ = M_mix + 6 * sinTilt q.angle * (∫ z in B34, ‖psiMode_d1 P τ 0 z‖) +
            6 * sinTilt q.angle * (∫ z in B34, ‖psiMode_d1 P τ 1 z‖) := by
            rw [hF0_B34.2, hF1_B34.2]; ring
    have hmulG := mul_le_mul_of_nonneg_left hQ_le (hGavg_r q).1
    have hM_nn : 0 ≤ M_mix := setIntegral_nonneg (squareBox_measurableSet _ _) fun _ _ => norm_nonneg _
    have hM_le : G_avg q * M_mix ≤ M_mix := (mul_le_mul_of_nonneg_right (hGavg_r q).2 hM_nn).trans_eq (one_mul _)
    linarith only [hmulG, hM_le]
  -- Mixed derivative sum using `overlap_cap_squareBox_threeQuarters (≤ 9)`
  have hmix_sum : ∑ q ∈ P.squares, ∫ z in squareBox q.center (3 / 4), ‖psiMode_d2 P τ 0 1 z‖ ≤
      (9 / 40 : ℝ) * C_mode1 * D + 9 * C_mode * τ * D ^ 2 := by
    have heq : ∑ q ∈ P.squares, ∫ z in squareBox q.center (3 / 4), ‖psiMode_d2 P τ 0 1 z‖ =
        ∫ z : Fin 2 → ℝ, ∑ q ∈ P.squares, (squareBox q.center (3 / 4)).indicator (fun w => ‖psiMode_d2 P τ 0 1 w‖) z := by
      rw [integral_finset_sum_real P.squares fun q _ =>
        ((hreg.2.2.1 0 1).norm.continuousOn.integrableOn_compact (squareBox_isCompact q.center (3 / 4))).integrable_indicator (squareBox_measurableSet _ _)]
      exact Finset.sum_congr rfl fun q _ => (integral_indicator (squareBox_measurableSet _ _)).symm
    rw [heq]
    have hpt : ∀ z : Fin 2 → ℝ, ∑ q ∈ P.squares, (squareBox q.center (3 / 4)).indicator (fun w => ‖psiMode_d2 P τ 0 1 w‖) z ≤
        9 * ‖psiMode_d2 P τ 0 1 z‖ := fun z => by
      have hcnt : ∑ q ∈ P.squares, (squareBox q.center (3 / 4)).indicator (fun w => ‖psiMode_d2 P τ 0 1 w‖) z =
          ((P.squares.filter fun q => z ∈ squareBox q.center (3 / 4)).card : ℝ) * ‖psiMode_d2 P τ 0 1 z‖ := by
        simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcnt]; exact mul_le_mul_of_nonneg_right (overlap_cap_squareBox_threeQuarters P z) (norm_nonneg _)
    have hle1 := integral_mono
      (integrable_finset_sum_real P.squares fun q _ =>
        ((hreg.2.2.1 0 1).norm.continuousOn.integrableOn_compact (squareBox_isCompact q.center (3 / 4))).integrable_indicator (squareBox_measurableSet _ _))
      (hsm.2.1.1.const_mul 9) hpt
    rw [integral_const_mul] at hle1
    have hCD : 0 ≤ C_mode1 * D := mul_nonneg C_mode1_pos.le hD_nn
    have hτle : C_mode1 * τ * D ≤ (1 / 40 : ℝ) * C_mode1 * D := by
      rw [show C_mode1 * τ * D = τ * (C_mode1 * D) by ring]; nlinarith only [hτ_le40, hCD]
    dsimp only [D] at hle1 hτle ⊢
    linarith only [hle1, hsm.2.1.2, hτle]
  -- Axial terms: 3-shift `sTilde` slice majorants on `squareBox q.center (3/4)` + `pair_psiMode_d1_lintegral`
  let S_near := P.squares.filter (fun q => sinTilt q.angle ≤ 2 * (8 * Λ))
  let S_far := P.squares.filter (fun q => 2 * (8 * Λ) < sinTilt q.angle)
  let supY_s : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |sTilde_d1 P 0 (vec2 s t)|
  let supX_s : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ∫ s : ℝ, |sTilde_d1 P 1 (vec2 t s)|
  let supY3 : ℝ → ℝ := fun t => supY_s (t - 1 / 2) + supY_s t + supY_s (t + 1 / 2)
  let supX3 : ℝ → ℝ := fun t => supX_s (t - 1 / 2) + supX_s t + supX_s (t + 1 / 2)
  have hnnY : ∀ t, 0 ≤ supY_s t := fun t => by simpa only [↓reduceIte] using hsT_supY.1 t
  have hnnX : ∀ t, 0 ≤ supX_s t := fun t => by simpa only [Fin.reduceEq, ↓reduceIte] using hsT_supX.1 t
  have hiY : Integrable supY_s volume := by simpa only [↓reduceIte] using hsT_supY.2.1
  have hiX : Integrable supX_s volume := by simpa only [Fin.reduceEq, ↓reduceIte] using hsT_supX.2.1
  have hsin_le_supY3 : ∀ q ∈ P.squares, ∀ z ∈ squareBox q.center (3 / 4), sinTilt q.angle ≤ supY3 (z 1) := fun q hq z hz => by
    have hcase : ∀ t : ℝ, |t - q.center 1| ≤ 1 / 4 → sinTilt q.angle ≤ supY_s t := fun t ht => by
      have hin : vec2 (q.center 0) t ∈ q.innerBox := squareBox_quarter_subset_innerBox q ⟨by simp, by simpa using ht⟩
      have heq := hsT.2.2.2.2.2.2.2.2 q hq _ hin
      have hpt := hsT_supY.2.2.2.1 (q.center 0) t
      simp only [↓reduceIte] at hpt
      rw [← heq, ← abs_of_nonneg (hsT.2.2.1 _).1]; exact hpt
    dsimp only [supY3]
    rcases abs_le.mp hz.2 with ⟨hlo, hhi⟩
    by_cases h1 : z 1 - q.center 1 < -(1 / 4 : ℝ)
    · have h := hcase (z 1 + 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith only [h, hnnY (z 1 - 1 / 2), hnnY (z 1)]
    · by_cases h2 : z 1 - q.center 1 ≤ 1 / 4
      · have h := hcase (z 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith only [h, hnnY (z 1 - 1 / 2), hnnY (z 1 + 1 / 2)]
      · have h := hcase (z 1 - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith only [h, hnnY (z 1), hnnY (z 1 + 1 / 2)]
  have hsin_le_supX3 : ∀ q ∈ P.squares, ∀ z ∈ squareBox q.center (3 / 4), sinTilt q.angle ≤ supX3 (z 0) := fun q hq z hz => by
    have hcase : ∀ t : ℝ, |t - q.center 0| ≤ 1 / 4 → sinTilt q.angle ≤ supX_s t := fun t ht => by
      have hin : vec2 t (q.center 1) ∈ q.innerBox := squareBox_quarter_subset_innerBox q ⟨by simpa using ht, by simp⟩
      have heq := hsT.2.2.2.2.2.2.2.2 q hq _ hin
      have hpt := hsT_supX.2.2.2.1 t (q.center 1)
      simp only [Fin.reduceEq, ↓reduceIte] at hpt
      rw [← heq, ← abs_of_nonneg (hsT.2.2.1 _).1]; exact hpt
    dsimp only [supX3]
    rcases abs_le.mp hz.1 with ⟨hlo, hhi⟩
    by_cases h1 : z 0 - q.center 0 < -(1 / 4 : ℝ)
    · have h := hcase (z 0 + 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith only [h, hnnX (z 0 - 1 / 2), hnnX (z 0)]
    · by_cases h2 : z 0 - q.center 0 ≤ 1 / 4
      · have h := hcase (z 0) (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith only [h, hnnX (z 0 - 1 / 2), hnnX (z 0 + 1 / 2)]
      · have h := hcase (z 0 - 1 / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith only [h, hnnX (z 0), hnnX (z 0 + 1 / 2)]
  have hsin_le1 : ∀ q : UnitSquare, sinTilt q.angle ≤ 1 := fun q =>
    (sinTilt_bounds q.angle).2.1.trans (div_le_one_of_le₀
      (by calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
  have hstrip_bound : ∀ (j : Fin 2),
      ∑ q ∈ P.squares, 6 * sinTilt q.angle * G_avg q * ∫ z in squareBox q.center (3 / 4), ‖psiMode_d1 P τ j z‖ ≤
      22 * C_mask_tail * D + (69 * C_sob + 4084 * C_con ^ 2) * τ * D ^ 2 := fun j => by
    let B34 : UnitSquare → Set (Fin 2 → ℝ) := fun q => squareBox q.center (3 / 4)
    have hB_m : ∀ q, MeasurableSet (B34 q) := fun q => squareBox_measurableSet _ _
    have hB_vol : ∀ q, volume (B34 q) = ENNReal.ofReal (9 / 4) := fun q => by
      dsimp only [B34]; rw [squareBox_volume _ (by norm_num)]; norm_num
    let W_near : (Fin 2 → ℝ) → ℝ := fun z => ∑ q ∈ S_near, (B34 q).indicator (fun _ => sinTilt q.angle) z
    let W_far : (Fin 2 → ℝ) → ℝ := fun z => ∑ q ∈ S_far, (B34 q).indicator (fun _ => sinTilt q.angle * G_avg q) z
    have hWnear_m : Measurable W_near := Finset.measurable_sum S_near fun q _ => measurable_const.indicator (hB_m q)
    have hWfar_m : Measurable W_far := Finset.measurable_sum S_far fun q _ => measurable_const.indicator (hB_m q)
    have hWnear_nn : ∀ z, 0 ≤ W_near z := fun z => Finset.sum_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => (sinTilt_bounds _).1) z
    have hWfar_nn : ∀ z, 0 ≤ W_far z := fun z => Finset.sum_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => mul_nonneg (sinTilt_bounds _).1 (hGavg_r q).1) z
    have hcap_sum : ∀ (S : Finset UnitSquare) (c : UnitSquare → ℝ) (M : ℝ), S ⊆ P.squares → 0 ≤ M →
        (∀ q ∈ S, 0 ≤ c q ∧ c q ≤ M) → ∀ z, ∑ q ∈ S, (B34 q).indicator (fun _ => c q) z ≤ 9 * M := fun S c M hS hM hc z => by
      calc ∑ q ∈ S, (B34 q).indicator (fun _ => c q) z
          ≤ ∑ q ∈ P.squares, (B34 q).indicator (fun _ => M) z := by
            refine (Finset.sum_le_sum fun q hq => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hS fun q _ _ => Set.indicator_nonneg (fun _ _ => hM) z)
            by_cases hm : z ∈ B34 q
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; exact (hc q hq).2
            · rw [Set.indicator_of_notMem hm]; exact Set.indicator_nonneg (fun _ _ => hM) z
        _ = ((P.squares.filter fun q => z ∈ B34 q).card : ℝ) * M := by
            simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * M := mul_le_mul_of_nonneg_right (overlap_cap_squareBox_threeQuarters P z) hM
    let supT : ℝ → ℝ := fun t => 9 * (if j = 0 then supY3 t else supX3 t)
    have hsupT_nn : ∀ t, 0 ≤ supT t := fun t => mul_nonneg (by norm_num) (by
      fin_cases j
      · dsimp only [supY3]; simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; linarith only [hnnY (t - 1 / 2), hnnY t, hnnY (t + 1 / 2)]
      · dsimp only [supX3]; simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; linarith only [hnnX (t - 1 / 2), hnnX t, hnnX (t + 1 / 2)])
    have hiY_sub : Integrable (fun t => supY_s (t - 1 / 2)) volume := hiY.comp_sub_right (1 / 2 : ℝ)
    have hiY_add : Integrable (fun t => supY_s (t + 1 / 2)) volume := hiY.comp_add_right (1 / 2 : ℝ)
    have hiY_12 : Integrable (fun t => supY_s (t - 1 / 2) + supY_s t) volume := hiY_sub.add hiY
    have hiX_sub : Integrable (fun t => supX_s (t - 1 / 2)) volume := hiX.comp_sub_right (1 / 2 : ℝ)
    have hiX_add : Integrable (fun t => supX_s (t + 1 / 2)) volume := hiX.comp_add_right (1 / 2 : ℝ)
    have hiX_12 : Integrable (fun t => supX_s (t - 1 / 2) + supX_s t) volume := hiX_sub.add hiX
    have hsupY3_i : Integrable supY3 volume := hiY_12.add hiY_add
    have hsupX3_i : Integrable supX3 volume := hiX_12.add hiX_add
    have hsupT_i : Integrable supT volume := by
      dsimp only [supT]; fin_cases j
      · exact hsupY3_i.const_mul 9
      · exact hsupX3_i.const_mul 9
    have hsupT_L1 : ∫ t, supT t ≤ (27 / 2 : ℝ) * C_con * D := by
      dsimp only [supT]; rw [integral_const_mul]
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        have heq3 : ∫ t, supY3 t = 3 * ∫ t, supY_s t := by
          dsimp only [supY3]
          rw [integral_add hiY_12 hiY_add, integral_add hiY_sub hiY,
            integral_sub_right_eq_self supY_s (1 / 2 : ℝ), integral_add_right_eq_self supY_s (1 / 2 : ℝ)]
          ring
        rw [heq3, show (∫ t, supY_s t) = (1 / 2 : ℝ) * ∫ z, |sTilde_d1 P 0 z| by simpa only [↓reduceIte] using hsT_supY.2.2.1]
        linarith only [(hsT.2.2.2.2.2.2.1 0).2]
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
        have heq3 : ∫ t, supX3 t = 3 * ∫ t, supX_s t := by
          dsimp only [supX3]
          rw [integral_add hiX_12 hiX_add, integral_add hiX_sub hiX,
            integral_sub_right_eq_self supX_s (1 / 2 : ℝ), integral_add_right_eq_self supX_s (1 / 2 : ℝ)]
          ring
        rw [heq3, show (∫ t, supX_s t) = (1 / 2 : ℝ) * ∫ z, |sTilde_d1 P 1 z| by simpa only [Fin.reduceEq, ↓reduceIte] using hsT_supX.2.2.1]
        linarith only [(hsT.2.2.2.2.2.2.1 1).2]
    have hWnear_sup : ∀ x y, W_near (vec2 x y) ≤ if j = 0 then supT y else supT x := fun x y => by
      have hMnn : 0 ≤ (if j = 0 then supY3 y else supX3 x) := by
        fin_cases j
        · dsimp only [supY3]; simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; linarith only [hnnY (y - 1 / 2), hnnY y, hnnY (y + 1 / 2)]
        · dsimp only [supX3]; simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; linarith only [hnnX (x - 1 / 2), hnnX x, hnnX (x + 1 / 2)]
      have hcap : ∀ q ∈ S_near, (B34 q).indicator (fun _ => sinTilt q.angle) (vec2 x y) ≤
          (B34 q).indicator (fun _ => if j = 0 then supY3 y else supX3 x) (vec2 x y) := fun q hq => by
        by_cases hm : vec2 x y ∈ B34 q
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
            simpa only [vec2_one] using hsin_le_supY3 q (Finset.mem_filter.mp hq).1 (vec2 x y) hm
          · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
            simpa only [vec2_zero] using hsin_le_supX3 q (Finset.mem_filter.mp hq).1 (vec2 x y) hm
        · rw [Set.indicator_of_notMem hm]; exact Set.indicator_nonneg (fun _ _ => hMnn) _
      calc W_near (vec2 x y)
          ≤ ∑ q ∈ P.squares, (B34 q).indicator (fun _ => if j = 0 then supY3 y else supX3 x) (vec2 x y) :=
            (Finset.sum_le_sum hcap).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Set.indicator_nonneg (fun _ _ => hMnn) _)
        _ = ((P.squares.filter fun q => vec2 x y ∈ B34 q).card : ℝ) * (if j = 0 then supY3 y else supX3 x) := by
            let val : ℝ := if j = 0 then supY3 y else supX3 x
            change (∑ q ∈ P.squares, (B34 q).indicator (fun _ => val) (vec2 x y)) = _ * val
            simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (if j = 0 then supY3 y else supX3 x) := mul_le_mul_of_nonneg_right (overlap_cap_squareBox_threeQuarters P (vec2 x y)) hMnn
        _ = if j = 0 then supT y else supT x := by fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue, supT]
    have hWfar_sup : ∀ x y, W_far (vec2 x y) ≤ if j = 0 then supT y else supT x := fun x y => by
      have hMnn : 0 ≤ (if j = 0 then supY3 y else supX3 x) := by
        fin_cases j
        · dsimp only [supY3]; simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]; linarith only [hnnY (y - 1 / 2), hnnY y, hnnY (y + 1 / 2)]
        · dsimp only [supX3]; simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]; linarith only [hnnX (x - 1 / 2), hnnX x, hnnX (x + 1 / 2)]
      have hcap : ∀ q ∈ S_far, (B34 q).indicator (fun _ => sinTilt q.angle * G_avg q) (vec2 x y) ≤
          (B34 q).indicator (fun _ => if j = 0 then supY3 y else supX3 x) (vec2 x y) := fun q hq => by
        by_cases hm : vec2 x y ∈ B34 q
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
          have hG1 : sinTilt q.angle * G_avg q ≤ sinTilt q.angle :=
            (mul_le_mul_of_nonneg_left (hGavg_r q).2 (sinTilt_bounds _).1).trans_eq (mul_one _)
          refine hG1.trans ?_
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
            simpa only [vec2_one] using hsin_le_supY3 q (Finset.mem_filter.mp hq).1 (vec2 x y) hm
          · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
            simpa only [vec2_zero] using hsin_le_supX3 q (Finset.mem_filter.mp hq).1 (vec2 x y) hm
        · rw [Set.indicator_of_notMem hm]; exact Set.indicator_nonneg (fun _ _ => hMnn) _
      calc W_far (vec2 x y)
          ≤ ∑ q ∈ P.squares, (B34 q).indicator (fun _ => if j = 0 then supY3 y else supX3 x) (vec2 x y) :=
            (Finset.sum_le_sum hcap).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Set.indicator_nonneg (fun _ _ => hMnn) _)
        _ = ((P.squares.filter fun q => vec2 x y ∈ B34 q).card : ℝ) * (if j = 0 then supY3 y else supX3 x) := by
            let val : ℝ := if j = 0 then supY3 y else supX3 x
            change (∑ q ∈ P.squares, (B34 q).indicator (fun _ => val) (vec2 x y)) = _ * val
            simp only [Set.indicator, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 9 * (if j = 0 then supY3 y else supX3 x) := mul_le_mul_of_nonneg_right (overlap_cap_squareBox_threeQuarters P (vec2 x y)) hMnn
        _ = if j = 0 then supT y else supT x := by fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue, supT]
    have hnear_pair : ∫⁻ z, ENNReal.ofReal (W_near z * ‖psiMode_d1 P τ j z‖) ≤
        ENNReal.ofReal (((23 / 2 : ℝ) * C_sob + (1701 / 5 : ℝ) * C_con ^ 2) * τ * D ^ 2) := by
      have hB_inf : ∀ z, W_near z ≤ 9 := fun z =>
        (hcap_sum S_near (fun q => sinTilt q.angle) 1 (Finset.filter_subset _ _) zero_le_one
          (fun q _ => ⟨(sinTilt_bounds _).1, hsin_le1 q⟩) z).trans_eq (mul_one 9)
      have hB_h : ∀ z, W_near z ≤ (18 / 5 : ℝ) * τ := fun z => by
        have h1 := hcap_sum S_near (fun q => sinTilt q.angle) (2 * (8 * Λ)) (Finset.filter_subset _ _) (by positivity)
          (fun q hq => ⟨(sinTilt_bounds _).1, (Finset.mem_filter.mp hq).2⟩) z
        refine h1.trans ?_; nlinarith only [hτ_sq, hτ_le40, hτ0]
      have hp := (pair_psiMode_d1_lintegral hL hτ0 hτ1 P j (W := W_near) (supT := supT)
        (B_inf := 9) (A_sup := (27 / 2 : ℝ) * C_con * D) hWnear_m hWnear_nn hB_inf (by norm_num)
        hsupT_nn hsupT_i hsupT_L1 (by have := C_con_pos; positivity) hWnear_sup).2 ((18 / 5 : ℝ) * τ) (by positivity) hB_h
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 0 ≤ C_sob * τ * D ^ 2 := by have := C_sob_pos; positivity
      have h2 : 0 ≤ C_con ^ 2 * τ * D ^ 2 := by have := C_con_pos; positivity
      linarith only [h1, h2]
    have hfar_L1 : ∫⁻ z, ENNReal.ofReal (W_far z) ≤ ENNReal.ofReal ((9 / 4 : ℝ) * (C_mask_tail / (8 * Λ)) * D) := by
      have hsum_e : ∀ z, ENNReal.ofReal (W_far z) = ∑ q ∈ S_far, (B34 q).indicator (fun _ => ENNReal.ofReal (sinTilt q.angle * G_avg q)) z := fun z => by
        dsimp only [W_far]; rw [ENNReal.ofReal_sum_of_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => mul_nonneg (sinTilt_bounds _).1 (hGavg_r q).1) z]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hm : z ∈ B34 q
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
      simp_rw [hsum_e]
      rw [lintegral_finset_sum_meas S_far fun q _ => measurable_const.indicator (hB_m q)]
      calc ∑ q ∈ S_far, ∫⁻ z, (B34 q).indicator (fun _ => ENNReal.ofReal (sinTilt q.angle * G_avg q)) z
          = ∑ q ∈ S_far, ENNReal.ofReal (sinTilt q.angle * G_avg q * (9 / 4 : ℝ)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [lintegral_indicator (hB_m q), setLIntegral_const, hB_vol q,
              ← ENNReal.ofReal_mul (mul_nonneg (sinTilt_bounds _).1 (hGavg_r q).1)]
        _ = ENNReal.ofReal (∑ q ∈ S_far, sinTilt q.angle * G_avg q * (9 / 4 : ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg fun q _ => by have := (sinTilt_bounds q.angle).1; have := (hGavg_r q).1; positivity).symm
        _ ≤ ENNReal.ofReal ((9 / 4 : ℝ) * (C_mask_tail / (8 * Λ)) * D) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : ∑ q ∈ S_far, sinTilt q.angle * G_avg q * (9 / 4 : ℝ) =
                (9 / 4 : ℝ) * ∑ q ∈ S_far, sinTilt q.angle * ∫ x in q.openRegion, G x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [G_avg]; ring
            rw [hle]; linarith only [hI4]
    have hfar_pair : ∫⁻ z, ENNReal.ofReal (W_far z * ‖psiMode_d1 P τ j z‖) ≤
        ENNReal.ofReal ((11 / 3 : ℝ) * C_mask_tail * D + (1701 / 5 : ℝ) * C_con ^ 2 * τ * D ^ 2) := by
      have hB_inf : ∀ z, W_far z ≤ 9 := fun z =>
        (hcap_sum S_far (fun q => sinTilt q.angle * G_avg q) 1 (Finset.filter_subset _ _) zero_le_one
          (fun q _ => ⟨mul_nonneg (sinTilt_bounds _).1 (hGavg_r q).1,
            (mul_le_mul (hsin_le1 q) (hGavg_r q).2 (hGavg_r q).1 zero_le_one).trans_eq (mul_one 1)⟩) z).trans_eq (mul_one 9)
      have hp := (pair_psiMode_d1_lintegral hL hτ0 hτ1 P j (W := W_far) (supT := supT)
        (B_inf := 9) (A_sup := (27 / 2 : ℝ) * C_con * D) hWfar_m hWfar_nn hB_inf (by norm_num)
        hsupT_nn hsupT_i hsupT_L1 (by have := C_con_pos; positivity) hWfar_sup).1
        ((9 / 4 : ℝ) * (C_mask_tail / (8 * Λ)) * D) (by have := C_mask_tail_pos; positivity) hfar_L1
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcancel : (41 / 20 : ℝ) * τ ^ 2 * ((9 / 4 : ℝ) * (C_mask_tail / (8 * Λ)) * D) = (369 / 640 : ℝ) * C_mask_tail * D := by
        rw [hτ_sq]; field_simp [hΛ0.ne']; ring
      rw [hcancel]
      have h1 : 0 ≤ C_mask_tail * D := mul_nonneg C_mask_tail_pos.le hD_nn
      have h2 : 0 ≤ C_con ^ 2 * τ * D ^ 2 := by have := C_con_pos; positivity
      linarith only [h1, h2]
    have hsum_e : ENNReal.ofReal (∑ q ∈ P.squares, 6 * sinTilt q.angle * G_avg q * ∫ z in B34 q, ‖psiMode_d1 P τ j z‖) ≤
        ENNReal.ofReal (22 * C_mask_tail * D + (69 * C_sob + 4084 * C_con ^ 2) * τ * D ^ 2) := by
      have hq_nn : ∀ q ∈ P.squares, 0 ≤ 6 * sinTilt q.angle * G_avg q * ∫ z in B34 q, ‖psiMode_d1 P τ j z‖ := fun q _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sinTilt_bounds _).1) (hGavg_r q).1)
          (setIntegral_nonneg (hB_m q) fun _ _ => norm_nonneg _)
      rw [ENNReal.ofReal_sum_of_nonneg hq_nn]
      have hq_e : ∀ q ∈ P.squares, ENNReal.ofReal (6 * sinTilt q.angle * G_avg q * ∫ z in B34 q, ‖psiMode_d1 P τ j z‖) ≤
          ∫⁻ z : Fin 2 → ℝ, (B34 q).indicator (fun w =>
            ENNReal.ofReal (6 * sinTilt q.angle * (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) * ‖psiMode_d1 P τ j w‖)) z := fun q _ => by
        have hle_G : G_avg q ≤ (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) := by
          split_ifs; exact (hGavg_r q).2; exact le_rfl
        have hcoef_le : 6 * sinTilt q.angle * G_avg q ≤ 6 * sinTilt q.angle * (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) :=
          mul_le_mul_of_nonneg_left hle_G (mul_nonneg (by norm_num) (sinTilt_bounds _).1)
        have hcoef_nn : 0 ≤ 6 * sinTilt q.angle * (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) :=
          mul_nonneg (mul_nonneg (by norm_num) (sinTilt_bounds _).1) (by split_ifs; exact zero_le_one; exact (hGavg_r q).1)
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (sinTilt_bounds _).1) (hGavg_r q).1), lintegral_indicator (hB_m q)]
        refine (mul_le_mul (ENNReal.ofReal_le_ofReal hcoef_le) (ofReal_integral_le_lintegral_ofReal' fun _ => norm_nonneg _) bot_le bot_le).trans_eq ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun (hB_m q) fun w _ => ?_
        rw [← ENNReal.ofReal_mul hcoef_nn]
      have hpt_sum : ∀ z : Fin 2 → ℝ, ∑ q ∈ P.squares, (B34 q).indicator (fun w =>
            ENNReal.ofReal (6 * sinTilt q.angle * (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) * ‖psiMode_d1 P τ j w‖)) z =
          ENNReal.ofReal 6 * ENNReal.ofReal (W_near z * ‖psiMode_d1 P τ j z‖) +
          ENNReal.ofReal 6 * ENNReal.ofReal (W_far z * ‖psiMode_d1 P τ j z‖) := fun z => by
        rw [← Finset.sum_filter_add_sum_filter_not P.squares (fun q => sinTilt q.angle ≤ 2 * (8 * Λ))]
        have hSfar_eq : P.squares.filter (fun q => ¬ sinTilt q.angle ≤ 2 * (8 * Λ)) = S_far := by
          ext q; simp only [S_far, Finset.mem_filter, not_le]
        rw [hSfar_eq]
        congr 1
        · rw [← ENNReal.ofReal_mul (by norm_num), show 6 * (W_near z * ‖psiMode_d1 P τ j z‖) =
              ∑ q ∈ S_near, (B34 q).indicator (fun _ => 6 * sinTilt q.angle * 1 * ‖psiMode_d1 P τ j z‖) z by
            dsimp only [W_near]; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hm : z ∈ B34 q <;> simp [hm]; ring]
          rw [ENNReal.ofReal_sum_of_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => by have := (sinTilt_bounds q.angle).1; positivity) z]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hle := (Finset.mem_filter.mp hq).2
          by_cases hm : z ∈ B34 q <;> simp [hm, hle]
        · rw [← ENNReal.ofReal_mul (by norm_num), show 6 * (W_far z * ‖psiMode_d1 P τ j z‖) =
              ∑ q ∈ S_far, (B34 q).indicator (fun _ => 6 * sinTilt q.angle * G_avg q * ‖psiMode_d1 P τ j z‖) z by
            dsimp only [W_far]; rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hm : z ∈ B34 q <;> simp [hm]; ring]
          rw [ENNReal.ofReal_sum_of_nonneg fun q _ => Set.indicator_nonneg (fun _ _ => by have := (sinTilt_bounds q.angle).1; have := (hGavg_r q).1; positivity) z]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hgt : ¬ sinTilt q.angle ≤ 2 * (8 * Λ) := not_le.mpr (Finset.mem_filter.mp hq).2
          by_cases hm : z ∈ B34 q <;> simp [hm, hgt]
      calc ∑ q ∈ P.squares, _
          ≤ ∑ q ∈ P.squares, ∫⁻ z, (B34 q).indicator (fun w => ENNReal.ofReal (6 * sinTilt q.angle *
              (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) * ‖psiMode_d1 P τ j w‖)) z :=
            Finset.sum_le_sum hq_e
        _ = ∫⁻ z, ∑ q ∈ P.squares, (B34 q).indicator (fun w => ENNReal.ofReal (6 * sinTilt q.angle *
              (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) * ‖psiMode_d1 P τ j w‖)) z := by
            have hm_q : ∀ q ∈ P.squares, Measurable (fun w => (B34 q).indicator (fun w => ENNReal.ofReal (6 * sinTilt q.angle *
                (if sinTilt q.angle ≤ 2 * (8 * Λ) then 1 else G_avg q) * ‖psiMode_d1 P τ j w‖)) w) := fun q _ =>
              Measurable.indicator (ENNReal.measurable_ofReal.comp (measurable_const.mul (hreg.2.1 j).norm.measurable)) (hB_m q)
            exact (lintegral_finset_sum_meas P.squares hm_q).symm
        _ = ∫⁻ z, (ENNReal.ofReal 6 * ENNReal.ofReal (W_near z * ‖psiMode_d1 P τ j z‖) +
              ENNReal.ofReal 6 * ENNReal.ofReal (W_far z * ‖psiMode_d1 P τ j z‖)) :=
            lintegral_congr hpt_sum
        _ = ENNReal.ofReal 6 * (∫⁻ z, ENNReal.ofReal (W_near z * ‖psiMode_d1 P τ j z‖)) +
            ENNReal.ofReal 6 * (∫⁻ z, ENNReal.ofReal (W_far z * ‖psiMode_d1 P τ j z‖)) := by
            have m1 : Measurable (fun z => ENNReal.ofReal 6 * ENNReal.ofReal (W_near z * ‖psiMode_d1 P τ j z‖)) :=
              (ENNReal.measurable_ofReal.comp (hWnear_m.mul (hreg.2.1 j).norm.measurable)).const_mul (ENNReal.ofReal 6)
            rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal 6 * ENNReal.ofReal (((23 / 2 : ℝ) * C_sob + (1701 / 5 : ℝ) * C_con ^ 2) * τ * D ^ 2) +
            ENNReal.ofReal 6 * ENNReal.ofReal ((11 / 3 : ℝ) * C_mask_tail * D + (1701 / 5 : ℝ) * C_con ^ 2 * τ * D ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hnear_pair bot_le) (mul_le_mul_of_nonneg_left hfar_pair bot_le)
        _ ≤ ENNReal.ofReal (22 * C_mask_tail * D + (69 * C_sob + 4084 * C_con ^ 2) * τ * D ^ 2) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by have := C_sob_pos; have := C_con_pos; positivity)
                (by have := C_mask_tail_pos; have := C_con_pos; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 0 ≤ C_con ^ 2 * τ * D ^ 2 := by have := C_con_pos; positivity
            linarith only [h1]
    exact (ENNReal.ofReal_le_ofReal_iff (by have := C_mask_tail_pos; have := C_sob_pos; have := C_con_pos; positivity)).mp hsum_e
  have hsum_all := Finset.sum_le_sum htile_4B
  simp only [Finset.sum_add_distrib] at hsum_all
  have h0 := hstrip_bound 0
  have h1 := hstrip_bound 1
  linarith only [hsum_all, hmix_sum, h0, h1]

/-- Term 2 of `diagonal_rigidity`: linear-in-waste bound on
`∑ q ∈ P.squares, ‖ψ_Q q * ∫_{q.openRegion} (G x - g0_avg q) * e^{2πi(x₀+x₁)}‖`. -/
private theorem diag_rigidity_term2 {L τ : ℝ} (_hL : 0 < L)
    (P : Packing L)
    {G g0 : (Fin 2 → ℝ) → ℝ} {d1 : Fin 2 → (Fin 2 → ℝ) → ℝ} {d2 : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hGc : Continuous G) (hg0c : Continuous g0) (hd1c : ∀ i, Continuous (d1 i)) (hd2c : ∀ i j, Continuous (d2 i j))
    (hGd1 : ∀ i x, HasDerivAt (fun s : ℝ => G (x + s • stdBasis2 i)) (d1 i x) 0)
    (hGd2 : ∀ i j x, HasDerivAt (fun s : ℝ => d1 i (x + s • stdBasis2 j)) (d2 i j x) 0)
    (hd2_L1 : ∀ i j, Integrable (d2 i j) volume ∧ ∫ x, |d2 i j x| ≤ C_mask_d2 * wastedArea P)
    (hI3_1 : ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x| ≤ C_mask_weighted * wastedArea P)
    (hI3_2 : ∀ i, ∑ q ∈ P.squares, sinTilt q.angle * ∫ x in q.openRegion, |d1 i x| ≤ C_mask_grad_w * wastedArea P)
    (hpsi_c : Continuous (psiMode P τ)) (hpsi_bd : ∀ x, ‖psiMode P τ x‖ ≤ 1) :
    let D := wastedArea P
    ∑ q ∈ P.squares,
      ‖(∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)‖ ≤
      (2 * C_mask_d2 + (11 / 10 : ℝ) * C_mask_weighted + (5 / 4 : ℝ) * C_mask_grad_w) * D := by
  intro D
  let e : (Fin 2 → ℝ) → ℂ := fun x => Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)
  have hec : Continuous e := Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 0).add (continuous_apply 1)))).mul continuous_const)
  have hen : ∀ x, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    rw [show (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * (x 0 + x 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hψQ_le1 : ∀ q : UnitSquare, ‖∫ y in q.openRegion, psiMode P τ y‖ ≤ 1 := fun q =>
    (norm_integral_le_integral_norm _).trans (by
      calc ∫ y in q.openRegion, ‖psiMode P τ y‖
          ≤ ∫ _y in q.openRegion, (1 : ℝ) :=
            setIntegral_mono_on ((hpsi_c.norm.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion)
              (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
              q.openRegion_measurableSet fun y _ => hpsi_bd y
        _ = 1 := by rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, smul_eq_mul, one_mul])
  have htile : ∀ q ∈ P.squares,
      ‖(∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x‖ ≤
      (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 * (∫ x in q.openRegion, |G x - g0 x|) +
      (5 / 8 : ℝ) * sinTilt q.angle * (∫ x in q.openRegion, |d1 0 x|) +
      (5 / 8 : ℝ) * sinTilt q.angle * (∫ x in q.openRegion, |d1 1 x|) +
      (1 / 2 : ℝ) * (∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|)) := fun q _ => by
    rw [norm_mul]
    refine ((mul_le_mul_of_nonneg_right (hψQ_le1 q) (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
    let G_avg : ℝ := ∫ y in q.openRegion, G y
    let g0_avg : ℝ := ∫ y in q.openRegion, g0 y
    let d0_avg : ℝ := ∫ y in q.openRegion, d1 0 y
    let d1_avg : ℝ := ∫ y in q.openRegion, d1 1 y
    let A_Q : (Fin 2 → ℝ) → ℝ := fun x => G_avg + d0_avg * (x 0 - q.center 0) + d1_avg * (x 1 - q.center 1)
    have hAc : Continuous A_Q :=
      (continuous_const.add (continuous_const.mul ((continuous_apply 0).sub continuous_const))).add
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))
    have hi_c : ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f → IntegrableOn f q.openRegion volume := fun f hf =>
      (hf.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
    have hsp : ∀ x, ((G x - g0_avg : ℝ) : ℂ) * e x =
        ((G_avg - g0_avg : ℝ) : ℂ) * e x + ((d0_avg : ℝ) : ℂ) * (((x 0 - q.center 0 : ℝ) : ℂ) * e x) +
        ((d1_avg : ℝ) : ℂ) * (((x 1 - q.center 1 : ℝ) : ℂ) * e x) + ((G x - A_Q x : ℝ) : ℂ) * e x := fun x => by
      dsimp only [A_Q]; push_cast; ring
    have i1 := hi_c (fun x => ((G_avg - g0_avg : ℝ) : ℂ) * e x) (continuous_const.mul hec)
    have i2 := hi_c (fun x => ((d0_avg : ℝ) : ℂ) * (((x 0 - q.center 0 : ℝ) : ℂ) * e x))
      (continuous_const.mul ((Complex.continuous_ofReal.comp ((continuous_apply 0).sub continuous_const)).mul hec))
    have i3 := hi_c (fun x => ((d1_avg : ℝ) : ℂ) * (((x 1 - q.center 1 : ℝ) : ℂ) * e x))
      (continuous_const.mul ((Complex.continuous_ofReal.comp ((continuous_apply 1).sub continuous_const)).mul hec))
    have i4 := hi_c (fun x => ((G x - A_Q x : ℝ) : ℂ) * e x) ((Complex.continuous_ofReal.comp (hGc.sub hAc)).mul hec)
    have i12 : IntegrableOn (fun x => ((G_avg - g0_avg : ℝ) : ℂ) * e x +
        ((d0_avg : ℝ) : ℂ) * (((x 0 - q.center 0 : ℝ) : ℂ) * e x)) q.openRegion volume := i1.add i2
    have i123 : IntegrableOn (fun x => ((G_avg - g0_avg : ℝ) : ℂ) * e x +
        ((d0_avg : ℝ) : ℂ) * (((x 0 - q.center 0 : ℝ) : ℂ) * e x) +
        ((d1_avg : ℝ) : ℂ) * (((x 1 - q.center 1 : ℝ) : ℂ) * e x)) q.openRegion volume := i12.add i3
    rw [setIntegral_congr_fun q.openRegion_measurableSet fun x _ => hsp x,
      integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hs1 : ‖((G_avg - g0_avg : ℝ) : ℂ) * ∫ x in q.openRegion, e x‖ ≤
        (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdiff : |G_avg - g0_avg| ≤ ∫ x in q.openRegion, |G x - g0 x| := by
        dsimp only [G_avg, g0_avg]
        rw [← integral_sub
          ((hGc.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion)
          ((hg0c.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion)]
        exact abs_integral_le_integral_abs
      have he_eq : ∫ x in q.openRegion, e x =
          Complex.exp (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I) * (mDiag q.angle : ℂ) := by
        have h := integral_cexp_openRegion_exact q 1 1
        simp only [Complex.ofReal_one, one_mul, neg_mul] at h
        rw [mDiag_eq_signed q.angle] at h
        simpa only [e, Complex.ofReal_add] using h
      have he_norm : ‖∫ x in q.openRegion, e x‖ ≤ (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 := by
        rw [he_eq, norm_mul, show ‖Complex.exp (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I)‖ = 1 by
          rw [show (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * (q.center 0 + q.center 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I], one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mDiag_bounds q.angle).1
      calc |G_avg - g0_avg| * ‖∫ x in q.openRegion, e x‖
          ≤ (∫ x in q.openRegion, |G x - g0 x|) * ((11 / 10 : ℝ) * (sinTilt q.angle) ^ 2) :=
            mul_le_mul hdiff he_norm (norm_nonneg _) (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => abs_nonneg _)
        _ = (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x| := by ring
    have hs2 : ‖((d0_avg : ℝ) : ℂ) * ∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x‖ ≤
        (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 0 x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlin := openRegion_lin_moment_cexp_le q 1 1 (by norm_num) (by norm_num) 0
      simp only [Complex.ofReal_one, one_mul] at hlin
      have hlin' : ‖∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x‖ ≤ (5 / 8 : ℝ) * sinTilt q.angle := by
        simpa only [e, Complex.ofReal_add] using hlin
      calc |d0_avg| * ‖∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x‖
          ≤ (∫ x in q.openRegion, |d1 0 x|) * ((5 / 8 : ℝ) * sinTilt q.angle) :=
            mul_le_mul abs_integral_le_integral_abs hlin' (norm_nonneg _) (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => abs_nonneg _)
        _ = (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 0 x| := by ring
    have hs3 : ‖((d1_avg : ℝ) : ℂ) * ∫ x in q.openRegion, ((x 1 - q.center 1 : ℝ) : ℂ) * e x‖ ≤
        (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 1 x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlin := openRegion_lin_moment_cexp_le q 1 1 (by norm_num) (by norm_num) 1
      simp only [Complex.ofReal_one, one_mul] at hlin
      have hlin' : ‖∫ x in q.openRegion, ((x 1 - q.center 1 : ℝ) : ℂ) * e x‖ ≤ (5 / 8 : ℝ) * sinTilt q.angle := by
        simpa only [e, Complex.ofReal_add] using hlin
      calc |d1_avg| * ‖∫ x in q.openRegion, ((x 1 - q.center 1 : ℝ) : ℂ) * e x‖
          ≤ (∫ x in q.openRegion, |d1 1 x|) * ((5 / 8 : ℝ) * sinTilt q.angle) :=
            mul_le_mul abs_integral_le_integral_abs hlin' (norm_nonneg _) (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => abs_nonneg _)
        _ = (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 1 x| := by ring
    have hs4 : ‖∫ x in q.openRegion, ((G x - A_Q x : ℝ) : ℂ) * e x‖ ≤
        (1 / 2 : ℝ) * ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) := by
      have hpoinc := poincare2D_L1_openRegion q hGc (hd1c 0) (hd1c 1)
        (hd2c 0 0) (hd2c 0 1) (hd2c 1 0) (hd2c 1 1)
        (hGd1 0) (hGd1 1) (hGd2 0 0) (hGd2 0 1) (hGd2 1 0) (hGd2 1 1)
      calc ‖∫ x in q.openRegion, ((G x - A_Q x : ℝ) : ℂ) * e x‖
          ≤ ∫ x in q.openRegion, ‖((G x - A_Q x : ℝ) : ℂ) * e x‖ := norm_integral_le_integral_norm _
        _ = ∫ x in q.openRegion, |G x - A_Q x| :=
            setIntegral_congr_fun q.openRegion_measurableSet fun x _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hen, mul_one]
        _ ≤ (1 / 2 : ℝ) * ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) := hpoinc
    have htri1 := norm_add_le (((G_avg - g0_avg : ℝ) : ℂ) * (∫ x in q.openRegion, e x) +
        ((d0_avg : ℝ) : ℂ) * (∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x) +
        ((d1_avg : ℝ) : ℂ) * (∫ x in q.openRegion, ((x 1 - q.center 1 : ℝ) : ℂ) * e x))
      (∫ x in q.openRegion, ((G x - A_Q x : ℝ) : ℂ) * e x)
    have htri2 := norm_add_le (((G_avg - g0_avg : ℝ) : ℂ) * (∫ x in q.openRegion, e x) +
        ((d0_avg : ℝ) : ℂ) * (∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x))
      (((d1_avg : ℝ) : ℂ) * ∫ x in q.openRegion, ((x 1 - q.center 1 : ℝ) : ℂ) * e x)
    have htri3 := norm_add_le (((G_avg - g0_avg : ℝ) : ℂ) * ∫ x in q.openRegion, e x)
      (((d0_avg : ℝ) : ℂ) * ∫ x in q.openRegion, ((x 0 - q.center 0 : ℝ) : ℂ) * e x)
    linarith only [htri1, htri2, htri3, hs1, hs2, hs3, hs4]
  have hsum_d2 : ∑ q ∈ P.squares, ∫ z in q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) ≤
      4 * C_mask_d2 * D := by
    have hi00 : Integrable (fun z => |d2 0 0 z|) volume := (hd2_L1 0 0).1.abs
    have hi01 : Integrable (fun z => |d2 0 1 z|) volume := (hd2_L1 0 1).1.abs
    have hi10 : Integrable (fun z => |d2 1 0 z|) volume := (hd2_L1 1 0).1.abs
    have hi11 : Integrable (fun z => |d2 1 1 z|) volume := (hd2_L1 1 1).1.abs
    have hi00_01 : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z|) volume := hi00.add hi01
    have hi00_10 : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z|) volume := hi00_01.add hi10
    have hH_int : Integrable (fun z => |d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) volume := hi00_10.add hi11
    rw [← integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint (fun _ _ => hH_int.integrableOn)]
    calc ∫ z in ⋃ q ∈ P.squares, q.openRegion, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|)
        ≤ ∫ z, (|d2 0 0 z| + |d2 0 1 z| + |d2 1 0 z| + |d2 1 1 z|) :=
          setIntegral_le_integral hH_int (Eventually.of_forall fun _ => by positivity)
      _ = (∫ z, |d2 0 0 z|) + (∫ z, |d2 0 1 z|) + (∫ z, |d2 1 0 z|) + (∫ z, |d2 1 1 z|) := by
          rw [integral_add hi00_10 hi11, integral_add hi00_01 hi10, integral_add hi00 hi01]
      _ ≤ 4 * C_mask_d2 * D := by linarith only [(hd2_L1 0 0).2, (hd2_L1 0 1).2, (hd2_L1 1 0).2, (hd2_L1 1 1).2]
  have hsum := Finset.sum_le_sum htile
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hA : ∑ q ∈ P.squares, (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x| ≤ (11 / 10 : ℝ) * C_mask_weighted * D := by
    have heq : (∑ q ∈ P.squares, (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x|) =
        (11 / 10 : ℝ) * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 * ∫ x in q.openRegion, |G x - g0 x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; linarith only [hI3_1]
  have hB0 : ∑ q ∈ P.squares, (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 0 x| ≤ (5 / 8 : ℝ) * C_mask_grad_w * D := by
    have heq : (∑ q ∈ P.squares, (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 0 x|) =
        (5 / 8 : ℝ) * ∑ q ∈ P.squares, sinTilt q.angle * ∫ x in q.openRegion, |d1 0 x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; linarith only [hI3_2 0]
  have hB1 : ∑ q ∈ P.squares, (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 1 x| ≤ (5 / 8 : ℝ) * C_mask_grad_w * D := by
    have heq : (∑ q ∈ P.squares, (5 / 8 : ℝ) * sinTilt q.angle * ∫ x in q.openRegion, |d1 1 x|) =
        (5 / 8 : ℝ) * ∑ q ∈ P.squares, sinTilt q.angle * ∫ x in q.openRegion, |d1 1 x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]; linarith only [hI3_2 1]
  linarith only [hsum, hA, hB0, hB1, hsum_d2]

/-- Main-term signal extraction for `diagonal_rigidity`: extracts
`(93/100) * ∑_{sinTilt ≤ Λ} (unsignedTilt q.angle)^2` from `-Re (∑ q, g0_avg q * ψ_Q q * ∫_q e)`. -/
private theorem diag_rigidity_main_term {L τ Λ : ℝ}
    (hL : 0 < L) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 32) (hΛ0 : 0 < Λ) (hΛ_hi : Λ ≤ 1 / 1600) (hτ_sq : τ ^ 2 = Λ)
    (P : Packing L) {g0 : (Fin 2 → ℝ) → ℝ}
    (hg0c : Continuous g0) (hg0r : ∀ x, 0 ≤ g0 x ∧ g0 x ≤ 1)
    (hI2_1 : ∀ q ∈ P.squares, 8 * Λ ≤ sinTilt q.angle → ∀ x ∈ q.openRegion, g0 x = 0)
    (hI2_2 : ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ (8 * Λ) / 8),
      (1 - ∫ x in q.openRegion, g0 x) * (sinTilt q.angle) ^ 2 ≤ (1 / 256 : ℝ) * C_con * wastedArea P) :
    let D := wastedArea P
    (93 / 100 : ℝ) * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ), (unsignedTilt q.angle) ^ 2 ≤
      -(∑ q ∈ P.squares,
        (((∫ y in q.openRegion, g0 y : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
          ∫ x in q.openRegion, Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)).re +
      (1 / 64 : ℝ) * C_con * D + ((11 / 10 : ℝ) * C_mode + (22 / 5 : ℝ) * C_pred) * τ * D ^ 2 := by
  intro D
  classical
  have hΛ'0 : 0 < 4 * Λ := by positivity
  have hΛ'_le_τ : 4 * Λ ≤ τ := by
    have hτ40 : τ ≤ 1 / 40 := by nlinarith only [hτ_sq, hΛ_hi, hτ0]
    nlinarith only [hτ_sq, hτ40, hτ0]
  have hsm := smoothed_mode_bounds hL hτ0 hτ1 hΛ'0 hΛ'_le_τ P
  have hpred := weighted_phase_prediction_error hL hΛ'0 hτ0 hτ1 P
  have hu_props := uHoriz_uVert_props P
  have hpsi_c : Continuous (psiMode P τ) := hsm.1.1
  have huPred_norm : ∀ y, ‖uPred P τ y‖ = 1 := fun y => by
    unfold uPred
    rw [show (2 * Real.pi * ((phiHoriz P τ y + phiVert P τ y : ℝ) : ℂ) * Complex.I : ℂ) =
      ((2 * Real.pi * (phiHoriz P τ y + phiVert P τ y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let e_c : UnitSquare → ℂ := fun q => Complex.exp (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I)
  have hec_norm : ∀ q, ‖e_c q‖ = 1 := fun q => by
    dsimp only [e_c]
    rw [show (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I : ℂ) =
      ((2 * Real.pi * (q.center 0 + q.center 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let g0_avg : UnitSquare → ℝ := fun q => ∫ y in q.openRegion, g0 y
  have hg0_range : ∀ q, 0 ≤ g0_avg q ∧ g0_avg q ≤ 1 := fun q =>
    ⟨setIntegral_nonneg q.openRegion_measurableSet fun _ _ => (hg0r _).1,
     by calc ∫ y in q.openRegion, g0 y ≤ ∫ _y in q.openRegion, (1 : ℝ) :=
              setIntegral_mono_on ((hg0c.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion)
                (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
                q.openRegion_measurableSet fun _ _ => (hg0r _).2
          _ = 1 := by rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul]⟩
  have hre_tile : ∀ q : UnitSquare,
      -((((g0_avg q : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
        ∫ x in q.openRegion, Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)).re =
      g0_avg q * (-mDiag q.angle) * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) := fun q => by
    have heq := integral_cexp_openRegion_exact q 1 1
    simp only [Complex.ofReal_one, one_mul, neg_mul] at heq
    rw [mDiag_eq_signed q.angle] at heq
    have heq' : ∫ x in q.openRegion, Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I) =
        e_c q * (mDiag q.angle : ℂ) := by simpa only [e_c, Complex.ofReal_add] using heq
    rw [heq']
    have hmul_assoc : ((g0_avg q : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y) * (e_c q * (mDiag q.angle : ℂ)) =
        (((g0_avg q * mDiag q.angle : ℝ) : ℂ)) * ∫ y in q.openRegion, (psiMode P τ y * e_c q) := by
      rw [integral_mul_const]; push_cast; ring
    rw [hmul_assoc, Complex.re_ofReal_mul]
    have hi : IntegrableOn (fun y => psiMode P τ y * e_c q) q.openRegion volume :=
      ((hpsi_c.mul continuous_const).continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
    have hre_comm : (∫ y in q.openRegion, psiMode P τ y * e_c q).re =
        ∫ y in q.openRegion, (psiMode P τ y * e_c q).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hi).symm
    rw [hre_comm]; ring
  let errF : (Fin 2 → ℝ) → ℝ := fun y =>
    (rhoLambda P (4 * Λ) y) ^ 2 *
      (‖psiMode P τ y - uPred P τ y‖ + ‖uHoriz P y * uVert P y - wHoriz P τ y * wVert P τ y‖)
  have herrF_int : Integrable errF volume ∧ ∫ y, errF y ≤ (C_mode + 4 * C_pred) * τ * D ^ 2 := by
    have hsp : errF = fun y => (rhoLambda P (4 * Λ) y) ^ 2 * ‖psiMode P τ y - uPred P τ y‖ +
        (rhoLambda P (4 * Λ) y) ^ 2 * ‖uHoriz P y * uVert P y - wHoriz P τ y * wVert P τ y‖ := funext fun y => mul_add _ _ _
    rw [hsp]
    refine ⟨hsm.2.2.2.1.1.add hpred.2.1, ?_⟩
    rw [integral_add hsm.2.2.2.1.1 hpred.2.1]
    have h4 : 4 * Λ / τ = 4 * τ := by rw [← hτ_sq]; field_simp [hτ0.ne']
    have h2 := hpred.2.2; rw [h4] at h2
    linarith only [hsm.2.2.2.1.2, h2]
  have htile_lb : ∀ q ∈ P.squares,
      (if sinTilt q.angle ≤ Λ then (93 / 100 : ℝ) * g0_avg q * (unsignedTilt q.angle) ^ 2 else 0) ≤
      g0_avg q * (-mDiag q.angle) * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) +
      (11 / 10 : ℝ) * ∫ y in q.openRegion, errF y := fun q hq => by
    by_cases hbig : 8 * Λ ≤ sinTilt q.angle
    · have hg0z : g0_avg q = 0 := by
        dsimp only [g0_avg]
        rw [setIntegral_congr_fun q.openRegion_measurableSet (hI2_1 q hq hbig), integral_zero]
      have hnot : ¬ sinTilt q.angle ≤ Λ := by linarith only [hbig, hΛ0]
      simp only [hnot, ↓reduceIte, hg0z, zero_mul, zero_add]
      exact mul_nonneg (by norm_num) (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mul_nonneg (sq_nonneg _) (by positivity))
    · push Not at hbig
      have hθ := unsignedTilt_bounds q.angle
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
      have hθ2s : unsignedTilt q.angle ≤ 2 * sinTilt q.angle := by nlinarith only [hθ.2.2.2.2.2, hpi, (sinTilt_bounds q.angle).1]
      have hθ_small : unsignedTilt q.angle ≤ 1 / 20 := by linarith only [hθ2s, hbig, hΛ_hi]
      have hm_neg : (98 / 100 : ℝ) * (unsignedTilt q.angle) ^ 2 ≤ -mDiag q.angle := by linarith only [(mDiag_bounds q.angle).2 hθ_small]
      have hm_nn : 0 ≤ -mDiag q.angle := le_trans (by positivity) hm_neg
      have hm_hi : -mDiag q.angle ≤ (11 / 10 : ℝ) * (sinTilt q.angle) ^ 2 := by
        have habs := (mDiag_bounds q.angle).1
        have hneg : -mDiag q.angle ≤ |mDiag q.angle| := neg_le_abs _
        linarith only [hneg, habs]
      have hpt_re : ∀ y ∈ q.openRegion,
          (19 / 20 : ℝ) - (‖psiMode P τ y - uPred P τ y‖ + ‖uHoriz P y * uVert P y - wHoriz P τ y * wVert P τ y‖) ≤
            (psiMode P τ y * e_c q).re := fun y hy => by
        have hyb := openRegion_subset_squareBox_threeQuarters q hy
        have huHV : uHoriz P y * uVert P y =
            Complex.exp (2 * Real.pi * ((y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1 : ℝ) : ℂ) * Complex.I) := by
          rw [(hu_props.2.2.2.1 q hq y hy).1, (hu_props.2.2.2.1 q hq y hy).2, ← Complex.exp_add]
          have harg : 2 * Real.pi * (y 0 - q.canonLocal y 0 - 1 / 2) * Complex.I +
              2 * Real.pi * (y 1 - q.canonLocal y 1 - 1 / 2) * Complex.I =
              2 * Real.pi * ((y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1 : ℝ) : ℂ) * Complex.I +
              ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hΔ_bd : |(y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1) - (q.center 0 + q.center 1)| ≤ (3 / 2 : ℝ) * sinTilt q.angle := by
          have hcs := cosTilt_sq_add_sinTilt_sq q.angle
          have hb := sinTilt_bounds q.angle
          have h1mc : 0 ≤ 1 - cosTilt q.angle ∧ 1 - cosTilt q.angle ≤ sinTilt q.angle := by
            have hnn : 0 ≤ cosTilt q.angle := le_trans (by positivity) hb.2.2.1
            have hle1 : sinTilt q.angle ≤ 1 := hb.2.1.trans (div_le_one_of_le₀
              (by calc (1 : ℝ) = Real.sqrt 1 := by simp
                    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
            exact ⟨by linarith only [hb.2.2.2], by nlinarith only [hcs, hnn, hb.1, hle1]⟩
          have hform : (y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1) - (q.center 0 + q.center 1) =
              ((1 - cosTilt q.angle) + signedSin q.angle) * (y 0 - q.center 0) +
              ((1 - cosTilt q.angle) - signedSin q.angle) * (y 1 - q.center 1) := by
            unfold UnitSquare.canonLocal; simp [vec2]; ring
          rw [hform]
          have htri := abs_add_le (((1 - cosTilt q.angle) + signedSin q.angle) * (y 0 - q.center 0))
            (((1 - cosTilt q.angle) - signedSin q.angle) * (y 1 - q.center 1))
          rw [abs_mul, abs_mul] at htri
          have hsum_abs : |(1 - cosTilt q.angle) + signedSin q.angle| + |(1 - cosTilt q.angle) - signedSin q.angle| =
              2 * sinTilt q.angle := by
            rcases le_total 0 (signedSin q.angle) with hs | hs
            · have heq : sinTilt q.angle = signedSin q.angle := by rw [← abs_signedSin_eq, abs_of_nonneg hs]
              rw [abs_of_nonneg (by linarith only [h1mc.1, hs]), abs_of_nonpos (by linarith only [h1mc.2, heq])]; linarith only [heq]
            · have heq : sinTilt q.angle = -signedSin q.angle := by rw [← abs_signedSin_eq, abs_of_nonpos hs]
              rw [abs_of_nonpos (by linarith only [h1mc.2, heq]), abs_of_nonneg (by linarith only [h1mc.1, hs])]; linarith only [heq]
          have hm1 := mul_le_mul_of_nonneg_left hyb.1 (abs_nonneg ((1 - cosTilt q.angle) + signedSin q.angle))
          have hm2 := mul_le_mul_of_nonneg_left hyb.2 (abs_nonneg ((1 - cosTilt q.angle) - signedSin q.angle))
          linarith only [htri, hm1, hm2, hsum_abs]
        have he_diff : ‖e_c q - uHoriz P y * uVert P y‖ ≤ 1 / 20 := by
          rw [huHV]; dsimp only [e_c]
          let Δ : ℝ := (y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1) - (q.center 0 + q.center 1)
          have hfac : Complex.exp (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (2 * Real.pi * ((y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1 : ℝ) : ℂ) * Complex.I) =
              -(Complex.exp (2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((2 * Real.pi * Δ : ℝ) : ℂ) * Complex.I) - 1)) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            have harg : 2 * Real.pi * ((q.center 0 + q.center 1 : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * Δ : ℝ) : ℂ) * Complex.I =
                2 * Real.pi * ((y 0 - q.canonLocal y 0 + y 1 - q.canonLocal y 1 : ℝ) : ℂ) * Complex.I := by
              dsimp only [Δ]; push_cast; ring
            rw [harg]; ring
          rw [hfac, norm_neg, norm_mul, hec_norm q, one_mul]
          have h1 := norm_cexp_I_sub_one_le (2 * Real.pi * Δ)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
          have hpi63 : 2 * Real.pi ≤ 63 / 10 := by linarith only [Real.pi_lt_d2]
          have hΔ_num : |Δ| ≤ 3 / 400 := by dsimp only [Δ]; linarith only [hΔ_bd, hbig, hΛ_hi]
          nlinarith only [h1, hΔ_num, hpi63, abs_nonneg Δ, Real.pi_pos]
        have hdecomp : psiMode P τ y * e_c q - 1 =
            (psiMode P τ y - uPred P τ y) * e_c q +
            uPred P τ y * (e_c q - uHoriz P y * uVert P y) +
            (uHoriz P y * uVert P y * uPred P τ y - 1) := by ring
        have hdist : ‖psiMode P τ y * e_c q - 1‖ ≤
            ‖psiMode P τ y - uPred P τ y‖ + 1 / 20 + ‖uHoriz P y * uVert P y - wHoriz P τ y * wVert P τ y‖ := by
          rw [hdecomp]
          have h1 := norm_add_le ((psiMode P τ y - uPred P τ y) * e_c q + uPred P τ y * (e_c q - uHoriz P y * uVert P y))
            (uHoriz P y * uVert P y * uPred P τ y - 1)
          have h2 := norm_add_le ((psiMode P τ y - uPred P τ y) * e_c q) (uPred P τ y * (e_c q - uHoriz P y * uVert P y))
          rw [hpred.1 y] at h1
          rw [norm_mul, hec_norm q, mul_one, norm_mul, huPred_norm y, one_mul] at h2
          linarith only [h1, h2, he_diff]
        have hre_ge : 1 - (psiMode P τ y * e_c q).re ≤ ‖psiMode P τ y * e_c q - 1‖ := by
          have h1 : ((1 : ℂ) - psiMode P τ y * e_c q).re ≤ ‖(1 : ℂ) - psiMode P τ y * e_c q‖ := Complex.re_le_norm _
          rw [norm_sub_rev] at h1; simpa using h1
        linarith only [hre_ge, hdist]
      have hrho_eq : ∀ y ∈ q.openRegion, rhoLambda P (4 * Λ) y = sinTilt q.angle := fun y hy => by
        unfold rhoLambda tileField
        rw [Finset.sum_eq_single q
          (fun q' hq' hne => Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (P.pairwiseDisjoint hq' hq hne) h hy) _)
          (fun h => absurd hq h), Set.indicator_of_mem hy]
        unfold truncSinWeight; exact min_eq_left (by linarith only [hbig])
      have havg_re : (19 / 20 : ℝ) * (sinTilt q.angle) ^ 2 ≤
          (sinTilt q.angle) ^ 2 * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) +
          ∫ y in q.openRegion, errF y := by
        have hpt_s : ∀ y ∈ q.openRegion,
            (19 / 20 : ℝ) * (sinTilt q.angle) ^ 2 ≤ (sinTilt q.angle) ^ 2 * (psiMode P τ y * e_c q).re + errF y := fun y hy => by
          dsimp only [errF]; rw [hrho_eq y hy]
          have := mul_le_mul_of_nonneg_left (hpt_re y hy) (sq_nonneg (sinTilt q.angle))
          linarith only [this]
        have hiL : IntegrableOn (fun _ : Fin 2 → ℝ => (19 / 20 : ℝ) * (sinTilt q.angle) ^ 2) q.openRegion volume :=
          integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top)
        have hiR1 : IntegrableOn (fun y => (sinTilt q.angle) ^ 2 * (psiMode P τ y * e_c q).re) q.openRegion volume :=
          ((continuous_const.mul (Complex.continuous_re.comp (hpsi_c.mul continuous_const))).continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
        have hiR2 : IntegrableOn errF q.openRegion volume := herrF_int.1.integrableOn
        have hiR12 : IntegrableOn (fun y => (sinTilt q.angle) ^ 2 * (psiMode P τ y * e_c q).re + errF y) q.openRegion volume := hiR1.add hiR2
        have hint_le := setIntegral_mono_on hiL hiR12 q.openRegion_measurableSet hpt_s
        rw [setIntegral_const, Measure.real, q.volume_openRegion, ENNReal.toReal_one, one_smul,
          integral_add hiR1 hiR2, integral_const_mul] at hint_le
        exact hint_le
      have hscaled : (19 / 20 : ℝ) * g0_avg q * (-mDiag q.angle) ≤
          g0_avg q * (-mDiag q.angle) * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) +
          (11 / 10 : ℝ) * ∫ y in q.openRegion, errF y := by
        by_cases hs0 : sinTilt q.angle = 0
        · have hm0 : -mDiag q.angle = 0 := by rw [hs0] at hm_hi; linarith only [hm_nn, hm_hi]
          rw [hm0]; simp only [mul_zero, zero_mul, zero_add]
          exact mul_nonneg (by norm_num) (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mul_nonneg (sq_nonneg _) (by positivity))
        · have hs2_pos : 0 < (sinTilt q.angle) ^ 2 := sq_pos_of_ne_zero hs0
          have hcoef_nn : 0 ≤ g0_avg q * (-mDiag q.angle) / (sinTilt q.angle) ^ 2 :=
            div_nonneg (mul_nonneg (hg0_range q).1 hm_nn) hs2_pos.le
          have hcoef_le : g0_avg q * (-mDiag q.angle) / (sinTilt q.angle) ^ 2 ≤ 11 / 10 := by
            rw [div_le_iff₀ hs2_pos]
            have h1 := mul_le_mul (hg0_range q).2 hm_hi hm_nn zero_le_one
            linarith only [h1]
          have hmul := mul_le_mul_of_nonneg_left havg_re hcoef_nn
          have hL_eq : g0_avg q * (-mDiag q.angle) / (sinTilt q.angle) ^ 2 * ((19 / 20 : ℝ) * (sinTilt q.angle) ^ 2) =
              (19 / 20 : ℝ) * g0_avg q * (-mDiag q.angle) := by field_simp [hs2_pos.ne']
          have hR1_eq : g0_avg q * (-mDiag q.angle) / (sinTilt q.angle) ^ 2 *
              ((sinTilt q.angle) ^ 2 * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re)) =
              g0_avg q * (-mDiag q.angle) * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hs2_pos.ne']
          rw [mul_add, hL_eq, hR1_eq] at hmul
          have herr_nn : 0 ≤ ∫ y in q.openRegion, errF y :=
            setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
          have hR2_le : g0_avg q * (-mDiag q.angle) / (sinTilt q.angle) ^ 2 * (∫ y in q.openRegion, errF y) ≤
              (11 / 10 : ℝ) * ∫ y in q.openRegion, errF y := mul_le_mul_of_nonneg_right hcoef_le herr_nn
          linarith only [hmul, hR2_le]
      split_ifs with hle
      · have h1 := mul_le_mul_of_nonneg_left hm_neg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) (hg0_range q).1)
        have hnn_gθ : 0 ≤ g0_avg q * (unsignedTilt q.angle) ^ 2 := mul_nonneg (hg0_range q).1 (sq_nonneg _)
        linarith only [h1, hscaled, hnn_gθ]
      · have hnn : 0 ≤ (19 / 20 : ℝ) * g0_avg q * (-mDiag q.angle) := mul_nonneg (mul_nonneg (by norm_num) (hg0_range q).1) hm_nn
        linarith only [hnn, hscaled]
  have hsum_lb := Finset.sum_le_sum htile_lb
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lb
  have hre_sum : -(∑ q ∈ P.squares,
      (((g0_avg q : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
        ∫ x in q.openRegion, Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)).re =
      ∑ q ∈ P.squares, g0_avg q * (-mDiag q.angle) * (∫ y in q.openRegion, (psiMode P τ y * e_c q).re) := by
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => hre_tile q
  have herr_sum : ∑ q ∈ P.squares, ∫ y in q.openRegion, errF y ≤ (C_mode + 4 * C_pred) * τ * D ^ 2 := by
    rw [← integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint (fun _ _ => herrF_int.1.integrableOn)]
    exact (setIntegral_le_integral herrF_int.1 (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (by positivity))).trans herrF_int.2
  have hcollar : (93 / 100 : ℝ) * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ), (unsignedTilt q.angle) ^ 2 -
      ∑ q ∈ P.squares, (if sinTilt q.angle ≤ Λ then (93 / 100 : ℝ) * g0_avg q * (unsignedTilt q.angle) ^ 2 else 0) ≤
      (1 / 64 : ℝ) * C_con * D := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hfilt_eq : P.squares.filter (fun q => sinTilt q.angle ≤ (8 * Λ) / 8) =
        P.squares.filter (fun q => sinTilt q.angle ≤ Λ) := by congr 1; ext q; ring_nf
    rw [hfilt_eq] at hI2_2
    have h4 : ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ),
        ((93 / 100 : ℝ) * (unsignedTilt q.angle) ^ 2 - (93 / 100 : ℝ) * g0_avg q * (unsignedTilt q.angle) ^ 2) ≤
        4 * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ),
          (1 - g0_avg q) * (sinTilt q.angle) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
      have hθ := unsignedTilt_bounds q.angle
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
      have hθ2s : unsignedTilt q.angle ≤ 2 * sinTilt q.angle := by nlinarith only [hθ.2.2.2.2.2, hpi, (sinTilt_bounds q.angle).1]
      have hsq : (unsignedTilt q.angle) ^ 2 ≤ 4 * (sinTilt q.angle) ^ 2 := by nlinarith only [hθ.1, hθ2s]
      have h1mg : 0 ≤ 1 - g0_avg q := by linarith only [(hg0_range q).2]
      nlinarith only [h1mg, hsq]
    dsimp only [g0_avg] at h4; linarith only [h4, hI2_2]
  rw [hre_sum]; linarith only [hsum_lb, herr_sum, hcollar]

/-! ## Section 3: Main Theorems (`diagonal_rigidity`, `phase_defect_area_bound`, `A_003_card_bound`) -/

/-- **Diagonal Rigidity (`diagonal_rigidity`)**: for every `k ≥ 2`, `δ ∈ (0, 1/2]`,
packing `P : Packing (k - δ)`, and `δ^2 / (k - δ)^2 ≤ Λ ≤ 1 / 1600`,
`∑_{sinTilt q.angle ≤ Λ} (unsignedTilt q.angle)^2 ≤ (100/93) * δ^2 + C_rig1 * D + C_rig2 * √Λ * D^2`. -/
theorem diagonal_rigidity {k : ℕ} (hk : 2 ≤ k) {δ Λ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ))
    (hΛ_lo : δ ^ 2 / ((k : ℝ) - δ) ^ 2 ≤ Λ) (hΛ_hi : Λ ≤ 1 / 1600) :
    let D := wastedArea P
    ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ), (unsignedTilt q.angle) ^ 2 ≤
      (100 / 93 : ℝ) * δ ^ 2 + C_rig1 * D + C_rig2 * Real.sqrt Λ * D ^ 2 := by
  intro D
  classical
  let L : ℝ := (k : ℝ) - δ
  let τ : ℝ := Real.sqrt Λ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_lo
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr hΛ0
  have hτ_sq : τ ^ 2 = Λ := Real.sq_sqrt hΛ0.le
  have hτ_le40 : τ ≤ 1 / 40 := by
    calc τ = Real.sqrt Λ := rfl
      _ ≤ Real.sqrt ((1 / 40 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hΛ_hi])
      _ = 1 / 40 := Real.sqrt_sq (by norm_num)
  have hτ1 : τ ≤ 1 / 32 := hτ_le40.trans (by norm_num)
  have ha0 : 0 < 8 * Λ := by positivity
  have ha1 : 8 * Λ ≤ 1 / 8 := by linarith only [hΛ_hi]
  have hΛ'0 : 0 < 4 * Λ := by positivity
  have hΛ'_le_τ : 4 * Λ ≤ τ := by nlinarith only [hτ_sq, hτ_le40, hτ0]
  have hreg := (smoothed_mode_bounds hL hτ0 hτ1 hΛ'0 hΛ'_le_τ P).1
  rcases levelSetMask_bundle hL ha0 ha1 P with
    ⟨G, g0, d1, d2, _d3, hCont, hProps, hDeriv, hI1, hI2, hI3, hI4⟩
  have hStepA := diag_rigidity_ibp_upper hk hδ0 hδ1 P hΛ_lo hΛ_hi
    hCont.1 hCont.2.2.1 hCont.2.2.2.1 hProps.1 hProps.2.2.1
    hDeriv.1 hDeriv.2.1 hI1.1 hI1.2.1 hI1.2.2.1
  have hTerm4A := diag_rigidity_term4A hL hτ0 hτ1 hΛ0 hΛ_hi hτ_sq P
    hCont.1 hCont.2.2.1 hCont.2.2.2.1 hProps.2.2.1
    hDeriv.1 hDeriv.2.1 hI1.1 hI1.2.1 hI1.2.2.1
  have hTerm4B := diag_rigidity_term4B hL hτ0 hτ1 hΛ0 hΛ_hi hτ_sq P
    hCont.1 hProps.1 hI4
  have hTerm2 := diag_rigidity_term2 hL P hCont.1 hCont.2.1 hCont.2.2.1 hCont.2.2.2.1
    hDeriv.1 hDeriv.2.1 hI1.2.2.1 hI3.1 hI3.2 hreg.1 hreg.2.2.2.1
  have hMain := diag_rigidity_main_term hL hτ0 hτ1 hΛ0 hΛ_hi hτ_sq P
    hCont.2.1 hProps.2.1 hI2.1 hI2.2
  let e : (Fin 2 → ℝ) → ℂ := fun x => Complex.exp (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I)
  have hec : Continuous e := Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 0).add (continuous_apply 1)))).mul continuous_const)
  have hen : ∀ x, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    rw [show (2 * Real.pi * ((x 0 + x 1 : ℝ) : ℂ) * Complex.I : ℂ) = ((2 * Real.pi * (x 0 + x 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let Fbox : (Fin 2 → ℝ) → ℂ := fun x => (G x : ℂ) * psiMode P τ x * e x
  have hFbox_c : Continuous Fbox := ((Complex.continuous_ofReal.comp hCont.1).mul hreg.1).mul hec
  have hFbox_box : IntegrableOn Fbox (box0L L) volume :=
    hFbox_c.continuousOn.integrableOn_compact (box0L_isCompact L)
  have hFbox_void : IntegrableOn Fbox P.void volume := hFbox_box.mono_set Set.sdiff_subset
  have hFbox_q : ∀ q ∈ P.squares, IntegrableOn Fbox q.openRegion volume := fun q hq =>
    hFbox_box.mono_set (P.inBox q hq)
  have hunion_m : MeasurableSet (⋃ q ∈ P.squares, q.openRegion) :=
    Finset.measurableSet_biUnion P.squares fun q _ => q.openRegion_measurableSet
  have hunion_sub : ⋃ q ∈ P.squares, q.openRegion ⊆ box0L L := Set.iUnion₂_subset P.inBox
  have hbox_eq : box0L L = P.void ∪ ⋃ q ∈ P.squares, q.openRegion := by
    unfold Packing.void; exact (Set.sdiff_union_of_subset hunion_sub).symm
  have hdisj_void : Disjoint P.void (⋃ q ∈ P.squares, q.openRegion) := Set.disjoint_sdiff_left
  have hbox_split : ∫ x in box0L L, Fbox x = (∫ x in P.void, Fbox x) + ∑ q ∈ P.squares, ∫ x in q.openRegion, Fbox x := by
    rw [hbox_eq, setIntegral_union hdisj_void hunion_m hFbox_void (hFbox_box.mono_set hunion_sub),
      integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint hFbox_q]
  have hvoid_bd : ‖∫ x in P.void, Fbox x‖ ≤ D := by
    have hvoid_m : MeasurableSet P.void := (box0L_measurableSet L).diff hunion_m
    have hvol_void : volume P.void = ENNReal.ofReal D := (P.volume_void_eq_wastedArea hL.le).2
    calc ‖∫ x in P.void, Fbox x‖ ≤ ∫ x in P.void, ‖Fbox x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x in P.void, (1 : ℝ) :=
          setIntegral_mono_on hFbox_void.norm (integrableOn_const (by rw [hvol_void]; exact ENNReal.ofReal_ne_top))
            hvoid_m fun x _ => by
            dsimp only [Fbox]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hProps.1 x).1, hen, mul_one]
            exact (mul_le_mul (hProps.1 x).2 (hreg.2.2.2.1 x) (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      _ = D := by rw [setIntegral_const, Measure.real, hvol_void, ENNReal.toReal_ofReal hD_nn, smul_eq_mul, mul_one]
  -- Exact per-tile algebraic identity: `Fbox = Main + Term2 + Term4A + Term4B`
  have htile_split : ∀ q ∈ P.squares,
      ∫ x in q.openRegion, Fbox x =
        ((((∫ y in q.openRegion, g0 y : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
          ∫ x in q.openRegion, e x) +
        ((∫ y in q.openRegion, psiMode P τ y) *
          ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x) +
        (∫ x in q.openRegion,
          ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x) +
        (((∫ y in q.openRegion, G y : ℝ) : ℂ) *
          ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x) := fun q _ => by
    let ψ_Q : ℂ := ∫ y in q.openRegion, psiMode P τ y
    let g0_avg : ℝ := ∫ y in q.openRegion, g0 y
    let G_avg : ℝ := ∫ y in q.openRegion, G y
    have hi_c : ∀ f : (Fin 2 → ℝ) → ℂ, Continuous f → IntegrableOn f q.openRegion volume := fun f hf =>
      (hf.continuousOn.integrableOn_compact q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
    let f1 : (Fin 2 → ℝ) → ℂ := fun x => ((g0_avg : ℝ) : ℂ) * ψ_Q * e x
    let f2 : (Fin 2 → ℝ) → ℂ := fun x => ψ_Q * (((G x - g0_avg : ℝ) : ℂ) * e x)
    let f3 : (Fin 2 → ℝ) → ℂ := fun x => ((G x - G_avg : ℝ) : ℂ) * (psiMode P τ x - ψ_Q) * e x
    let f4 : (Fin 2 → ℝ) → ℂ := fun x => ((G_avg : ℝ) : ℂ) * ((psiMode P τ x - ψ_Q) * e x)
    have hf1 : IntegrableOn f1 q.openRegion volume := hi_c _ (continuous_const.mul hec)
    have hf2 : IntegrableOn f2 q.openRegion volume :=
      hi_c _ (continuous_const.mul ((Complex.continuous_ofReal.comp (hCont.1.sub continuous_const)).mul hec))
    have hf3 : IntegrableOn f3 q.openRegion volume :=
      hi_c _ (((Complex.continuous_ofReal.comp (hCont.1.sub continuous_const)).mul (hreg.1.sub continuous_const)).mul hec)
    have hf4 : IntegrableOn f4 q.openRegion volume :=
      hi_c _ (continuous_const.mul ((hreg.1.sub continuous_const).mul hec))
    have hpt_eq : ∀ x, Fbox x = f1 x + f2 x + f3 x + f4 x := fun x => by
      dsimp only [Fbox, f1, f2, f3, f4, ψ_Q, g0_avg, G_avg]
      rw [Complex.ofReal_sub (G x), Complex.ofReal_sub (G x)]; ring
    have hf12 : IntegrableOn (fun x => f1 x + f2 x) q.openRegion volume := hf1.add hf2
    have hf123 : IntegrableOn (fun x => f1 x + f2 x + f3 x) q.openRegion volume := hf12.add hf3
    rw [setIntegral_congr_fun q.openRegion_measurableSet fun x _ => hpt_eq x,
      integral_add hf123 hf4, integral_add hf12 hf3, integral_add hf1 hf2]
    dsimp only [f1, f2, f3, f4, ψ_Q, g0_avg, G_avg]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hsum_ident :
      ∑ q ∈ P.squares,
        ((((∫ y in q.openRegion, g0 y : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
          ∫ x in q.openRegion, e x) =
      (∫ x in box0L L, Fbox x) - (∫ x in P.void, Fbox x) -
      (∑ q ∈ P.squares, (∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x) -
      (∑ q ∈ P.squares, ∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x) -
      (∑ q ∈ P.squares, ((∫ y in q.openRegion, G y : ℝ) : ℂ) *
        ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x) := by
    rw [hbox_split, Finset.sum_congr rfl htile_split]
    simp only [Finset.sum_add_distrib]; ring
  have hneg_re_le :
      -(∑ q ∈ P.squares,
        ((((∫ y in q.openRegion, g0 y : ℝ) : ℂ) * (∫ y in q.openRegion, psiMode P τ y)) *
          ∫ x in q.openRegion, e x)).re ≤
      ‖∫ x in box0L L, Fbox x‖ + ‖∫ x in P.void, Fbox x‖ +
      (∑ q ∈ P.squares, ‖(∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x‖) +
      (∑ q ∈ P.squares, ‖∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x‖) +
      (∑ q ∈ P.squares, ‖((∫ y in q.openRegion, G y : ℝ) : ℂ) *
        ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x‖) := by
    rw [hsum_ident]
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    have t1 := norm_sub_le ((∫ x in box0L L, Fbox x) - (∫ x in P.void, Fbox x) -
      (∑ q ∈ P.squares, (∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x) -
      (∑ q ∈ P.squares, ∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x))
      (∑ q ∈ P.squares, ((∫ y in q.openRegion, G y : ℝ) : ℂ) *
        ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x)
    have t2 := norm_sub_le ((∫ x in box0L L, Fbox x) - (∫ x in P.void, Fbox x) -
      (∑ q ∈ P.squares, (∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x))
      (∑ q ∈ P.squares, ∫ x in q.openRegion,
        ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x)
    have t3 := norm_sub_le ((∫ x in box0L L, Fbox x) - (∫ x in P.void, Fbox x))
      (∑ q ∈ P.squares, (∫ y in q.openRegion, psiMode P τ y) *
        ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x)
    have t4 := norm_sub_le (∫ x in box0L L, Fbox x) (∫ x in P.void, Fbox x)
    have s2 := norm_sum_le P.squares fun q => (∫ y in q.openRegion, psiMode P τ y) *
      ∫ x in q.openRegion, ((G x - ∫ y in q.openRegion, g0 y : ℝ) : ℂ) * e x
    have s4A := norm_sum_le P.squares fun q => ∫ x in q.openRegion,
      ((G x - ∫ y in q.openRegion, G y : ℝ) : ℂ) * (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x
    have s4B := norm_sum_le P.squares fun q => ((∫ y in q.openRegion, G y : ℝ) : ℂ) *
      ∫ x in q.openRegion, (psiMode P τ x - ∫ y in q.openRegion, psiMode P τ y) * e x
    linarith only [t1, t2, t3, t4, s2, s4A, s4B]
  have hsum_all : (93 / 100 : ℝ) * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ Λ), (unsignedTilt q.angle) ^ 2 ≤
      (δ ^ 2 + ((2 / 5 : ℝ) * C_mask_d1 + (5 / 18 : ℝ) * C_mask_d2 + (1 / 90 : ℝ) * C_mode1) * D +
        ((21 / 5 : ℝ) * C_con ^ 2 * C_mask_inf + (7 / 5 : ℝ) * C_con * C_mask_d2 + (7 / 9 : ℝ) * C_mode) * τ * D ^ 2) +
      D +
      (2 * C_mask_d2 + (11 / 10 : ℝ) * C_mask_weighted + (5 / 4 : ℝ) * C_mask_grad_w) * D +
      (((4 + (3 / 40 : ℝ) * K1_mol2D) * C_mask_d2 + (2583 / 800 : ℝ) * C_mask_d1) * D +
        (63 / 5 : ℝ) * (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2) +
      (((9 / 40 : ℝ) * C_mode1 + 44 * C_mask_tail) * D +
        (9 * C_mode + 138 * C_sob + 8168 * C_con ^ 2) * τ * D ^ 2) +
      (1 / 64 : ℝ) * C_con * D + ((11 / 10 : ℝ) * C_mode + (22 / 5 : ℝ) * C_pred) * τ * D ^ 2 := by
    dsimp only [Fbox, e] at hneg_re_le hvoid_bd
    dsimp only [τ, L, D] at hStepA hTerm4A hTerm4B hTerm2 hMain hneg_re_le hvoid_bd ⊢
    linarith only [hMain, hneg_re_le, hStepA, hvoid_bd, hTerm2, hTerm4A, hTerm4B]
  have hdiff : (100 / 93 : ℝ) * δ ^ 2 + C_rig1 * D + C_rig2 * τ * D ^ 2 = (100 / 93 : ℝ) * (
      (δ ^ 2 + ((2 / 5 : ℝ) * C_mask_d1 + (5 / 18 : ℝ) * C_mask_d2 + (1 / 90 : ℝ) * C_mode1) * D +
        ((21 / 5 : ℝ) * C_con ^ 2 * C_mask_inf + (7 / 5 : ℝ) * C_con * C_mask_d2 + (7 / 9 : ℝ) * C_mode) * τ * D ^ 2) +
      D +
      (2 * C_mask_d2 + (11 / 10 : ℝ) * C_mask_weighted + (5 / 4 : ℝ) * C_mask_grad_w) * D +
      (((4 + (3 / 40 : ℝ) * K1_mol2D) * C_mask_d2 + (2583 / 800 : ℝ) * C_mask_d1) * D +
        (63 / 5 : ℝ) * (3 * C_con ^ 2 * C_mask_inf + C_con * C_mask_d2) * τ * D ^ 2) +
      (((9 / 40 : ℝ) * C_mode1 + 44 * C_mask_tail) * D +
        (9 * C_mode + 138 * C_sob + 8168 * C_con ^ 2) * τ * D ^ 2) +
      (1 / 64 : ℝ) * C_con * D + ((11 / 10 : ℝ) * C_mode + (22 / 5 : ℝ) * C_pred) * τ * D ^ 2) := by
    unfold C_rig1 C_rig2; ring
  dsimp only [τ, D] at hsum_all hdiff ⊢
  linarith only [hsum_all, hdiff]

/-- **Phase-Defect Slice Measure Bound (`phase_defect_area_bound`)**: for every `k ≥ 2`,
`δ ∈ (0, 1/2]`, packing `P : Packing (k - δ)`, and `ε > 0`, either `L < (δ / beta_def) * D^(1/3)`
or every horizontal and vertical slice `x, y ∈ [0, k - δ]` satisfies
`volume (Z_horiz P x ε), volume (Z_vert P y ε) ≤ ENNReal.ofReal ((C_def_d2 * δ^2 + C_def_1 * D + C_def_53 * D^(5/3)) / ε)`. -/
theorem phase_defect_area_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) {ε : ℝ} (hε : 0 < ε) :
    let L := (k : ℝ) - δ
    let D := wastedArea P
    let B_def := (C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ (5 / 3 : ℝ)) / ε
    L < (δ / beta_def) * D ^ (1 / 3 : ℝ) ∨
    ((∀ x ∈ Set.Icc (0 : ℝ) L, MeasurableSet (Z_horiz P x ε) ∧
      volume (Z_horiz P x ε) ≤ ENNReal.ofReal B_def) ∧
     (∀ y ∈ Set.Icc (0 : ℝ) L, MeasurableSet (Z_vert P y ε) ∧
      volume (Z_vert P y ε) ≤ ENNReal.ofReal B_def)) := by
  intro L D B_def
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hD_floor : c_floor ≤ D := wastedArea_pos_floor hk hδ0 hδ1 P
  have hD_pos : 0 < D := lt_of_lt_of_le c_floor_pos hD_floor
  have hhu := uHoriz_uVert_props P
  -- Case 1: `L < (δ / beta_def) * D^(1/3)` (small-box regime)
  by_cases hsmallL : L < (δ / beta_def) * D ^ (1 / 3 : ℝ)
  · exact Or.inl hsmallL
  right
  push Not at hsmallL
  -- Case 2: `2 < ε` — defect sets are empty
  by_cases hε2 : 2 < ε
  · have hZ0 : ∀ x ∈ Set.Icc (0 : ℝ) L, Z_horiz P x ε = ∅ := fun x _ => Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
      have h1 : ‖uHoriz P (vec2 x y) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [(hhu.1 _).1, norm_one]; norm_num)
      linarith only [hy.2, h1, hε2]
    have hZ1 : ∀ y ∈ Set.Icc (0 : ℝ) L, Z_vert P y ε = ∅ := fun y _ => Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have h1 : ‖uVert P (vec2 x y) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [(hhu.1 _).2, norm_one]; norm_num)
      linarith only [hx.2, h1, hε2]
    exact ⟨fun x hx => by rw [hZ0 x hx]; exact ⟨MeasurableSet.empty, by simp⟩,
      fun y hy => by rw [hZ1 y hy]; exact ⟨MeasurableSet.empty, by simp⟩⟩
  push Not at hε2
  let Λ : ℝ := beta_def ^ 2 / D ^ (2 / 3 : ℝ)
  have hΛ0 : 0 < Λ := by dsimp only [Λ]; have := beta_def_pos; positivity
  -- Case 3: `Λ > 1 / 1600` — use `τ = 1 / 32` and `tilt_energy_bound` (`D^(1/3) < 40 * beta_def`)
  by_cases hΛbig : (1 / 1600 : ℝ) < Λ
  · have hD13_lt : D ^ (1 / 3 : ℝ) < 40 * beta_def := by
      have hsq : (D ^ (1 / 3 : ℝ)) ^ 2 < (40 * beta_def) ^ 2 := by
        have h1 : (1 / 1600 : ℝ) * D ^ (2 / 3 : ℝ) < beta_def ^ 2 := (lt_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)).mp hΛbig
        have h2 : (D ^ (1 / 3 : ℝ)) ^ 2 = D ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (D ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hD_pos.le]; norm_num
        rw [h2]; nlinarith only [h1]
      nlinarith only [hsq, Real.rpow_nonneg hD_pos.le (1 / 3 : ℝ), beta_def_pos]
    have hsec := phase_defect_section_bound hL (by norm_num : (0 : ℝ) < 1 / 32) le_rfl P
    have hsob := tilt_energy_bound hL P
    have hS2_le : ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ 2 * (1 / 32 : ℝ)), (sinTilt q.angle) ^ 2 ≤
        C_sob * D ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hsob
    have halg : (C_sec_D * (D / (1 / 32 : ℝ)) + C_sec_S * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ 2 * (1 / 32 : ℝ)), (sinTilt q.angle) ^ 2) / ε ≤
        B_def := by
      refine div_le_div_of_nonneg_right ?_ hε.le
      have hD2 : D ^ 2 = D ^ (1 / 3 : ℝ) * D ^ (5 / 3 : ℝ) := by
        rw [← Real.rpow_add hD_pos, ← Real.rpow_natCast D 2]; norm_num
      have h1 : C_sec_D * (D / (1 / 32 : ℝ)) ≤ C_def_1 * D := by
        have hc : 32 * C_sec_D ≤ C_def_1 := le_max_left _ _
        nlinarith only [hc, hD_pos]
      have h2 : C_sec_S * (C_sob * D ^ 2) ≤ C_def_53 * D ^ (5 / 3 : ℝ) := by
        have hc : 40 * beta_def * C_sec_S * C_sob ≤ C_def_53 := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hD13_lt.le (by have := C_sec_S_pos; have := C_sob_pos; positivity : 0 ≤ C_sec_S * C_sob * D ^ (5 / 3 : ℝ))
        have hmul2 := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hD_pos.le (5 / 3 : ℝ))
        rw [hD2]; linarith only [hmul, hmul2,
          show C_sec_S * (C_sob * (D ^ (1 / 3 : ℝ) * D ^ (5 / 3 : ℝ))) = D ^ (1 / 3 : ℝ) * (C_sec_S * C_sob * D ^ (5 / 3 : ℝ)) by ring,
          show (40 * beta_def) * (C_sec_S * C_sob * D ^ (5 / 3 : ℝ)) = (40 * beta_def * C_sec_S * C_sob) * D ^ (5 / 3 : ℝ) by ring]
      have h3 := mul_le_mul_of_nonneg_left hS2_le C_sec_S_pos.le
      have h4 : 0 ≤ C_def_d2 * δ ^ 2 := by have := C_def_d2_pos; positivity
      linarith only [h1, h2, h3, h4]
    exact ⟨fun x hx => ⟨(hsec.1 x hx ε hε).1, (hsec.1 x hx ε hε).2.trans (ENNReal.ofReal_le_ofReal halg)⟩,
      fun y hy => ⟨(hsec.2.1 y hy ε hε).1, (hsec.2.1 y hy ε hε).2.trans (ENNReal.ofReal_le_ofReal halg)⟩⟩
  -- Case 4: `δ^2 / L^2 ≤ Λ ≤ 1 / 1600` — combine `diagonal_rigidity` and `phase_defect_section_bound`
  push Not at hΛbig
  have hΛ_lo : δ ^ 2 / L ^ 2 ≤ Λ := by
    rw [div_le_iff₀ (sq_pos_of_pos hL)]
    have hsq : ((δ / beta_def) * D ^ (1 / 3 : ℝ)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (by have := beta_def_pos; positivity) hsmallL 2
    rw [mul_pow, div_pow, ← Real.rpow_natCast (D ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hD_pos.le,
      show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hΛ0.le
    have heq : Λ * (δ ^ 2 / beta_def ^ 2 * D ^ (2 / 3 : ℝ)) = δ ^ 2 := by
      dsimp only [Λ]; field_simp [beta_def_pos.ne', (Real.rpow_pos_of_pos hD_pos _).ne']
    linarith only [hmul, heq]
  let τ : ℝ := Λ / 2
  have hτ0 : 0 < τ := half_pos hΛ0
  have hτ1 : τ ≤ 1 / 32 := by dsimp only [τ]; linarith only [hΛbig]
  have hrig := diagonal_rigidity hk hδ0 hδ1 P hΛ_lo hΛbig
  have hsec := phase_defect_section_bound hL hτ0 hτ1 P
  have hS2_le : ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ 2 * τ), (sinTilt q.angle) ^ 2 ≤
      (100 / 93 : ℝ) * δ ^ 2 + C_rig1 * D + C_rig2 * Real.sqrt Λ * D ^ 2 := by
    have h2τ : 2 * τ = Λ := by dsimp only [τ]; ring
    rw [h2τ]
    refine (Finset.sum_le_sum fun q _ => ?_).trans hrig
    have hb := unsignedTilt_bounds q.angle
    exact pow_le_pow_left₀ (sinTilt_bounds _).1 hb.2.2.2.2.1 2
  have hsqrtΛ : Real.sqrt Λ = beta_def / D ^ (1 / 3 : ℝ) := by
    dsimp only [Λ]
    rw [Real.sqrt_div (sq_nonneg beta_def), Real.sqrt_sq beta_def_pos.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hmain_alg : (C_sec_D * (D / τ) + C_sec_S * ∑ q ∈ P.squares.filter (fun q => sinTilt q.angle ≤ 2 * τ), (sinTilt q.angle) ^ 2) / ε ≤
      B_def := by
    refine div_le_div_of_nonneg_right ?_ hε.le
    have hD1 : D / τ = (2 / beta_def ^ 2) * D ^ (5 / 3 : ℝ) := by
      dsimp only [τ, Λ]
      have hD53 : D * D ^ (2 / 3 : ℝ) = D ^ (5 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hD_pos]; norm_num
      field_simp [beta_def_pos.ne', (Real.rpow_pos_of_pos hD_pos _).ne']
      linarith only [hD53]
    have hD3 : C_rig2 * Real.sqrt Λ * D ^ 2 = (C_rig2 * beta_def) * D ^ (5 / 3 : ℝ) := by
      rw [hsqrtΛ]
      have hD53 : D ^ 2 / D ^ (1 / 3 : ℝ) = D ^ (5 / 3 : ℝ) := by
        rw [← Real.rpow_natCast D 2, ← Real.rpow_sub hD_pos]; norm_num
      calc C_rig2 * (beta_def / D ^ (1 / 3 : ℝ)) * D ^ 2
          = (C_rig2 * beta_def) * (D ^ 2 / D ^ (1 / 3 : ℝ)) := by ring
        _ = (C_rig2 * beta_def) * D ^ (5 / 3 : ℝ) := by rw [hD53]
    have hmulS := mul_le_mul_of_nonneg_left hS2_le C_sec_S_pos.le
    have hc1 : C_sec_S * C_rig1 ≤ C_def_1 := le_max_right _ _
    have hc53 : 2 * C_sec_D / beta_def ^ 2 + C_sec_S * C_rig2 * beta_def ≤ C_def_53 := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_right hc1 hD_pos.le
    have h53 := mul_le_mul_of_nonneg_right hc53 (Real.rpow_nonneg hD_pos.le (5 / 3 : ℝ))
    have hcd2 : C_sec_S * ((100 / 93 : ℝ) * δ ^ 2) = C_def_d2 * δ ^ 2 := by unfold C_def_d2; ring
    rw [hD3] at hmulS
    rw [hD1]
    linarith only [hmulS, h1, h53, hcd2,
      show C_sec_D * (2 / beta_def ^ 2 * D ^ (5 / 3 : ℝ)) + C_sec_S * (C_rig2 * beta_def * D ^ (5 / 3 : ℝ)) =
        (2 * C_sec_D / beta_def ^ 2 + C_sec_S * C_rig2 * beta_def) * D ^ (5 / 3 : ℝ) by ring]
  exact ⟨fun x hx => ⟨(hsec.1 x hx ε hε).1, (hsec.1 x hx ε hε).2.trans (ENNReal.ofReal_le_ofReal hmain_alg)⟩,
    fun y hy => ⟨(hsec.2.1 y hy ε hε).1, (hsec.2.1 y hy ε hε).2.trans (ENNReal.ofReal_le_ofReal hmain_alg)⟩⟩

/-- Quantitative circle lower bound: if `t : ℝ` is at distance `≥ d` (`0 < d ≤ 1 / 3`) from `ℤ`,
then `‖exp(2πi t) - 1‖ ≥ 2 * (3 * d - (3 * d)^3 / 6)`. -/
theorem norm_cexp_twoPi_sub_one_ge {t d : ℝ} (hd0 : 0 < d) (_hd1 : d ≤ 1 / 3)
    (hdist : ∀ m : ℤ, d ≤ |t - (m : ℝ)|) :
    2 * (3 * d - (3 * d) ^ 3 / 6) ≤ ‖Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I) - 1‖ := by
  let m : ℤ := round t
  let r : ℝ := t - (m : ℝ)
  have hr_lo : d ≤ |r| := hdist m
  have hr_hi : |r| ≤ 1 / 2 := abs_sub_round t
  have hexp_eq : Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) := by
    have harg : 2 * Real.pi * (t : ℂ) * Complex.I =
        ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [r]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hnorm_sq : ‖Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (Real.pi * r)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * r)
    have h2s : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * r)
      have h1 := Real.cos_sq_add_sin_sq (Real.pi * r)
      rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring]; linarith only [h, h1]
    rw [mul_pow, sq_abs]; nlinarith only [hcs, h2s]
  have hnorm_eq : ‖Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (Real.pi * r)| := by
    nlinarith only [hnorm_sq, norm_nonneg (Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (Real.pi * r))]
  rw [hnorm_eq]
  have hsin_abs : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * |r|) := by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr)
        (by nlinarith only [hr_hi, abs_of_nonneg hr, Real.pi_pos]))]
    · rw [abs_of_nonpos hr, mul_neg, Real.sin_neg]
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hr))
        (by nlinarith only [hr_hi, abs_of_nonpos hr, Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hnn
      exact abs_of_nonpos (by linarith only [hnn])
  rw [hsin_abs]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have h3d_le : 3 * d ≤ Real.pi * |r| := by nlinarith only [hpi3, hr_lo, hd0]
  have hpr_le : Real.pi * |r| ≤ Real.pi / 2 := by nlinarith only [hr_hi, Real.pi_pos]
  have hsin_mono : Real.sin (3 * d) ≤ Real.sin (Real.pi * |r|) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hd0, Real.pi_pos]) hpr_le h3d_le
  have hcube : 3 * d - (3 * d) ^ 3 / 6 < Real.sin (3 * d) :=
    Real.sin_gt_sub_cube (by positivity : (0 : ℝ) < 3 * d)
  linarith only [hsin_mono, hcube]

/-- **Off-Lattice Tile Count Bound (`A_003_card_bound`)**: for every `k ≥ 2`, `δ ∈ (0, 1/2]`,
and packing `P : Packing (k - δ)`, either `L < (δ / beta_def) * D^(1/3)` or the number of tiles
whose center lies more than `3/100` from `(ℤ + 1/2)^2` satisfies
`(A_003 P).card ≤ L * (C_A_d2 * δ^2 + C_A_1 * D + C_A_53 * D^(5/3))`. -/
theorem A_003_card_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) :
    let L := (k : ℝ) - δ
    let D := wastedArea P
    L < (δ / beta_def) * D ^ (1 / 3 : ℝ) ∨
    ((A_003 P).card : ℝ) ≤ L * (C_A_d2 * δ ^ 2 + C_A_1 * D + C_A_53 * D ^ (5 / 3 : ℝ)) := by
  intro L D
  classical
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_ge : (3 / 2 : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hL : 0 < L := by linarith only [hL_ge]
  have hD_floor : c_floor ≤ D := wastedArea_pos_floor hk hδ0 hδ1 P
  have hD_pos : 0 < D := lt_of_lt_of_le c_floor_pos hD_floor
  let ε : ℝ := 149 / 1000
  have hε : 0 < ε := by norm_num
  rcases phase_defect_area_bound hk hδ0 hδ1 P hε with hsmallL | hdef
  · exact Or.inl hsmallL
  right
  let B_def : ℝ := (C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ (5 / 3 : ℝ)) / ε
  have hBdef_nn : 0 ≤ B_def := by dsimp only [B_def]; have := C_def_d2_pos; have := C_def_1_pos; have := C_def_53_pos; positivity
  let S_big := (A_003 P).filter (fun q => 1 / 100 < sinTilt q.angle)
  let S_small := (A_003 P).filter (fun q => sinTilt q.angle ≤ 1 / 100)
  have hcard_split : ((A_003 P).card : ℝ) = (S_big.card : ℝ) + (S_small.card : ℝ) := by
    have hdisj : Disjoint S_small S_big := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
    have hun : S_small ∪ S_big = A_003 P := by
      ext q; simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt (sinTilt q.angle) (1 / 100) with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
    have hc : (A_003 P).card = S_small.card + S_big.card := by rw [← hun, Finset.card_union_of_disjoint hdisj]
    have hcR : ((A_003 P).card : ℝ) = (S_small.card : ℝ) + (S_big.card : ℝ) := by exact_mod_cast hc
    linarith only [hcR]
  -- Part 1: `S_big` via `tilt_energy_bound` and `D ≤ L^2 ⇒ D^(1/3) ≤ L`
  have hbig_le : (S_big.card : ℝ) ≤ 10000 * C_sob * L * D ^ (5 / 3 : ℝ) := by
    have hsob := tilt_energy_bound hL P
    have hsub : S_big ⊆ P.squares := (Finset.filter_subset _ _).trans (A_003_subset P)
    have hsum_big : (S_big.card : ℝ) * (1 / 10000 : ℝ) ≤ ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 := by
      calc (S_big.card : ℝ) * (1 / 10000 : ℝ) = ∑ _q ∈ S_big, (1 / 10000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ S_big, (sinTilt q.angle) ^ 2 := Finset.sum_le_sum fun q hq => by
            have hgt := (Finset.mem_filter.mp hq).2; nlinarith only [hgt]
        _ ≤ ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hD_le_L2 : D ≤ L ^ 2 := by
      unfold D wastedArea; linarith only [Nat.cast_nonneg (α := ℝ) P.squares.card]
    have hD13_le_L : D ^ (1 / 3 : ℝ) ≤ L := by
      calc D ^ (1 / 3 : ℝ) ≤ (L ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hD_pos.le hD_le_L2 (by norm_num)
        _ = L ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge]) (by norm_num)
        _ = L := Real.rpow_one L
    have hD2_eq : D ^ 2 = D ^ (1 / 3 : ℝ) * D ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_add hD_pos, ← Real.rpow_natCast D 2]; norm_num
    have hcard_D2 : (S_big.card : ℝ) ≤ 10000 * C_sob * D ^ 2 := by linarith only [hsum_big, hsob]
    rw [hD2_eq] at hcard_D2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD13_le_L (by have := C_sob_pos; positivity : (0 : ℝ) ≤ 10000 * C_sob))
      (Real.rpow_nonneg hD_pos.le (5 / 3 : ℝ))
    linarith only [hcard_D2, hmul]
  -- Part 2: `S_small` via `squareBox q.center (48 / 100) ⊆ q.openRegion` and `ε = 149 / 1000`
  have hsmall_le : (S_small.card : ℝ) ≤ 15 * L * (C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ (5 / 3 : ℝ)) := by
    have hu_props := uHoriz_uVert_props P
    let SH : Set (Fin 2 → ℝ) := {z ∈ box0L L | ε ≤ ‖uHoriz P z - 1‖}
    let SV : Set (Fin 2 → ℝ) := {z ∈ box0L L | ε ≤ ‖uVert P z - 1‖}
    have hcexp_m : ∀ f : (Fin 2 → ℝ) → ℝ, Continuous f →
        Measurable (fun p => Complex.exp (2 * Real.pi * (f p : ℂ) * Complex.I)) := fun f hf =>
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hf)).mul continuous_const)).measurable
    have huH_m : Measurable (uHoriz P) := by
      unfold uHoriz
      have hset : MeasurableSet {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 1 ≤ L} :=
        (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
          ((isClosed_le continuous_const (continuous_apply 1)).measurableSet.inter
            (isClosed_le (continuous_apply 1) continuous_const).measurableSet)
      refine (measurable_const.add (((hcexp_m (fun z => z 0) (continuous_apply 0)).sub measurable_const).indicator hset)).add ?_
      refine Finset.measurable_sum P.squares fun q _ => ?_
      unfold sqHorizJump
      have hc1 : Continuous (fun z : Fin 2 → ℝ => Complex.exp (2 * Real.pi * ((z 0 : ℂ) - (q.canonLocal z 0 : ℂ) - 1 / 2) * Complex.I)) :=
        Complex.continuous_exp.comp ((continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_apply 0)).sub
          (Complex.continuous_ofReal.comp (q.canonLocal_continuous 0))).sub continuous_const)).mul continuous_const)
      exact (hc1.measurable.sub (hcexp_m (fun z => z 0) (continuous_apply 0))).indicator q.openRegion_measurableSet
    have huV_m : Measurable (uVert P) := by
      unfold uVert
      have hset : MeasurableSet {z : Fin 2 → ℝ | 0 ≤ z 1 ∧ 0 ≤ z 0 ∧ z 0 ≤ L} :=
        (isClosed_le continuous_const (continuous_apply 1)).measurableSet.inter
          ((isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
            (isClosed_le (continuous_apply 0) continuous_const).measurableSet)
      refine (measurable_const.add (((hcexp_m (fun z => z 1) (continuous_apply 1)).sub measurable_const).indicator hset)).add ?_
      refine Finset.measurable_sum P.squares fun q _ => ?_
      unfold sqVertJump
      have hc1 : Continuous (fun z : Fin 2 → ℝ => Complex.exp (2 * Real.pi * ((z 1 : ℂ) - (q.canonLocal z 1 : ℂ) - 1 / 2) * Complex.I)) :=
        Complex.continuous_exp.comp ((continuous_const.mul (((Complex.continuous_ofReal.comp (continuous_apply 1)).sub
          (Complex.continuous_ofReal.comp (q.canonLocal_continuous 1))).sub continuous_const)).mul continuous_const)
      exact (hc1.measurable.sub (hcexp_m (fun z => z 1) (continuous_apply 1))).indicator q.openRegion_measurableSet
    have hSH_m : MeasurableSet SH := (box0L_measurableSet L).inter (measurableSet_le measurable_const (huH_m.sub measurable_const).norm)
    have hSV_m : MeasurableSet SV := (box0L_measurableSet L).inter (measurableSet_le measurable_const (huV_m.sub measurable_const).norm)
    have hvol_SH : volume SH ≤ ENNReal.ofReal (L * B_def) := by
      have hvec_c : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
      have hSH_eq : volume SH = ∫⁻ z, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) z := (lintegral_indicator_one hSH_m).symm
      rw [hSH_eq]
      have hcongr : ∫⁻ p : ℝ × ℝ, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2) =
          ∫⁻ z : Fin 2 → ℝ, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) z := by
        have h1 := fin2EquivProd_measurePreserving.lintegral_comp_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
        rw [← h1]
        refine lintegral_congr fun z => ?_; rw [vec2_fin2EquivProd]
      rw [← hcongr, Measure.volume_eq_prod,
        lintegral_prod (f := fun p : ℝ × ℝ => SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
          ((measurable_const.indicator hSH_m).comp hvec_c.measurable).aemeasurable]
      have hslice : ∀ x : ℝ, ∫⁻ y : ℝ, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) ≤
          (Set.Icc (0 : ℝ) L).indicator (fun _ => ENNReal.ofReal B_def) x := fun x => by
        by_cases hx : x ∈ Set.Icc (0 : ℝ) L
        · rw [Set.indicator_of_mem hx]
          have hsub : ∀ y, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) = (Z_horiz P x ε).indicator (1 : ℝ → ℝ≥0∞) y := fun y => by
            by_cases hm : y ∈ Z_horiz P x ε
            · rw [Set.indicator_of_mem hm,
                Set.indicator_of_mem (show vec2 x y ∈ SH from ⟨⟨hx.1, hx.2, hm.1.1, hm.1.2⟩, hm.2⟩)]; rfl
            · rw [Set.indicator_of_notMem hm,
                Set.indicator_of_notMem (fun (h : vec2 x y ∈ SH) => hm ⟨⟨h.1.2.2.1, h.1.2.2.2⟩, h.2⟩)]
          simp_rw [hsub]; rw [lintegral_indicator_one (hdef.1 x hx).1]; exact (hdef.1 x hx).2
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y, SH.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) = 0 := fun y =>
            Set.indicator_of_notMem (fun (h : vec2 x y ∈ SH) => hx ⟨h.1.1, h.1.2.1⟩) _
          simp_rw [hzero]; simp
      calc _ ≤ ∫⁻ x : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ => ENNReal.ofReal B_def) x := lintegral_mono hslice
        _ = ENNReal.ofReal (L * B_def) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
              mul_comm, ← ENNReal.ofReal_mul hL.le]
    have hvol_SV : volume SV ≤ ENNReal.ofReal (L * B_def) := by
      have hvec_c : Continuous (fun p : ℝ × ℝ => vec2 p.1 p.2) :=
        continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
      have hSV_eq : volume SV = ∫⁻ z, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) z := (lintegral_indicator_one hSV_m).symm
      rw [hSV_eq]
      have hcongr : ∫⁻ p : ℝ × ℝ, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2) =
          ∫⁻ z : Fin 2 → ℝ, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) z := by
        have h1 := fin2EquivProd_measurePreserving.lintegral_comp_emb fin2EquivProd.measurableEmbedding
          (fun p : ℝ × ℝ => SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
        rw [← h1]
        refine lintegral_congr fun z => ?_; rw [vec2_fin2EquivProd]
      rw [← hcongr, Measure.volume_eq_prod,
        lintegral_prod_symm (f := fun p : ℝ × ℝ => SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 p.1 p.2))
          ((measurable_const.indicator hSV_m).comp hvec_c.measurable).aemeasurable]
      have hslice : ∀ y : ℝ, ∫⁻ x : ℝ, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) ≤
          (Set.Icc (0 : ℝ) L).indicator (fun _ => ENNReal.ofReal B_def) y := fun y => by
        by_cases hy : y ∈ Set.Icc (0 : ℝ) L
        · rw [Set.indicator_of_mem hy]
          have hsub : ∀ x, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) = (Z_vert P y ε).indicator (1 : ℝ → ℝ≥0∞) x := fun x => by
            by_cases hm : x ∈ Z_vert P y ε
            · rw [Set.indicator_of_mem hm,
                Set.indicator_of_mem (show vec2 x y ∈ SV from ⟨⟨hm.1.1, hm.1.2, hy.1, hy.2⟩, hm.2⟩)]; rfl
            · rw [Set.indicator_of_notMem hm,
                Set.indicator_of_notMem (fun (h : vec2 x y ∈ SV) => hm ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩)]
          simp_rw [hsub]; rw [lintegral_indicator_one (hdef.2 y hy).1]; exact (hdef.2 y hy).2
        · rw [Set.indicator_of_notMem hy]
          have hzero : ∀ x, SV.indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) (vec2 x y) = 0 := fun x =>
            Set.indicator_of_notMem (fun (h : vec2 x y ∈ SV) => hy ⟨h.1.2.2.1, h.1.2.2.2⟩) _
          simp_rw [hzero]; simp
      calc _ ≤ ∫⁻ y : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ => ENNReal.ofReal B_def) y := lintegral_mono hslice
        _ = ENNReal.ofReal (L * B_def) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
              mul_comm, ← ENNReal.ofReal_mul hL.le]
    have hbox48_sub : ∀ q ∈ S_small, squareBox q.center (48 / 100) ⊆ q.openRegion := fun q hq z hzB => by
      have hqs : sinTilt q.angle ≤ 1 / 100 := (Finset.mem_filter.mp hq).2
      have hb := sinTilt_bounds q.angle
      have hcos_abs : |cosTilt q.angle| ≤ 1 := abs_le.mpr ⟨by linarith only [hb.2.2.1, div_nonneg zero_le_one (Real.sqrt_nonneg 2)], hb.2.2.2⟩
      rw [(q.mem_regions_iff_canonLocal z).1]
      constructor
      · unfold UnitSquare.canonLocal; simp only [vec2_zero]
        have ht := abs_add_le (cosTilt q.angle * (z 0 - q.center 0)) (signedSin q.angle * (z 1 - q.center 1))
        rw [abs_mul, abs_mul, abs_signedSin_eq] at ht
        have m0 := mul_le_mul hcos_abs hzB.1 (abs_nonneg _) zero_le_one
        have m1 := mul_le_mul hqs hzB.2 (abs_nonneg _) (by norm_num)
        linarith only [ht, m0, m1]
      · unfold UnitSquare.canonLocal; simp only [vec2_one]
        have ht := abs_add_le (-signedSin q.angle * (z 0 - q.center 0)) (cosTilt q.angle * (z 1 - q.center 1))
        rw [abs_mul, abs_neg, abs_signedSin_eq, abs_mul] at ht
        have m0 := mul_le_mul hqs hzB.1 (abs_nonneg _) (by norm_num)
        have m1 := mul_le_mul hcos_abs hzB.2 (abs_nonneg _) zero_le_one
        linarith only [ht, m0, m1]
    have hbox_sub : ⋃ q ∈ S_small, squareBox q.center (48 / 100) ⊆ SH ∪ SV := by
      intro z hz; simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨q, hq, hzB⟩
      have hqA := (Finset.mem_filter.mp hq).1
      have hqP : q ∈ P.squares := (mem_A_003.mp hqA).1
      have hqnot : ¬ (nearHalfInt (q.center 0) ∧ nearHalfInt (q.center 1)) := (mem_A_003.mp hqA).2
      have hqs : sinTilt q.angle ≤ 1 / 100 := (Finset.mem_filter.mp hq).2
      have hzq : z ∈ q.openRegion := hbox48_sub q hq hzB
      have hzbox : z ∈ box0L L := P.inBox q hqP z hzq
      have h1mc : 0 ≤ 1 - cosTilt q.angle ∧ 1 - cosTilt q.angle ≤ (sinTilt q.angle) ^ 2 := by
        have hcs := cosTilt_sq_add_sinTilt_sq q.angle
        have hb := sinTilt_bounds q.angle
        have hnn : 0 ≤ cosTilt q.angle := le_trans (by positivity) hb.2.2.1
        exact ⟨by linarith only [hb.2.2.2], by nlinarith only [hcs, hnn]⟩
      have h1mc_num : 1 - cosTilt q.angle ≤ 1 / 10000 := by
        have hsq : (sinTilt q.angle) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (sinTilt_bounds _).1 hqs 2
        linarith only [h1mc.2, hsq]
      have hdrift : ∀ i : Fin 2, |(z i - q.canonLocal z i) - q.center i| ≤ 1 / 200 := fun i => by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]
          have hform : (z 0 - q.canonLocal z 0) - q.center 0 =
              (1 - cosTilt q.angle) * (z 0 - q.center 0) - signedSin q.angle * (z 1 - q.center 1) := by
            unfold UnitSquare.canonLocal; simp [vec2]; ring
          rw [hform]
          have htri := abs_sub ((1 - cosTilt q.angle) * (z 0 - q.center 0)) (signedSin q.angle * (z 1 - q.center 1))
          rw [abs_mul, abs_mul, abs_of_nonneg h1mc.1, abs_signedSin_eq] at htri
          have ha := mul_le_mul h1mc_num hzB.1 (abs_nonneg _) (by norm_num)
          have hb := mul_le_mul hqs hzB.2 (abs_nonneg _) (by norm_num)
          linarith only [htri, ha, hb]
        · simp only [Fin.mk_one, Fin.isValue]
          have hform : (z 1 - q.canonLocal z 1) - q.center 1 =
              signedSin q.angle * (z 0 - q.center 0) + (1 - cosTilt q.angle) * (z 1 - q.center 1) := by
            unfold UnitSquare.canonLocal; simp [vec2]; ring
          rw [hform]
          have htri := abs_add_le (signedSin q.angle * (z 0 - q.center 0)) ((1 - cosTilt q.angle) * (z 1 - q.center 1))
          rw [abs_mul, abs_mul, abs_of_nonneg h1mc.1, abs_signedSin_eq] at htri
          have ha := mul_le_mul hqs hzB.1 (abs_nonneg _) (by norm_num)
          have hb := mul_le_mul h1mc_num hzB.2 (abs_nonneg _) (by norm_num)
          linarith only [htri, ha, hb]
      have hdist_imp : ∀ i : Fin 2, ¬ nearHalfInt (q.center i) →
          ε ≤ ‖Complex.exp (2 * Real.pi * ((z i - q.canonLocal z i - 1 / 2 : ℝ) : ℂ) * Complex.I) - 1‖ := fun i hnot => by
        have hsep : ∀ m : ℤ, (1 / 40 : ℝ) ≤ |(z i - q.canonLocal z i - 1 / 2) - (m : ℝ)| := fun m => by
          have hc_gt : 3 / 100 < |q.center i - ((m : ℝ) + 1 / 2)| := by
            by_contra hle; push Not at hle; exact hnot ⟨m, hle⟩
          have htri := abs_add_le (q.center i - (z i - q.canonLocal z i)) ((z i - q.canonLocal z i - 1 / 2) - (m : ℝ))
          have heq : (q.center i - (z i - q.canonLocal z i)) + ((z i - q.canonLocal z i - 1 / 2) - (m : ℝ)) =
              q.center i - ((m : ℝ) + 1 / 2) := by ring
          rw [heq, abs_sub_comm (q.center i) (z i - q.canonLocal z i)] at htri
          linarith only [htri, hc_gt, hdrift i]
        have hlb := norm_cexp_twoPi_sub_one_ge (d := 1 / 40) (by norm_num) (by norm_num) hsep
        have hnum : ε ≤ 2 * (3 * (1 / 40 : ℝ) - (3 * (1 / 40 : ℝ)) ^ 3 / 6) := by dsimp only [ε]; norm_num
        exact hnum.trans hlb
      by_cases h0 : nearHalfInt (q.center 0)
      · have h1 : ¬ nearHalfInt (q.center 1) := fun h => hqnot ⟨h0, h⟩
        right; refine ⟨hzbox, ?_⟩
        rw [(hu_props.2.2.2.1 q hqP z hzq).2]
        simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hdist_imp 1 h1
      · left; refine ⟨hzbox, ?_⟩
        rw [(hu_props.2.2.2.1 q hqP z hzq).1]
        simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hdist_imp 0 h0
    have hdisj_B : (S_small : Set UnitSquare).PairwiseDisjoint (fun q => squareBox q.center (48 / 100)) := fun q1 h1 q2 h2 hne => by
      have h1P : q1 ∈ P.squares := (mem_A_003.mp (Finset.mem_filter.mp h1).1).1
      have h2P : q2 ∈ P.squares := (mem_A_003.mp (Finset.mem_filter.mp h2).1).1
      exact (P.pairwiseDisjoint h1P h2P hne).mono (hbox48_sub q1 h1) (hbox48_sub q2 h2)
    have hmeas_union : volume (⋃ q ∈ S_small, squareBox q.center (48 / 100)) =
        ENNReal.ofReal ((576 / 625 : ℝ) * (S_small.card : ℝ)) := by
      rw [measure_biUnion_finset hdisj_B fun q _ => squareBox_measurableSet _ _]
      have hvol : ∀ q ∈ S_small, volume (squareBox q.center (48 / 100)) = ENNReal.ofReal (576 / 625) := fun q _ => by
        rw [squareBox_volume _ (by norm_num)]; norm_num
      rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul, mul_comm,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    have hmeas_le : ENNReal.ofReal ((576 / 625 : ℝ) * (S_small.card : ℝ)) ≤
        ENNReal.ofReal (2 * (L * B_def)) := by
      rw [← hmeas_union]
      calc volume (⋃ q ∈ S_small, squareBox q.center (48 / 100))
          ≤ volume (SH ∪ SV) := measure_mono hbox_sub
        _ ≤ volume SH + volume SV := measure_union_le _ _
        _ ≤ ENNReal.ofReal (L * B_def) + ENNReal.ofReal (L * B_def) :=
            add_le_add hvol_SH hvol_SV
        _ = ENNReal.ofReal (2 * (L * B_def)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas_le
    have hnn : 0 ≤ L * (C_def_d2 * δ ^ 2 + C_def_1 * D + C_def_53 * D ^ (5 / 3 : ℝ)) := by
      have := C_def_d2_pos; have := C_def_1_pos; have := C_def_53_pos; positivity
    dsimp only [B_def, ε] at hreal
    linarith only [hreal, hnn]
  unfold C_A_d2 C_A_1 C_A_53; linarith only [hcard_split, hbig_le, hsmall_le]

end SquarePacking
