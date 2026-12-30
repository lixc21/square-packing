module

public import SquarePacking.Lower.AngleAndWedge

/-!
# Local Orientation-Void Rigidity (`SquarePacking.Lower.OrientationRigidity`)

Proves `corner_orientation_jump_le_void` (Zero-Grid Analytic 5-Square 2-Step Corner Lock):
around any corner `v` of a unit square `S` in the pinwheel-extended packing, any square `T`
intersecting `openBall2 v (1 / 10)` has `angleDistC4 S.angle T.angle ≤ C_loc * volume (P.void ∩ openBall2 v (3 / 2))`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal

/-- Explicit corner orientation-to-void constant `C_loc := 550` (`(π / 4) * 700 < 550`). -/
def C_loc : ℝ := 550

/-- Explicit Shift-Integral pair orientation-gradient constant `C_pair := 7200`. -/
def C_pair : ℝ := 7200

/-- Explicit universal tilt-gradient constant `C_con := 2 * K1_mol2D * 125 * (4 / 5) + C_pair = 7840`. -/
def C_con : ℝ := 2 * K1_mol2D * 125 * (4 / 5) + C_pair

theorem C_loc_pos : 0 < C_loc := by unfold C_loc; norm_num
theorem C_pair_pos : 0 < C_pair := by unfold C_pair; norm_num
theorem C_con_pos : 0 < C_con := by unfold C_con K1_mol2D C_pair; norm_num

/-- Euclidean triangle inequality for `Real.sqrt ∘ normSq2`. -/
theorem sqrt_normSq2_add_le (a b : Fin 2 → ℝ) :
    Real.sqrt (normSq2 (a + b)) ≤ Real.sqrt (normSq2 a) + Real.sqrt (normSq2 b) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : (a 0 * b 0 + a 1 * b 1) ^ 2 ≤ normSq2 a * normSq2 b := by
    unfold normSq2; nlinarith only [sq_nonneg (a 0 * b 1 - a 1 * b 0)]
  have hdot : a 0 * b 0 + a 1 * b 1 ≤ Real.sqrt (normSq2 a) * Real.sqrt (normSq2 b) := by
    rw [← Real.sqrt_mul (by unfold normSq2; positivity)]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : normSq2 (a + b) = normSq2 a + normSq2 b + 2 * (a 0 * b 0 + a 1 * b 1) := by
    unfold normSq2; simp only [Pi.add_apply]; ring
  rw [add_sq, Real.sq_sqrt (by unfold normSq2; positivity), Real.sq_sqrt (by unfold normSq2; positivity)]
  linarith only [hexp, hdot]

/-- Exact area of the closed 2D ball `closedBall2 x R` for `R > 0`. -/
theorem volume_closedBall2 (x : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R) :
    volume (closedBall2 x R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  let eInv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) R⁻¹ (inv_ne_zero hR.ne')
  have himg : closedBall2 x R = (fun y => -x + y) ⁻¹' (eInv ⁻¹' closedBall2 0 1) := by
    ext y
    change normSq2 (y - x) ≤ R ^ 2 ↔ normSq2 (R⁻¹ • (-x + y) - 0) ≤ 1 ^ 2
    rw [sub_zero, neg_add_eq_sub]
    unfold normSq2; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add, one_pow, inv_pow,
      inv_mul_le_iff₀ (sq_pos_of_pos hR), mul_one]
  rw [himg, measure_preimage_add volume (-x), Measure.addHaar_preimage_linearEquiv]
  have hsymm : eInv.symm.toLinearMap = R • LinearMap.id := by
    apply LinearMap.ext; intro u; ext i; change (R⁻¹)⁻¹ * u i = R * u i; rw [inv_inv]
  rw [hsymm, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one,
    abs_of_pos (sq_pos_of_pos hR), volume_closedBall2_one,
    ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

theorem volume_openBall2_le (x : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R) :
    volume (openBall2 x R) ≤ ENNReal.ofReal (Real.pi * R ^ 2) :=
  (measure_mono fun y (hy : y ∈ openBall2 x R) => show normSq2 (y - x) ≤ R ^ 2 from le_of_lt hy).trans
    (volume_closedBall2 x hR).le

/-- Every unit square contains the open inscribed disk `openBall2 Q.center (1 / 2)`. -/
theorem UnitSquare.openBall2_half_subset_openRegion (Q : UnitSquare) :
    openBall2 Q.center (1 / 2) ⊆ Q.openRegion := by
  intro z hz
  rw [(Q.mem_regions_iff_canonLocal z).1]
  have hcs := cosTilt_sq_add_sinTilt_sq Q.angle
  have habs := abs_signedSin_eq Q.angle
  have hσ2 : signedSin Q.angle ^ 2 = sinTilt Q.angle ^ 2 := by rw [← sq_abs, habs]
  have hnorm : Q.canonLocal z 0 ^ 2 + Q.canonLocal z 1 ^ 2 = normSq2 (z - Q.center) := by
    unfold UnitSquare.canonLocal normSq2; simp only [vec2_zero, vec2_one, Pi.sub_apply]
    linear_combination ((z 0 - Q.center 0) ^ 2 + (z 1 - Q.center 1) ^ 2) * (by linarith only [hcs, hσ2] : cosTilt Q.angle ^ 2 + signedSin Q.angle ^ 2 - 1 = 0)
  have hlt : Q.canonLocal z 0 ^ 2 + Q.canonLocal z 1 ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hnorm]; exact hz
  constructor
  · have h0 : Q.canonLocal z 0 ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [hlt, sq_nonneg (Q.canonLocal z 1)]
    rw [← sq_abs] at h0; nlinarith only [h0, abs_nonneg (Q.canonLocal z 0)]
  · have h1 : Q.canonLocal z 1 ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [hlt, sq_nonneg (Q.canonLocal z 0)]
    rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (Q.canonLocal z 1)]

/-- Axis-aligned inscribed core and circumscribed bounding box for a near-axis-aligned unit square. -/
private theorem axisCore_bounds (Q : UnitSquare) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 5)
    (hang : unsignedTilt Q.angle ≤ θ) :
    let s : ℝ := (1 - θ ^ 2 / 2 - θ) / 2
    let h : ℝ := (1 + θ) / 2
    (∀ z : Fin 2 → ℝ, |z 0 - Q.center 0| < s → |z 1 - Q.center 1| < s → z ∈ Q.openRegion) ∧
    (∀ z : Fin 2 → ℝ, z ∈ Q.openRegion → |z 0 - Q.center 0| < h ∧ |z 1 - Q.center 1| < h) := by
  intro s h
  have htb := unsignedTilt_bounds Q.angle
  have hcs := cosTilt_sq_add_sinTilt_sq Q.angle
  have habs := abs_signedSin_eq Q.angle
  have hσ2 : signedSin Q.angle ^ 2 = sinTilt Q.angle ^ 2 := by rw [← sq_abs, habs]
  have hs_le : sinTilt Q.angle ≤ θ := by
    rw [← htb.2.2.1]; exact (Real.sin_le htb.1).trans hang
  have hc_ge : 1 - θ ^ 2 / 2 ≤ cosTilt Q.angle := by
    rw [← htb.2.2.2.1]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := unsignedTilt Q.angle)
    have h2 : unsignedTilt Q.angle ^ 2 ≤ θ ^ 2 := by nlinarith only [htb.1, hang]
    linarith only [h1, h2]
  have hc_le1 : cosTilt Q.angle ≤ 1 := (sinTilt_bounds Q.angle).2.2.2
  have hs_nn : 0 ≤ sinTilt Q.angle := (sinTilt_bounds Q.angle).1
  have hc_nn : 0 ≤ cosTilt Q.angle := by nlinarith only [hc_ge, hθ0, hθ1]
  have hc_pos : 0 < cosTilt Q.angle := by nlinarith only [hc_ge, hθ0, hθ1]
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith only [hθ0, hθ1]
  constructor
  · intro z hz0 hz1
    rw [(Q.mem_regions_iff_canonLocal z).1]
    unfold UnitSquare.canonLocal; simp only [vec2_zero, vec2_one]
    have hcs_prod : (cosTilt Q.angle + sinTilt Q.angle) * s ≤ 1 / 2 := by
      have hs_le' : s ≤ (cosTilt Q.angle - sinTilt Q.angle) / 2 := by dsimp only [s]; linarith only [hc_ge, hs_le]
      have hprod : (cosTilt Q.angle + sinTilt Q.angle) * ((cosTilt Q.angle - sinTilt Q.angle) / 2) =
          (cosTilt Q.angle ^ 2 - sinTilt Q.angle ^ 2) / 2 := by ring
      nlinarith only [hs_le', hprod, hcs, hc_nn, hs_nn, sq_nonneg (sinTilt Q.angle)]
    have hlt0 : cosTilt Q.angle * |z 0 - Q.center 0| + sinTilt Q.angle * |z 1 - Q.center 1| < 1 / 2 := by
      nlinarith only [hz0, hz1, hc_pos, hs_nn, hcs_prod]
    have hlt1 : sinTilt Q.angle * |z 0 - Q.center 0| + cosTilt Q.angle * |z 1 - Q.center 1| < 1 / 2 := by
      nlinarith only [hz0, hz1, hc_pos, hs_nn, hcs_prod]
    constructor
    · calc |cosTilt Q.angle * (z 0 - Q.center 0) + signedSin Q.angle * (z 1 - Q.center 1)|
          ≤ |cosTilt Q.angle * (z 0 - Q.center 0)| + |signedSin Q.angle * (z 1 - Q.center 1)| := abs_add_le _ _
        _ = cosTilt Q.angle * |z 0 - Q.center 0| + sinTilt Q.angle * |z 1 - Q.center 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, habs]
        _ < 1 / 2 := hlt0
    · calc |-signedSin Q.angle * (z 0 - Q.center 0) + cosTilt Q.angle * (z 1 - Q.center 1)|
          ≤ |-signedSin Q.angle * (z 0 - Q.center 0)| + |cosTilt Q.angle * (z 1 - Q.center 1)| := abs_add_le _ _
        _ = sinTilt Q.angle * |z 0 - Q.center 0| + cosTilt Q.angle * |z 1 - Q.center 1| := by
            rw [abs_mul, abs_neg, habs, abs_mul, abs_of_nonneg hc_nn]
        _ < 1 / 2 := hlt1
  · intro z hz
    rw [(Q.mem_regions_iff_canonLocal z).1] at hz
    set u := Q.canonLocal z 0
    set v := Q.canonLocal z 1
    have hdx : z 0 - Q.center 0 = cosTilt Q.angle * u - signedSin Q.angle * v := by
      dsimp only [u, v]; unfold UnitSquare.canonLocal; simp only [vec2_zero, vec2_one]
      linear_combination -(z 0 - Q.center 0) * (by linarith only [hcs, hσ2] : cosTilt Q.angle ^ 2 + signedSin Q.angle ^ 2 - 1 = 0)
    have hdy : z 1 - Q.center 1 = signedSin Q.angle * u + cosTilt Q.angle * v := by
      dsimp only [u, v]; unfold UnitSquare.canonLocal; simp only [vec2_zero, vec2_one]
      linear_combination -(z 1 - Q.center 1) * (by linarith only [hcs, hσ2] : cosTilt Q.angle ^ 2 + signedSin Q.angle ^ 2 - 1 = 0)
    constructor
    · calc |z 0 - Q.center 0| = |cosTilt Q.angle * u + -(signedSin Q.angle * v)| := by rw [hdx, sub_eq_add_neg]
        _ ≤ |cosTilt Q.angle * u| + |-(signedSin Q.angle * v)| := abs_add_le _ _
        _ = cosTilt Q.angle * |u| + sinTilt Q.angle * |v| := by rw [abs_mul, abs_of_nonneg hc_nn, abs_neg, abs_mul, habs]
        _ < (cosTilt Q.angle + sinTilt Q.angle) * (1 / 2) := by nlinarith only [hz.1, hz.2, hc_pos, hs_nn]
        _ ≤ h := by dsimp only [h]; linarith only [hc_le1, hs_le]
    · calc |z 1 - Q.center 1| = |signedSin Q.angle * u + cosTilt Q.angle * v| := by rw [hdy]
        _ ≤ |signedSin Q.angle * u| + |cosTilt Q.angle * v| := abs_add_le _ _
        _ = sinTilt Q.angle * |u| + cosTilt Q.angle * |v| := by rw [abs_mul, habs, abs_mul, abs_of_nonneg hc_nn]
        _ < (cosTilt Q.angle + sinTilt Q.angle) * (1 / 2) := by nlinarith only [hz.1, hz.2, hc_pos, hs_nn]
        _ ≤ h := by dsimp only [h]; linarith only [hc_le1, hs_le]

/-- If an open axis-aligned box `(a0, b0) × (a1, b1) ⊆ Q.openRegion` has a closed point within
Euclidean distance `< 1/2` of `T.center`, then `Q.openRegion` and `T.openRegion` intersect. -/
private theorem rect_near_center_inter {Q T : UnitSquare} {a0 b0 a1 b1 p0 p1 : ℝ}
    (hab0 : a0 < b0) (hab1 : a1 < b1)
    (hQ : ∀ z : Fin 2 → ℝ, a0 < z 0 → z 0 < b0 → a1 < z 1 → z 1 < b1 → z ∈ Q.openRegion)
    (hp0 : a0 ≤ p0 ∧ p0 ≤ b0) (hp1 : a1 ≤ p1 ∧ p1 ≤ b1)
    (hdist : (T.center 0 - p0) ^ 2 + (T.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2) :
    (Q.openRegion ∩ T.openRegion).Nonempty := by
  let m0 : ℝ := (a0 + b0) / 2
  let m1 : ℝ := (a1 + b1) / 2
  let f : ℝ → ℝ := fun r => (((1 - r) * p0 + r * m0) - T.center 0) ^ 2 + (((1 - r) * p1 + r * m1) - T.center 1) ^ 2
  have hf_cont : Continuous f := by
    have h0 : Continuous fun r : ℝ => (1 - r) * p0 + r * m0 - T.center 0 :=
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).sub continuous_const
    have h1 : Continuous fun r : ℝ => (1 - r) * p1 + r * m1 - T.center 1 :=
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).sub continuous_const
    exact (h0.pow 2).add (h1.pow 2)
  have hf0 : f 0 < (1 / 2 : ℝ) ^ 2 := by
    dsimp only [f]; ring_nf; linarith only [hdist, show (p0 - T.center 0) ^ 2 = (T.center 0 - p0) ^ 2 by ring,
      show (p1 - T.center 1) ^ 2 = (T.center 1 - p1) ^ 2 by ring]
  rcases Metric.isOpen_iff.mp (isOpen_lt hf_cont continuous_const) 0 hf0 with ⟨η, hη, hball⟩
  let r : ℝ := min (1 / 2) (η / 2)
  have hr0 : 0 < r := lt_min (by norm_num) (half_pos hη)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_ball : f r < (1 / 2 : ℝ) ^ 2 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact (min_le_right _ _).trans_lt (half_lt_self hη))
  let z : Fin 2 → ℝ := vec2 ((1 - r) * p0 + r * m0) ((1 - r) * p1 + r * m1)
  refine ⟨z, hQ z ?_ ?_ ?_ ?_, T.openBall2_half_subset_openRegion hr_ball⟩
  · dsimp only [z, m0]; rw [vec2_zero]; nlinarith only [hp0.1, hab0, hr0, hr1]
  · dsimp only [z, m0]; rw [vec2_zero]; nlinarith only [hp0.2, hab0, hr0, hr1]
  · dsimp only [z, m1]; rw [vec2_one]; nlinarith only [hp1.1, hab1, hr0, hr1]
  · dsimp only [z, m1]; rw [vec2_one]; nlinarith only [hp1.2, hab1, hr0, hr1]

/-- Two overlapping open intervals `(a1, b1)` and `(a2, b2)` contain their common midpoint. -/
private lemma open_inter_mid {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h2 : a2 < b2) (h12 : a1 < b2) (h21 : a2 < b1) :
    let m := (max a1 a2 + min b1 b2) / 2
    (a1 < m ∧ m < b1) ∧ (a2 < m ∧ m < b2) := by
  have hlt : max a1 a2 < min b1 b2 := max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨h1, h12⟩, lt_min_iff.mpr ⟨h21, h2⟩⟩
  exact ⟨⟨by linarith only [le_max_left a1 a2, hlt], by linarith only [min_le_left b1 b2, hlt]⟩,
    ⟨by linarith only [le_max_right a1 a2, hlt], by linarith only [min_le_right b1 b2, hlt]⟩⟩

/-- Clamping `t` into `[a, b]` (`a ≤ b`) stays in `[a, b]` and has squared distance `≤ d^2`
whenever `a - t ≤ d` and `t - b ≤ d`. -/
private lemma clamp_Icc_sub_sq_le {a b t d : ℝ} (hab : a ≤ b) (_hd : 0 ≤ d)
    (hlo : a - t ≤ d) (hhi : t - b ≤ d) :
    (t - min (max t a) b) ^ 2 ≤ d ^ 2 := by
  rcases le_total t a with hta | hat
  · rw [max_eq_right hta, min_eq_left hab]; nlinarith only [hta, hlo, _hd]
  · rw [max_eq_left hat]
    rcases le_total t b with htb | hbt
    · rw [min_eq_left htb]; nlinarith only [_hd]
    · rw [min_eq_right hbt]; nlinarith only [hbt, hhi, _hd]

open Classical in
/-- Probe-disk locking step in world coordinates: if `volume (P.void ∩ openBall2 v (3/2)) < 1/700`,
then an outward probe disk of radius `22/1000` touching the midpoint `m_e` of an edge of `A ∈ All`
must intersect a distinct square `Q ∈ All` with `angleDistC4 A.angle Q.angle ≤ 25 * ε`. -/
private theorem probe_lock_step {L B : ℝ} (_hL : 0 < L)
    (P : Packing L) (E : Finset UnitSquare)
    (hE_disjB : ∀ q ∈ E, Disjoint q.openRegion (box0L L))
    (hE_disj : (E : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion)
    (hE_cov : ∀ z ∈ symBox B, z ∉ box0L L → ∃ q ∈ E, z ∈ q.closedRegion)
    {v : Fin 2 → ℝ} (hvB : max |v 0| |v 1| + 3 / 2 ≤ B)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_lt : ε < 1 / 700)
    (hε_eq : volume (P.void ∩ openBall2 v (3 / 2)) = ENNReal.ofReal ε)
    {A : UnitSquare} (hA : A ∈ P.squares ∪ E) {φ : ℝ} (hφ : ∃ m : ℤ, φ = A.angle + (m : ℝ) * (Real.pi / 2))
    (hpd_sub : openBall2 (rigidEquiv A.center φ (vec2 (1 / 2 + 22 / 1000) 0)) (22 / 1000) ⊆ openBall2 v (3 / 2))
    (hme_sub : openBall2 (rigidEquiv A.center φ (vec2 (1 / 2) 0)) (7 / 10) ⊆ openBall2 v (3 / 2)) :
    ∃ Q ∈ P.squares ∪ E, Q ≠ A ∧
      (∃ q' ∈ Q.openRegion, normSq2 (q' - rigidEquiv A.center φ (vec2 (1 / 2 + 22 / 1000) 0)) < (22 / 1000 : ℝ) ^ 2) ∧
      angleDistC4 A.angle Q.angle ≤ 25 * ε := by
  classical
  let All : Finset UnitSquare := P.squares ∪ E
  have hAll_disj : (All : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion := by
    intro a ha b hb hab
    simp only [All, Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact P.pairwiseDisjoint ha hb hab
    · exact (hE_disjB b hb).symm.mono_left (fun z hz => P.inBox a ha z hz)
    · exact (hE_disjB a ha).mono_right (fun z hz => P.inBox b hb z hz)
    · exact hE_disj ha hb hab
  let m_e : Fin 2 → ℝ := rigidEquiv A.center φ (vec2 (1 / 2) 0)
  let p_d : Fin 2 → ℝ := rigidEquiv A.center φ (vec2 (1 / 2 + 22 / 1000) 0)
  let Bdy : Set (Fin 2 → ℝ) := ⋃ Q ∈ E, Q.closedRegion \ Q.openRegion
  have hBdy_null : volume Bdy = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume Bdy ≤ ∑ Q ∈ E, volume (Q.closedRegion \ Q.openRegion) := measure_biUnion_finset_le _ _
      _ = ∑ _Q ∈ E, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun Q _ => Q.volume_boundary_zero
      _ = 0 := by simp
  -- Step 1: `openBall2 p_d (22/1000)` has area `> 1/700 > ε`, so some `Q ∈ All` meets it.
  have hhit : ∃ Q ∈ All, ∃ q' ∈ Q.openRegion, normSq2 (q' - p_d) < (22 / 1000 : ℝ) ^ 2 := by
    by_contra hnone; push Not at hnone
    have hsub : openBall2 p_d (22 / 1000) \ Bdy ⊆ P.void ∩ openBall2 v (3 / 2) := by
      intro z ⟨hz_pd, hz_notBdy⟩
      have hz_v : z ∈ openBall2 v (3 / 2) := hpd_sub hz_pd
      have hz_notAll : ∀ Q ∈ All, z ∉ Q.openRegion := fun Q hQ hzQ =>
        not_lt.mpr (hnone Q hQ z hzQ) hz_pd
      have hz_box : z ∈ box0L L := by
        by_contra hnotBox
        have hz_sym : z ∈ symBox B := by
          have hsq : normSq2 (z - v) < (3 / 2 : ℝ) ^ 2 := hz_v
          have h0 : |z 0 - v 0| < 3 / 2 := by
            have : (z 0 - v 0) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
              unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 1 - v 1)]
            rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 0 - v 0)]
          have h1 : |z 1 - v 1| < 3 / 2 := by
            have : (z 1 - v 1) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
              unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 0 - v 0)]
            rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 1 - v 1)]
          exact ⟨by calc |z 0| ≤ |z 0 - v 0| + |v 0| := by simpa using abs_add_le (z 0 - v 0) (v 0)
                      _ ≤ 3 / 2 + max |v 0| |v 1| := add_le_add h0.le (le_max_left _ _)
                      _ ≤ B := by linarith only [hvB],
                 by calc |z 1| ≤ |z 1 - v 1| + |v 1| := by simpa using abs_add_le (z 1 - v 1) (v 1)
                      _ ≤ 3 / 2 + max |v 0| |v 1| := add_le_add h1.le (le_max_right _ _)
                      _ ≤ B := by linarith only [hvB]⟩
        rcases hE_cov z hz_sym hnotBox with ⟨Q, hQE, hzQcl⟩
        exact hz_notBdy (Set.mem_biUnion hQE ⟨hzQcl, hz_notAll Q (Finset.mem_union_right P.squares hQE)⟩)
      exact ⟨⟨hz_box, fun hmem => by
        rcases Set.mem_iUnion₂.mp hmem with ⟨Q, hQP, hzQ⟩
        exact hz_notAll Q (Finset.mem_union_left E hQP) hzQ⟩, hz_v⟩
    have hcl_sub : closedBall2 p_d (215 / 10000) ⊆ openBall2 p_d (22 / 1000) := fun z hz =>
      lt_of_le_of_lt (show normSq2 (z - p_d) ≤ (215 / 10000 : ℝ) ^ 2 from hz) (by norm_num)
    have hvol : ENNReal.ofReal (Real.pi * (215 / 10000 : ℝ) ^ 2) ≤ ENNReal.ofReal ε := by
      rw [← volume_closedBall2 p_d (by norm_num), ← hε_eq]
      calc volume (closedBall2 p_d (215 / 10000))
          ≤ volume (openBall2 p_d (22 / 1000)) := measure_mono hcl_sub
        _ = volume (openBall2 p_d (22 / 1000) \ Bdy) := (measure_sdiff_null hBdy_null).symm
        _ ≤ volume (P.void ∩ openBall2 v (3 / 2)) := measure_mono hsub
    rw [ENNReal.ofReal_le_ofReal_iff hε_nn] at hvol
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    nlinarith only [hvol, hpi, hε_lt]
  rcases hhit with ⟨Q, hQAll, q', hq'Q, hq'_pd⟩
  -- Step 2: `A` in rotated frame `rigidEquiv A.center φ` equals `stdOpenSquare` / `stdClosedSquare`.
  rcases hφ with ⟨m_rot, rfl⟩
  have hA_pre : (rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))) ⁻¹' A.openRegion = stdOpenSquare ∧
      (rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))) ⁻¹' A.closedRegion = stdClosedSquare := by
    have hc0 : (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).center = 0 := by
      unfold UnitSquare.pullbackRigid; ext i; fin_cases i <;> simp [rigidEquiv_symm_apply]
    have hst : sinTilt (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).angle = 0 := by
      change sinTilt (A.angle - (A.angle + (m_rot : ℝ) * (Real.pi / 2))) = 0
      rw [show A.angle - (A.angle + (m_rot : ℝ) * (Real.pi / 2)) = 0 + ((-m_rot : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        sinTilt_add_int_mul_pi_div_two]; unfold sinTilt; simp
    have hct : cosTilt (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).angle = 1 := by
      have hsq := cosTilt_sq_add_sinTilt_sq (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).angle
      rw [hst] at hsq
      have hc0' : 0 < cosTilt (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).angle :=
        lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds _).2.2.1
      nlinarith only [hsq, hc0']
    have hss : signedSin (A.pullbackRigid A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).angle = 0 :=
      abs_eq_zero.mp ((abs_signedSin_eq _).trans hst)
    constructor
    · ext x; rw [Set.mem_preimage, ← (A.mem_pullbackRigid_iff _ _ x).1,
        ((A.pullbackRigid _ _).mem_regions_iff_canonLocal x).1]
      unfold UnitSquare.canonLocal stdOpenSquare; rw [hc0, hct, hss]
      simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
        vec2_zero, vec2_one, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo, abs_lt]
      exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
    · ext x; rw [Set.mem_preimage, ← (A.mem_pullbackRigid_iff _ _ x).2,
        ((A.pullbackRigid _ _).mem_regions_iff_canonLocal x).2]
      unfold UnitSquare.canonLocal stdClosedSquare; rw [hc0, hct, hss]
      simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
        vec2_zero, vec2_one, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]
      exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
  have hQA : Q ≠ A := by
    intro heq; subst heq
    let u := (rigidEquiv Q.center (Q.angle + (m_rot : ℝ) * (Real.pi / 2))).symm q'
    have hu_in : u ∈ stdOpenSquare := by
      rw [← hA_pre.1, Set.mem_preimage]; dsimp only [u]; rwa [(rigidEquiv _ _).apply_symm_apply]
    have hu_dist : normSq2 (u - vec2 (1 / 2 + 22 / 1000) 0) < (22 / 1000 : ℝ) ^ 2 := by
      have h1 : rigidEquiv Q.center (Q.angle + (m_rot : ℝ) * (Real.pi / 2)) u = q' := (rigidEquiv _ _).apply_symm_apply q'
      rw [← rigidEquiv_preserves_normSq Q.center (Q.angle + (m_rot : ℝ) * (Real.pi / 2)), h1]; exact hq'_pd
    have hu0 : u 0 < 1 / 2 := (hu_in 0 (Set.mem_univ 0)).2
    unfold normSq2 at hu_dist; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hu_dist
    nlinarith only [hu_dist, hu0, sq_nonneg (u 1)]
  have hme_cl : m_e ∈ A.closedRegion := by
    change vec2 (1 / 2 : ℝ) 0 ∈ (rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))) ⁻¹' A.closedRegion
    rw [hA_pre.2]; intro i _; fin_cases i <;> simp [vec2]
  have hme_not : m_e ∉ A.openRegion := by
    change vec2 (1 / 2 : ℝ) 0 ∉ (rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))) ⁻¹' A.openRegion
    rw [hA_pre.1]; intro h; have h0 := (h 0 (Set.mem_univ 0)).2; simp [vec2] at h0
  have hme_mid : normSq2 (m_e - A.center) = 1 / 4 := by
    have h0 : A.center = rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2)) 0 := by
      ext i; fin_cases i <;> simp [rigidEquiv_apply]
    dsimp only [m_e]
    conv_lhs => arg 1; arg 2; rw [h0]
    rw [rigidEquiv_preserves_normSq]
    unfold normSq2; simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, vec2_zero, vec2_one]; norm_num
  have hme_vert : ∀ s0 s1 : ℝ, |s0| = 1 / 2 → |s1| = 1 / 2 →
      (9 / 20 : ℝ) ^ 2 ≤ normSq2 (m_e - rigidEquiv A.center A.angle (vec2 s0 s1)) := by
    intro s0 s1 hs0 hs1
    let v_loc := (rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))).symm (rigidEquiv A.center A.angle (vec2 s0 s1))
    have hv_cl : v_loc ∈ stdClosedSquare := by
      rw [← hA_pre.2, Set.mem_preimage]; dsimp only [v_loc]; rw [(rigidEquiv _ _).apply_symm_apply]
      change vec2 s0 s1 ∈ (rigidEquiv A.center A.angle) ⁻¹' A.closedRegion
      rw [A.preimage_closedRegion]; intro i _; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vec2_zero, Set.mem_Icc]; exact abs_le.mp (le_of_eq hs0)
      · simp only [Fin.mk_one, Fin.isValue, vec2_one, Set.mem_Icc]; exact abs_le.mp (le_of_eq hs1)
    have hv_norm : normSq2 v_loc = 1 / 2 := by
      have h0 : rigidEquiv A.center A.angle 0 = A.center := by ext i; fin_cases i <;> simp [rigidEquiv_apply]
      have h0' : rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2)) 0 = A.center := by ext i; fin_cases i <;> simp [rigidEquiv_apply]
      have h1 : normSq2 (v_loc - 0) = normSq2 (rigidEquiv A.center A.angle (vec2 s0 s1) - A.center) := by
        conv_rhs => arg 1; arg 2; rw [← h0']
        rw [← rigidEquiv_preserves_normSq A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2))]
        dsimp only [v_loc]; rw [(rigidEquiv _ _).apply_symm_apply]
      rw [sub_zero] at h1; rw [h1]
      conv_lhs => arg 1; arg 2; rw [← h0]
      rw [rigidEquiv_preserves_normSq]
      unfold normSq2; simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, vec2_zero, vec2_one]
      have h0sq : s0 ^ 2 = 1 / 4 := by rw [← sq_abs, hs0]; norm_num
      have h1sq : s1 ^ 2 = 1 / 4 := by rw [← sq_abs, hs1]; norm_num
      linarith only [h0sq, h1sq]
    have hdist_eq : normSq2 (m_e - rigidEquiv A.center A.angle (vec2 s0 s1)) = normSq2 (vec2 (1 / 2) 0 - v_loc) := by
      have h1 : rigidEquiv A.center (A.angle + (m_rot : ℝ) * (Real.pi / 2)) v_loc = rigidEquiv A.center A.angle (vec2 s0 s1) :=
        (rigidEquiv _ _).apply_symm_apply _
      dsimp only [m_e]; rw [← h1, rigidEquiv_preserves_normSq]
    rw [hdist_eq]; unfold normSq2 at hv_norm ⊢; simp only [Pi.sub_apply, vec2_zero, vec2_one]
    have hv0 : v_loc 0 ≤ 1 / 2 := (hv_cl 0 (Set.mem_univ 0)).2
    nlinarith only [hv_norm, hv0]
  have hq'_me : normSq2 (q' - m_e) < (44 / 1000 : ℝ) ^ 2 := by
    have htri := sqrt_normSq2_add_le (q' - p_d) (p_d - m_e)
    rw [sub_add_sub_cancel] at htri
    have h1 : Real.sqrt (normSq2 (q' - p_d)) < 22 / 1000 := by
      calc Real.sqrt (normSq2 (q' - p_d)) < Real.sqrt ((22 / 1000 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hq'_pd
        _ = 22 / 1000 := Real.sqrt_sq (by norm_num)
    have h2 : normSq2 (p_d - m_e) = (22 / 1000 : ℝ) ^ 2 := by
      dsimp only [p_d, m_e]; rw [rigidEquiv_preserves_normSq]
      unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; norm_num
    have hlt : Real.sqrt (normSq2 (q' - m_e)) < 44 / 1000 := by
      rw [h2, Real.sqrt_sq (by norm_num)] at htri; linarith only [htri, h1]
    rw [← Real.sq_sqrt (show 0 ≤ normSq2 (q' - m_e) by unfold normSq2; positivity)]
    exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 (q' - m_e)), hlt]) hlt
  have hDisjAQ : Disjoint A.openRegion Q.openRegion := hAll_disj hA hQAll hQA.symm
  rcases edge_wedge_void_probe A Q hDisjAQ hme_cl hme_not hme_mid hme_vert hq'Q hq'_me with
    ⟨W, _, hWp, hWA, hWQ, hWAll, hWvol⟩
  have hW_in_V : W \ Bdy ⊆ P.void ∩ openBall2 v (3 / 2) := by
    intro z ⟨hz, hz_notBdy⟩
    have hz_v : z ∈ openBall2 v (3 / 2) := hme_sub (lt_trans (hWp z hz) (by norm_num))
    have hz_notAll : ∀ R ∈ All, z ∉ R.openRegion := fun R hR hzR => by
      by_cases hRA : R = A
      · subst hRA; exact Set.disjoint_left.mp hWA hz hzR
      · by_cases hRQ : R = Q
        · subst hRQ; exact Set.disjoint_left.mp hWQ hz hzR
        · exact Set.disjoint_left.mp (hWAll R (hAll_disj hR hA hRA) (hAll_disj hR hQAll hRQ)) hz hzR
    have hz_box : z ∈ box0L L := by
      by_contra hnotBox
      have hz_sym : z ∈ symBox B := by
        have hsq : normSq2 (z - v) < (3 / 2 : ℝ) ^ 2 := hz_v
        have h0 : |z 0 - v 0| < 3 / 2 := by
          have : (z 0 - v 0) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
            unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 1 - v 1)]
          rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 0 - v 0)]
        have h1 : |z 1 - v 1| < 3 / 2 := by
          have : (z 1 - v 1) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
            unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 0 - v 0)]
          rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 1 - v 1)]
        exact ⟨by calc |z 0| ≤ |z 0 - v 0| + |v 0| := by simpa using abs_add_le (z 0 - v 0) (v 0)
                    _ ≤ 3 / 2 + max |v 0| |v 1| := add_le_add h0.le (le_max_left _ _)
                    _ ≤ B := by linarith only [hvB],
               by calc |z 1| ≤ |z 1 - v 1| + |v 1| := by simpa using abs_add_le (z 1 - v 1) (v 1)
                    _ ≤ 3 / 2 + max |v 0| |v 1| := add_le_add h1.le (le_max_right _ _)
                    _ ≤ B := by linarith only [hvB]⟩
      rcases hE_cov z hz_sym hnotBox with ⟨R, hRE, hzRcl⟩
      exact hz_notBdy (Set.mem_biUnion hRE ⟨hzRcl, hz_notAll R (Finset.mem_union_right P.squares hRE)⟩)
    exact ⟨⟨hz_box, fun hmem => by
      rcases Set.mem_iUnion₂.mp hmem with ⟨R, hRP, hzR⟩
      exact hz_notAll R (Finset.mem_union_left E hRP) hzR⟩, hz_v⟩
  have hvol_le : volume W ≤ volume (P.void ∩ openBall2 v (3 / 2)) := by
    rw [← measure_sdiff_null hBdy_null]; exact measure_mono hW_in_V
  have hbd : ENNReal.ofReal (min ((1 / 5 : ℝ) * (9 / 20) ^ 2 * angleDistC4 A.angle Q.angle) (1 / 400)) ≤ ENNReal.ofReal ε :=
    hWvol.trans (hvol_le.trans hε_eq.le)
  rw [ENNReal.ofReal_le_ofReal_iff hε_nn] at hbd
  have hlt_min : (1 / 5 : ℝ) * (9 / 20) ^ 2 * angleDistC4 A.angle Q.angle ≤ ε := by
    rcases min_cases ((1 / 5 : ℝ) * (9 / 20) ^ 2 * angleDistC4 A.angle Q.angle) (1 / 400) with ⟨he, _⟩ | ⟨he, _⟩
    · linarith only [hbd, he]
    · linarith only [hbd, he, hε_lt]
  refine ⟨Q, hQAll, hQA, ⟨q', hq'Q, hq'_pd⟩, ?_⟩
  linarith only [hlt_min, angleDistC4_nonneg A.angle Q.angle]

/-- **Corner orientation-void rigidity (Zero-Grid Analytic 5-Square 2-Step Corner Lock)**:
for any square `S ∈ P.squares ∪ E`, any corner `v` of `S`, and any square `T ∈ P.squares ∪ E`
intersecting `openBall2 v (11 / 100)`,
`angleDistC4 S.angle T.angle ≤ C_loc * (volume (P.void ∩ openBall2 v (3 / 2))).toReal`. -/
theorem corner_orientation_jump_le_void {L B : ℝ} (hL : 0 < L)
    (P : Packing L) (E : Finset UnitSquare)
    (hE_disjB : ∀ q ∈ E, Disjoint q.openRegion (box0L L))
    (hE_disj : (E : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion)
    (hE_cov : ∀ z ∈ symBox B, z ∉ box0L L → ∃ q ∈ E, z ∈ q.closedRegion)
    {S T : UnitSquare} (hS : S ∈ P.squares ∨ S ∈ E) (hT : T ∈ P.squares ∨ T ∈ E)
    {s0 s1 : ℝ} (hs0 : |s0| = 1 / 2) (hs1 : |s1| = 1 / 2)
    (hvB : max |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0|
               |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1| + 3 / 2 ≤ B)
    (hmeetT : (T.openRegion ∩ openBall2 (rigidEquiv S.center S.angle (vec2 s0 s1)) (11 / 100)).Nonempty) :
    angleDistC4 S.angle T.angle ≤
      C_loc * (volume (P.void ∩ openBall2 (rigidEquiv S.center S.angle (vec2 s0 s1)) (3 / 2))).toReal := by
  classical
  let All : Finset UnitSquare := P.squares ∪ E
  have hSAll : S ∈ All := by simpa [All] using hS
  have hTAll : T ∈ All := by simpa [All] using hT
  have hAll_disj : (All : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion := by
    intro a ha b hb hab
    simp only [All, Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact P.pairwiseDisjoint ha hb hab
    · exact (hE_disjB b hb).symm.mono_left (fun z hz => P.inBox a ha z hz)
    · exact (hE_disjB a ha).mono_right (fun z hz => P.inBox b hb z hz)
    · exact hE_disj ha hb hab
  let v : Fin 2 → ℝ := rigidEquiv S.center S.angle (vec2 s0 s1)
  let Vball : Set (Fin 2 → ℝ) := P.void ∩ openBall2 v (3 / 2)
  have hVball_fin : volume Vball ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_left : Vball ⊆ P.void))
    rw [(P.volume_void_eq_wastedArea hL.le).2]; exact ENNReal.ofReal_ne_top
  let ε : ℝ := (volume Vball).toReal
  have hε_nn : 0 ≤ ε := ENNReal.toReal_nonneg
  have hε_eq : volume Vball = ENNReal.ofReal ε := (ENNReal.ofReal_toReal hVball_fin).symm
  by_cases hbig : (1 / 700 : ℝ) ≤ ε
  · have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hle := angleDistC4_le S.angle T.angle
    unfold C_loc; linarith only [hpi, hle, hbig]
  push Not at hbig
  -- Step 1: Rotate `S`'s frame by `mS * (π/2)` so `v = rigidEquiv S.center φS (vec2 (1/2) (1/2))`.
  have hmS_ex : ∃ mS : ℤ, rigidEquiv S.center (S.angle + (mS : ℝ) * (Real.pi / 2)) (vec2 (1 / 2) (1 / 2)) = v := by
    dsimp only [v]
    rcases eq_or_eq_neg_of_abs_eq hs0 with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq hs1 with rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [rigidEquiv_apply, Int.cast_neg, Int.cast_one,
        ← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, vec2] <;> ring
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [rigidEquiv_apply, Int.cast_one, one_mul,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2] <;> ring
    · refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [rigidEquiv_apply, Int.cast_ofNat,
        show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, vec2]
  rcases hmS_ex with ⟨mS, hv_eq⟩
  let φS : ℝ := S.angle + (mS : ℝ) * (Real.pi / 2)
  let eS := rigidEquiv S.center φS
  have heS_dist : ∀ a b, normSq2 (eS a - eS b) = normSq2 (a - b) := rigidEquiv_preserves_normSq S.center φS
  have hball_sub_of : ∀ (c0 : Fin 2 → ℝ) (r1 r2 : ℝ), 0 ≤ r1 → 0 ≤ r2 →
      normSq2 (c0 - v) ≤ (r2 - r1) ^ 2 → r1 ≤ r2 → openBall2 c0 r1 ⊆ openBall2 v r2 := by
    intro c0 r1 r2 hr1 hr2 hcv hle z hz
    have htri := sqrt_normSq2_add_le (z - c0) (c0 - v)
    rw [sub_add_sub_cancel] at htri
    have h1 : Real.sqrt (normSq2 (z - c0)) < r1 := by
      calc Real.sqrt (normSq2 (z - c0)) < Real.sqrt (r1 ^ 2) := Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hz
        _ = r1 := Real.sqrt_sq hr1
    have h2 : Real.sqrt (normSq2 (c0 - v)) ≤ r2 - r1 := by
      calc Real.sqrt (normSq2 (c0 - v)) ≤ Real.sqrt ((r2 - r1) ^ 2) := Real.sqrt_le_sqrt hcv
        _ = r2 - r1 := Real.sqrt_sq (by linarith only [hle])
    have hlt : Real.sqrt (normSq2 (z - v)) < r2 := by linarith only [htri, h1, h2]
    change normSq2 (z - v) < r2 ^ 2
    rw [← Real.sq_sqrt (show 0 ≤ normSq2 (z - v) by unfold normSq2; positivity)]
    exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 (z - v)), hr2, hlt]) hlt
  -- Step 2: Lock `Q_T` (top of `S`, direction `φS + π/2`) and `Q_R` (right of `S`, direction `φS`).
  have hrot_top : ∀ u : Fin 2 → ℝ, rigidEquiv S.center (φS + Real.pi / 2) u = eS (vec2 (-u 1) (u 0)) := fun u => by
    ext i; fin_cases i <;> simp [eS, rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2] <;> ring
  have hmT_eq : rigidEquiv S.center (φS + Real.pi / 2) (vec2 (1 / 2) 0) = eS (vec2 0 (1 / 2)) := by
    rw [hrot_top]; ext i; fin_cases i <;> simp [vec2]
  have hpT_eq : rigidEquiv S.center (φS + Real.pi / 2) (vec2 (1 / 2 + 22 / 1000) 0) = eS (vec2 0 (1 / 2 + 22 / 1000)) := by
    rw [hrot_top]; ext i; fin_cases i <;> simp [vec2]
  rcases probe_lock_step (φ := φS + Real.pi / 2) hL P E hE_disjB hE_disj hE_cov hvB hε_nn hbig hε_eq hSAll
      ⟨mS + 1, by dsimp only [φS]; push_cast; ring⟩
      (hball_sub_of _ (22 / 1000) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hpT_eq, ← hv_eq, heS_dist]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; norm_num) (by norm_num))
      (hball_sub_of _ (7 / 10) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hmT_eq, ← hv_eq, heS_dist]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; norm_num) (by norm_num)) with
    ⟨QT, hQTAll, hQTS, ⟨qT, hqT_in, hqT_pd⟩, hQT_ang⟩
  rcases probe_lock_step (φ := φS) hL P E hE_disjB hE_disj hE_cov hvB hε_nn hbig hε_eq hSAll
      ⟨mS, rfl⟩
      (hball_sub_of _ (22 / 1000) (3 / 2) (by norm_num) (by norm_num) (by
        change normSq2 (eS (vec2 (1 / 2 + 22 / 1000) 0) - v) ≤ _
        rw [← hv_eq, heS_dist]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; norm_num) (by norm_num))
      (hball_sub_of _ (7 / 10) (3 / 2) (by norm_num) (by norm_num) (by
        change normSq2 (eS (vec2 (1 / 2) 0) - v) ≤ _
        rw [← hv_eq, heS_dist]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; norm_num) (by norm_num)) with
    ⟨QR, hQRAll, hQRS, ⟨qR, hqR_in, hqR_pd⟩, hQR_ang⟩
  -- Pull `S`, `QT`, `QR`, `T` into `eS`-coordinates (`S ↦ stdOpenSquare`, `v ↦ (1/2, 1/2)`).
  let qT_loc := QT.pullbackRigid S.center φS
  let qR_loc := QR.pullbackRigid S.center φS
  let qT_ang_lt : unsignedTilt qT_loc.angle ≤ 36 / 1000 := by
    have heq : unsignedTilt qT_loc.angle = angleDistC4 S.angle QT.angle := by
      change unsignedTilt (QT.angle - (S.angle + (mS : ℝ) * (Real.pi / 2))) = unsignedTilt (S.angle - QT.angle)
      rw [show QT.angle - (S.angle + (mS : ℝ) * (Real.pi / 2)) = (QT.angle - S.angle) + ((-mS : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        unsignedTilt_add_int_mul_pi_div_two, ← neg_sub S.angle QT.angle, unsignedTilt_neg]
    rw [heq]; linarith only [hQT_ang, hbig]
  let qR_ang_lt : unsignedTilt qR_loc.angle ≤ 36 / 1000 := by
    have heq : unsignedTilt qR_loc.angle = angleDistC4 S.angle QR.angle := by
      change unsignedTilt (QR.angle - (S.angle + (mS : ℝ) * (Real.pi / 2))) = unsignedTilt (S.angle - QR.angle)
      rw [show QR.angle - (S.angle + (mS : ℝ) * (Real.pi / 2)) = (QR.angle - S.angle) + ((-mS : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        unsignedTilt_add_int_mul_pi_div_two, ← neg_sub S.angle QR.angle, unsignedTilt_neg]
    rw [heq]; linarith only [hQR_ang, hbig]
  have hS_std : ∀ z, eS z ∈ S.openRegion ↔ z ∈ stdOpenSquare := fun z => by
    rw [← (S.mem_pullbackRigid_iff S.center φS z).1]
    have hc0 : (S.pullbackRigid S.center φS).center = 0 := by
      unfold UnitSquare.pullbackRigid; ext i; fin_cases i <;> simp [rigidEquiv_symm_apply]
    have hst : sinTilt (S.pullbackRigid S.center φS).angle = 0 := by
      change sinTilt (S.angle - (S.angle + (mS : ℝ) * (Real.pi / 2))) = 0
      rw [show S.angle - (S.angle + (mS : ℝ) * (Real.pi / 2)) = 0 + ((-mS : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        sinTilt_add_int_mul_pi_div_two]; unfold sinTilt; simp
    have hct : cosTilt (S.pullbackRigid S.center φS).angle = 1 := by
      have hsq := cosTilt_sq_add_sinTilt_sq (S.pullbackRigid S.center φS).angle
      rw [hst] at hsq
      have hc0' : 0 < cosTilt (S.pullbackRigid S.center φS).angle :=
        lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds _).2.2.1
      nlinarith only [hsq, hc0']
    have hss : signedSin (S.pullbackRigid S.center φS).angle = 0 :=
      abs_eq_zero.mp ((abs_signedSin_eq _).trans hst)
    rw [((S.pullbackRigid S.center φS).mem_regions_iff_canonLocal z).1]
    unfold UnitSquare.canonLocal stdOpenSquare; rw [hc0, hct, hss]
    simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
      vec2_zero, vec2_one, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo, abs_lt]
    exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
  -- Local box bounds on `qT_loc` and `qR_loc`:
  have hQT_core := axisCore_bounds qT_loc (by norm_num) (by norm_num) qT_ang_lt
  have hQR_core := axisCore_bounds qR_loc (by norm_num) (by norm_num) qR_ang_lt
  have hqT_loc_in : eS.symm qT ∈ qT_loc.openRegion :=
    (QT.mem_pullbackRigid_iff S.center φS (eS.symm qT)).1.mpr (by rwa [eS.apply_symm_apply])
  have hqT_loc_pd : normSq2 (eS.symm qT - vec2 0 (1 / 2 + 22 / 1000)) < (22 / 1000 : ℝ) ^ 2 := by
    rw [← heS_dist, eS.apply_symm_apply, ← hpT_eq]; exact hqT_pd
  have hqR_loc_in : eS.symm qR ∈ qR_loc.openRegion :=
    (QR.mem_pullbackRigid_iff S.center φS (eS.symm qR)).1.mpr (by rwa [eS.apply_symm_apply])
  have hqR_loc_pd : normSq2 (eS.symm qR - vec2 (1 / 2 + 22 / 1000) 0) < (22 / 1000 : ℝ) ^ 2 := by
    rw [← heS_dist, eS.apply_symm_apply]; exact hqR_pd
  -- `cT = qT_loc.center`: `|cT 0| < 22/1000 + (1 + 36/1000)/2 = 54/100`, `cT 1 ∈ [1/2 + s1, 1/2 + 44/1000 + (1 + 36/1000)/2]`.
  set s1 : ℝ := (1 - (36 / 1000 : ℝ) ^ 2 / 2 - 36 / 1000) / 2
  set h1 : ℝ := (1 + (36 / 1000 : ℝ)) / 2
  have hcT_box : |qT_loc.center 0| < 54 / 100 ∧ 1 / 2 + s1 ≤ qT_loc.center 1 ∧ qT_loc.center 1 < 1 / 2 + 44 / 1000 + h1 := by
    have hbb := hQT_core.2 (eS.symm qT) hqT_loc_in
    have hd0 : |eS.symm qT 0| < 22 / 1000 := by
      unfold normSq2 at hqT_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_zero] at hqT_loc_pd
      have hsq : eS.symm qT 0 ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqT_loc_pd, sq_nonneg (eS.symm qT 1 - (1 / 2 + 22 / 1000))]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qT 0)]
    have hd1 : |eS.symm qT 1 - (1 / 2 + 22 / 1000)| < 22 / 1000 := by
      unfold normSq2 at hqT_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_zero] at hqT_loc_pd
      have hsq : (eS.symm qT 1 - (1 / 2 + 22 / 1000)) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqT_loc_pd, sq_nonneg (eS.symm qT 0)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qT 1 - (1 / 2 + 22 / 1000))]
    have hc0 : |qT_loc.center 0| < 54 / 100 := by
      have htri : |qT_loc.center 0| ≤ |qT_loc.center 0 - eS.symm qT 0| + |eS.symm qT 0| := by simpa using abs_add_le (qT_loc.center 0 - eS.symm qT 0) (eS.symm qT 0)
      rw [abs_sub_comm] at htri; dsimp only [h1] at hbb; linarith only [htri, hbb.1, hd0]
    have hc1_hi : qT_loc.center 1 < 1 / 2 + 44 / 1000 + h1 := by
      have h1' := (abs_lt.mp hbb.2).1; have h2' := (abs_lt.mp hd1).2
      dsimp only [h1] at h1' ⊢; linarith only [h1', h2']
    have hc1_lo : 1 / 2 + s1 ≤ qT_loc.center 1 := by
      by_contra hlt; push Not at hlt
      rcases abs_lt.mp hc0 with ⟨hl, hr⟩
      have hc1_gt : -(1 / 2 : ℝ) < qT_loc.center 1 + s1 := by
        have h1' := (abs_lt.mp hbb.2).2; have h2' := (abs_lt.mp hd1).1
        dsimp only [s1, h1] at h1' ⊢; linarith only [h1', h2']
      have hs1_pos : (0 : ℝ) < s1 := by dsimp only [s1]; norm_num
      have hmx := open_inter_mid (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2) (a2 := qT_loc.center 0 - s1) (b2 := qT_loc.center 0 + s1)
        (by norm_num) (by linarith only [hs1_pos]) (by dsimp only [s1]; linarith only [hl]) (by dsimp only [s1]; linarith only [hr])
      have hmy := open_inter_mid (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2) (a2 := qT_loc.center 1 - s1) (b2 := qT_loc.center 1 + s1)
        (by norm_num) (by linarith only [hs1_pos]) hc1_gt (by linarith only [hlt])
      let zm : Fin 2 → ℝ := vec2 ((max (-(1 / 2)) (qT_loc.center 0 - s1) + min (1 / 2) (qT_loc.center 0 + s1)) / 2)
        ((max (-(1 / 2)) (qT_loc.center 1 - s1) + min (1 / 2) (qT_loc.center 1 + s1)) / 2)
      have hzm_S : eS zm ∈ S.openRegion := (hS_std zm).mpr fun i _ => by
        fin_cases i
        · exact hmx.1
        · exact hmy.1
      have hzm_QT : eS zm ∈ QT.openRegion := (QT.mem_pullbackRigid_iff S.center φS zm).1.mp (hQT_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.2]⟩))
      exact Set.disjoint_left.mp (hAll_disj hQTAll hSAll hQTS) hzm_QT hzm_S
    exact ⟨hc0, hc1_lo, hc1_hi⟩
  have hcR_box : |qR_loc.center 1| < 54 / 100 ∧ 1 / 2 + s1 ≤ qR_loc.center 0 ∧ qR_loc.center 0 < 1 / 2 + 44 / 1000 + h1 := by
    have hbb := hQR_core.2 (eS.symm qR) hqR_loc_in
    have hd1 : |eS.symm qR 1| < 22 / 1000 := by
      unfold normSq2 at hqR_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_zero] at hqR_loc_pd
      have hsq : eS.symm qR 1 ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqR_loc_pd, sq_nonneg (eS.symm qR 0 - (1 / 2 + 22 / 1000))]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qR 1)]
    have hd0 : |eS.symm qR 0 - (1 / 2 + 22 / 1000)| < 22 / 1000 := by
      unfold normSq2 at hqR_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_zero] at hqR_loc_pd
      have hsq : (eS.symm qR 0 - (1 / 2 + 22 / 1000)) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqR_loc_pd, sq_nonneg (eS.symm qR 1)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qR 0 - (1 / 2 + 22 / 1000))]
    have hc1 : |qR_loc.center 1| < 54 / 100 := by
      have htri : |qR_loc.center 1| ≤ |qR_loc.center 1 - eS.symm qR 1| + |eS.symm qR 1| := by simpa using abs_add_le (qR_loc.center 1 - eS.symm qR 1) (eS.symm qR 1)
      rw [abs_sub_comm] at htri; dsimp only [h1] at hbb; linarith only [htri, hbb.2, hd1]
    have hc0_hi : qR_loc.center 0 < 1 / 2 + 44 / 1000 + h1 := by
      have h1' := (abs_lt.mp hbb.1).1; have h2' := (abs_lt.mp hd0).2
      dsimp only [h1] at h1' ⊢; linarith only [h1', h2']
    have hc0_lo : 1 / 2 + s1 ≤ qR_loc.center 0 := by
      by_contra hlt; push Not at hlt
      rcases abs_lt.mp hc1 with ⟨hl, hr⟩
      have hc0_gt : -(1 / 2 : ℝ) < qR_loc.center 0 + s1 := by
        have h1' := (abs_lt.mp hbb.1).2; have h2' := (abs_lt.mp hd0).1
        dsimp only [s1, h1] at h1' ⊢; linarith only [h1', h2']
      have hs1_pos : (0 : ℝ) < s1 := by dsimp only [s1]; norm_num
      have hmy := open_inter_mid (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2) (a2 := qR_loc.center 1 - s1) (b2 := qR_loc.center 1 + s1)
        (by norm_num) (by linarith only [hs1_pos]) (by dsimp only [s1]; linarith only [hl]) (by dsimp only [s1]; linarith only [hr])
      have hmx := open_inter_mid (a1 := -(1 / 2 : ℝ)) (b1 := 1 / 2) (a2 := qR_loc.center 0 - s1) (b2 := qR_loc.center 0 + s1)
        (by norm_num) (by linarith only [hs1_pos]) hc0_gt (by linarith only [hlt])
      let zm : Fin 2 → ℝ := vec2 ((max (-(1 / 2)) (qR_loc.center 0 - s1) + min (1 / 2) (qR_loc.center 0 + s1)) / 2)
        ((max (-(1 / 2)) (qR_loc.center 1 - s1) + min (1 / 2) (qR_loc.center 1 + s1)) / 2)
      have hzm_S : eS zm ∈ S.openRegion := (hS_std zm).mpr fun i _ => by
        fin_cases i
        · exact hmx.1
        · exact hmy.1
      have hzm_QR : eS zm ∈ QR.openRegion := (QR.mem_pullbackRigid_iff S.center φS zm).1.mp (hQR_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.2]⟩))
      exact Set.disjoint_left.mp (hAll_disj hQRAll hSAll hQRS) hzm_QR hzm_S
    exact ⟨hc1, hc0_lo, hc0_hi⟩
  -- Step 3: Lock `Q_U` (on `Q_T`'s nearly-`+x` edge) and `Q_V` (on `Q_R`'s nearly-`+y` edge).
  rcases unsignedTilt_exists_int qT_loc.angle with ⟨mT, hmT_eq'⟩
  let δT : ℝ := qT_loc.angle - (mT : ℝ) * (Real.pi / 2)
  have hδT_abs : |δT| ≤ 36 / 1000 := by rw [← hmT_eq']; exact qT_ang_lt
  have hδT_sin : |Real.sin δT| ≤ 36 / 1000 := (Real.abs_sin_le_abs).trans hδT_abs
  have hδT_cos : 999 / 1000 ≤ Real.cos δT := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := δT)
    have h2 : δT ^ 2 ≤ (36 / 1000 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hδT_abs, abs_nonneg δT]
    linarith only [h1, h2]
  have hδT_cos1 : Real.cos δT ≤ 1 := Real.cos_le_one δT
  let φU : ℝ := QT.angle + ((-mT : ℤ) : ℝ) * (Real.pi / 2)
  have hφU_rel : φU - φS = δT := by
    dsimp only [φU, δT, qT_loc, UnitSquare.pullbackRigid]; push_cast; ring
  have hrigid_pull : ∀ (A : UnitSquare) (ψ : ℝ) (u : Fin 2 → ℝ),
      eS.symm (rigidEquiv A.center ψ u) = rigidEquiv (A.pullbackRigid S.center φS).center (ψ - φS) u := fun A ψ u => by
    ext i; fin_cases i <;> simp [eS, rigidEquiv_apply, rigidEquiv_symm_apply, UnitSquare.pullbackRigid,
      vec2, Real.cos_sub, Real.sin_sub] <;> ring
  have hmU_loc : eS.symm (rigidEquiv QT.center φU (vec2 (1 / 2) 0)) =
      vec2 (qT_loc.center 0 + (1 / 2) * Real.cos δT) (qT_loc.center 1 + (1 / 2) * Real.sin δT) := by
    rw [hrigid_pull, hφU_rel]; ext i; fin_cases i <;> simp [rigidEquiv_apply, vec2] <;> ring
  have hpU_loc : eS.symm (rigidEquiv QT.center φU (vec2 (1 / 2 + 22 / 1000) 0)) =
      vec2 (qT_loc.center 0 + (1 / 2 + 22 / 1000) * Real.cos δT) (qT_loc.center 1 + (1 / 2 + 22 / 1000) * Real.sin δT) := by
    rw [hrigid_pull, hφU_rel]; ext i; fin_cases i <;> simp [rigidEquiv_apply, vec2] <;> ring
  have hnorm_pull_v : ∀ p : Fin 2 → ℝ, normSq2 (p - v) = normSq2 (eS.symm p - vec2 (1 / 2) (1 / 2)) := fun p => by
    calc normSq2 (p - v) = normSq2 (eS (eS.symm p) - eS (vec2 (1 / 2) (1 / 2))) := by rw [eS.apply_symm_apply, hv_eq]
      _ = normSq2 (eS.symm p - vec2 (1 / 2) (1 / 2)) := heS_dist _ _
  rcases probe_lock_step (φ := φU) hL P E hE_disjB hE_disj hE_cov hvB hε_nn hbig hε_eq hQTAll
      ⟨-mT, rfl⟩
      (hball_sub_of _ (22 / 1000) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hnorm_pull_v, hpU_loc]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]
        rcases abs_lt.mp hcT_box.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_le.mp hδT_sin with ⟨hs_lo, hs_hi⟩
        dsimp only [s1, h1] at hcT_box
        nlinarith only [hx_lo, hx_hi, hcT_box.2.1, hcT_box.2.2, hs_lo, hs_hi, hδT_cos, hδT_cos1]) (by norm_num))
      (hball_sub_of _ (7 / 10) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hnorm_pull_v, hmU_loc]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]
        rcases abs_lt.mp hcT_box.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_le.mp hδT_sin with ⟨hs_lo, hs_hi⟩
        dsimp only [s1, h1] at hcT_box
        nlinarith only [hx_lo, hx_hi, hcT_box.2.1, hcT_box.2.2, hs_lo, hs_hi, hδT_cos, hδT_cos1]) (by norm_num)) with
    ⟨QU, hQUAll, hQUQT, ⟨qU, hqU_in, hqU_pd⟩, hQU_ang⟩
  rcases unsignedTilt_exists_int qR_loc.angle with ⟨mR, hmR_eq'⟩
  let δR : ℝ := qR_loc.angle - (mR : ℝ) * (Real.pi / 2)
  have hδR_abs : |δR| ≤ 36 / 1000 := by rw [← hmR_eq']; exact qR_ang_lt
  have hδR_sin : |Real.sin δR| ≤ 36 / 1000 := (Real.abs_sin_le_abs).trans hδR_abs
  have hδR_cos : 999 / 1000 ≤ Real.cos δR := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := δR)
    have h2 : δR ^ 2 ≤ (36 / 1000 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hδR_abs, abs_nonneg δR]
    linarith only [h1, h2]
  have hδR_cos1 : Real.cos δR ≤ 1 := Real.cos_le_one δR
  let φV : ℝ := QR.angle + ((-mR + 1 : ℤ) : ℝ) * (Real.pi / 2)
  have hφV_rel : φV - φS = δR + Real.pi / 2 := by
    dsimp only [φV, δR, qR_loc, UnitSquare.pullbackRigid]; push_cast; ring
  have hmV_loc : eS.symm (rigidEquiv QR.center φV (vec2 (1 / 2) 0)) =
      vec2 (qR_loc.center 0 - (1 / 2) * Real.sin δR) (qR_loc.center 1 + (1 / 2) * Real.cos δR) := by
    rw [hrigid_pull, hφV_rel]; ext i; fin_cases i <;>
      simp [rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2] <;> ring
  have hpV_loc : eS.symm (rigidEquiv QR.center φV (vec2 (1 / 2 + 22 / 1000) 0)) =
      vec2 (qR_loc.center 0 - (1 / 2 + 22 / 1000) * Real.sin δR) (qR_loc.center 1 + (1 / 2 + 22 / 1000) * Real.cos δR) := by
    rw [hrigid_pull, hφV_rel]; ext i; fin_cases i <;>
      simp [rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2] <;> ring
  rcases probe_lock_step (φ := φV) hL P E hE_disjB hE_disj hE_cov hvB hε_nn hbig hε_eq hQRAll
      ⟨-mR + 1, rfl⟩
      (hball_sub_of _ (22 / 1000) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hnorm_pull_v, hpV_loc]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]
        rcases abs_lt.mp hcR_box.1 with ⟨hy_lo, hy_hi⟩
        rcases abs_le.mp hδR_sin with ⟨hs_lo, hs_hi⟩
        dsimp only [s1, h1] at hcR_box
        nlinarith only [hy_lo, hy_hi, hcR_box.2.1, hcR_box.2.2, hs_lo, hs_hi, hδR_cos, hδR_cos1]) (by norm_num))
      (hball_sub_of _ (7 / 10) (3 / 2) (by norm_num) (by norm_num) (by
        rw [hnorm_pull_v, hmV_loc]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]
        rcases abs_lt.mp hcR_box.1 with ⟨hy_lo, hy_hi⟩
        rcases abs_le.mp hδR_sin with ⟨hs_lo, hs_hi⟩
        dsimp only [s1, h1] at hcR_box
        nlinarith only [hy_lo, hy_hi, hcR_box.2.1, hcR_box.2.2, hs_lo, hs_hi, hδR_cos, hδR_cos1]) (by norm_num)) with
    ⟨QV, hQVAll, hQVQR, ⟨qV, hqV_in, hqV_pd⟩, hQV_ang⟩
  -- Step 4: Pull `QU`, `QV`, `T` into `eS`-frame and derive `cU`, `cV` box bounds!
  let qU_loc := QU.pullbackRigid S.center φS
  let qV_loc := QV.pullbackRigid S.center φS
  let T_loc := T.pullbackRigid S.center φS
  have hQU_S_ang : angleDistC4 S.angle QU.angle ≤ 50 * ε :=
    (angleDistC4_triangle S.angle QT.angle QU.angle).trans (by linarith only [hQT_ang, hQU_ang])
  have hQV_S_ang : angleDistC4 S.angle QV.angle ≤ 50 * ε :=
    (angleDistC4_triangle S.angle QR.angle QV.angle).trans (by linarith only [hQR_ang, hQV_ang])
  have qU_ang_lt : unsignedTilt qU_loc.angle ≤ 72 / 1000 := by
    have heq : unsignedTilt qU_loc.angle = angleDistC4 S.angle QU.angle := by
      change unsignedTilt (QU.angle - (S.angle + (mS : ℝ) * (Real.pi / 2))) = unsignedTilt (S.angle - QU.angle)
      rw [show QU.angle - (S.angle + (mS : ℝ) * (Real.pi / 2)) = (QU.angle - S.angle) + ((-mS : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        unsignedTilt_add_int_mul_pi_div_two, ← neg_sub S.angle QU.angle, unsignedTilt_neg]
    rw [heq]; linarith only [hQU_S_ang, hbig]
  have qV_ang_lt : unsignedTilt qV_loc.angle ≤ 72 / 1000 := by
    have heq : unsignedTilt qV_loc.angle = angleDistC4 S.angle QV.angle := by
      change unsignedTilt (QV.angle - (S.angle + (mS : ℝ) * (Real.pi / 2))) = unsignedTilt (S.angle - QV.angle)
      rw [show QV.angle - (S.angle + (mS : ℝ) * (Real.pi / 2)) = (QV.angle - S.angle) + ((-mS : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
        unsignedTilt_add_int_mul_pi_div_two, ← neg_sub S.angle QV.angle, unsignedTilt_neg]
    rw [heq]; linarith only [hQV_S_ang, hbig]
  have hQU_core := axisCore_bounds qU_loc (by norm_num) (by norm_num) qU_ang_lt
  have hQV_core := axisCore_bounds qV_loc (by norm_num) (by norm_num) qV_ang_lt
  set s2 : ℝ := (1 - (72 / 1000 : ℝ) ^ 2 / 2 - 72 / 1000) / 2
  set h2 : ℝ := (1 + (72 / 1000 : ℝ)) / 2
  have hqU_loc_in : eS.symm qU ∈ qU_loc.openRegion :=
    (QU.mem_pullbackRigid_iff S.center φS (eS.symm qU)).1.mpr (by rwa [eS.apply_symm_apply])
  have hqU_loc_pd : normSq2 (eS.symm qU - vec2 (qT_loc.center 0 + (1 / 2 + 22 / 1000) * Real.cos δT)
      (qT_loc.center 1 + (1 / 2 + 22 / 1000) * Real.sin δT)) < (22 / 1000 : ℝ) ^ 2 := by
    rw [← hpU_loc, ← heS_dist, eS.apply_symm_apply, eS.apply_symm_apply]; exact hqU_pd
  have hqV_loc_in : eS.symm qV ∈ qV_loc.openRegion :=
    (QV.mem_pullbackRigid_iff S.center φS (eS.symm qV)).1.mpr (by rwa [eS.apply_symm_apply])
  have hqV_loc_pd : normSq2 (eS.symm qV - vec2 (qR_loc.center 0 - (1 / 2 + 22 / 1000) * Real.sin δR)
      (qR_loc.center 1 + (1 / 2 + 22 / 1000) * Real.cos δR)) < (22 / 1000 : ℝ) ^ 2 := by
    rw [← hpV_loc, ← heS_dist, eS.apply_symm_apply, eS.apply_symm_apply]; exact hqV_pd
  -- Bounds on `qU_loc.center`:
  --   `cU 0 ≤ cT 0 + (1/2 + 22/1000)*1 + 22/1000 + h2`, `cU 0 ≥ cT 0 + s1 + s2` (core disjointness from `qT_loc`!),
  --   `cU 1 ∈ [cT 1 - (1/2+22/1000)*(36/1000) - 22/1000 - h2, cT 1 + (1/2+22/1000)*(36/1000) + 22/1000 + h2]`.
  have hcU_box : qT_loc.center 0 + s1 + s2 ≤ qU_loc.center 0 ∧
      qU_loc.center 0 < qT_loc.center 0 + 544 / 1000 + h2 ∧
      qT_loc.center 1 - 41 / 1000 - h2 < qU_loc.center 1 ∧
      qU_loc.center 1 < qT_loc.center 1 + 41 / 1000 + h2 := by
    have hbb := hQU_core.2 (eS.symm qU) hqU_loc_in
    set px := qT_loc.center 0 + (1 / 2 + 22 / 1000) * Real.cos δT
    set py := qT_loc.center 1 + (1 / 2 + 22 / 1000) * Real.sin δT
    have hd0 : |eS.symm qU 0 - px| < 22 / 1000 := by
      unfold normSq2 at hqU_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hqU_loc_pd
      have hsq : (eS.symm qU 0 - px) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqU_loc_pd, sq_nonneg (eS.symm qU 1 - py)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qU 0 - px)]
    have hd1 : |eS.symm qU 1 - py| < 22 / 1000 := by
      unfold normSq2 at hqU_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hqU_loc_pd
      have hsq : (eS.symm qU 1 - py) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqU_loc_pd, sq_nonneg (eS.symm qU 0 - px)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qU 1 - py)]
    rcases abs_lt.mp hbb.1 with ⟨bx1, bx2⟩
    rcases abs_lt.mp hbb.2 with ⟨by1, by2⟩
    rcases abs_lt.mp hd0 with ⟨dx1, dx2⟩
    rcases abs_lt.mp hd1 with ⟨dy1, dy2⟩
    rcases abs_le.mp hδT_sin with ⟨sn1, sn2⟩
    have hc0_hi : qU_loc.center 0 < qT_loc.center 0 + 544 / 1000 + h2 := by
      dsimp only [px, h2] at bx1 dx2 ⊢; nlinarith only [bx1, dx2, hδT_cos1]
    have hc1_lo : qT_loc.center 1 - 41 / 1000 - h2 < qU_loc.center 1 := by
      dsimp only [py, h2] at by2 dy1 ⊢; nlinarith only [by2, dy1, sn1]
    have hc1_hi : qU_loc.center 1 < qT_loc.center 1 + 41 / 1000 + h2 := by
      dsimp only [py, h2] at by1 dy2 ⊢; nlinarith only [by1, dy2, sn2]
    have hc0_lo : qT_loc.center 0 + s1 + s2 ≤ qU_loc.center 0 := by
      by_contra hlt; push Not at hlt
      have hc0_gt : qT_loc.center 0 - s1 < qU_loc.center 0 + s2 := by
        dsimp only [px, s1, s2, h2] at bx2 dx1 ⊢; nlinarith only [bx2, dx1, hδT_cos]
      have hs1_pos : (0 : ℝ) < s1 := by dsimp only [s1]; norm_num
      have hs2_pos : (0 : ℝ) < s2 := by dsimp only [s2]; norm_num
      have hmx := open_inter_mid (a1 := qT_loc.center 0 - s1) (b1 := qT_loc.center 0 + s1)
        (a2 := qU_loc.center 0 - s2) (b2 := qU_loc.center 0 + s2)
        (by linarith only [hs1_pos]) (by linarith only [hs2_pos]) hc0_gt (by linarith only [hlt])
      have hmy := open_inter_mid (a1 := qT_loc.center 1 - s1) (b1 := qT_loc.center 1 + s1)
        (a2 := qU_loc.center 1 - s2) (b2 := qU_loc.center 1 + s2)
        (by linarith only [hs1_pos]) (by linarith only [hs2_pos])
        (by dsimp only [s1, s2, h2] at hc1_lo ⊢; linarith only [hc1_lo])
        (by dsimp only [s1, s2, h2] at hc1_hi ⊢; linarith only [hc1_hi])
      let zm : Fin 2 → ℝ := vec2
        ((max (qT_loc.center 0 - s1) (qU_loc.center 0 - s2) + min (qT_loc.center 0 + s1) (qU_loc.center 0 + s2)) / 2)
        ((max (qT_loc.center 1 - s1) (qU_loc.center 1 - s2) + min (qT_loc.center 1 + s1) (qU_loc.center 1 + s2)) / 2)
      have hzQT : eS zm ∈ QT.openRegion := (QT.mem_pullbackRigid_iff S.center φS zm).1.mp (hQT_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.1.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.1.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.1.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.1.2]⟩))
      have hzQU : eS zm ∈ QU.openRegion := (QU.mem_pullbackRigid_iff S.center φS zm).1.mp (hQU_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.2]⟩))
      exact Set.disjoint_left.mp (hAll_disj hQUAll hQTAll hQUQT) hzQU hzQT
    exact ⟨hc0_lo, hc0_hi, hc1_lo, hc1_hi⟩
  -- Symmetric bounds on `qV_loc.center` relative to `qR_loc.center`:
  have hcV_box : qR_loc.center 1 + s1 + s2 ≤ qV_loc.center 1 ∧
      qV_loc.center 1 < qR_loc.center 1 + 544 / 1000 + h2 ∧
      qR_loc.center 0 - 41 / 1000 - h2 < qV_loc.center 0 ∧
      qV_loc.center 0 < qR_loc.center 0 + 41 / 1000 + h2 := by
    have hbb := hQV_core.2 (eS.symm qV) hqV_loc_in
    set px := qR_loc.center 0 - (1 / 2 + 22 / 1000) * Real.sin δR
    set py := qR_loc.center 1 + (1 / 2 + 22 / 1000) * Real.cos δR
    have hd0 : |eS.symm qV 0 - px| < 22 / 1000 := by
      unfold normSq2 at hqV_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hqV_loc_pd
      have hsq : (eS.symm qV 0 - px) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqV_loc_pd, sq_nonneg (eS.symm qV 1 - py)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qV 0 - px)]
    have hd1 : |eS.symm qV 1 - py| < 22 / 1000 := by
      unfold normSq2 at hqV_loc_pd; simp only [Pi.sub_apply, vec2_zero, vec2_one] at hqV_loc_pd
      have hsq : (eS.symm qV 1 - py) ^ 2 < (22 / 1000 : ℝ) ^ 2 := by nlinarith only [hqV_loc_pd, sq_nonneg (eS.symm qV 0 - px)]
      rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (eS.symm qV 1 - py)]
    rcases abs_lt.mp hbb.1 with ⟨bx1, bx2⟩
    rcases abs_lt.mp hbb.2 with ⟨by1, by2⟩
    rcases abs_lt.mp hd0 with ⟨dx1, dx2⟩
    rcases abs_lt.mp hd1 with ⟨dy1, dy2⟩
    rcases abs_le.mp hδR_sin with ⟨sn1, sn2⟩
    have hc1_hi : qV_loc.center 1 < qR_loc.center 1 + 544 / 1000 + h2 := by
      dsimp only [py, h2] at by1 dy2 ⊢; nlinarith only [by1, dy2, hδR_cos1]
    have hc0_lo : qR_loc.center 0 - 41 / 1000 - h2 < qV_loc.center 0 := by
      dsimp only [px, h2] at bx2 dx1 ⊢; nlinarith only [bx2, dx1, sn2]
    have hc0_hi : qV_loc.center 0 < qR_loc.center 0 + 41 / 1000 + h2 := by
      dsimp only [px, h2] at bx1 dx2 ⊢; nlinarith only [bx1, dx2, sn1]
    have hc1_lo : qR_loc.center 1 + s1 + s2 ≤ qV_loc.center 1 := by
      by_contra hlt; push Not at hlt
      have hc1_gt : qR_loc.center 1 - s1 < qV_loc.center 1 + s2 := by
        dsimp only [py, s1, s2, h2] at by2 dy1 ⊢; nlinarith only [by2, dy1, hδR_cos]
      have hs1_pos : (0 : ℝ) < s1 := by dsimp only [s1]; norm_num
      have hs2_pos : (0 : ℝ) < s2 := by dsimp only [s2]; norm_num
      have hmy := open_inter_mid (a1 := qR_loc.center 1 - s1) (b1 := qR_loc.center 1 + s1)
        (a2 := qV_loc.center 1 - s2) (b2 := qV_loc.center 1 + s2)
        (by linarith only [hs1_pos]) (by linarith only [hs2_pos]) hc1_gt (by linarith only [hlt])
      have hmx := open_inter_mid (a1 := qR_loc.center 0 - s1) (b1 := qR_loc.center 0 + s1)
        (a2 := qV_loc.center 0 - s2) (b2 := qV_loc.center 0 + s2)
        (by linarith only [hs1_pos]) (by linarith only [hs2_pos])
        (by dsimp only [s1, s2, h2] at hc0_lo ⊢; linarith only [hc0_lo])
        (by dsimp only [s1, s2, h2] at hc0_hi ⊢; linarith only [hc0_hi])
      let zm : Fin 2 → ℝ := vec2
        ((max (qR_loc.center 0 - s1) (qV_loc.center 0 - s2) + min (qR_loc.center 0 + s1) (qV_loc.center 0 + s2)) / 2)
        ((max (qR_loc.center 1 - s1) (qV_loc.center 1 - s2) + min (qR_loc.center 1 + s1) (qV_loc.center 1 + s2)) / 2)
      have hzQR : eS zm ∈ QR.openRegion := (QR.mem_pullbackRigid_iff S.center φS zm).1.mp (hQR_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.1.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.1.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.1.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.1.2]⟩))
      have hzQV : eS zm ∈ QV.openRegion := (QV.mem_pullbackRigid_iff S.center φS zm).1.mp (hQV_core.1 zm
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.1], by dsimp only [zm]; rw [vec2_zero]; linarith only [hmx.2.2]⟩)
        (abs_lt.mpr ⟨by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.1], by dsimp only [zm]; rw [vec2_one]; linarith only [hmy.2.2]⟩))
      exact Set.disjoint_left.mp (hAll_disj hQVAll hQRAll hQVQR) hzQV hzQR
    exact ⟨hc1_lo, hc1_hi, hc0_lo, hc0_hi⟩
  -- Step 5: `T_loc.center ∈ openBall2 (1/2, 1/2) (82/100)` must meet one of `{S, QT, QU, QR, QV}`,
  -- forcing `T ∈ {S, QT, QU, QR, QV}`, hence `angleDistC4 S.angle T.angle ≤ 50 * ε ≤ C_loc * ε`!
  have hT_in_five : T = S ∨ T = QT ∨ T = QU ∨ T = QR ∨ T = QV := by
    by_contra hnot5; push Not at hnot5
    rcases hnot5 with ⟨hTS, hTQT, hTQU, hTQR, hTQV⟩
    have hcT_ball : (T_loc.center 0 - 1 / 2) ^ 2 + (T_loc.center 1 - 1 / 2) ^ 2 < (82 / 100 : ℝ) ^ 2 := by
      rcases hmeetT with ⟨z, hzT, hzB⟩
      have htri := sqrt_normSq2_add_le (T.center - z) (z - v)
      rw [sub_add_sub_cancel] at htri
      have h1 : Real.sqrt (normSq2 (T.center - z)) < 708 / 1000 := by
        have hsq := T.openRegion_subset_ball hzT
        have hsym : normSq2 (T.center - z) = normSq2 (z - T.center) := by unfold normSq2; simp only [Pi.sub_apply]; ring
        rw [hsym]
        calc Real.sqrt (normSq2 (z - T.center)) < Real.sqrt ((708 / 1000 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) (lt_trans hsq (by norm_num))
          _ = 708 / 1000 := Real.sqrt_sq (by norm_num)
      have h2 : Real.sqrt (normSq2 (z - v)) < 11 / 100 := by
        calc Real.sqrt (normSq2 (z - v)) < Real.sqrt ((11 / 100 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hzB
          _ = 11 / 100 := Real.sqrt_sq (by norm_num)
      have hlt : Real.sqrt (normSq2 (T.center - v)) < 82 / 100 := by linarith only [htri, h1, h2]
      have heq : (T_loc.center 0 - 1 / 2) ^ 2 + (T_loc.center 1 - 1 / 2) ^ 2 = normSq2 (T.center - v) := by
        have h0 : normSq2 (T_loc.center - vec2 (1 / 2) (1 / 2)) = normSq2 (T.center - v) := by
          rw [← heS_dist, hv_eq]; congr 1
          change eS (eS.symm T.center) - v = T.center - v; rw [eS.apply_symm_apply]
        simpa [normSq2, vec2] using h0
      rw [heq, ← Real.sq_sqrt (show 0 ≤ normSq2 (T.center - v) by unfold normSq2; positivity)]
      exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 (T.center - v)), hlt]) hlt
    -- Helper: if any open box inside `Q_loc.openRegion` has a closed point within `< 1/2` of `T_loc.center`, contradiction!
    have hkill_S : ∀ p0 p1 : ℝ, -(1 / 2 : ℝ) ≤ p0 → p0 ≤ 1 / 2 → -(1 / 2 : ℝ) ≤ p1 → p1 ≤ 1 / 2 →
        (T_loc.center 0 - p0) ^ 2 + (T_loc.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2 → False := by
      intro p0 p1 h0l h0u h1l h1u hd
      rcases rect_near_center_inter (Q := S.pullbackRigid S.center φS) (T := T_loc) (by norm_num) (by norm_num)
        (fun z hz0l hz0u hz1l hz1u => (S.mem_pullbackRigid_iff S.center φS z).1.mpr ((hS_std z).mpr fun i _ => by
          fin_cases i; exact ⟨hz0l, hz0u⟩; exact ⟨hz1l, hz1u⟩))
        ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ hd with ⟨z, hzS, hzT⟩
      exact Set.disjoint_left.mp (hAll_disj hTAll hSAll hTS)
        ((T.mem_pullbackRigid_iff S.center φS z).1.mp hzT) ((S.mem_pullbackRigid_iff S.center φS z).1.mp hzS)
    have hkill_QT : ∀ p0 p1 : ℝ, qT_loc.center 0 - s1 ≤ p0 → p0 ≤ qT_loc.center 0 + s1 →
        qT_loc.center 1 - s1 ≤ p1 → p1 ≤ qT_loc.center 1 + s1 →
        (T_loc.center 0 - p0) ^ 2 + (T_loc.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2 → False := by
      intro p0 p1 h0l h0u h1l h1u hd
      rcases rect_near_center_inter (Q := qT_loc) (T := T_loc) (by dsimp only [s1]; linarith) (by dsimp only [s1]; linarith)
        (fun z hz0l hz0u hz1l hz1u => hQT_core.1 z (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ hd with ⟨z, hzQ, hzT⟩
      exact Set.disjoint_left.mp (hAll_disj hTAll hQTAll hTQT)
        ((T.mem_pullbackRigid_iff S.center φS z).1.mp hzT) ((QT.mem_pullbackRigid_iff S.center φS z).1.mp hzQ)
    have hkill_QU : ∀ p0 p1 : ℝ, qU_loc.center 0 - s2 ≤ p0 → p0 ≤ qU_loc.center 0 + s2 →
        qU_loc.center 1 - s2 ≤ p1 → p1 ≤ qU_loc.center 1 + s2 →
        (T_loc.center 0 - p0) ^ 2 + (T_loc.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2 → False := by
      intro p0 p1 h0l h0u h1l h1u hd
      rcases rect_near_center_inter (Q := qU_loc) (T := T_loc) (by dsimp only [s2]; linarith) (by dsimp only [s2]; linarith)
        (fun z hz0l hz0u hz1l hz1u => hQU_core.1 z (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ hd with ⟨z, hzQ, hzT⟩
      exact Set.disjoint_left.mp (hAll_disj hTAll hQUAll hTQU)
        ((T.mem_pullbackRigid_iff S.center φS z).1.mp hzT) ((QU.mem_pullbackRigid_iff S.center φS z).1.mp hzQ)
    have hkill_QR : ∀ p0 p1 : ℝ, qR_loc.center 0 - s1 ≤ p0 → p0 ≤ qR_loc.center 0 + s1 →
        qR_loc.center 1 - s1 ≤ p1 → p1 ≤ qR_loc.center 1 + s1 →
        (T_loc.center 0 - p0) ^ 2 + (T_loc.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2 → False := by
      intro p0 p1 h0l h0u h1l h1u hd
      rcases rect_near_center_inter (Q := qR_loc) (T := T_loc) (by dsimp only [s1]; linarith) (by dsimp only [s1]; linarith)
        (fun z hz0l hz0u hz1l hz1u => hQR_core.1 z (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ hd with ⟨z, hzQ, hzT⟩
      exact Set.disjoint_left.mp (hAll_disj hTAll hQRAll hTQR)
        ((T.mem_pullbackRigid_iff S.center φS z).1.mp hzT) ((QR.mem_pullbackRigid_iff S.center φS z).1.mp hzQ)
    have hkill_QV : ∀ p0 p1 : ℝ, qV_loc.center 0 - s2 ≤ p0 → p0 ≤ qV_loc.center 0 + s2 →
        qV_loc.center 1 - s2 ≤ p1 → p1 ≤ qV_loc.center 1 + s2 →
        (T_loc.center 0 - p0) ^ 2 + (T_loc.center 1 - p1) ^ 2 < (1 / 2 : ℝ) ^ 2 → False := by
      intro p0 p1 h0l h0u h1l h1u hd
      rcases rect_near_center_inter (Q := qV_loc) (T := T_loc) (by dsimp only [s2]; linarith) (by dsimp only [s2]; linarith)
        (fun z hz0l hz0u hz1l hz1u => hQV_core.1 z (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩))
        ⟨h0l, h0u⟩ ⟨h1l, h1u⟩ hd with ⟨z, hzQ, hzT⟩
      exact Set.disjoint_left.mp (hAll_disj hTAll hQVAll hTQV)
        ((T.mem_pullbackRigid_iff S.center φS z).1.mp hzT) ((QV.mem_pullbackRigid_iff S.center φS z).1.mp hzQ)
    set x := T_loc.center 0
    set y := T_loc.center 1
    have hxy_lo : -(32 / 100 : ℝ) < x ∧ x < 132 / 100 ∧ -(32 / 100 : ℝ) < y ∧ y < 132 / 100 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [hcT_ball, sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
    rcases abs_lt.mp hcT_box.1 with ⟨cTx_lo, cTx_hi⟩
    rcases abs_lt.mp hcR_box.1 with ⟨cRy_lo, cRy_hi⟩
    -- Substitute exact rational values for `s1, h1, s2, h2` so every linear check is purely rational
    have hs1_val : s1 = 481676 / 1000000 := by dsimp only [s1]; norm_num
    have hh1_val : h1 = 518 / 1000 := by dsimp only [h1]; norm_num
    have hs2_val : s2 = 462704 / 1000000 := by dsimp only [s2]; norm_num
    have hh2_val : h2 = 536 / 1000 := by dsimp only [h2]; norm_num
    rw [hs1_val] at hkill_QT hkill_QR
    rw [hs2_val] at hkill_QU hkill_QV
    rw [hs1_val, hh1_val] at hcT_box hcR_box
    rw [hs1_val, hs2_val, hh2_val] at hcU_box hcV_box
    -- 4-quadrant exhaustive case split around `(1/2, 1/2)`:
    by_cases hx_le : x ≤ 1 / 2
    · by_cases hy_le : y ≤ 1 / 2 + 46 / 100
      · exact hkill_S x (min y (1 / 2)) (by linarith only [hxy_lo.1]) hx_le
          (le_min (by linarith only [hxy_lo.2.2.1]) (by norm_num)) (min_le_right _ _)
          (by rcases min_cases y (1 / 2) with ⟨he, h⟩ | ⟨he, h⟩ <;> nlinarith only [he, h, hy_le])
      · push Not at hy_le
        have hx_gt : -(19 / 100 : ℝ) < x := by nlinarith only [hcT_ball, hy_le, hx_le]
        by_cases hxT : x ≤ qT_loc.center 0 + 481676 / 1000000
        · let px := min (max x (qT_loc.center 0 - 481676 / 1000000)) (qT_loc.center 0 + 481676 / 1000000)
          let py := min (max y (qT_loc.center 1 - 481676 / 1000000)) (qT_loc.center 1 + 481676 / 1000000)
          exact hkill_QT px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
            (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
              have hdx := clamp_Icc_sub_sq_le (a := qT_loc.center 0 - 481676 / 1000000) (b := qT_loc.center 0 + 481676 / 1000000) (t := x) (d := 25 / 100)
                (by linarith) (by norm_num) (by linarith only [hx_gt, cTx_hi]) (by linarith only [hxT])
              have hdy := clamp_Icc_sub_sq_le (a := qT_loc.center 1 - 481676 / 1000000) (b := qT_loc.center 1 + 481676 / 1000000) (t := y) (d := 14 / 100)
                (by linarith) (by norm_num) (by linarith only [hy_le, hcT_box.2.2])
                (by linarith only [hxy_lo.2.2.2, hcT_box.2.1])
              dsimp only [px, py]; linarith only [hdx, hdy])
        · push Not at hxT
          let px := min (max x (qU_loc.center 0 - 462704 / 1000000)) (qU_loc.center 0 + 462704 / 1000000)
          let py := min (max y (qU_loc.center 1 - 462704 / 1000000)) (qU_loc.center 1 + 462704 / 1000000)
          exact hkill_QU px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
            (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
              have hdx := clamp_Icc_sub_sq_le (a := qU_loc.center 0 - 462704 / 1000000) (b := qU_loc.center 0 + 462704 / 1000000) (t := x) (d := 14 / 100)
                (by linarith) (by norm_num) (by linarith only [hxT, hcU_box.2.1])
                (by linarith only [hx_le, cTx_lo, hcU_box.1])
              have hdy := clamp_Icc_sub_sq_le (a := qU_loc.center 1 - 462704 / 1000000) (b := qU_loc.center 1 + 462704 / 1000000) (t := y) (d := 46 / 100)
                (by linarith) (by norm_num) (by linarith only [hy_le, hcT_box.2.2, hcU_box.2.2.2])
                (by linarith only [hxy_lo.2.2.2, hcT_box.2.1, hcU_box.2.2.1])
              dsimp only [px, py]; linarith only [hdx, hdy])
    · push Not at hx_le
      by_cases hy_le : y ≤ 1 / 2
      · by_cases hx46 : x ≤ 1 / 2 + 46 / 100
        · exact hkill_S (1 / 2) y (by norm_num) le_rfl (by linarith only [hxy_lo.2.2.1]) hy_le
            (by nlinarith only [hx_le, hx46])
        · push Not at hx46
          have hy_gt : -(19 / 100 : ℝ) < y := by nlinarith only [hcT_ball, hx46, hy_le]
          by_cases hyR : y ≤ qR_loc.center 1 + 481676 / 1000000
          · let px := min (max x (qR_loc.center 0 - 481676 / 1000000)) (qR_loc.center 0 + 481676 / 1000000)
            let py := min (max y (qR_loc.center 1 - 481676 / 1000000)) (qR_loc.center 1 + 481676 / 1000000)
            exact hkill_QR px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                have hdy := clamp_Icc_sub_sq_le (a := qR_loc.center 1 - 481676 / 1000000) (b := qR_loc.center 1 + 481676 / 1000000) (t := y) (d := 25 / 100)
                  (by linarith) (by norm_num) (by linarith only [hy_gt, cRy_hi]) (by linarith only [hyR])
                have hdx := clamp_Icc_sub_sq_le (a := qR_loc.center 0 - 481676 / 1000000) (b := qR_loc.center 0 + 481676 / 1000000) (t := x) (d := 14 / 100)
                  (by linarith) (by norm_num) (by linarith only [hx46, hcR_box.2.2])
                  (by linarith only [hxy_lo.2.1, hcR_box.2.1])
                dsimp only [px, py]; linarith only [hdx, hdy])
          · push Not at hyR
            let px := min (max x (qV_loc.center 0 - 462704 / 1000000)) (qV_loc.center 0 + 462704 / 1000000)
            let py := min (max y (qV_loc.center 1 - 462704 / 1000000)) (qV_loc.center 1 + 462704 / 1000000)
            exact hkill_QV px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                have hdy := clamp_Icc_sub_sq_le (a := qV_loc.center 1 - 462704 / 1000000) (b := qV_loc.center 1 + 462704 / 1000000) (t := y) (d := 14 / 100)
                  (by linarith) (by norm_num) (by linarith only [hyR, hcV_box.2.1])
                  (by linarith only [hy_le, cRy_lo, hcV_box.1])
                have hdx := clamp_Icc_sub_sq_le (a := qV_loc.center 0 - 462704 / 1000000) (b := qV_loc.center 0 + 462704 / 1000000) (t := x) (d := 46 / 100)
                  (by linarith) (by norm_num) (by linarith only [hx46, hcR_box.2.2, hcV_box.2.2.2])
                  (by linarith only [hxy_lo.2.1, hcR_box.2.1, hcV_box.2.2.1])
                dsimp only [px, py]; linarith only [hdx, hdy])
      · -- Quadrant 4: `x > 1/2` and `y > 1/2`!
        push Not at hy_le
        by_cases hnear : (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2
        · exact hkill_S (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) le_rfl hnear
        push Not at hnear
        by_cases hxy : y ≤ x
        · have hx_lo4 : 1 / 2 + 35 / 100 ≤ x := by nlinarith only [hnear, hxy, hx_le, hy_le]
          have hy_hi4 : y < 1 / 2 + 58 / 100 := by nlinarith only [hcT_ball, hxy, hx_le, hy_le]
          by_cases hyR : y ≤ qR_loc.center 1 + 481676 / 1000000
          · let px := min (max x (qR_loc.center 0 - 481676 / 1000000)) (qR_loc.center 0 + 481676 / 1000000)
            let py := min (max y (qR_loc.center 1 - 481676 / 1000000)) (qR_loc.center 1 + 481676 / 1000000)
            exact hkill_QR px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                have hdy := clamp_Icc_sub_sq_le (a := qR_loc.center 1 - 481676 / 1000000) (b := qR_loc.center 1 + 481676 / 1000000) (t := y) (d := 0)
                  (by linarith) le_rfl (by linarith only [hy_le, cRy_hi]) (by linarith only [hyR])
                have hdx := clamp_Icc_sub_sq_le (a := qR_loc.center 0 - 481676 / 1000000) (b := qR_loc.center 0 + 481676 / 1000000) (t := x) (d := 14 / 100)
                  (by linarith) (by norm_num) (by linarith only [hx_lo4, hcR_box.2.2])
                  (by linarith only [hxy_lo.2.1, hcR_box.2.1])
                dsimp only [px, py]; linarith only [hdx, hdy])
          · push Not at hyR
            let px := min (max x (qV_loc.center 0 - 462704 / 1000000)) (qV_loc.center 0 + 462704 / 1000000)
            let py := min (max y (qV_loc.center 1 - 462704 / 1000000)) (qV_loc.center 1 + 462704 / 1000000)
            exact hkill_QV px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                by_cases hy46 : y ≤ 1 / 2 + 46 / 100
                · have hdy := clamp_Icc_sub_sq_le (a := qV_loc.center 1 - 462704 / 1000000) (b := qV_loc.center 1 + 462704 / 1000000) (t := y) (d := 14 / 100)
                    (by linarith) (by norm_num) (by linarith only [hyR, hcV_box.2.1])
                    (by linarith only [hy46, cRy_lo, hcV_box.1])
                  have hdx := clamp_Icc_sub_sq_le (a := qV_loc.center 0 - 462704 / 1000000) (b := qV_loc.center 0 + 462704 / 1000000) (t := x) (d := 46 / 100)
                    (by linarith) (by norm_num) (by linarith only [hx_lo4, hcR_box.2.2, hcV_box.2.2.2])
                    (by linarith only [hxy_lo.2.1, hcR_box.2.1, hcV_box.2.2.1])
                  dsimp only [px, py]; linarith only [hdx, hdy]
                · push Not at hy46
                  have hx_hi4b : x < 1 / 2 + 69 / 100 := by nlinarith only [hcT_ball, hy46, hx_le]
                  have hdy := clamp_Icc_sub_sq_le (a := qV_loc.center 1 - 462704 / 1000000) (b := qV_loc.center 1 + 462704 / 1000000) (t := y) (d := 22 / 100)
                    (by linarith) (by norm_num) (by linarith only [hyR, hcV_box.2.1])
                    (by linarith only [hy_hi4, cRy_lo, hcV_box.1])
                  have hdx := clamp_Icc_sub_sq_le (a := qV_loc.center 0 - 462704 / 1000000) (b := qV_loc.center 0 + 462704 / 1000000) (t := x) (d := 33 / 100)
                    (by linarith) (by norm_num) (by linarith only [hy46, hxy, hcR_box.2.2, hcV_box.2.2.2])
                    (by linarith only [hx_hi4b, hcR_box.2.1, hcV_box.2.2.1])
                  dsimp only [px, py]; linarith only [hdx, hdy])
        · -- Mirror `x < y` in Quadrant 4 using `QT, QU`:
          push Not at hxy
          have hy_lo4 : 1 / 2 + 35 / 100 ≤ y := by nlinarith only [hnear, hxy, hx_le, hy_le]
          have hx_hi4 : x < 1 / 2 + 58 / 100 := by nlinarith only [hcT_ball, hxy, hx_le, hy_le]
          by_cases hxT : x ≤ qT_loc.center 0 + 481676 / 1000000
          · let px := min (max x (qT_loc.center 0 - 481676 / 1000000)) (qT_loc.center 0 + 481676 / 1000000)
            let py := min (max y (qT_loc.center 1 - 481676 / 1000000)) (qT_loc.center 1 + 481676 / 1000000)
            exact hkill_QT px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                have hdx := clamp_Icc_sub_sq_le (a := qT_loc.center 0 - 481676 / 1000000) (b := qT_loc.center 0 + 481676 / 1000000) (t := x) (d := 0)
                  (by linarith) le_rfl (by linarith only [hx_le, cTx_hi]) (by linarith only [hxT])
                have hdy := clamp_Icc_sub_sq_le (a := qT_loc.center 1 - 481676 / 1000000) (b := qT_loc.center 1 + 481676 / 1000000) (t := y) (d := 14 / 100)
                  (by linarith) (by norm_num) (by linarith only [hy_lo4, hcT_box.2.2])
                  (by linarith only [hxy_lo.2.2.2, hcT_box.2.1])
                dsimp only [px, py]; linarith only [hdx, hdy])
          · push Not at hxT
            let px := min (max x (qU_loc.center 0 - 462704 / 1000000)) (qU_loc.center 0 + 462704 / 1000000)
            let py := min (max y (qU_loc.center 1 - 462704 / 1000000)) (qU_loc.center 1 + 462704 / 1000000)
            exact hkill_QU px py (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _)
              (le_min (le_max_right _ _) (by linarith)) (min_le_right _ _) (by
                by_cases hx46 : x ≤ 1 / 2 + 46 / 100
                · have hdx := clamp_Icc_sub_sq_le (a := qU_loc.center 0 - 462704 / 1000000) (b := qU_loc.center 0 + 462704 / 1000000) (t := x) (d := 14 / 100)
                    (by linarith) (by norm_num) (by linarith only [hxT, hcU_box.2.1])
                    (by linarith only [hx46, cTx_lo, hcU_box.1])
                  have hdy := clamp_Icc_sub_sq_le (a := qU_loc.center 1 - 462704 / 1000000) (b := qU_loc.center 1 + 462704 / 1000000) (t := y) (d := 46 / 100)
                    (by linarith) (by norm_num) (by linarith only [hy_lo4, hcT_box.2.2, hcU_box.2.2.2])
                    (by linarith only [hxy_lo.2.2.2, hcT_box.2.1, hcU_box.2.2.1])
                  dsimp only [px, py]; linarith only [hdx, hdy]
                · push Not at hx46
                  have hy_hi4b : y < 1 / 2 + 69 / 100 := by nlinarith only [hcT_ball, hx46, hy_le]
                  have hdx := clamp_Icc_sub_sq_le (a := qU_loc.center 0 - 462704 / 1000000) (b := qU_loc.center 0 + 462704 / 1000000) (t := x) (d := 22 / 100)
                    (by linarith) (by norm_num) (by linarith only [hxT, hcU_box.2.1])
                    (by linarith only [hx_hi4, cTx_lo, hcU_box.1])
                  have hdy := clamp_Icc_sub_sq_le (a := qU_loc.center 1 - 462704 / 1000000) (b := qU_loc.center 1 + 462704 / 1000000) (t := y) (d := 33 / 100)
                    (by linarith) (by norm_num) (by linarith only [hx46, hxy, hcT_box.2.2, hcU_box.2.2.2])
                    (by linarith only [hy_hi4b, hcT_box.2.1, hcU_box.2.2.1])
                  dsimp only [px, py]; linarith only [hdx, hdy])
  rcases hT_in_five with rfl | rfl | rfl | rfl | rfl
  · rw [angleDistC4_self]; unfold C_loc; linarith only [hε_nn]
  · unfold C_loc; linarith only [hQT_ang, hε_nn]
  · unfold C_loc; linarith only [hQU_S_ang, hε_nn]
  · unfold C_loc; linarith only [hQR_ang, hε_nn]
  · unfold C_loc; linarith only [hQV_S_ang, hε_nn]

end SquarePacking
