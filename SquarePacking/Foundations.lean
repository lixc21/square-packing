module

public import SquarePacking.Lower.OrientationRigidity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Foundational 2D Packing Estimates (`SquarePacking.Foundations`)

Core analytical inequalities for unrestricted packings of rotated unit squares in `[0, L]^2`:
1. The tilt-gradient bound (`tilt_gradient_bound`) with explicit constant `C_con`;
2. The 1D FTC supremum bound (`ftc_1d_abs_le_half_L1`), the 2D Loomis-Whitney Sobolev inequality
   (`sobolev_2d_L2_le`), the tilt-energy bound (`tilt_energy_bound`) with explicit constant `C_sob`,
   and the slice-supremum estimate (`slice_sup_bound`);
3. The projection surplus inequality (`projection_surplus_raw`, `projection_surplus_ineq`) and the
   uniform wasted-area floor (`wastedArea_pos_floor`) with explicit constant `c_floor`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking

open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal

/-- Finite-sum integrability of real-valued functions. -/
theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of Bochner integrals of real-valued functions. -/
theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Continuity of finite sums of real-valued functions. -/
theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Negation invariance of Lebesgue measure on `Fin 2 → ℝ`. -/
instance instIsNegInvariantVolumeFin2 : (volume : Measure (Fin 2 → ℝ)).IsNegInvariant := by
  have h1 : (fun u : Fin 2 → ℝ => -u) = rigidEquiv 0 Real.pi := by
    funext u; ext i; fin_cases i <;> simp [rigidEquiv_apply, vec2, Real.cos_pi, Real.sin_pi]
  refine ⟨?_⟩
  change Measure.map (fun u : Fin 2 → ℝ => -u) volume = volume
  rw [h1]
  exact (rigidEquiv_measurePreserving 0 Real.pi).map_eq

/-- Shift a `HasDerivAt` at `0` to any basepoint `s : ℝ`. -/
theorem hasDerivAt_shift_zero {f : ℝ → ℝ} {f' s : ℝ}
    (h : HasDerivAt (fun h : ℝ => f (s + h)) f' (0 : ℝ)) :
    HasDerivAt f f' s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa [zero_add] using h

/-- Recombining coordinates from `fin2EquivProd` recovers the original vector. -/
@[simp] theorem vec2_fin2EquivProd (x : Fin 2 → ℝ) :
    vec2 (fin2EquivProd x).1 (fin2EquivProd x).2 = x := by
  ext i; fin_cases i <;> rfl

/-- Measurability of the open Euclidean ball `openBall2 x r`. -/
theorem openBall2_measurableSet (x : Fin 2 → ℝ) (r : ℝ) : MeasurableSet (openBall2 x r) := by
  have hopen : IsOpen (openBall2 x r) :=
    isOpen_lt ((((continuous_apply (0 : Fin 2)).sub continuous_const).pow 2).add
      (((continuous_apply (1 : Fin 2)).sub continuous_const).pow 2)) continuous_const
  exact hopen.measurableSet

/-- Product set-integral Fubini (`∫ p in s ×ˢ t, f p = ∫ x in s, ∫ y in t, f (x, y)`). -/
theorem setIntegral_prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ p in s ×ˢ t, f p ∂(μ.prod ν) = ∫ x in s, ∫ y in t, f (x, y) ∂ν ∂μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  rw [← Measure.prod_restrict]
  exact integral_prod f hf

/-- Symmetric product set-integral Fubini (`∫ p in s ×ˢ t, f p = ∫ y in t, ∫ x in s, f (x, y)`). -/
theorem setIntegral_prod_symm_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ p in s ×ˢ t, f p ∂(μ.prod ν) = ∫ y in t, ∫ x in s, f (x, y) ∂μ ∂ν := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  rw [← Measure.prod_restrict]
  exact integral_prod_symm f hf

/-! ## Section 1: Tile Fields, Smoothed Fields, and the Tilt-Gradient Bound -/

/-- Piecewise-constant tile field assigning `w q.angle` on `q.openRegion` (`0` on the void). -/
def tileField {L : ℝ} (P : Packing L) (w : ℝ → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ q ∈ P.squares, q.openRegion.indicator (fun _ => w q.angle) x

/-- Smoothed tile field `mol2D (1/20) * tileField P w`. -/
def smoothTileField {L : ℝ} (P : Packing L) (w : ℝ → ℝ) : (Fin 2 → ℝ) → ℝ :=
  conv2D (mol2D (1 / 125)) (tileField P w)

/-- First partial derivative of `smoothTileField P w` along axis `a : Fin 2`. -/
def smoothTileField_d1 {L : ℝ} (P : Packing L) (w : ℝ → ℝ) (a : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  ∑ q ∈ P.squares, w q.angle * ∫ y in q.openRegion, mol2D_d1 (1 / 125) a (x - y)

/-- Explicit inner core `c_q + R(q.angle)[-2/5, 2/5]^2 ⊂ q.openRegion` at distance `≥ 1/10 > 1/20`
from `∂q`. -/
def UnitSquare.innerBox (q : UnitSquare) : Set (Fin 2 → ℝ) :=
  (rigidEquiv q.center q.angle).symm ⁻¹' Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(2 / 5 : ℝ)) (2 / 5)

theorem UnitSquare.innerBox_props (q : UnitSquare) :
    MeasurableSet q.innerBox ∧
    q.innerBox ⊆ q.openRegion ∧
    volume q.innerBox = ENNReal.ofReal (16 / 25 : ℝ) ∧
    (∀ x ∈ q.innerBox, ∀ y : Fin 2 → ℝ, normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 → y ∈ q.openRegion) := by
  let e := rigidEquiv q.center q.angle
  have he_mp := rigidEquiv_measurePreserving q.center q.angle
  have hbox_meas : MeasurableSet (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(2 / 5 : ℝ)) (2 / 5)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  refine ⟨hbox_meas.preimage e.symm.measurable, ?_, ?_, ?_⟩
  · intro x hx
    have hpre := q.preimage_openRegion
    have hx' : e.symm x ∈ stdOpenSquare := fun a _ => by
      have ha := hx a (Set.mem_univ a); exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [← hpre, Set.mem_preimage, e.apply_symm_apply] at hx'; exact hx'
  · unfold UnitSquare.innerBox
    rw [he_mp.symm.measure_preimage hbox_meas.nullMeasurableSet,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  · intro x hx y hy
    have hdist : normSq2 (e.symm y - e.symm x) < (1 / 125 : ℝ) ^ 2 := by
      have h := rigidEquiv_preserves_normSq q.center q.angle (e.symm y) (e.symm x)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      have hsym : normSq2 (y - x) = normSq2 (x - y) := by unfold normSq2; simp only [Pi.sub_apply]; ring
      linarith only [h, hsym, hy]
    have hmem : e.symm y ∈ stdOpenSquare := fun a _ => by
      unfold normSq2 at hdist; simp only [Pi.sub_apply] at hdist
      fin_cases a
      · have ha : -(2 / 5 : ℝ) ≤ e.symm x 0 ∧ e.symm x 0 ≤ 2 / 5 := hx 0 (Set.mem_univ 0)
        have hsq : (e.symm y 0 - e.symm x 0) ^ 2 < (1 / 125 : ℝ) ^ 2 := by
          nlinarith only [hdist, sq_nonneg (e.symm y 1 - e.symm x 1)]
        rw [← sq_abs] at hsq
        have habs : |e.symm y 0 - e.symm x 0| < 1 / 125 := by nlinarith only [hsq, abs_nonneg (e.symm y 0 - e.symm x 0)]
        rcases abs_lt.mp habs with ⟨d1, d2⟩
        change -(1 / 2 : ℝ) < e.symm y 0 ∧ e.symm y 0 < 1 / 2
        exact ⟨by linarith only [ha.1, d1], by linarith only [ha.2, d2]⟩
      · have ha : -(2 / 5 : ℝ) ≤ e.symm x 1 ∧ e.symm x 1 ≤ 2 / 5 := hx 1 (Set.mem_univ 1)
        have hsq : (e.symm y 1 - e.symm x 1) ^ 2 < (1 / 125 : ℝ) ^ 2 := by
          nlinarith only [hdist, sq_nonneg (e.symm y 0 - e.symm x 0)]
        rw [← sq_abs] at hsq
        have habs : |e.symm y 1 - e.symm x 1| < 1 / 125 := by nlinarith only [hsq, abs_nonneg (e.symm y 1 - e.symm x 1)]
        rcases abs_lt.mp habs with ⟨d1, d2⟩
        change -(1 / 2 : ℝ) < e.symm y 1 ∧ e.symm y 1 < 1 / 2
        exact ⟨by linarith only [ha.1, d1], by linarith only [ha.2, d2]⟩
    have hpre := q.preimage_openRegion
    rw [← hpre, Set.mem_preimage, e.apply_symm_apply] at hmem; exact hmem


/-- Tighter inner core `c_q + R(q.angle)[-123/250, 123/250]^2 ⊂ q.openRegion` at distance `1/125`
from `∂q`, of area `(123/125)^2 = 15129/15625 > 0.968`. -/
def UnitSquare.innerBox125 (q : UnitSquare) : Set (Fin 2 → ℝ) :=
  (rigidEquiv q.center q.angle).symm ⁻¹' Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(123 / 250 : ℝ)) (123 / 250)

theorem UnitSquare.innerBox125_props (q : UnitSquare) :
    MeasurableSet q.innerBox125 ∧
    q.innerBox125 ⊆ q.openRegion ∧
    volume q.innerBox125 = ENNReal.ofReal (15129 / 15625 : ℝ) ∧
    (∀ x ∈ q.innerBox125, ∀ y : Fin 2 → ℝ, normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 → y ∈ q.openRegion) := by
  let e := rigidEquiv q.center q.angle
  have he_mp := rigidEquiv_measurePreserving q.center q.angle
  have hbox_meas : MeasurableSet (Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(123 / 250 : ℝ)) (123 / 250)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  refine ⟨hbox_meas.preimage e.symm.measurable, ?_, ?_, ?_⟩
  · intro x hx
    have hpre := q.preimage_openRegion
    have hx' : e.symm x ∈ stdOpenSquare := fun a _ => by
      have ha := hx a (Set.mem_univ a); exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [← hpre, Set.mem_preimage, e.apply_symm_apply] at hx'; exact hx'
  · unfold UnitSquare.innerBox125
    rw [he_mp.symm.measure_preimage hbox_meas.nullMeasurableSet,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  · intro x hx y hy
    have hdist : normSq2 (e.symm y - e.symm x) < (1 / 125 : ℝ) ^ 2 := by
      have h := rigidEquiv_preserves_normSq q.center q.angle (e.symm y) (e.symm x)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      have hsym : normSq2 (y - x) = normSq2 (x - y) := by unfold normSq2; simp only [Pi.sub_apply]; ring
      linarith only [h, hsym, hy]
    have hmem : e.symm y ∈ stdOpenSquare := fun a _ => by
      unfold normSq2 at hdist; simp only [Pi.sub_apply] at hdist
      fin_cases a
      · have ha : -(123 / 250 : ℝ) ≤ e.symm x 0 ∧ e.symm x 0 ≤ 123 / 250 := hx 0 (Set.mem_univ 0)
        have hsq : (e.symm y 0 - e.symm x 0) ^ 2 < (1 / 125 : ℝ) ^ 2 := by
          nlinarith only [hdist, sq_nonneg (e.symm y 1 - e.symm x 1)]
        rw [← sq_abs] at hsq
        have habs : |e.symm y 0 - e.symm x 0| < 1 / 125 := by nlinarith only [hsq, abs_nonneg (e.symm y 0 - e.symm x 0)]
        rcases abs_lt.mp habs with ⟨d1, d2⟩
        change -(1 / 2 : ℝ) < e.symm y 0 ∧ e.symm y 0 < 1 / 2
        exact ⟨by linarith only [ha.1, d1], by linarith only [ha.2, d2]⟩
      · have ha : -(123 / 250 : ℝ) ≤ e.symm x 1 ∧ e.symm x 1 ≤ 123 / 250 := hx 1 (Set.mem_univ 1)
        have hsq : (e.symm y 1 - e.symm x 1) ^ 2 < (1 / 125 : ℝ) ^ 2 := by
          nlinarith only [hdist, sq_nonneg (e.symm y 0 - e.symm x 0)]
        rw [← sq_abs] at hsq
        have habs : |e.symm y 1 - e.symm x 1| < 1 / 125 := by nlinarith only [hsq, abs_nonneg (e.symm y 1 - e.symm x 1)]
        rcases abs_lt.mp habs with ⟨d1, d2⟩
        change -(1 / 2 : ℝ) < e.symm y 1 ∧ e.symm y 1 < 1 / 2
        exact ⟨by linarith only [ha.1, d1], by linarith only [ha.2, d2]⟩
    have hpre := q.preimage_openRegion
    rw [← hpre, Set.mem_preimage, e.apply_symm_apply] at hmem; exact hmem

/-- Helper: `smoothTileField P w` written as a finite sum over `P.squares`. -/
theorem smoothTileField_eq_sum {L : ℝ} (P : Packing L) (w : ℝ → ℝ) (x : Fin 2 → ℝ) :
    smoothTileField P w x =
      ∑ q ∈ P.squares, w q.angle * ∫ y in q.openRegion, mol2D (1 / 125) (x - y) := by
  unfold smoothTileField conv2D tileField
  simp_rw [Finset.mul_sum]
  have hint : ∀ q ∈ P.squares, Integrable
      (fun y => mol2D (1 / 125) (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) volume := fun q _ => by
    have hrew : (fun y => mol2D (1 / 125) (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) =
        q.openRegion.indicator (fun y => w q.angle * mol2D (1 / 125) (x - y)) := by
      funext y; by_cases hy : y ∈ q.openRegion <;> simp [hy, mul_comm]
    rw [hrew, integrable_indicator_iff q.openRegion_measurableSet]
    exact ((continuous_const.mul ((mol2D_continuous (1 / 125)).comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
  rw [integral_finset_sum_real P.squares hint]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hrew : (fun y => mol2D (1 / 125) (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) =
      q.openRegion.indicator (fun y => w q.angle * mol2D (1 / 125) (x - y)) := by
    funext y; by_cases hy : y ∈ q.openRegion <;> simp [hy, mul_comm]
  rw [hrew, integral_indicator q.openRegion_measurableSet, integral_const_mul]

/-- Helper: `smoothTileField_d1 P w a` equals `conv2D (mol2D_d1 (1/20) a) (tileField P w)`. -/
theorem smoothTileField_d1_eq_conv {L : ℝ} (P : Packing L) (w : ℝ → ℝ) (a : Fin 2) (x : Fin 2 → ℝ) :
    smoothTileField_d1 P w a x = conv2D (mol2D_d1 (1 / 125) a) (tileField P w) x := by
  unfold smoothTileField_d1 conv2D tileField
  simp_rw [Finset.mul_sum]
  have hp := mol2D_d1_props (by norm_num : (0 : ℝ) < 1 / 125) a
  have hint : ∀ q ∈ P.squares, Integrable
      (fun y => mol2D_d1 (1 / 125) a (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) volume := fun q _ => by
    have hrew : (fun y => mol2D_d1 (1 / 125) a (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) =
        q.openRegion.indicator (fun y => w q.angle * mol2D_d1 (1 / 125) a (x - y)) := by
      funext y; by_cases hy : y ∈ q.openRegion <;> simp [hy, mul_comm]
    rw [hrew, integrable_indicator_iff q.openRegion_measurableSet]
    exact ((continuous_const.mul (hp.1.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      q.closedRegion_isCompact).mono_set q.openRegion_subset_closedRegion
  rw [integral_finset_sum_real P.squares hint]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hrew : (fun y => mol2D_d1 (1 / 125) a (x - y) * q.openRegion.indicator (fun _ => w q.angle) y) =
      q.openRegion.indicator (fun y => w q.angle * mol2D_d1 (1 / 125) a (x - y)) := by
    funext y; by_cases hy : y ∈ q.openRegion <;> simp [hy, mul_comm]
  rw [hrew, integral_indicator q.openRegion_measurableSet, integral_const_mul]

/-- Oddness gives `∫ u, mol2D_d1 r a u = 0`. -/
theorem integral_mol2D_d1_zero {r : ℝ} (_hr : 0 < r) (a : Fin 2) :
    ∫ u : Fin 2 → ℝ, mol2D_d1 r a u = 0 := by
  have hodd : ∀ u : Fin 2 → ℝ, mol2D_d1 r a (-u) = -mol2D_d1 r a u := fun u => by
    unfold mol2D_d1 mol2D_unit_d1
    have h0 : (-u 0 / r) ^ 2 = (u 0 / r) ^ 2 := by ring
    have h1 : (-u 1 / r) ^ 2 = (u 1 / r) ^ 2 := by ring
    simp only [Pi.neg_apply, h0, h1]; ring
  have hneg : ∫ u : Fin 2 → ℝ, mol2D_d1 r a (-u) = ∫ u : Fin 2 → ℝ, mol2D_d1 r a u :=
    integral_neg_eq_self (mol2D_d1 r a) volume
  simp_rw [hodd, integral_neg] at hneg
  linarith only [hneg]

/-- Regularity and axial differentiability of `smoothTileField P w`. -/
theorem smoothTileField_regularity {L : ℝ} (P : Packing L) (w : ℝ → ℝ) :
    Continuous (smoothTileField P w) ∧
    (∀ a, Continuous (smoothTileField_d1 P w a)) ∧
    (∀ a x, HasDerivAt (fun s : ℝ => smoothTileField P w (x + s • stdBasis2 a)) (smoothTileField_d1 P w a x) (0 : ℝ)) ∧
    (∀ x, x ∉ symBox (L + 1) → smoothTileField P w x = 0) ∧
    (∀ a x, x ∉ symBox (L + 1) → smoothTileField_d1 P w a x = 0) := by
  have hfar : ∀ x, x ∉ symBox (L + 1) → ∀ q ∈ P.squares, ∀ y ∈ q.openRegion,
      (1 / 125 : ℝ) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x hx q hq y hy
    rcases P.inBox q hq y hy with ⟨h0l, h0u, h1l, h1u⟩
    unfold symBox at hx; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with h0 | h1
    · rcases lt_abs.mp h0 with h | h <;> nlinarith only [h, h0l, h0u, sq_nonneg (x 1 - y 1)]
    · rcases lt_abs.mp h1 with h | h <;> nlinarith only [h, h1l, h1u, sq_nonneg (x 0 - y 0)]
  have hp1 := fun a => mol2D_d1_props (by norm_num : (0 : ℝ) < 1 / 125) a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show smoothTileField P w = fun x => ∑ q ∈ P.squares, w q.angle * ∫ y in q.openRegion, mol2D (1 / 125) (x - y) from
      funext (smoothTileField_eq_sum P w)]
    refine continuous_finset_sum_real _ fun q _ => continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun _ => 7 / (Real.pi * (1 / 125 : ℝ) ^ 2))
      (fun z => ((mol2D_continuous (1 / 125)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mol2D_nonneg (by norm_num) _)]; exact mol2D_le (by norm_num) _)
      (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
      (Eventually.of_forall fun y => (mol2D_continuous (1 / 125)).comp (continuous_id.sub continuous_const))
  · intro a
    unfold smoothTileField_d1
    refine continuous_finset_sum_real _ fun q _ => continuous_const.mul ?_
    refine continuous_of_dominated (bound := fun _ => K1_mol2D_inf / (Real.pi * (1 / 125 : ℝ) ^ 3))
      (fun z => ((hp1 a).1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact (hp1 a).2.2.1 _)
      (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
      (Eventually.of_forall fun y => (hp1 a).1.comp (continuous_id.sub continuous_const))
  · intro a x
    have hfun : (fun s : ℝ => smoothTileField P w (x + s • stdBasis2 a)) =
        fun s : ℝ => ∑ q ∈ P.squares, w q.angle * ∫ y in q.openRegion, mol2D (1 / 125) (x + s • stdBasis2 a - y) :=
      funext fun s => smoothTileField_eq_sum P w _
    rw [hfun]; unfold smoothTileField_d1
    refine HasDerivAt.fun_sum fun q _ => HasDerivAt.const_mul (w q.angle) ?_
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict q.openRegion)
      (F := fun (s : ℝ) (y : Fin 2 → ℝ) => mol2D (1 / 125) (x + s • stdBasis2 a - y))
      (F' := fun (s : ℝ) (y : Fin 2 → ℝ) => mol2D_d1 (1 / 125) a (x + s • stdBasis2 a - y))
      (bound := fun _ => K1_mol2D_inf / (Real.pi * (1 / 125 : ℝ) ^ 3))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun s => ((mol2D_continuous (1 / 125)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (((mol2D_continuous (1 / 125)).comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact q.closedRegion_isCompact
        |>.mono_set q.openRegion_subset_closedRegion)
      (((hp1 a).1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y s _ => by rw [Real.norm_eq_abs]; exact (hp1 a).2.2.1 _)
      (integrableOn_const (by rw [q.volume_openRegion]; exact ENNReal.one_ne_top))
      (Eventually.of_forall fun y s _ => by
        refine hasDerivAt_shift_zero ?_
        have hd := mol2D_hasDerivAt_axis (by norm_num : (0 : ℝ) < 1 / 125) a (x + s • stdBasis2 a - y)
        have hfn : (fun h : ℝ => mol2D (1 / 125) (x + (s + h) • stdBasis2 a - y)) =
            fun h : ℝ => mol2D (1 / 125) (x + s • stdBasis2 a - y + h • stdBasis2 a) := by
          funext h; congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis2]; split_ifs <;> ring
        rwa [hfn])
    simpa using hdom.2
  · intro x hx; rw [smoothTileField_eq_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => mol2D_zero_of_normSq_ge (by norm_num) (hfar x hx q hq y hy), mul_zero]
  · intro a x hx; unfold smoothTileField_d1
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => (hp1 a).2.1 _ (hfar x hx q hq y hy), mul_zero]

section
open Classical

/-- Finite-packing overlap bound for balls centered at square centers. -/
private theorem sum_void_ball_center_le {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (P : Packing L) (E : Finset UnitSquare)
    (hE_disjB : ∀ q ∈ E, Disjoint q.openRegion (box0L L))
    (hE_disj : (E : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion)
    (N : ℕ) (hN : Real.pi * (R + 708 / 1000) ^ 2 < (N : ℝ) + 1) :
    ∑ S ∈ P.squares ∪ E, (volume (P.void ∩ openBall2 S.center R)).toReal ≤ (N : ℝ) * wastedArea P := by
  classical
  let All : Finset UnitSquare := P.squares ∪ E
  have hAll_disj : (All : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion := by
    intro a ha b hb hab
    simp only [All, Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact P.pairwiseDisjoint ha hb hab
    · exact (hE_disjB b hb).symm.mono_left (fun z hz => P.inBox a ha z hz)
    · exact (hE_disjB a ha).mono_right (fun z hz => P.inBox b hb z hz)
    · exact hE_disj ha hb hab
  have hV_fin : volume P.void ≠ ⊤ := by
    rw [(P.volume_void_eq_wastedArea hL.le).2]; exact ENNReal.ofReal_ne_top
  have hterm : ∀ S ∈ All, (volume (P.void ∩ openBall2 S.center R)).toReal =
      ∫ z in P.void, (openBall2 S.center R).indicator (fun _ => (1 : ℝ)) z := fun S _ => by
    rw [integral_indicator (openBall2_measurableSet _ _), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply (openBall2_measurableSet _ _), Set.inter_comm]
  have hint_S : ∀ S ∈ All, IntegrableOn ((openBall2 S.center R).indicator (fun _ => (1 : ℝ))) P.void volume := fun S _ =>
    (integrableOn_const (hs := hV_fin)).indicator (openBall2_measurableSet _ _)
  rw [Finset.sum_congr rfl hterm, ← integral_finset_sum_real All hint_S]
  have hpt : ∀ z ∈ P.void, ∑ S ∈ All, (openBall2 S.center R).indicator (fun _ => (1 : ℝ)) z ≤ (N : ℝ) := fun z _ => by
    let Fz := All.filter fun S => z ∈ openBall2 S.center R
    have hsum_eq : ∑ S ∈ All, (openBall2 S.center R).indicator (fun _ => (1 : ℝ)) z = (Fz.card : ℝ) := by
      simp [Fz, Set.indicator, Finset.sum_boole]
    rw [hsum_eq]
    have hsub : ∀ S ∈ Fz, S.openRegion ⊆ openBall2 z (R + 708 / 1000) := fun S hS y hy => by
      have hzS : z ∈ openBall2 S.center R := (Finset.mem_filter.mp hS).2
      have htri := sqrt_normSq2_add_le (y - S.center) (S.center - z)
      rw [sub_add_sub_cancel] at htri
      have h1 : Real.sqrt (normSq2 (y - S.center)) < 708 / 1000 := by
        calc Real.sqrt (normSq2 (y - S.center)) < Real.sqrt ((708 / 1000 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) (lt_trans (S.openRegion_subset_ball hy) (by norm_num))
          _ = 708 / 1000 := Real.sqrt_sq (by norm_num)
      have h2 : Real.sqrt (normSq2 (S.center - z)) < R := by
        have hsym : normSq2 (S.center - z) = normSq2 (z - S.center) := by unfold normSq2; simp only [Pi.sub_apply]; ring
        rw [hsym]
        calc Real.sqrt (normSq2 (z - S.center)) < Real.sqrt (R ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hzS
          _ = R := Real.sqrt_sq hR.le
      have hlt : Real.sqrt (normSq2 (y - z)) < R + 708 / 1000 := by linarith only [htri, h1, h2]
      change normSq2 (y - z) < (R + 708 / 1000) ^ 2
      rw [← Real.sq_sqrt (show 0 ≤ normSq2 (y - z) by unfold normSq2; positivity)]
      exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 (y - z)), hR, hlt]) hlt
    have hvolU : volume (⋃ S ∈ Fz, S.openRegion) = (Fz.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset (hAll_disj.subset fun S hS => (Finset.mem_filter.mp hS).1)
        (fun S _ => S.openRegion_measurableSet)]
      simp only [UnitSquare.volume_openRegion, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hcard_le : (Fz.card : ℝ) ≤ Real.pi * (R + 708 / 1000) ^ 2 := by
      have h1 : (Fz.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.pi * (R + 708 / 1000) ^ 2) := by
        rw [← hvolU]
        exact (measure_mono (Set.iUnion₂_subset hsub)).trans (volume_openBall2_le z (by positivity))
      rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hnat : Fz.card < N + 1 := by exact_mod_cast (hcard_le.trans_lt hN)
    exact_mod_cast Nat.lt_succ_iff.mp hnat
  calc ∫ z in P.void, ∑ S ∈ All, (openBall2 S.center R).indicator (fun _ => (1 : ℝ)) z
      ≤ ∫ _z in P.void, (N : ℝ) :=
        setIntegral_mono_on (integrable_finset_sum_real All hint_S) (integrableOn_const (hs := hV_fin))
          P.void_measurableSet hpt
    _ = (N : ℝ) * wastedArea P := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, (P.volume_void_eq_wastedArea hL.le).2,
          ENNReal.toReal_ofReal (wastedArea_nonneg P), mul_comm]

/-- Canonical corner signs `c : Fin 4 ↦ (±1/2, ±1/2)`. -/
private def cornerSign (c : Fin 4) : ℝ × ℝ :=
  match c with
  | ⟨0, _⟩ => (1 / 2, 1 / 2)
  | ⟨1, _⟩ => (1 / 2, -(1 / 2))
  | ⟨2, _⟩ => (-(1 / 2), 1 / 2)
  | ⟨3, _⟩ => (-(1 / 2), -(1 / 2))

private def cornerPt (S : UnitSquare) (c : Fin 4) : Fin 2 → ℝ :=
  rigidEquiv S.center S.angle (vec2 (cornerSign c).1 (cornerSign c).2)

/-- Quadrant-disjoint corner overlap bound: `∑ S ∈ All, ∑ c : Fin 4, vol(P.void ∩ B(v(S,c), 3/2)) ≤ 61 * D`. -/
private theorem sum_void_ball_corners_le {L : ℝ} (hL : 0 < L)
    (P : Packing L) (E : Finset UnitSquare)
    (hE_disjB : ∀ q ∈ E, Disjoint q.openRegion (box0L L))
    (hE_disj : (E : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion) :
    ∑ S ∈ P.squares ∪ E, ∑ c : Fin 4, (volume (P.void ∩ openBall2 (cornerPt S c) (3 / 2))).toReal ≤
      61 * wastedArea P := by
  classical
  let All : Finset UnitSquare := P.squares ∪ E
  have hAll_disj : (All : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion := by
    intro a ha b hb hab
    simp only [All, Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact P.pairwiseDisjoint ha hb hab
    · exact (hE_disjB b hb).symm.mono_left (fun z hz => P.inBox a ha z hz)
    · exact (hE_disjB a ha).mono_right (fun z hz => P.inBox b hb z hz)
    · exact hE_disj ha hb hab
  have hV_fin : volume P.void ≠ ⊤ := by
    rw [(P.volume_void_eq_wastedArea hL.le).2]; exact ENNReal.ofReal_ne_top
  let Pairs : Finset (UnitSquare × Fin 4) := All ×ˢ Finset.univ
  have hsum_eq : ∑ S ∈ All, ∑ c : Fin 4, (volume (P.void ∩ openBall2 (cornerPt S c) (3 / 2))).toReal =
      ∑ p ∈ Pairs, ∫ z in P.void, (openBall2 (cornerPt p.1 p.2) (3 / 2)).indicator (fun _ => (1 : ℝ)) z := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun c _ => ?_
    rw [integral_indicator (openBall2_measurableSet _ _), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply (openBall2_measurableSet _ _), Set.inter_comm]
  have hint_p : ∀ p ∈ Pairs, IntegrableOn ((openBall2 (cornerPt p.1 p.2) (3 / 2)).indicator (fun _ => (1 : ℝ))) P.void volume :=
    fun p _ => (integrableOn_const (hs := hV_fin)).indicator (openBall2_measurableSet _ _)
  rw [hsum_eq, ← integral_finset_sum_real Pairs hint_p]
  -- Define quadrant sub-squares of area `1/4` touching each corner `cornerPt S c`.
  let quadStd : Fin 4 → Set (Fin 2 → ℝ) := fun c =>
    Set.pi Set.univ fun i : Fin 2 =>
      let s := if i = 0 then (cornerSign c).1 else (cornerSign c).2
      if 0 < s then Set.Ioo (0 : ℝ) (1 / 2) else Set.Ioo (-(1 / 2 : ℝ)) 0
  let quadSet : UnitSquare × Fin 4 → Set (Fin 2 → ℝ) := fun p =>
    rigidEquiv p.1.center p.1.angle '' quadStd p.2
  have hq_meas : ∀ p, MeasurableSet (quadSet p) := fun p =>
    (rigidEquiv p.1.center p.1.angle).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi fun i => by dsimp only; split_ifs <;> exact measurableSet_Ioo)
  have hq_vol : ∀ p, volume (quadSet p) = ENNReal.ofReal (1 / 4 : ℝ) := fun p => by
    let e := rigidEquiv p.1.center p.1.angle
    have hpre : e ⁻¹' (e '' quadStd p.2) = quadStd p.2 := e.injective.preimage_image _
    have hmp := rigidEquiv_measurePreserving p.1.center p.1.angle
    have hm_img : MeasurableSet (e '' quadStd p.2) := hq_meas p
    have heq : volume (quadSet p) = volume (quadStd p.2) := by
      conv_rhs => rw [← hpre]
      exact (hmp.measure_preimage hm_img.nullMeasurableSet).symm
    rw [heq]; dsimp only [quadStd]
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    rcases p with ⟨S, c⟩
    fin_cases c <;>
      (dsimp only [cornerSign]
       simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
         show (0 : ℝ) < 1 / 2 by norm_num, show ¬((0 : ℝ) < -(1 / 2)) by norm_num,
         Real.volume_Ioo, sub_zero, zero_sub, neg_neg]
       rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; norm_num)
  have hq_in_S : ∀ p, quadSet p ⊆ p.1.openRegion := fun p y hy => by
    rcases hy with ⟨u, hu, rfl⟩
    rw [← Set.mem_preimage (f := rigidEquiv p.1.center p.1.angle), p.1.preimage_openRegion]
    intro i _; have hi := hu i (Set.mem_univ i); dsimp only at hi
    split_ifs at hi <;> exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hq_disj : (Pairs : Set (UnitSquare × Fin 4)).PairwiseDisjoint quadSet := by
    intro p1 hp1 p2 hp2 hne
    by_cases hS : p1.1 = p2.1
    · have hc : p1.2 ≠ p2.2 := fun heq => hne (Prod.ext hS heq)
      change Disjoint (quadSet p1) (quadSet p2)
      rw [Set.disjoint_left]; rintro _ ⟨u1, hu1, rfl⟩ ⟨u2, hu2, heq⟩
      rw [hS] at heq; have hu := (rigidEquiv p2.1.center p2.1.angle).injective heq; subst hu
      have h01 := hu1 0 (Set.mem_univ 0); have h11 := hu1 1 (Set.mem_univ 1)
      have h02 := hu2 0 (Set.mem_univ 0); have h12 := hu2 1 (Set.mem_univ 1)
      rcases p1 with ⟨S1, c1⟩; rcases p2 with ⟨S2, c2⟩
      fin_cases c1 <;> fin_cases c2 <;>
        (dsimp only [quadStd, cornerSign] at hc h01 h11 h02 h12
         first | exact absurd rfl hc | (norm_num at h01 h11 h02 h12; linarith))
    · exact (hAll_disj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1 hS).mono
        (hq_in_S p1) (hq_in_S p2)
  have hpt : ∀ z ∈ P.void, ∑ p ∈ Pairs, (openBall2 (cornerPt p.1 p.2) (3 / 2)).indicator (fun _ => (1 : ℝ)) z ≤ 61 := fun z _ => by
    let Fz := Pairs.filter fun p => z ∈ openBall2 (cornerPt p.1 p.2) (3 / 2)
    have hse : ∑ p ∈ Pairs, (openBall2 (cornerPt p.1 p.2) (3 / 2)).indicator (fun _ => (1 : ℝ)) z = (Fz.card : ℝ) := by
      simp [Fz, Set.indicator, Finset.sum_boole]
    rw [hse]
    have hsub : ∀ p ∈ Fz, quadSet p ⊆ openBall2 z (3 / 2 + 708 / 1000) := fun p hp y hy => by
      rcases hy with ⟨u, hu, rfl⟩
      have hzv : z ∈ openBall2 (cornerPt p.1 p.2) (3 / 2) := (Finset.mem_filter.mp hp).2
      have htri := sqrt_normSq2_add_le (rigidEquiv p.1.center p.1.angle u - cornerPt p.1 p.2) (cornerPt p.1 p.2 - z)
      rw [sub_add_sub_cancel] at htri
      have h1 : Real.sqrt (normSq2 (rigidEquiv p.1.center p.1.angle u - cornerPt p.1 p.2)) < 708 / 1000 := by
        have hsq : normSq2 (rigidEquiv p.1.center p.1.angle u - cornerPt p.1 p.2) < 1 / 2 := by
          unfold cornerPt; rw [rigidEquiv_preserves_normSq]; unfold normSq2
          simp only [Pi.sub_apply, vec2_zero, vec2_one]
          have h0 := hu 0 (Set.mem_univ 0); have h1' := hu 1 (Set.mem_univ 1)
          rcases p with ⟨S, c⟩
          fin_cases c <;> (dsimp only [quadStd, cornerSign] at h0 h1' ⊢; norm_num at h0 h1' ⊢; nlinarith only [h0.1, h0.2, h1'.1, h1'.2])
        calc Real.sqrt (normSq2 (rigidEquiv p.1.center p.1.angle u - cornerPt p.1 p.2))
            < Real.sqrt ((708 / 1000 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) (lt_trans hsq (by norm_num))
          _ = 708 / 1000 := Real.sqrt_sq (by norm_num)
      have h2 : Real.sqrt (normSq2 (cornerPt p.1 p.2 - z)) < 3 / 2 := by
        have hsym : normSq2 (cornerPt p.1 p.2 - z) = normSq2 (z - cornerPt p.1 p.2) := by
          unfold normSq2; simp only [Pi.sub_apply]; ring
        rw [hsym]
        calc Real.sqrt (normSq2 (z - cornerPt p.1 p.2)) < Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hzv
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      have hlt : Real.sqrt (normSq2 (rigidEquiv p.1.center p.1.angle u - z)) < 3 / 2 + 708 / 1000 := by
        linarith only [htri, h1, h2]
      change normSq2 (rigidEquiv p.1.center p.1.angle u - z) < (3 / 2 + 708 / 1000 : ℝ) ^ 2
      rw [← Real.sq_sqrt (show 0 ≤ normSq2 (rigidEquiv p.1.center p.1.angle u - z) by unfold normSq2; positivity)]
      exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 (rigidEquiv p.1.center p.1.angle u - z)), hlt]) hlt
    have hvolU : volume (⋃ p ∈ Fz, quadSet p) = ENNReal.ofReal ((Fz.card : ℝ) * (1 / 4 : ℝ)) := by
      rw [measure_biUnion_finset (hq_disj.subset fun p hp => (Finset.mem_filter.mp hp).1) (fun p _ => hq_meas p),
        Finset.sum_congr rfl fun p _ => hq_vol p, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hle : (Fz.card : ℝ) * (1 / 4 : ℝ) ≤ Real.pi * (3 / 2 + 708 / 1000) ^ 2 := by
      have h1 : ENNReal.ofReal ((Fz.card : ℝ) * (1 / 4 : ℝ)) ≤ ENNReal.ofReal (Real.pi * (3 / 2 + 708 / 1000) ^ 2) := by
        rw [← hvolU]
        exact (measure_mono (Set.iUnion₂_subset hsub)).trans (volume_openBall2_le z (by norm_num))
      rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hlt62 : (Fz.card : ℝ) < 62 := by nlinarith only [hle, hpi]
    have hnat : Fz.card < 62 := by exact_mod_cast hlt62
    exact_mod_cast Nat.lt_succ_iff.mp hnat
  calc ∫ z in P.void, ∑ p ∈ Pairs, (openBall2 (cornerPt p.1 p.2) (3 / 2)).indicator (fun _ => (1 : ℝ)) z
      ≤ ∫ _z in P.void, (61 : ℝ) :=
        setIntegral_mono_on (integrable_finset_sum_real Pairs hint_p) (integrableOn_const (hs := hV_fin))
          P.void_measurableSet hpt
    _ = 61 * wastedArea P := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, (P.volume_void_eq_wastedArea hL.le).2,
          ENNReal.toReal_ofReal (wastedArea_nonneg P), mul_comm]

end

/-- **Refined 2D Tilt-Gradient Bound (`tilt_gradient_bound_mw`)**: separates the `L^∞` void-jump
term `2 * K1_mol2D * 125 * Mw` from the Shift-Integral pair orientation-jump term `C_pair * Lw`. -/
theorem tilt_gradient_bound_mw {L : ℝ} (hL : 0 < L) (P : Packing L) (w : ℝ → ℝ) {Mw Lw : ℝ}
    (hMw : 0 ≤ Mw) (hMw_bd : ∀ θ, |w θ| ≤ Mw)
    (hw : IsC4TiltWeight w Lw) (a : Fin 2) :
    (∀ x, HasDerivAt (fun s : ℝ => smoothTileField P w (x + s • stdBasis2 a)) (smoothTileField_d1 P w a x) (0 : ℝ)) ∧
    Integrable (smoothTileField_d1 P w a) volume ∧
    ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w a x| ≤ (2 * K1_mol2D * 125 * Mw + C_pair * Lw) * wastedArea P := by
  classical
  have hreg := smoothTileField_regularity P w
  have hp1 := mol2D_d1_props (by norm_num : (0 : ℝ) < 1 / 125) a
  have hK := isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -(L + 1)) (b := L + 1)
  have hd_int : Integrable (smoothTileField_d1 P w a) volume :=
    (hreg.2.1 a).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
      by_contra hnot; apply hx; apply hreg.2.2.2.2 a x
      intro hm; apply hnot; intro i _; exact abs_le.mp (by fin_cases i; exact hm.1; exact hm.2))
  refine ⟨hreg.2.2.1 a, hd_int, ?_⟩
  rcases exteriorCompletion hL (by linarith : 0 ≤ L + 10) with ⟨E, hE_ang, hE_disjB, hE_disj, hE_cov⟩
  let All : Finset UnitSquare := P.squares ∪ E
  have hAll_disj : (All : Set UnitSquare).PairwiseDisjoint UnitSquare.openRegion := by
    intro q1 h1 q2 h2 hne
    simp only [All, Finset.coe_union, Set.mem_union, Finset.mem_coe] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact P.pairwiseDisjoint h1 h2 hne
    · exact (hE_disjB q2 h2).symm.mono_left (fun z hz => P.inBox q1 h1 z hz)
    · exact (hE_disjB q1 h1).mono_right (fun z hz => P.inBox q2 h2 z hz)
    · exact hE_disj h1 h2 hne
  let N : Set (Fin 2 → ℝ) := ⋃ q ∈ All, q.closedRegion \ q.openRegion
  have hN_null : volume N = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume N ≤ ∑ q ∈ All, volume (q.closedRegion \ q.openRegion) := measure_biUnion_finset_le _ _
      _ = ∑ _q ∈ All, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun q _ => q.volume_boundary_zero
      _ = 0 := by simp
  have htf_meas : Measurable (tileField P w) := by
    unfold tileField
    exact Finset.measurable_sum P.squares fun q _ => measurable_const.indicator q.openRegion_measurableSet
  have htf_bd : ∀ u, |tileField P w u| ≤ Mw := fun u => by
    by_cases hex : ∃ q ∈ P.squares, u ∈ q.openRegion
    · rcases hex with ⟨q, hqP, huq⟩
      have hval : tileField P w u = w q.angle := by
        unfold tileField
        rw [Finset.sum_eq_single q
          (fun q' hq' hne => Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (P.pairwiseDisjoint hq' hqP hne) h huq) _)
          (fun h => absurd hqP h), Set.indicator_of_mem huq]
      rw [hval]; exact hMw_bd q.angle
    · push Not at hex
      unfold tileField
      rw [Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (hex q hq) _, abs_zero]; exact hMw
  have htf_val_All : ∀ q ∈ All, ∀ u ∈ q.openRegion, tileField P w u = w q.angle := fun q hq u hu => by
    rcases Finset.mem_union.mp hq with hqP | hqE
    · unfold tileField
      rw [Finset.sum_eq_single q
        (fun q' hq' hne => Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (P.pairwiseDisjoint hq' hqP hne) h hu) _)
        (fun h => absurd hqP h), Set.indicator_of_mem hu]
    · have h0 : tileField P w u = 0 := by
        unfold tileField
        exact Finset.sum_eq_zero fun q' hq' =>
          Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hE_disjB q hqE) hu (P.inBox q' hq' u h)) _
      have hw0 : w q.angle = 0 := by rw [hE_ang q hqE, hw.hZero]
      rw [h0, hw0]
  -- Step 1: Rewrite `|smoothTileField_d1 P w a x| ≤ ∫ h, |mol2D_d1 (1/125) a h| * |tileField P w (x - h) - tileField P w x|`.
  have hpt_conv : ∀ x : Fin 2 → ℝ,
      |smoothTileField_d1 P w a x| ≤
        ∫ h : Fin 2 → ℝ, |mol2D_d1 (1 / 125) a h| * |tileField P w (x - h) - tileField P w x| := fun x => by
    rw [smoothTileField_d1_eq_conv]; unfold conv2D
    have hchg : ∫ y : Fin 2 → ℝ, mol2D_d1 (1 / 125) a (x - y) * tileField P w y =
        ∫ h : Fin 2 → ℝ, mol2D_d1 (1 / 125) a h * tileField P w (x - h) := by
      have h1 := integral_sub_left_eq_self (fun h => mol2D_d1 (1 / 125) a h * tileField P w (x - h)) volume x
      simpa [sub_sub_cancel] using h1
    have hzero : ∫ h : Fin 2 → ℝ, mol2D_d1 (1 / 125) a h * tileField P w x = 0 := by
      rw [integral_mul_const, integral_mol2D_d1_zero (by norm_num) a, zero_mul]
    have hint1 : Integrable (fun h => mol2D_d1 (1 / 125) a h * tileField P w (x - h)) volume :=
      (hp1.2.2.2.1.abs.const_mul Mw).mono
        ((hp1.1.measurable.mul (htf_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun h => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMw (abs_nonneg _)), mul_comm Mw]
          exact mul_le_mul_of_nonneg_left (htf_bd _) (abs_nonneg _))
    have hint2 : Integrable (fun h => mol2D_d1 (1 / 125) a h * tileField P w x) volume :=
      hp1.2.2.2.1.mul_const _
    have hdiff_eq : ∫ y : Fin 2 → ℝ, mol2D_d1 (1 / 125) a (x - y) * tileField P w y =
        ∫ h : Fin 2 → ℝ, mol2D_d1 (1 / 125) a h * (tileField P w (x - h) - tileField P w x) := by
      rw [hchg, ← sub_zero (∫ h, mol2D_d1 (1 / 125) a h * tileField P w (x - h)), ← hzero, ← integral_sub hint1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun h => by ring)
    rw [hdiff_eq]
    calc |∫ h, mol2D_d1 (1 / 125) a h * (tileField P w (x - h) - tileField P w x)|
        ≤ ∫ h, |mol2D_d1 (1 / 125) a h * (tileField P w (x - h) - tileField P w x)| := abs_integral_le_integral_abs
      _ = ∫ h, |mol2D_d1 (1 / 125) a h| * |tileField P w (x - h) - tileField P w x| := by
          simp_rw [abs_mul]
  -- Step 2: Restrict `x` to `symBox (L + 1)` and swap `∫ x` with `∫ h` via Fubini.
  let Sbox : Set (Fin 2 → ℝ) := symBox (L + 1)
  have hSbox_meas : MeasurableSet Sbox :=
    (isClosed_le (continuous_apply 0).abs continuous_const).measurableSet.inter
      (isClosed_le (continuous_apply 1).abs continuous_const).measurableSet
  have hSbox_fin : volume Sbox ≠ ⊤ := by
    have hsub : Sbox ⊆ Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(L + 1)) (L + 1) := fun x hx i _ =>
      abs_le.mp (by fin_cases i; exact hx.1; exact hx.2)
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hF_prod : Integrable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Sbox.indicator (fun x => |mol2D_d1 (1 / 125) a p.2| * |tileField P w (x - p.2) - tileField P w x|) p.1)
      (volume.prod volume) := by
    have hmeas : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        Sbox.indicator (fun x => |mol2D_d1 (1 / 125) a p.2| * |tileField P w (x - p.2) - tileField P w x|) p.1) := by
      have hset : MeasurableSet (Sbox ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := hSbox_meas.prod MeasurableSet.univ
      have heq : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          Sbox.indicator (fun x => |mol2D_d1 (1 / 125) a p.2| * |tileField P w (x - p.2) - tileField P w x|) p.1) =
          (Sbox ×ˢ Set.univ).indicator (fun p => |mol2D_d1 (1 / 125) a p.2| * |tileField P w (p.1 - p.2) - tileField P w p.1|) := by
        funext p; by_cases hp : p.1 ∈ Sbox <;> simp [hp]
      rw [heq]
      exact ((hp1.1.abs.measurable.comp measurable_snd).mul
        (continuous_abs.measurable.comp ((htf_meas.comp (measurable_fst.sub measurable_snd)).sub (htf_meas.comp measurable_fst)))).indicator hset
    have hdom : Integrable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (Sbox.indicator (fun _ => (2 * Mw : ℝ)) p.1) * |mol2D_d1 (1 / 125) a p.2|) (volume.prod volume) :=
      ((integrableOn_const (hs := hSbox_fin)).integrable_indicator hSbox_meas).mul_prod hp1.2.2.2.1.abs
    refine hdom.mono hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ∈ Sbox
    · simp only [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_abs]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hMw]
      have h2m : |tileField P w (p.1 - p.2) - tileField P w p.1| ≤ 2 * Mw := by
        calc |tileField P w (p.1 - p.2) - tileField P w p.1|
            ≤ |tileField P w (p.1 - p.2)| + |tileField P w p.1| := abs_sub _ _
          _ ≤ Mw + Mw := add_le_add (htf_bd _) (htf_bd _)
          _ = 2 * Mw := by ring
      nlinarith only [h2m, abs_nonneg (mol2D_d1 (1 / 125) a p.2)]
    · simp [hp]
  have hfub : ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w a x| ≤
      ∫ h : Fin 2 → ℝ, |mol2D_d1 (1 / 125) a h| * ∫ x in Sbox, |tileField P w (x - h) - tileField P w x| := by
    have h1 : ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w a x| = ∫ x in Sbox, |smoothTileField_d1 P w a x| := by
      rw [← integral_indicator hSbox_meas]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Sbox
      · rw [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, hreg.2.2.2.2 a x hx, abs_zero]
    rw [h1, ← integral_indicator hSbox_meas]
    have hle : ∫ x : Fin 2 → ℝ, Sbox.indicator (fun x => |smoothTileField_d1 P w a x|) x ≤
        ∫ x : Fin 2 → ℝ, ∫ h : Fin 2 → ℝ,
          Sbox.indicator (fun x => |mol2D_d1 (1 / 125) a h| * |tileField P w (x - h) - tileField P w x|) x := by
      refine integral_mono (hd_int.abs.indicator hSbox_meas) hF_prod.integral_prod_left fun x => ?_
      by_cases hx : x ∈ Sbox
      · simp only [Set.indicator_of_mem hx]; exact hpt_conv x
      · simp only [Set.indicator_of_notMem hx, integral_zero]; exact le_rfl
    refine hle.trans_eq ?_
    rw [integral_integral_swap hF_prod]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_indicator hSbox_meas]
  -- Step 3: For each fixed `h` with `normSq2 h < (1/125)^2`, bound `∫ x in Sbox, |tileField P w (x - h) - tileField P w x|`
  -- via void-jump + 4 boundary strips per square `S ∈ AllNear`!
  let AllNear : Finset UnitSquare := All.filter fun S => (S.openRegion ∩ Sbox).Nonempty
  let φEdge : UnitSquare → Fin 4 → ℝ := fun S e => S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2)
  let inNorm : UnitSquare → Fin 4 → Fin 2 → ℝ := fun S e => vec2 (-Real.cos (φEdge S e)) (-Real.sin (φEdge S e))
  have hinNorm_unit : ∀ S e, normSq2 (inNorm S e) = 1 := fun S e => by
    unfold inNorm normSq2; simp only [vec2_zero, vec2_one]
    have := Real.cos_sq_add_sin_sq (φEdge S e); nlinarith
  let eCornerPos : UnitSquare → Fin 4 → Fin 2 → ℝ := fun S e => rigidEquiv S.center (φEdge S e) (vec2 (1 / 2) (1 / 2))
  let eCornerNeg : UnitSquare → Fin 4 → Fin 2 → ℝ := fun S e => rigidEquiv S.center (φEdge S e) (vec2 (1 / 2) (-(1 / 2)))
  let cBand1 : ℝ := (100 / 9 : ℝ) * (490 / 81)
  let cBand2 : ℝ := (1000 / 68 : ℝ) * 10
  let weightE : UnitSquare → Fin 4 → ℝ := fun S e =>
    cBand1 * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal +
    cBand2 * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal +
    (1 / 10 : ℝ) * C_loc * ((volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal +
                            (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal)
  -- Helper: exact 1D integrals on `(-1/2, 1/2)` for the two edge bands!
  have hInt_invSq : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 / 2 →
      ∫ u in Set.Ioo a b, ((1 / 2 : ℝ) - u) ^ (-(2 : ℤ)) = (1 / 2 - b)⁻¹ - (1 / 2 - a)⁻¹ := by
    intro a0 b0 ha0 hab hb0
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
    have hF : ∀ u ∈ Set.uIcc a0 b0, HasDerivAt (fun t : ℝ => (1 / 2 - t)⁻¹) (((1 / 2 : ℝ) - u) ^ (-(2 : ℤ))) u := fun u hu => by
      rw [Set.uIcc_of_le hab] at hu
      have hne : (1 / 2 : ℝ) - u ≠ 0 := by linarith only [hu.2, hb0]
      have hsub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1) u := by
        simpa using ((hasDerivAt_id u).const_sub (1 / 2 : ℝ))
      have hinv := hsub.inv hne
      refine hinv.congr_deriv ?_
      rw [zpow_neg, zpow_two]; field_simp [hne]
    have hcont : ContinuousOn (fun u : ℝ => ((1 / 2 : ℝ) - u) ^ (-(2 : ℤ))) (Set.uIcc a0 b0) := fun u hu => by
      rw [Set.uIcc_of_le hab] at hu
      have hne : (1 / 2 : ℝ) - u ≠ 0 := by linarith only [hu.2, hb0]
      exact ((continuousAt_const.sub continuousAt_id).zpow₀ (-2) (Or.inl hne)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
  have hshift_bd : ∀ h : Fin 2 → ℝ, normSq2 h < (1 / 125 : ℝ) ^ 2 →
      ∫ x in Sbox, |tileField P w (x - h) - tileField P w x| ≤
        2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e := by
    intro h hh
    have hV_fin : volume P.void ≠ ⊤ := by
      rw [(P.volume_void_eq_wastedArea hL.le).2]; exact ENNReal.ofReal_ne_top
    have hshift_N_null : volume ((fun x => x - h) ⁻¹' N) = 0 := by
      have h1 : (fun x : Fin 2 → ℝ => x - h) = fun x => x + (-h) := funext fun x => sub_eq_add_neg x h
      rw [h1, measure_preimage_add_right volume (-h), hN_null]
    have hDiff_int : IntegrableOn (fun x => |tileField P w (x - h) - tileField P w x|) Sbox volume := by
      refine Integrable.mono (integrableOn_const (C := 2 * Mw) (hs := hSbox_fin))
        (continuous_abs.measurable.comp ((htf_meas.comp (measurable_id.sub measurable_const)).sub htf_meas)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Mw)]
      calc |tileField P w (x - h) - tileField P w x| ≤ |tileField P w (x - h)| + |tileField P w x| := abs_sub _ _
        _ ≤ Mw + Mw := add_le_add (htf_bd _) (htf_bd _)
        _ = 2 * Mw := by ring
    -- Bound pointwise for a.e. `x ∈ Sbox` by `Mw * (1_{P.void}(x) + 1_{P.void}(x - h)) + ∑ S ∈ AllNear, 1_{S.openRegion}(x) * pairBound S x`!
    let pairB : UnitSquare → (Fin 2 → ℝ) → ℝ := fun S x =>
      ∑ e : Fin 4,
        let u := (rigidEquiv S.center (φEdge S e)).symm x
        if 1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 then
          if |u 1| ≤ 3 / 10 then
            (100 / 9 : ℝ) * (min (9 / 20 : ℝ) (1 / 2 - |u 1|)) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
          else if |u 1| ≤ 2 / 5 then
            (1000 / 68 : ℝ) * (1 / 2 - |u 1|) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
          else if 0 < u 1 then
            C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal
          else
            C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal
        else 0
    have hpairB_nn : ∀ S x, 0 ≤ pairB S x := fun S x => Finset.sum_nonneg fun e _ => by
      dsimp only; split_ifs <;>
        first | exact le_rfl | positivity | (have := C_loc_pos; positivity)
    -- Integrate `pairB S` over `S.openRegion` (`≤ ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e`)!
    have hpairB_int : ∀ S ∈ AllNear, IntegrableOn (pairB S) S.openRegion volume ∧
        ∫ x in S.openRegion, pairB S x ≤ ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e := fun S _ => by
      let termE : Fin 4 → (Fin 2 → ℝ) → ℝ := fun e x =>
        let u := (rigidEquiv S.center (φEdge S e)).symm x
        if 1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 then
          if |u 1| ≤ 3 / 10 then
            (100 / 9 : ℝ) * (min (9 / 20 : ℝ) (1 / 2 - |u 1|)) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
          else if |u 1| ≤ 2 / 5 then
            (1000 / 68 : ℝ) * (1 / 2 - |u 1|) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
          else if 0 < u 1 then
            C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal
          else
            C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal
        else 0
      have htermE_int : ∀ e : Fin 4, IntegrableOn (termE e) S.openRegion volume ∧
          ∫ x in S.openRegion, termE e x ≤ max 0 (dot2 h (inNorm S e)) * weightE S e := fun e => by
        let er := rigidEquiv S.center (φEdge S e)
        have her_mp := rigidEquiv_measurePreserving S.center (φEdge S e)
        have hS_pre : er ⁻¹' S.openRegion = stdOpenSquare := by
          ext u; rw [Set.mem_preimage, ← (S.mem_pullbackRigid_iff S.center (φEdge S e) u).1]
          have hc0 : (S.pullbackRigid S.center (φEdge S e)).center = 0 := by
            unfold UnitSquare.pullbackRigid; ext i; fin_cases i <;> simp [rigidEquiv_symm_apply]
          have hst : sinTilt (S.pullbackRigid S.center (φEdge S e)).angle = 0 := by
            change sinTilt (S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2))) = 0
            rw [show S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2)) = 0 + ((-((e : ℕ) : ℤ) : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
              sinTilt_add_int_mul_pi_div_two]; unfold sinTilt; simp
          have hct : cosTilt (S.pullbackRigid S.center (φEdge S e)).angle = 1 := by
            have hsq := cosTilt_sq_add_sinTilt_sq (S.pullbackRigid S.center (φEdge S e)).angle
            rw [hst] at hsq
            have hc0' : 0 < cosTilt (S.pullbackRigid S.center (φEdge S e)).angle :=
              lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds _).2.2.1
            nlinarith only [hsq, hc0']
          have hss : signedSin (S.pullbackRigid S.center (φEdge S e)).angle = 0 :=
            abs_eq_zero.mp ((abs_signedSin_eq _).trans hst)
          rw [((S.pullbackRigid S.center (φEdge S e)).mem_regions_iff_canonLocal u).1]
          unfold UnitSquare.canonLocal stdOpenSquare; rw [hc0, hct, hss]
          simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
            vec2_zero, vec2_one, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo, abs_lt]
          exact ⟨fun ⟨a0, b0⟩ i => by fin_cases i; exact a0; exact b0, fun h0 => ⟨h0 0, h0 1⟩⟩
        let wStrip : ℝ := max 0 (dot2 h (inNorm S e))
        have hwStrip_nn : 0 ≤ wStrip := le_max_left _ _
        have hwStrip_lt : wStrip < 1 / 125 := by
          have hcs : (dot2 h (inNorm S e)) ^ 2 ≤ normSq2 h * normSq2 (inNorm S e) := by
            unfold dot2 normSq2; nlinarith only [sq_nonneg (h 0 * inNorm S e 1 - h 1 * inNorm S e 0)]
          rw [hinNorm_unit, mul_one] at hcs
          have hlt : dot2 h (inNorm S e) < 1 / 125 := by nlinarith only [hcs, hh]
          exact max_lt (by norm_num) hlt
        let g1D : ℝ → ℝ := fun v =>
          if |v| ≤ 3 / 10 then
            (100 / 9 : ℝ) * (min (9 / 20 : ℝ) (1 / 2 - |v|)) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
          else if |v| ≤ 2 / 5 then
            (1000 / 68 : ℝ) * (1 / 2 - |v|) ^ (-(2 : ℤ)) *
              (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
          else if 0 < v then
            C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal
          else
            C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal
        have hg1D_meas : Measurable g1D := by
          dsimp only [g1D]
          refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            (((measurable_const.min (measurable_const.sub continuous_abs.measurable)).pow_const (-2 : ℤ)).const_mul _ |>.mul_const _) ?_
          refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            ((((measurable_const.sub continuous_abs.measurable).pow_const (-2 : ℤ)).const_mul _).mul_const _) ?_
          exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
        let Cmax : ℝ := (100 / 9 : ℝ) * 25 * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal +
          (1000 / 68 : ℝ) * 100 * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal +
          C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal +
          C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal
        have hg1D_bd : ∀ v : ℝ, |v| < 1 / 2 → 0 ≤ g1D v ∧ g1D v ≤ Cmax := fun v _ => by
          dsimp only [g1D, Cmax]
          have hV1 : 0 ≤ (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal := ENNReal.toReal_nonneg
          have hV2 : 0 ≤ (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal := ENNReal.toReal_nonneg
          have hV3 : 0 ≤ (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal := ENNReal.toReal_nonneg
          have hV4 : 0 ≤ (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal := ENNReal.toReal_nonneg
          have hCl : 0 ≤ C_loc := C_loc_pos.le
          split_ifs with h1 h2 h3
          · have hm : 1 / 5 ≤ min (9 / 20 : ℝ) (1 / 2 - |v|) := le_min (by norm_num) (by linarith only [h1])
            have hpow : (min (9 / 20 : ℝ) (1 / 2 - |v|)) ^ (-(2 : ℤ)) ≤ 25 := by
              rw [zpow_neg, zpow_two, inv_le_iff_one_le_mul₀ (by nlinarith only [hm])]; nlinarith only [hm]
            exact ⟨by positivity, by nlinarith only [hpow, hV1, hV2, hV3, hV4, hCl]⟩
          · have hm : 1 / 10 ≤ 1 / 2 - |v| := by linarith only [h2]
            have hpow : (1 / 2 - |v|) ^ (-(2 : ℤ)) ≤ 100 := by
              rw [zpow_neg, zpow_two, inv_le_iff_one_le_mul₀ (by nlinarith only [hm])]; nlinarith only [hm]
            exact ⟨by positivity, by nlinarith only [hpow, hV1, hV2, hV3, hV4, hCl]⟩
          · exact ⟨mul_nonneg hCl hV3, by nlinarith only [hV1, hV2, hV3, hV4, hCl]⟩
          · exact ⟨mul_nonneg hCl hV4, by nlinarith only [hV1, hV2, hV3, hV4, hCl]⟩
        have hI0_fin : volume (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have hg1D_int : IntegrableOn g1D (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) volume := by
          refine Integrable.mono (integrableOn_const (C := Cmax) (hs := hI0_fin))
            hg1D_meas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun v hv => ?_))
          have hbd := hg1D_bd v (abs_lt.mpr hv)
          rw [Real.norm_eq_abs, abs_of_nonneg hbd.1, Real.norm_eq_abs, abs_of_nonneg (hbd.1.trans hbd.2)]; exact hbd.2
        -- Evaluate `∫ v in Ioo (-1/2) (1/2), g1D v ≤ weightE S e` by splitting into the 4 intervals!
        have hg1D_val : ∫ v in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), g1D v ≤ weightE S e := by
          let I1 : Set ℝ := Set.Ioo (-(1 / 20 : ℝ)) (1 / 20)
          let I2p : Set ℝ := Set.Ioo (1 / 20 : ℝ) (3 / 10)
          let I2n : Set ℝ := Set.Ioo (-(3 / 10 : ℝ)) (-(1 / 20))
          let I3p : Set ℝ := Set.Ioo (3 / 10 : ℝ) (2 / 5)
          let I3n : Set ℝ := Set.Ioo (-(2 / 5 : ℝ)) (-(3 / 10))
          let I4p : Set ℝ := Set.Ioo (2 / 5 : ℝ) (1 / 2)
          let I4n : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (-(2 / 5))
          -- Bound pointwise by indicator sum on the 7 open intervals (which agree a.e. with `Ioo (-1/2) (1/2)`)!
          have hcover : (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) : Set ℝ) =ᵐ[volume]
              I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ∪ I3p ∪ I4p := by
            have hpts : (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) \ (I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ∪ I3p ∪ I4p)) ⊆
                ({-(2 / 5 : ℝ), -(3 / 10), -(1 / 20), 1 / 20, 3 / 10, 2 / 5} : Set ℝ) := by
              intro v ⟨hv, hnot⟩
              simp only [Set.mem_union, I4n, I3n, I2n, I1, I2p, I3p, I4p, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              by_contra hall; push Not at hall
              rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
              rcases lt_or_gt_of_ne h1 with h | h
              · rcases hnot.1.1.1.1.1.1 with ha | ha <;> linarith only [hv.1, h, ha]
              · rcases lt_or_gt_of_ne h2 with h2' | h2'
                · rcases hnot.1.1.1.1.1.2 with ha | ha <;> linarith only [h, h2', ha]
                · rcases lt_or_gt_of_ne h3 with h3' | h3'
                  · rcases hnot.1.1.1.1.2 with ha | ha <;> linarith only [h2', h3', ha]
                  · rcases lt_or_gt_of_ne h4 with h4' | h4'
                    · rcases hnot.1.1.1.2 with ha | ha <;> linarith only [h3', h4', ha]
                    · rcases lt_or_gt_of_ne h5 with h5' | h5'
                      · rcases hnot.1.1.2 with ha | ha <;> linarith only [h4', h5', ha]
                      · rcases lt_or_gt_of_ne h6 with h6' | h6'
                        · rcases hnot.1.2 with ha | ha <;> linarith only [h5', h6', ha]
                        · rcases hnot.2 with ha | ha <;> linarith only [h6', hv.2, ha]
            have hsub2 : I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ∪ I3p ∪ I4p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
              intro v hv; simp only [Set.mem_union, I4n, I3n, I2n, I1, I2p, I3p, I4p, Set.mem_Ioo] at hv
              rcases hv with (((((h | h) | h) | h) | h) | h) | h <;> exact ⟨by linarith, by linarith⟩
            have hfin0 : volume ({-(2 / 5 : ℝ), -(3 / 10), -(1 / 20), 1 / 20, 3 / 10, 2 / 5} : Set ℝ) = 0 :=
              Set.Finite.measure_zero (Set.toFinite _) _
            have hsdiff0 : volume (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) \ (I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ∪ I3p ∪ I4p)) = 0 :=
              measure_mono_null hpts hfin0
            exact ae_eq_set.mpr ⟨hsdiff0, by rw [Set.sdiff_eq_empty.mpr hsub2]; simp⟩
          have hsplit7 : ∫ v in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), g1D v =
              (∫ v in I4n, g1D v) + (∫ v in I3n, g1D v) + (∫ v in I2n, g1D v) + (∫ v in I1, g1D v) +
              (∫ v in I2p, g1D v) + (∫ v in I3p, g1D v) + (∫ v in I4p, g1D v) := by
            rw [setIntegral_congr_set hcover]
            have hi : ∀ A : Set ℝ, A ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) → IntegrableOn g1D A volume := fun A hA => hg1D_int.mono_set hA
            have hsub : ∀ A B : Set ℝ, A ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) → B ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) → A ∪ B ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
              fun _ _ hA hB => Set.union_subset hA hB
            have hI4n : I4n ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨h.1, by linarith [h.2]⟩
            have hI3n : I3n ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
            have hI2n : I2n ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
            have hI1 : I1 ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
            have hI2p : I2p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
            have hI3p : I3p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
            have hI4p : I4p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := fun _ h => ⟨by linarith [h.1], h.2⟩
            have hU2 : I4n ∪ I3n ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := hsub _ _ hI4n hI3n
            have hU3 : I4n ∪ I3n ∪ I2n ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := hsub _ _ hU2 hI2n
            have hU4 : I4n ∪ I3n ∪ I2n ∪ I1 ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := hsub _ _ hU3 hI1
            have hU5 : I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := hsub _ _ hU4 hI2p
            have hU6 : I4n ∪ I3n ∪ I2n ∪ I1 ∪ I2p ∪ I3p ⊆ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := hsub _ _ hU5 hI3p
            rw [setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [Set.mem_union, I4n, I3n, I2n, I1, I2p, I3p, Set.mem_Ioo] at h1 h2; rcases h1 with (((((h|h)|h)|h)|h)|h) <;> linarith) measurableSet_Ioo (hi _ hU6) (hi _ hI4p),
              setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [Set.mem_union, I4n, I3n, I2n, I1, I2p, Set.mem_Ioo] at h1 h2; rcases h1 with ((((h|h)|h)|h)|h) <;> linarith) measurableSet_Ioo (hi _ hU5) (hi _ hI3p),
              setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [Set.mem_union, I4n, I3n, I2n, I1, Set.mem_Ioo] at h1 h2; rcases h1 with (((h|h)|h)|h) <;> linarith) measurableSet_Ioo (hi _ hU4) (hi _ hI2p),
              setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [Set.mem_union, I4n, I3n, I2n, Set.mem_Ioo] at h1 h2; rcases h1 with ((h|h)|h) <;> linarith) measurableSet_Ioo (hi _ hU3) (hi _ hI1),
              setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [Set.mem_union, I4n, I3n, Set.mem_Ioo] at h1 h2; rcases h1 with (h|h) <;> linarith) measurableSet_Ioo (hi _ hU2) (hi _ hI2n),
              setIntegral_union (Set.disjoint_left.mpr fun v h1 h2 => by simp only [I4n, Set.mem_Ioo] at h1 h2; linarith) measurableSet_Ioo (hi _ hI4n) (hi _ hI3n)]
          rw [hsplit7]
          have h1_val : ∫ v in I1, g1D v = (100 / 9 : ℝ) * (40 / 81) * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal := by
            have heq : Set.EqOn g1D (fun _ => (100 / 9 : ℝ) * (9 / 20 : ℝ) ^ (-(2 : ℤ)) *
                (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal) I1 := fun v hv => by
              dsimp only [g1D, I1] at hv ⊢
              have ha : |v| < 1 / 20 := abs_lt.mpr hv
              simp only [show |v| ≤ 3 / 10 by linarith only [ha], ↓reduceIte,
                min_eq_left (show (9 / 20 : ℝ) ≤ 1 / 2 - |v| by linarith only [ha])]
            rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
            norm_num; ring
          have h2p_val : ∫ v in I2p, g1D v = (100 / 9 : ℝ) * (25 / 9) * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal := by
            have heq : Set.EqOn g1D (fun v => ((100 / 9 : ℝ) * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal) *
                ((1 / 2 : ℝ) - v) ^ (-(2 : ℤ))) I2p := fun v hv => by
              dsimp only [g1D, I2p] at hv ⊢
              rw [abs_of_pos (by linarith only [hv.1])]
              simp only [hv.2.le, ↓reduceIte, min_eq_right (show (1 / 2 : ℝ) - v ≤ 9 / 20 by linarith only [hv.1])]; ring
            rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul, hInt_invSq (1 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num)]
            norm_num; ring
          have h2n_val : ∫ v in I2n, g1D v = (100 / 9 : ℝ) * (25 / 9) * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal := by
            have heq : Set.EqOn g1D (fun v => g1D (-v)) I2n := fun v hv => by
              dsimp only [g1D, I2n] at hv ⊢; rw [abs_neg]
              have hle : |v| ≤ 3 / 10 := abs_le.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
              simp only [hle, ↓reduceIte]
            rw [setIntegral_congr_fun measurableSet_Ioo heq]
            have hchg : ∫ v in I2n, g1D (-v) = ∫ u in I2p, g1D u := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
                ← intervalIntegral.integral_of_le (by norm_num : -(3 / 10 : ℝ) ≤ -(1 / 20)),
                ← intervalIntegral.integral_of_le (by norm_num : (1 / 20 : ℝ) ≤ 3 / 10),
                intervalIntegral.integral_comp_neg]; norm_num
            rw [hchg, h2p_val]
          have h3p_val : ∫ v in I3p, g1D v = (1000 / 68 : ℝ) * 5 * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal := by
            have heq : Set.EqOn g1D (fun v => ((1000 / 68 : ℝ) * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal) *
                ((1 / 2 : ℝ) - v) ^ (-(2 : ℤ))) I3p := fun v hv => by
              dsimp only [g1D, I3p] at hv ⊢
              rw [abs_of_pos (by linarith only [hv.1])]
              simp only [not_le.mpr hv.1, hv.2.le, ↓reduceIte]; ring
            rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul, hInt_invSq (3 / 10) (2 / 5) (by norm_num) (by norm_num) (by norm_num)]
            norm_num; ring
          have h3n_val : ∫ v in I3n, g1D v = (1000 / 68 : ℝ) * 5 * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal := by
            have heq : Set.EqOn g1D (fun v => g1D (-v)) I3n := fun v hv => by
              dsimp only [g1D, I3n] at hv ⊢; rw [abs_neg]
              have hgt : ¬(|v| ≤ 3 / 10) := by rw [abs_of_neg (by linarith only [hv.2])]; linarith only [hv.2]
              have hle : |v| ≤ 2 / 5 := abs_le.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
              simp only [hgt, hle, ↓reduceIte]
            rw [setIntegral_congr_fun measurableSet_Ioo heq]
            have hchg : ∫ v in I3n, g1D (-v) = ∫ u in I3p, g1D u := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
                ← intervalIntegral.integral_of_le (by norm_num : -(2 / 5 : ℝ) ≤ -(3 / 10)),
                ← intervalIntegral.integral_of_le (by norm_num : (3 / 10 : ℝ) ≤ 2 / 5),
                intervalIntegral.integral_comp_neg]; norm_num
            rw [hchg, h3p_val]
          have h4p_val : ∫ v in I4p, g1D v = (1 / 10 : ℝ) * C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal := by
            have heq : Set.EqOn g1D (fun _ => C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal) I4p := fun v hv => by
              dsimp only [g1D, I4p] at hv ⊢
              rw [abs_of_pos (by linarith only [hv.1])]
              simp only [show ¬(v ≤ 3 / 10) by linarith only [hv.1], show ¬(v ≤ 2 / 5) by linarith only [hv.1],
                show (0 : ℝ) < v by linarith only [hv.1], ↓reduceIte]
            rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; ring
          have h4n_val : ∫ v in I4n, g1D v = (1 / 10 : ℝ) * C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal := by
            have heq : Set.EqOn g1D (fun _ => C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal) I4n := fun v hv => by
              dsimp only [g1D, I4n] at hv ⊢
              rw [abs_of_neg (by linarith only [hv.2])]
              simp only [show ¬(-v ≤ 3 / 10) by linarith only [hv.2], show ¬(-v ≤ 2 / 5) by linarith only [hv.2],
                show ¬((0 : ℝ) < v) by linarith only [hv.2], ↓reduceIte]
            rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; ring
          rw [h1_val, h2p_val, h2n_val, h3p_val, h3n_val, h4p_val, h4n_val]
          dsimp only [weightE, cBand1, cBand2]; exact le_of_eq (by ring)
        -- Pull `termE e` back via `er` to `stdOpenSquare` = `Ioo (-1/2) (1/2) × Ioo (-1/2) (1/2)`!
        let Iu : Set ℝ := Set.Ico (1 / 2 - wStrip) (1 / 2)
        let Iv : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
        have hcomp_er : (fun u : Fin 2 → ℝ => termE e (er u)) =
            (fun p : ℝ × ℝ => (Iu.indicator (fun _ => (1 : ℝ)) p.1) * (Iv.indicator g1D p.2)) ∘ fin2EquivProd := by
          funext u
          dsimp only [Function.comp_apply, termE, er, fin2EquivProd]
          rw [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.finTwoArrow_apply]
          dsimp only
          by_cases h1 : u 0 ∈ Iu
          · by_cases h2 : u 1 ∈ Iv
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul]
              have hcond : 1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 :=
                ⟨h1.1, h1.2, h2.1, h2.2⟩
              simp only [hcond]; rfl
            · rw [Set.indicator_of_notMem h2, mul_zero]
              have hnot : ¬ (1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2) :=
                fun hc => h2 ⟨hc.2.2.1, hc.2.2.2⟩
              simp only [hnot, ↓reduceIte]
          · rw [Set.indicator_of_notMem h1, zero_mul]
            have hnot : ¬ (1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2) :=
              fun hc => h1 ⟨hc.1, hc.2.1⟩
            simp only [hnot, ↓reduceIte]
        have hprod_int : IntegrableOn (fun p : ℝ × ℝ => (Iu.indicator (fun _ => (1 : ℝ)) p.1) * (Iv.indicator g1D p.2))
            (Iv ×ˢ Iv) (volume.prod volume) := by
          have hIu : IntegrableOn (Iu.indicator (fun _ => (1 : ℝ))) Iv volume :=
            (integrableOn_const (hs := hI0_fin)).indicator measurableSet_Ico
          have hIv : IntegrableOn (Iv.indicator g1D) Iv volume :=
            hg1D_int.indicator measurableSet_Ioo
          rw [IntegrableOn, ← Measure.prod_restrict]; exact hIu.mul_prod hIv
        have hpre2 : fin2EquivProd ⁻¹' (Iv ×ˢ Iv) = stdOpenSquare := by
          ext u; change (-(1 / 2 : ℝ) < u 0 ∧ u 0 < 1 / 2) ∧ (-(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2) ↔ u ∈ stdOpenSquare
          simp only [stdOpenSquare, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]
          exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1, fun h => ⟨h 0, h 1⟩⟩
        have hterm_int_std : IntegrableOn (fun u => termE e (er u)) stdOpenSquare volume := by
          rw [hcomp_er, ← hpre2]
          exact (fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding).mpr
            (by rwa [Measure.volume_eq_prod])
        have hterm_int : IntegrableOn (termE e) S.openRegion volume :=
          (her_mp.integrableOn_comp_preimage er.measurableEmbedding (s := S.openRegion)).mp (by rwa [hS_pre])
        refine ⟨hterm_int, ?_⟩
        have hvol_eq : ∫ x in S.openRegion, termE e x =
            (∫ u in Iv, Iu.indicator (fun _ => (1 : ℝ)) u) * (∫ v in Iv, Iv.indicator g1D v) := by
          rw [← her_mp.setIntegral_preimage_emb er.measurableEmbedding (termE e) S.openRegion, hS_pre, hcomp_er, ← hpre2]
          change ∫ x in fin2EquivProd ⁻¹' (Iv ×ˢ Iv),
            (fun p : ℝ × ℝ => Iu.indicator (fun _ => (1 : ℝ)) p.1 * Iv.indicator g1D p.2) (fin2EquivProd x) = _
          rw [fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
              (fun p : ℝ × ℝ => Iu.indicator (fun _ => (1 : ℝ)) p.1 * Iv.indicator g1D p.2) (Iv ×ˢ Iv),
            Measure.volume_eq_prod, setIntegral_prod_mul]
        have hIu_sub : Iu ⊆ Iv := fun u hu => ⟨by linarith only [hu.1, hwStrip_lt], hu.2⟩
        have hIu_val : ∫ u in Iv, Iu.indicator (fun _ => (1 : ℝ)) u = wStrip := by
          rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hIu_sub, setIntegral_const, smul_eq_mul,
            mul_one, Measure.real, Real.volume_Ico, show (1 / 2 : ℝ) - (1 / 2 - wStrip) = wStrip by ring,
            ENNReal.toReal_ofReal hwStrip_nn]
        have hIv_val : ∫ v in Iv, Iv.indicator g1D v = ∫ v in Iv, g1D v := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.inter_self]
        rw [hvol_eq, hIu_val, hIv_val]
        exact mul_le_mul_of_nonneg_left hg1D_val hwStrip_nn
      refine ⟨integrable_finset_sum_real Finset.univ fun e _ => (htermE_int e).1, ?_⟩
      change ∫ x in S.openRegion, ∑ e : Fin 4, termE e x ≤ _
      rw [integral_finset_sum_real Finset.univ fun e _ => (htermE_int e).1]
      exact Finset.sum_le_sum fun e _ => (htermE_int e).2
    -- Pointwise a.e. domination on `Sbox`:
    let RHS : (Fin 2 → ℝ) → ℝ := fun x =>
      Mw * (P.void.indicator (fun _ => (1 : ℝ)) x + P.void.indicator (fun _ => (1 : ℝ)) (x - h)) +
      Lw * ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x
    have hRHS_int : IntegrableOn RHS Sbox volume := by
      have hi1 : IntegrableOn (P.void.indicator (fun _ => (1 : ℝ))) Sbox volume :=
        (integrableOn_const (hs := hSbox_fin)).indicator P.void_measurableSet
      have hi2 : IntegrableOn (fun x => P.void.indicator (fun _ => (1 : ℝ)) (x - h)) Sbox volume := by
        have hm : MeasurableSet ((fun x => x - h) ⁻¹' P.void) :=
          P.void_measurableSet.preimage (measurable_id.sub measurable_const)
        have heq : (fun x => P.void.indicator (fun _ => (1 : ℝ)) (x - h)) =
            ((fun x => x - h) ⁻¹' P.void).indicator (fun _ => (1 : ℝ)) := by funext x; by_cases hx : x - h ∈ P.void <;> simp [hx]
        rw [heq]; exact (integrableOn_const (hs := hSbox_fin)).indicator hm
      have hi3 : IntegrableOn (fun x => ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x) Sbox volume :=
        integrable_finset_sum_real AllNear fun S hS =>
          ((hpairB_int S hS).1.integrable_indicator S.openRegion_measurableSet).integrableOn
      exact ((hi1.add hi2).const_mul Mw).add (hi3.const_mul Lw)
    have hae_dom : ∀ᵐ x ∂(volume.restrict Sbox), |tileField P w (x - h) - tileField P w x| ≤ RHS x := by
      have hbad0 : volume (N ∪ ((fun x => x - h) ⁻¹' N)) = 0 :=
        measure_union_null hN_null hshift_N_null
      have hae : ∀ᵐ x ∂(volume.restrict Sbox), x ∈ Sbox ∧ x ∉ N ∧ x - h ∉ N := by
        rw [ae_restrict_iff' hSbox_meas]
        filter_upwards [compl_mem_ae_iff.mpr hbad0] with x hx hxs
        exact ⟨hxs, fun h1 => hx (Or.inl h1), fun h2 => hx (Or.inr h2)⟩
      filter_upwards [hae] with x ⟨hxS, hxN, hxhN⟩
      have hpair_nn_sum : 0 ≤ Lw * ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x :=
        mul_nonneg hw.hL_nn (Finset.sum_nonneg fun S _ => Set.indicator_nonneg (fun _ _ => hpairB_nn S _) _)
      have hvoid_nn : 0 ≤ Mw * (P.void.indicator (fun _ => (1 : ℝ)) x + P.void.indicator (fun _ => (1 : ℝ)) (x - h)) :=
        mul_nonneg hMw (add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      by_cases hxV : x ∈ P.void
      · have hval : tileField P w x = 0 := Finset.sum_eq_zero fun q hq =>
          Set.indicator_of_notMem (fun hm => hxV.2 (Set.mem_biUnion hq hm)) _
        rw [hval, sub_zero]
        have h1 : |tileField P w (x - h)| ≤ Mw := htf_bd _
        have h2 : Mw ≤ Mw * (P.void.indicator (fun _ => (1 : ℝ)) x + P.void.indicator (fun _ => (1 : ℝ)) (x - h)) := by
          rw [Set.indicator_of_mem hxV]
          have hnn : 0 ≤ P.void.indicator (fun _ => (1 : ℝ)) (x - h) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          nlinarith only [hMw, hnn]
        dsimp only [RHS]; linarith only [h1, h2, hpair_nn_sum]
      by_cases hxhV : x - h ∈ P.void
      · have hval : tileField P w (x - h) = 0 := Finset.sum_eq_zero fun q hq =>
          Set.indicator_of_notMem (fun hm => hxhV.2 (Set.mem_biUnion hq hm)) _
        rw [hval, zero_sub, abs_neg]
        have h1 : |tileField P w x| ≤ Mw := htf_bd _
        have h2 : Mw ≤ Mw * (P.void.indicator (fun _ => (1 : ℝ)) x + P.void.indicator (fun _ => (1 : ℝ)) (x - h)) := by
          rw [Set.indicator_of_mem hxhV]
          have hnn : 0 ≤ P.void.indicator (fun _ => (1 : ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
          nlinarith only [hMw, hnn]
        dsimp only [RHS]; linarith only [h1, h2, hpair_nn_sum]
      -- Neither `x` nor `x - h` is in `P.void ∪ N`: each lies in some `S, T ∈ All`!
      have hmem_All : ∀ z : Fin 2 → ℝ, z ∈ symBox (L + 10) → z ∉ P.void → z ∉ N → ∃ Q ∈ All, z ∈ Q.openRegion := fun z hzB hzV hzN => by
        by_cases hbox : z ∈ box0L L
        · have hex : z ∈ ⋃ q ∈ P.squares, q.openRegion := by by_contra h; exact hzV ⟨hbox, h⟩
          rcases Set.mem_iUnion₂.mp hex with ⟨Q, hQP, hzQ⟩
          exact ⟨Q, Finset.mem_union_left E hQP, hzQ⟩
        · rcases hE_cov z hzB hbox with ⟨Q, hQE, hzQcl⟩
          have hzQopen : z ∈ Q.openRegion := by
            by_contra hnot; exact hzN (Set.mem_biUnion (Finset.mem_union_right P.squares hQE) ⟨hzQcl, hnot⟩)
          exact ⟨Q, Finset.mem_union_right P.squares hQE, hzQopen⟩
      have hx_sym10 : x ∈ symBox (L + 10) := ⟨by linarith only [hxS.1], by linarith only [hxS.2]⟩
      have hxh_sym10 : x - h ∈ symBox (L + 10) := by
        have h0 : |h 0| < 1 / 125 := by
          have : h 0 ^ 2 < (1 / 125 : ℝ) ^ 2 := by unfold normSq2 at hh; nlinarith only [hh, sq_nonneg (h 1)]
          rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (h 0)]
        have h1 : |h 1| < 1 / 125 := by
          have : h 1 ^ 2 < (1 / 125 : ℝ) ^ 2 := by unfold normSq2 at hh; nlinarith only [hh, sq_nonneg (h 0)]
          rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (h 1)]
        exact ⟨by calc |x 0 - h 0| ≤ |x 0| + |h 0| := abs_sub _ _
                    _ ≤ L + 10 := by linarith only [hxS.1, h0],
               by calc |x 1 - h 1| ≤ |x 1| + |h 1| := abs_sub _ _
                    _ ≤ L + 10 := by linarith only [hxS.2, h1]⟩
      rcases hmem_All x hx_sym10 hxV hxN with ⟨S, hSAll, hxSq⟩
      rcases hmem_All (x - h) hxh_sym10 hxhV hxhN with ⟨T, hTAll, hxhTq⟩
      have hSNear : S ∈ AllNear := Finset.mem_filter.mpr ⟨hSAll, ⟨x, hxSq, hxS⟩⟩
      rw [htf_val_All T hTAll (x - h) hxhTq, htf_val_All S hSAll x hxSq]
      by_cases hST : S = T
      · subst hST; rw [sub_self, abs_zero]; dsimp only [RHS]; linarith only [hvoid_nn, hpair_nn_sum]
      have hDisjST : Disjoint S.openRegion T.openRegion := hAll_disj hSAll hTAll hST
      have hxh_notS : x - h ∉ S.openRegion := fun hm => Set.disjoint_left.mp hDisjST hm hxhTq
      -- Since `x ∈ S.openRegion` and `x - h ∉ S.openRegion`, some edge `e : Fin 4` has `u_e(x - h) 0 ≥ 1/2`!
      have hedge_ex : ∃ e : Fin 4,
          let u := (rigidEquiv S.center (φEdge S e)).symm x
          1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 := by
        let w0 := (rigidEquiv S.center S.angle).symm x
        let w1 := (rigidEquiv S.center S.angle).symm (x - h)
        have hw0 : w0 ∈ stdOpenSquare := by rw [← S.preimage_openRegion, Set.mem_preimage]; dsimp only [w0]; rwa [(rigidEquiv _ _).apply_symm_apply]
        have hw1 : w1 ∉ stdOpenSquare := by intro hm; apply hxh_notS; rw [← S.preimage_openRegion] at hm; dsimp only [w1] at hm; rwa [Set.mem_preimage, (rigidEquiv _ _).apply_symm_apply] at hm
        have hout : 1 / 2 ≤ w1 0 ∨ w1 0 ≤ -(1 / 2) ∨ 1 / 2 ≤ w1 1 ∨ w1 1 ≤ -(1 / 2) := by
          by_contra hnone; push Not at hnone
          apply hw1; intro i _; fin_cases i
          · exact ⟨hnone.2.1, hnone.1⟩
          · exact ⟨hnone.2.2.2, hnone.2.2.1⟩
        have hrel : ∀ e : Fin 4,
            ((rigidEquiv S.center (φEdge S e)).symm (x - h)) 0 =
              ((rigidEquiv S.center (φEdge S e)).symm x) 0 + dot2 h (inNorm S e) := fun e => by
          simp only [rigidEquiv_symm_apply, inNorm, dot2, Pi.sub_apply, vec2_zero, vec2_one]; ring
        have hrot_in : ∀ e : Fin 4, (rigidEquiv S.center (φEdge S e)).symm x ∈ stdOpenSquare := fun e => by
          have h0 := hw0 0 (Set.mem_univ 0); have h1 := hw0 1 (Set.mem_univ 1)
          simp only [w0, rigidEquiv_symm_apply, vec2_zero, vec2_one, Set.mem_Ioo] at h0 h1
          intro i _
          fin_cases e <;> fin_cases i <;>
            simp [φEdge, rigidEquiv_symm_apply, vec2,
              Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
              show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
              show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring] <;>
            exact ⟨by linarith only [h0.1, h0.2, h1.1, h1.2], by linarith only [h0.1, h0.2, h1.1, h1.2]⟩
        have hpick : ∃ e : Fin 4, (1 / 2 : ℝ) ≤ ((rigidEquiv S.center (φEdge S e)).symm (x - h)) 0 := by
          rcases hout with h0 | h0 | h0 | h0
          · exact ⟨0, by simpa [φEdge, w1] using h0⟩
          · refine ⟨2, ?_⟩
            simp only [w1, rigidEquiv_symm_apply, vec2_zero] at h0
            simp only [φEdge, Fin.val_two, Nat.cast_ofNat, rigidEquiv_symm_apply, vec2_zero,
              show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
            linarith only [h0]
          · refine ⟨1, ?_⟩
            simp only [w1, rigidEquiv_symm_apply, vec2_one] at h0
            simp only [φEdge, Fin.val_one, Nat.cast_one, one_mul, rigidEquiv_symm_apply, vec2_zero,
              Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
            linarith only [h0]
          · refine ⟨3, ?_⟩
            simp only [w1, rigidEquiv_symm_apply, vec2_one] at h0
            simp only [φEdge, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, rigidEquiv_symm_apply, vec2_zero,
              show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring,
              Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
            linarith only [h0]
        rcases hpick with ⟨e, he⟩
        have hin := hrot_in e
        have h0 := hin 0 (Set.mem_univ 0); have h1 := hin 1 (Set.mem_univ 1)
        refine ⟨e, ?_, h0.2, h1.1, h1.2⟩
        rw [hrel e] at he
        have hpos : 0 < dot2 h (inNorm S e) := by linarith only [he, h0.2]
        rw [max_eq_right hpos.le]; linarith only [he, h0.2]
      rcases hedge_ex with ⟨e, he_in⟩
      -- Prove `angleDistC4 S.angle T.angle ≤ pairB S x` using the `e`-th summand!
      have hang_le : angleDistC4 S.angle T.angle ≤ pairB S x := by
        let termE_e :=
          let u := (rigidEquiv S.center (φEdge S e)).symm x
          if 1 / 2 - max 0 (dot2 h (inNorm S e)) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 then
            if |u 1| ≤ 3 / 10 then
              (100 / 9 : ℝ) * (min (9 / 20 : ℝ) (1 / 2 - |u 1|)) ^ (-(2 : ℤ)) *
                (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
            else if |u 1| ≤ 2 / 5 then
              (1000 / 68 : ℝ) * (1 / 2 - |u 1|) ^ (-(2 : ℤ)) *
                (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
            else if 0 < u 1 then
              C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e) (3 / 2))).toReal
            else
              C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e) (3 / 2))).toReal
          else 0
        have hsingle : termE_e ≤ pairB S x :=
          Finset.single_le_sum (f := fun e' : Fin 4 =>
            let u := (rigidEquiv S.center (φEdge S e')).symm x
            if 1 / 2 - max 0 (dot2 h (inNorm S e')) ≤ u 0 ∧ u 0 < 1 / 2 ∧ -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 then
              if |u 1| ≤ 3 / 10 then
                (100 / 9 : ℝ) * (min (9 / 20 : ℝ) (1 / 2 - |u 1|)) ^ (-(2 : ℤ)) *
                  (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
              else if |u 1| ≤ 2 / 5 then
                (1000 / 68 : ℝ) * (1 / 2 - |u 1|) ^ (-(2 : ℤ)) *
                  (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
              else if 0 < u 1 then
                C_loc * (volume (P.void ∩ openBall2 (eCornerPos S e') (3 / 2))).toReal
              else
                C_loc * (volume (P.void ∩ openBall2 (eCornerNeg S e') (3 / 2))).toReal
            else 0)
            (fun e' _ => by dsimp only; split_ifs <;> first | exact le_rfl | positivity | (have := C_loc_pos; positivity))
            (Finset.mem_univ e)
        refine le_trans ?_ hsingle
        let er := rigidEquiv S.center (φEdge S e)
        let u := er.symm x
        let p_e : Fin 2 → ℝ := er (vec2 (1 / 2) (u 1))
        have hu_xh_dist : normSq2 ((x - h) - p_e) < (1 / 125 : ℝ) ^ 2 := by
          have h1 : normSq2 ((x - h) - p_e) = normSq2 (er.symm (x - h) - vec2 (1 / 2) (u 1)) := by
            rw [← rigidEquiv_preserves_normSq S.center (φEdge S e) (er.symm (x - h)) (vec2 (1 / 2) (u 1))]
            show normSq2 ((x - h) - er (vec2 (1 / 2) (u 1))) = normSq2 (er (er.symm (x - h)) - er (vec2 (1 / 2) (u 1)))
            rw [er.apply_symm_apply]
          have h2 : normSq2 (er.symm (x - h) - u) = normSq2 h := by
            rw [← rigidEquiv_preserves_normSq S.center (φEdge S e)]
            have h3 : er (er.symm (x - h)) - er u = -h := by
              rw [er.apply_symm_apply]; dsimp only [u]; rw [er.apply_symm_apply]; abel
            rw [h3]; unfold normSq2; simp
          rw [h1]; unfold normSq2 at h2 hh ⊢; simp only [Pi.sub_apply, vec2_zero, vec2_one] at h2 ⊢
          have h0_eq : (er.symm (x - h)) 0 = u 0 + dot2 h (inNorm S e) := by
            dsimp only [u, er, inNorm, dot2]; simp only [rigidEquiv_symm_apply, Pi.sub_apply, vec2_zero, vec2_one]; ring
          have hu0_ge : 1 / 2 - dot2 h (inNorm S e) ≤ u 0 := by
            have := he_in.1
            rcases le_total 0 (dot2 h (inNorm S e)) with hd | hd
            · rwa [max_eq_right hd] at this
            · rw [max_eq_left hd, sub_zero] at this; linarith only [this, he_in.2.1]
          have hsq_le : ((er.symm (x - h)) 0 - 1 / 2) ^ 2 ≤ ((er.symm (x - h)) 0 - u 0) ^ 2 := by
            rw [h0_eq]; nlinarith only [hu0_ge, he_in.2.1]
          linarith only [hsq_le, h2, hh]
        have hpe_cl : p_e ∈ S.closedRegion := by
          rw [← (S.mem_pullbackRigid_iff S.center (φEdge S e) (vec2 (1 / 2) (u 1))).2]
          have hc0 : (S.pullbackRigid S.center (φEdge S e)).center = 0 := by
            unfold UnitSquare.pullbackRigid; ext i; fin_cases i <;> simp [rigidEquiv_symm_apply]
          have hst : sinTilt (S.pullbackRigid S.center (φEdge S e)).angle = 0 := by
            change sinTilt (S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2))) = 0
            rw [show S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2)) = 0 + ((-((e : ℕ) : ℤ) : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
              sinTilt_add_int_mul_pi_div_two]; unfold sinTilt; simp
          have hct : cosTilt (S.pullbackRigid S.center (φEdge S e)).angle = 1 := by
            have hsq := cosTilt_sq_add_sinTilt_sq (S.pullbackRigid S.center (φEdge S e)).angle
            rw [hst] at hsq
            have hc0' : 0 < cosTilt (S.pullbackRigid S.center (φEdge S e)).angle :=
              lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds _).2.2.1
            nlinarith only [hsq, hc0']
          have hss : signedSin (S.pullbackRigid S.center (φEdge S e)).angle = 0 :=
            abs_eq_zero.mp ((abs_signedSin_eq _).trans hst)
          rw [((S.pullbackRigid S.center (φEdge S e)).mem_regions_iff_canonLocal _).2]
          unfold UnitSquare.canonLocal; rw [hc0, hct, hss]
          simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
            vec2_zero, vec2_one, abs_le]
          exact ⟨⟨by norm_num, by norm_num⟩, ⟨he_in.2.2.1.le, he_in.2.2.2.le⟩⟩
        have hpe_not : p_e ∉ S.openRegion := by
          rw [← (S.mem_pullbackRigid_iff S.center (φEdge S e) (vec2 (1 / 2) (u 1))).1]
          have hc0 : (S.pullbackRigid S.center (φEdge S e)).center = 0 := by
            unfold UnitSquare.pullbackRigid; ext i; fin_cases i <;> simp [rigidEquiv_symm_apply]
          have hst : sinTilt (S.pullbackRigid S.center (φEdge S e)).angle = 0 := by
            change sinTilt (S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2))) = 0
            rw [show S.angle - (S.angle + ((e : ℕ) : ℝ) * (Real.pi / 2)) = 0 + ((-((e : ℕ) : ℤ) : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring,
              sinTilt_add_int_mul_pi_div_two]; unfold sinTilt; simp
          have hct : cosTilt (S.pullbackRigid S.center (φEdge S e)).angle = 1 := by
            have hsq := cosTilt_sq_add_sinTilt_sq (S.pullbackRigid S.center (φEdge S e)).angle
            rw [hst] at hsq
            have hc0' : 0 < cosTilt (S.pullbackRigid S.center (φEdge S e)).angle :=
              lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds _).2.2.1
            nlinarith only [hsq, hc0']
          have hss : signedSin (S.pullbackRigid S.center (φEdge S e)).angle = 0 :=
            abs_eq_zero.mp ((abs_signedSin_eq _).trans hst)
          rw [((S.pullbackRigid S.center (φEdge S e)).mem_regions_iff_canonLocal _).1]
          unfold UnitSquare.canonLocal; rw [hc0, hct, hss]
          simp only [Pi.zero_apply, sub_zero, one_mul, zero_mul, neg_zero, add_zero, zero_add,
            vec2_zero, vec2_one, not_and_or, not_lt]
          exact Or.inl (by norm_num)
        have hpe_vert : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 - |u 1| → ∀ s0 s1 : ℝ, |s0| = 1 / 2 → |s1| = 1 / 2 →
            ρ ^ 2 ≤ normSq2 (p_e - rigidEquiv S.center S.angle (vec2 s0 s1)) := fun ρ hρ0 hρu s0 s1 hs0 hs1 => by
          let vloc := er.symm (rigidEquiv S.center S.angle (vec2 s0 s1))
          have hv_abs : |vloc 0| = 1 / 2 ∧ |vloc 1| = 1 / 2 := by
            have h0 : vloc = vec2 (if e = 0 then s0 else if e = 1 then s1 else if e = 2 then -s0 else -s1)
                                  (if e = 0 then s1 else if e = 1 then -s0 else if e = 2 then -s1 else s0) := by
              have hcs := Real.cos_sq_add_sin_sq S.angle
              fin_cases e <;> ext i <;> fin_cases i <;>
                simp [vloc, er, φEdge, rigidEquiv_symm_apply, rigidEquiv_apply, vec2,
                  Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
                  show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
                  show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring]
              · linear_combination s0 * hcs
              · linear_combination s1 * hcs
              · linear_combination s1 * hcs
              · linear_combination (-s0) * hcs
              · linear_combination (-s0) * hcs
              · linear_combination (-s1) * hcs
              · linear_combination (-s1) * hcs
              · linear_combination s0 * hcs
            rw [h0]; fin_cases e <;> simp [vec2, hs0, hs1]
          have hdeq : normSq2 (p_e - rigidEquiv S.center S.angle (vec2 s0 s1)) = normSq2 (vec2 (1 / 2) (u 1) - vloc) := by
            rw [← rigidEquiv_preserves_normSq S.center (φEdge S e) (vec2 (1 / 2) (u 1)) vloc]
            show normSq2 (er (vec2 (1 / 2) (u 1)) - rigidEquiv S.center S.angle (vec2 s0 s1)) =
              normSq2 (er (vec2 (1 / 2) (u 1)) - er (er.symm (rigidEquiv S.center S.angle (vec2 s0 s1))))
            rw [er.apply_symm_apply]
          rw [hdeq]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]
          have h1 : ρ ≤ |u 1 - vloc 1| := by
            have htri := abs_sub_abs_le_abs_sub (vloc 1) (u 1)
            rw [hv_abs.2, abs_sub_comm] at htri; linarith only [hρu, htri]
          have hsq : ρ ^ 2 ≤ (u 1 - vloc 1) ^ 2 := by rw [← sq_abs (u 1 - vloc 1)]; nlinarith only [h1, hρ0]
          nlinarith only [hsq, sq_nonneg (1 / 2 - vloc 0)]
        -- Helper: push any wedge `W` inside `openBall2 S.center R` (with `0 ≤ R ≤ 2`) into `P.void ∩ openBall2 S.center R`!
        have hW_to_void : ∀ (W : Set (Fin 2 → ℝ)) (R : ℝ), 0 ≤ R → R ≤ 2 →
            (∀ z ∈ W, normSq2 (z - S.center) < R ^ 2) →
            Disjoint W S.openRegion → Disjoint W T.openRegion →
            (∀ Q : UnitSquare, Disjoint Q.openRegion S.openRegion → Disjoint Q.openRegion T.openRegion → Disjoint W Q.openRegion) →
            volume W ≤ volume (P.void ∩ openBall2 S.center R) := fun W R hR0 hR2 hWR hWS hWT hWQ => by
          let Bdy : Set (Fin 2 → ℝ) := ⋃ Q ∈ E, Q.closedRegion \ Q.openRegion
          have hBdy_null : volume Bdy = 0 := by
            refine le_antisymm ?_ bot_le
            calc volume Bdy ≤ ∑ Q ∈ E, volume (Q.closedRegion \ Q.openRegion) := measure_biUnion_finset_le _ _
              _ = ∑ _Q ∈ E, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun Q _ => Q.volume_boundary_zero
              _ = 0 := by simp
          rw [← measure_sdiff_null hBdy_null]
          refine measure_mono fun z ⟨hzW, hzNotB⟩ => ?_
          have hzB : z ∈ openBall2 S.center R := hWR z hzW
          have hz_notAll : ∀ Q ∈ All, z ∉ Q.openRegion := fun Q hQ hzQ => by
            by_cases hQS : Q = S
            · subst hQS; exact Set.disjoint_left.mp hWS hzW hzQ
            · by_cases hQT : Q = T
              · subst hQT; exact Set.disjoint_left.mp hWT hzW hzQ
              · exact Set.disjoint_left.mp (hWQ Q (hAll_disj hQ hSAll hQS) (hAll_disj hQ hTAll hQT)) hzW hzQ
          have hSc_sym : max |S.center 0| |S.center 1| ≤ L + 2 := by
            have hsq := S.openRegion_subset_ball hxSq
            have h0 : |x 0 - S.center 0| < 1 := by
              have : (x 0 - S.center 0) ^ 2 < 1 := by unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (x 1 - S.center 1)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (x 0 - S.center 0)]
            have h1 : |x 1 - S.center 1| < 1 := by
              have : (x 1 - S.center 1) ^ 2 < 1 := by unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (x 0 - S.center 0)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (x 1 - S.center 1)]
            refine max_le ?_ ?_
            · calc |S.center 0| ≤ |S.center 0 - x 0| + |x 0| := by simpa using abs_add_le (S.center 0 - x 0) (x 0)
                _ ≤ L + 2 := by rw [abs_sub_comm]; linarith only [h0, hxS.1]
            · calc |S.center 1| ≤ |S.center 1 - x 1| + |x 1| := by simpa using abs_add_le (S.center 1 - x 1) (x 1)
                _ ≤ L + 2 := by rw [abs_sub_comm]; linarith only [h1, hxS.2]
          have hz_box : z ∈ box0L L := by
            by_contra hnotB
            have hz_sym : z ∈ symBox (L + 10) := by
              have h0 : |z 0 - S.center 0| < 2 := by
                have hsq : normSq2 (z - S.center) < 4 := lt_of_lt_of_le hzB (by nlinarith only [hR0, hR2])
                have : (z 0 - S.center 0) ^ 2 < 4 := by unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 1 - S.center 1)]
                rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 0 - S.center 0)]
              have h1 : |z 1 - S.center 1| < 2 := by
                have hsq : normSq2 (z - S.center) < 4 := lt_of_lt_of_le hzB (by nlinarith only [hR0, hR2])
                have : (z 1 - S.center 1) ^ 2 < 4 := by unfold normSq2 at hsq; simp only [Pi.sub_apply] at hsq; nlinarith only [hsq, sq_nonneg (z 0 - S.center 0)]
                rw [← sq_abs] at this; nlinarith only [this, abs_nonneg (z 1 - S.center 1)]
              exact ⟨by calc |z 0| ≤ |z 0 - S.center 0| + |S.center 0| := by simpa using abs_add_le (z 0 - S.center 0) (S.center 0)
                          _ ≤ 2 + max |S.center 0| |S.center 1| := add_le_add h0.le (le_max_left _ _)
                          _ ≤ L + 10 := by linarith only [hSc_sym],
                     by calc |z 1| ≤ |z 1 - S.center 1| + |S.center 1| := by simpa using abs_add_le (z 1 - S.center 1) (S.center 1)
                          _ ≤ 2 + max |S.center 0| |S.center 1| := add_le_add h1.le (le_max_right _ _)
                          _ ≤ L + 10 := by linarith only [hSc_sym]⟩
            rcases hE_cov z hz_sym hnotB with ⟨Q, hQE, hzQcl⟩
            exact hzNotB (Set.mem_biUnion hQE ⟨hzQcl, hz_notAll Q (Finset.mem_union_right P.squares hQE)⟩)
          exact ⟨⟨hz_box, fun hm => by rcases Set.mem_iUnion₂.mp hm with ⟨Q, hQP, hzQ⟩; exact hz_notAll Q (Finset.mem_union_left E hQP) hzQ⟩, hzB⟩
        dsimp only [termE_e]
        rw [ite_eq_left_iff.mpr (fun h => absurd he_in h)]
        split_ifs with h1 h2 h3
        · -- Band 1: `|u 1| ≤ 3 / 10`, `ρ := min (9/20) (1/2 - |u 1|) ∈ [1/5, 9/20]`, `c_g := 1/25`, `g0 := 1/125`.
          let ρ : ℝ := min (9 / 20 : ℝ) (1 / 2 - |u 1|)
          have hρ_lo : 1 / 5 ≤ ρ := le_min (by norm_num) (by linarith only [h1])
          have hρ_hi : ρ ≤ 9 / 20 := min_le_left _ _
          rcases edge_wedge_void_band S T hDisjST (ρ := ρ) (g0 := 1 / 125) (c_g := 1 / 25)
            (by linarith only [hρ_lo]) hρ_hi (by norm_num) (by norm_num) (by norm_num) (by linarith only [hρ_lo])
            hpe_cl hpe_not (hpe_vert ρ (by linarith only [hρ_lo]) (min_le_right _ _)) hxhTq hu_xh_dist with
            ⟨W, _, hWc, hWS, hWT, hWQ, hWv⟩
          have hvol_le : volume W ≤ volume (P.void ∩ openBall2 S.center (1074 / 1000)) :=
            hW_to_void W (1074 / 1000) (by norm_num) (by norm_num)
              (fun z hz => lt_of_lt_of_le (hWc z hz) (by nlinarith only [hρ_hi, hρ_lo])) hWS hWT hWQ
          have hfin : volume (P.void ∩ openBall2 S.center (1074 / 1000)) ≠ ⊤ :=
            ne_top_of_le_ne_top hV_fin (measure_mono Set.inter_subset_left)
          have hbd := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
            (hWv.trans (hvol_le.trans (ENNReal.ofReal_toReal hfin).symm.le))
          have hcoef : (9 / 100 : ℝ) * ρ ^ 2 * angleDistC4 S.angle T.angle ≤
              (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal := by
            have hnum : (9 / 100 : ℝ) ≤ ((((1 - 2 * (1 / 25 : ℝ) - 5 / 1000) / 2 - (1 / 25) / 2 - 5 / 1000) ^ 2 -
                ((1 / 25) / 2 + 1 / 100) ^ 2) / 2) := by norm_num
            have hnn : 0 ≤ ρ ^ 2 * angleDistC4 S.angle T.angle := mul_nonneg (sq_nonneg _) (angleDistC4_nonneg _ _)
            nlinarith only [hbd, hnum, hnn]
          change angleDistC4 S.angle T.angle ≤ (100 / 9 : ℝ) * ρ ^ (-(2 : ℤ)) * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          have hρ2_pos : 0 < ρ ^ 2 := by nlinarith only [hρ_lo]
          have hmul := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (100 / 9 : ℝ) * (ρ ^ 2)⁻¹ by positivity)
          have hcan : (100 / 9 : ℝ) * (ρ ^ 2)⁻¹ * ((9 / 100 : ℝ) * ρ ^ 2 * angleDistC4 S.angle T.angle) = angleDistC4 S.angle T.angle := by
            field_simp [hρ2_pos.ne']
          linarith only [hmul, hcan]
        · -- Band 2: `3 / 10 < |u 1| ≤ 2 / 5`, `ρ := 1/2 - |u 1| ∈ [1/10, 1/5]`, `c_g := 2/25`, `g0 := 1/125`.
          let ρ : ℝ := 1 / 2 - |u 1|
          have hρ_lo : 1 / 10 ≤ ρ := by dsimp only [ρ]; linarith only [h2]
          have hρ_hi : ρ ≤ 1 / 5 := by dsimp only [ρ]; linarith only [not_le.mp h1]
          rcases edge_wedge_void_band S T hDisjST (ρ := ρ) (g0 := 1 / 125) (c_g := 2 / 25)
            (by linarith only [hρ_lo]) (by linarith only [hρ_hi]) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hρ_lo])
            hpe_cl hpe_not (hpe_vert ρ (by linarith only [hρ_lo]) le_rfl) hxhTq hu_xh_dist with
            ⟨W, _, hWc, hWS, hWT, hWQ, hWv⟩
          have hvol_le : volume W ≤ volume (P.void ∩ openBall2 S.center (861 / 1000)) :=
            hW_to_void W (861 / 1000) (by norm_num) (by norm_num)
              (fun z hz => lt_of_lt_of_le (hWc z hz) (by nlinarith only [hρ_hi, hρ_lo])) hWS hWT hWQ
          have hfin : volume (P.void ∩ openBall2 S.center (861 / 1000)) ≠ ⊤ :=
            ne_top_of_le_ne_top hV_fin (measure_mono Set.inter_subset_left)
          have hbd := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
            (hWv.trans (hvol_le.trans (ENNReal.ofReal_toReal hfin).symm.le))
          have hcoef : (68 / 1000 : ℝ) * ρ ^ 2 * angleDistC4 S.angle T.angle ≤
              (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal := by
            have hnum : (68 / 1000 : ℝ) ≤ ((((1 - 2 * (2 / 25 : ℝ) - 5 / 1000) / 2 - (2 / 25) / 2 - 5 / 1000) ^ 2 -
                ((2 / 25) / 2 + 1 / 100) ^ 2) / 2) := by norm_num
            have hnn : 0 ≤ ρ ^ 2 * angleDistC4 S.angle T.angle := mul_nonneg (sq_nonneg _) (angleDistC4_nonneg _ _)
            nlinarith only [hbd, hnum, hnn]
          change angleDistC4 S.angle T.angle ≤ (1000 / 68 : ℝ) * ρ ^ (-(2 : ℤ)) * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal
          rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
          have hρ2_pos : 0 < ρ ^ 2 := by nlinarith only [hρ_lo]
          have hmul := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (1000 / 68 : ℝ) * (ρ ^ 2)⁻¹ by positivity)
          have hcan : (1000 / 68 : ℝ) * (ρ ^ 2)⁻¹ * ((68 / 1000 : ℝ) * ρ ^ 2 * angleDistC4 S.angle T.angle) = angleDistC4 S.angle T.angle := by
            field_simp [hρ2_pos.ne']
          linarith only [hmul, hcan]
        · -- Corner `+`: `2 / 5 < u 1 < 1 / 2`, `x - h ∈ T.openRegion ∩ openBall2 (eCornerPos S e) (11/100)`.
          have hu1_gt : 2 / 5 < u 1 := by
            have := not_le.mp h2; rwa [abs_of_pos h3] at this
          have hcorn_eq : ∃ s0 s1 : ℝ, |s0| = 1 / 2 ∧ |s1| = 1 / 2 ∧
              eCornerPos S e = rigidEquiv S.center S.angle (vec2 s0 s1) := by
            fin_cases e
            · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by simp [eCornerPos, φEdge]⟩
            · refine ⟨-(1 / 2), 1 / 2, by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerPos, φEdge, Nat.cast_one, one_mul,
                rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2_zero, vec2_one] <;> ring
            · refine ⟨-(1 / 2), -(1 / 2), by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerPos, φEdge, Nat.cast_ofNat,
                show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring,
                rigidEquiv_apply, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
            · refine ⟨1 / 2, -(1 / 2), by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerPos, φEdge, Nat.cast_ofNat,
                show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring,
                rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
          rcases hcorn_eq with ⟨s0, s1, hs0, hs1, hce⟩
          have hvB : max |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0|
              |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1| + 3 / 2 ≤ L + 10 := by
            have htri := sqrt_normSq2_add_le (rigidEquiv S.center S.angle (vec2 s0 s1) - S.center) (S.center - x)
            rw [sub_add_sub_cancel] at htri
            have h1' : normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - S.center) = 1 / 2 := by
              rw [show rigidEquiv S.center S.angle (vec2 s0 s1) - S.center =
                rigidEquiv S.center S.angle (vec2 s0 s1) - rigidEquiv S.center S.angle 0 by
                congr 1; ext i; fin_cases i <;> simp [rigidEquiv_apply], rigidEquiv_preserves_normSq]
              unfold normSq2; simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, vec2_zero, vec2_one]
              have h0sq : s0 ^ 2 = 1 / 4 := by rw [← sq_abs, hs0]; norm_num
              have h1sq : s1 ^ 2 = 1 / 4 := by rw [← sq_abs, hs1]; norm_num
              linarith only [h0sq, h1sq]
            have h2' : normSq2 (S.center - x) < 1 / 2 := by
              have hsym : normSq2 (S.center - x) = normSq2 (x - S.center) := by unfold normSq2; simp only [Pi.sub_apply]; ring
              rw [hsym]; exact S.openRegion_subset_ball hxSq
            have hdist2 : Real.sqrt (normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x)) < 2 := by
              have hrt : Real.sqrt (1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have hlt2 : Real.sqrt (normSq2 (S.center - x)) < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by unfold normSq2; positivity) h2'
              rw [h1'] at htri; linarith only [htri, hrt, hlt2]
            have hsq4 : normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x) < 4 := by
              rw [← Real.sq_sqrt (show 0 ≤ normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x) by unfold normSq2; positivity)]
              nlinarith only [hdist2, Real.sqrt_nonneg (normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x))]
            have hc0 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0| < 2 := by
              have : ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0) ^ 2 < 4 := by
                unfold normSq2 at hsq4; simp only [Pi.sub_apply] at hsq4; nlinarith only [hsq4, sq_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0)]
            have hc1 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1| < 2 := by
              have : ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1) ^ 2 < 4 := by
                unfold normSq2 at hsq4; simp only [Pi.sub_apply] at hsq4; nlinarith only [hsq4, sq_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1)]
            have hm0 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0| ≤ L + 3 := by
              calc |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0|
                  ≤ |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0| + |x 0| := by
                    simpa using abs_add_le ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0) (x 0)
                _ ≤ L + 3 := by linarith only [hc0, hxS.1]
            have hm1 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1| ≤ L + 3 := by
              calc |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1|
                  ≤ |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1| + |x 1| := by
                    simpa using abs_add_le ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1) (x 1)
                _ ≤ L + 3 := by linarith only [hc1, hxS.2]
            linarith only [max_le hm0 hm1]
          have hmeet : (T.openRegion ∩ openBall2 (rigidEquiv S.center S.angle (vec2 s0 s1)) (11 / 100)).Nonempty := by
            refine ⟨x - h, hxhTq, ?_⟩
            rw [← hce]
            have htri := sqrt_normSq2_add_le ((x - h) - p_e) (p_e - eCornerPos S e)
            rw [sub_add_sub_cancel] at htri
            have h1' : Real.sqrt (normSq2 ((x - h) - p_e)) < 1 / 125 := by
              calc Real.sqrt (normSq2 ((x - h) - p_e)) < Real.sqrt ((1 / 125 : ℝ) ^ 2) :=
                    Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hu_xh_dist
                _ = 1 / 125 := Real.sqrt_sq (by norm_num)
            have h2' : Real.sqrt (normSq2 (p_e - eCornerPos S e)) < 1 / 10 := by
              have hsq : normSq2 (p_e - eCornerPos S e) < (1 / 10 : ℝ) ^ 2 := by
                dsimp only [p_e, eCornerPos]; rw [rigidEquiv_preserves_normSq]
                unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
                nlinarith only [hu1_gt, he_in.2.2.2]
              calc Real.sqrt (normSq2 (p_e - eCornerPos S e)) < Real.sqrt ((1 / 10 : ℝ) ^ 2) :=
                    Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hsq
                _ = 1 / 10 := Real.sqrt_sq (by norm_num)
            have hlt : Real.sqrt (normSq2 ((x - h) - eCornerPos S e)) < 11 / 100 := by linarith only [htri, h1', h2']
            change normSq2 ((x - h) - eCornerPos S e) < (11 / 100 : ℝ) ^ 2
            rw [← Real.sq_sqrt (show 0 ≤ normSq2 ((x - h) - eCornerPos S e) by unfold normSq2; positivity)]
            exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 ((x - h) - eCornerPos S e)), hlt]) hlt
          rw [hce]
          exact corner_orientation_jump_le_void hL P E hE_disjB hE_disj hE_cov
            (Finset.mem_union.mp hSAll) (Finset.mem_union.mp hTAll) hs0 hs1 hvB hmeet
        · -- Corner `-`: `-(1/2) < u 1 < -(2/5)`, `x - h ∈ T.openRegion ∩ openBall2 (eCornerNeg S e) (11/100)`.
          have hu1_lt : u 1 < -(2 / 5 : ℝ) := by
            have hnot3 : u 1 ≤ 0 := not_lt.mp h3
            have := not_le.mp h2; rw [abs_of_nonpos hnot3] at this; linarith only [this]
          have hcorn_eq : ∃ s0 s1 : ℝ, |s0| = 1 / 2 ∧ |s1| = 1 / 2 ∧
              eCornerNeg S e = rigidEquiv S.center S.angle (vec2 s0 s1) := by
            fin_cases e
            · exact ⟨1 / 2, -(1 / 2), by norm_num, by norm_num, by simp [eCornerNeg, φEdge]⟩
            · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerNeg, φEdge, Nat.cast_one, one_mul,
                rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2_zero, vec2_one] <;> ring
            · refine ⟨-(1 / 2), 1 / 2, by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerNeg, φEdge, Nat.cast_ofNat,
                show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring,
                rigidEquiv_apply, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
            · refine ⟨-(1 / 2), -(1 / 2), by norm_num, by norm_num, ?_⟩
              ext i; fin_cases i <;> simp only [eCornerNeg, φEdge, Nat.cast_ofNat,
                show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring,
                rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
          rcases hcorn_eq with ⟨s0, s1, hs0, hs1, hce⟩
          have hvB : max |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0|
              |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1| + 3 / 2 ≤ L + 10 := by
            have htri := sqrt_normSq2_add_le (rigidEquiv S.center S.angle (vec2 s0 s1) - S.center) (S.center - x)
            rw [sub_add_sub_cancel] at htri
            have h1' : normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - S.center) = 1 / 2 := by
              rw [show rigidEquiv S.center S.angle (vec2 s0 s1) - S.center =
                rigidEquiv S.center S.angle (vec2 s0 s1) - rigidEquiv S.center S.angle 0 by
                congr 1; ext i; fin_cases i <;> simp [rigidEquiv_apply], rigidEquiv_preserves_normSq]
              unfold normSq2; simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, vec2_zero, vec2_one]
              have h0sq : s0 ^ 2 = 1 / 4 := by rw [← sq_abs, hs0]; norm_num
              have h1sq : s1 ^ 2 = 1 / 4 := by rw [← sq_abs, hs1]; norm_num
              linarith only [h0sq, h1sq]
            have h2' : normSq2 (S.center - x) < 1 / 2 := by
              have hsym : normSq2 (S.center - x) = normSq2 (x - S.center) := by unfold normSq2; simp only [Pi.sub_apply]; ring
              rw [hsym]; exact S.openRegion_subset_ball hxSq
            have hdist2 : Real.sqrt (normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x)) < 2 := by
              have hrt : Real.sqrt (1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
              have hlt2 : Real.sqrt (normSq2 (S.center - x)) < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by unfold normSq2; positivity) h2'
              rw [h1'] at htri; linarith only [htri, hrt, hlt2]
            have hsq4 : normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x) < 4 := by
              rw [← Real.sq_sqrt (show 0 ≤ normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x) by unfold normSq2; positivity)]
              nlinarith only [hdist2, Real.sqrt_nonneg (normSq2 (rigidEquiv S.center S.angle (vec2 s0 s1) - x))]
            have hc0 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0| < 2 := by
              have : ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0) ^ 2 < 4 := by
                unfold normSq2 at hsq4; simp only [Pi.sub_apply] at hsq4; nlinarith only [hsq4, sq_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0)]
            have hc1 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1| < 2 := by
              have : ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1) ^ 2 < 4 := by
                unfold normSq2 at hsq4; simp only [Pi.sub_apply] at hsq4; nlinarith only [hsq4, sq_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0)]
              rw [← sq_abs] at this; nlinarith only [this, abs_nonneg ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1)]
            have hm0 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0| ≤ L + 3 := by
              calc |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0|
                  ≤ |(rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0| + |x 0| := by
                    simpa using abs_add_le ((rigidEquiv S.center S.angle (vec2 s0 s1)) 0 - x 0) (x 0)
                _ ≤ L + 3 := by linarith only [hc0, hxS.1]
            have hm1 : |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1| ≤ L + 3 := by
              calc |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1|
                  ≤ |(rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1| + |x 1| := by
                    simpa using abs_add_le ((rigidEquiv S.center S.angle (vec2 s0 s1)) 1 - x 1) (x 1)
                _ ≤ L + 3 := by linarith only [hc1, hxS.2]
            linarith only [max_le hm0 hm1]
          have hmeet : (T.openRegion ∩ openBall2 (rigidEquiv S.center S.angle (vec2 s0 s1)) (11 / 100)).Nonempty := by
            refine ⟨x - h, hxhTq, ?_⟩
            rw [← hce]
            have htri := sqrt_normSq2_add_le ((x - h) - p_e) (p_e - eCornerNeg S e)
            rw [sub_add_sub_cancel] at htri
            have h1' : Real.sqrt (normSq2 ((x - h) - p_e)) < 1 / 125 := by
              calc Real.sqrt (normSq2 ((x - h) - p_e)) < Real.sqrt ((1 / 125 : ℝ) ^ 2) :=
                    Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hu_xh_dist
                _ = 1 / 125 := Real.sqrt_sq (by norm_num)
            have h2' : Real.sqrt (normSq2 (p_e - eCornerNeg S e)) < 1 / 10 := by
              have hsq : normSq2 (p_e - eCornerNeg S e) < (1 / 10 : ℝ) ^ 2 := by
                dsimp only [p_e, eCornerNeg]; rw [rigidEquiv_preserves_normSq]
                unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
                nlinarith only [hu1_lt, he_in.2.2.1]
              calc Real.sqrt (normSq2 (p_e - eCornerNeg S e)) < Real.sqrt ((1 / 10 : ℝ) ^ 2) :=
                    Real.sqrt_lt_sqrt (by unfold normSq2; positivity) hsq
                _ = 1 / 10 := Real.sqrt_sq (by norm_num)
            have hlt : Real.sqrt (normSq2 ((x - h) - eCornerNeg S e)) < 11 / 100 := by linarith only [htri, h1', h2']
            change normSq2 ((x - h) - eCornerNeg S e) < (11 / 100 : ℝ) ^ 2
            rw [← Real.sq_sqrt (show 0 ≤ normSq2 ((x - h) - eCornerNeg S e) by unfold normSq2; positivity)]
            exact sq_lt_sq' (by linarith only [Real.sqrt_nonneg (normSq2 ((x - h) - eCornerNeg S e)), hlt]) hlt
          rw [hce]
          exact corner_orientation_jump_le_void hL P E hE_disjB hE_disj hE_cov
            (Finset.mem_union.mp hSAll) (Finset.mem_union.mp hTAll) hs0 hs1 hvB hmeet
      have hw_diff : |w T.angle - w S.angle| ≤ Lw * angleDistC4 S.angle T.angle := by
        rw [abs_sub_comm]; exact hw.hLip S.angle T.angle
      have hsingle_S : pairB S x ≤ ∑ S' ∈ AllNear, S'.openRegion.indicator (pairB S') x := by
        have hmem : pairB S x = S.openRegion.indicator (pairB S) x := (Set.indicator_of_mem hxSq _).symm
        rw [hmem]
        exact Finset.single_le_sum (f := fun S' => S'.openRegion.indicator (pairB S') x)
          (fun S' _ => Set.indicator_nonneg (fun _ _ => hpairB_nn S' _) _) hSNear
      dsimp only [RHS]
      have hstep := mul_le_mul_of_nonneg_left (hang_le.trans hsingle_S) hw.hL_nn
      linarith only [hw_diff, hstep, hvoid_nn]
    -- Integrate `hae_dom` over `Sbox`:
    have hmon := integral_mono_ae hDiff_int hRHS_int hae_dom
    have hV1_le : ∫ x in Sbox, P.void.indicator (fun _ => (1 : ℝ)) x ≤ wastedArea P := by
      rw [setIntegral_indicator P.void_measurableSet, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hle : volume (Sbox ∩ P.void) ≤ volume P.void := measure_mono Set.inter_subset_right
      calc (volume (Sbox ∩ P.void)).toReal ≤ (volume P.void).toReal := ENNReal.toReal_mono hV_fin hle
        _ = wastedArea P := by rw [(P.volume_void_eq_wastedArea hL.le).2, ENNReal.toReal_ofReal (wastedArea_nonneg P)]
    have hV2_le : ∫ x in Sbox, P.void.indicator (fun _ => (1 : ℝ)) (x - h) ≤ wastedArea P := by
      have hm : MeasurableSet ((fun x => x - h) ⁻¹' P.void) :=
        P.void_measurableSet.preimage (measurable_id.sub measurable_const)
      have heq : (fun x => P.void.indicator (fun _ => (1 : ℝ)) (x - h)) =
          ((fun x => x - h) ⁻¹' P.void).indicator (fun _ => (1 : ℝ)) := by funext x; by_cases hx : x - h ∈ P.void <;> simp [hx]
      rw [heq, setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hvol_eq : volume ((fun x => x - h) ⁻¹' P.void) = volume P.void := by
        have h1 : (fun x : Fin 2 → ℝ => x - h) = fun x => x + (-h) := funext fun x => sub_eq_add_neg x h
        rw [h1, measure_preimage_add_right volume (-h)]
      have hfin' : volume ((fun x => x - h) ⁻¹' P.void) ≠ ⊤ := by rwa [hvol_eq]
      calc (volume (Sbox ∩ (fun x => x - h) ⁻¹' P.void)).toReal
          ≤ (volume ((fun x => x - h) ⁻¹' P.void)).toReal := ENNReal.toReal_mono hfin' (measure_mono Set.inter_subset_right)
        _ = wastedArea P := by rw [hvol_eq, (P.volume_void_eq_wastedArea hL.le).2, ENNReal.toReal_ofReal (wastedArea_nonneg P)]
    have hS_le : ∫ x in Sbox, ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x ≤
        ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e := by
      have hi_all : ∀ S ∈ AllNear, IntegrableOn (S.openRegion.indicator (pairB S)) Sbox volume := fun S hS =>
        ((hpairB_int S hS).1.integrable_indicator S.openRegion_measurableSet).integrableOn
      rw [integral_finset_sum_real AllNear hi_all]
      refine Finset.sum_le_sum fun S hS => ?_
      calc ∫ x in Sbox, S.openRegion.indicator (pairB S) x
          ≤ ∫ x : Fin 2 → ℝ, S.openRegion.indicator (pairB S) x :=
            setIntegral_le_integral ((hpairB_int S hS).1.integrable_indicator S.openRegion_measurableSet)
              (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => hpairB_nn S _) _)
        _ = ∫ x in S.openRegion, pairB S x := integral_indicator S.openRegion_measurableSet
        _ ≤ ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e := (hpairB_int S hS).2
    have hRHS_split : ∫ x in Sbox, RHS x =
        Mw * ((∫ x in Sbox, P.void.indicator (fun _ => (1 : ℝ)) x) +
              (∫ x in Sbox, P.void.indicator (fun _ => (1 : ℝ)) (x - h))) +
        Lw * ∫ x in Sbox, ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x := by
      have hi1 : IntegrableOn (P.void.indicator (fun _ => (1 : ℝ))) Sbox volume :=
        (integrableOn_const (hs := hSbox_fin)).indicator P.void_measurableSet
      have hi2 : IntegrableOn (fun x => P.void.indicator (fun _ => (1 : ℝ)) (x - h)) Sbox volume := by
        have hm : MeasurableSet ((fun x => x - h) ⁻¹' P.void) :=
          P.void_measurableSet.preimage (measurable_id.sub measurable_const)
        have heq : (fun x => P.void.indicator (fun _ => (1 : ℝ)) (x - h)) =
            ((fun x => x - h) ⁻¹' P.void).indicator (fun _ => (1 : ℝ)) := by funext x; by_cases hx : x - h ∈ P.void <;> simp [hx]
        rw [heq]; exact (integrableOn_const (hs := hSbox_fin)).indicator hm
      have hi12 : IntegrableOn (fun x => P.void.indicator (fun _ => (1 : ℝ)) x + P.void.indicator (fun _ => (1 : ℝ)) (x - h)) Sbox volume :=
        hi1.add hi2
      have hi3 : IntegrableOn (fun x => ∑ S ∈ AllNear, S.openRegion.indicator (pairB S) x) Sbox volume :=
        integrable_finset_sum_real AllNear fun S hS =>
          ((hpairB_int S hS).1.integrable_indicator S.openRegion_measurableSet).integrableOn
      dsimp only [RHS]
      rw [integral_add (hi12.const_mul Mw) (hi3.const_mul Lw), integral_const_mul, integral_const_mul, integral_add hi1 hi2]
    rw [hRHS_split] at hmon
    nlinarith only [hmon, hV1_le, hV2_le, hS_le, hMw, hw.hL_nn]
  -- Step 4: Integrate `hshift_bd` against `|mol2D_d1 (1/125) a h|` over `h`!
  have hint_lhs_h : Integrable (fun h => |mol2D_d1 (1 / 125) a h| * ∫ x in Sbox, |tileField P w (x - h) - tileField P w x|) volume := by
    have h1 := hF_prod.integral_prod_right
    have heq : (fun h => ∫ x, Sbox.indicator (fun x => |mol2D_d1 (1 / 125) a h| * |tileField P w (x - h) - tileField P w x|) x) =
        fun h => |mol2D_d1 (1 / 125) a h| * ∫ x in Sbox, |tileField P w (x - h) - tileField P w x| := by
      funext h; rw [← integral_const_mul, ← integral_indicator hSbox_meas]
    rwa [heq] at h1
  have hint_rhs_h : Integrable (fun h => |mol2D_d1 (1 / 125) a h| *
      (2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e)) volume := by
    have h1 : Integrable (fun h => |mol2D_d1 (1 / 125) a h| * (2 * Mw * wastedArea P)) volume :=
      hp1.2.2.2.1.abs.mul_const _
    have h2 : Integrable (fun h => Lw * ∑ S ∈ AllNear, ∑ e : Fin 4,
        (max 0 (dot2 h (inNorm S e)) * |mol2D_d1 (1 / 125) a h|) * weightE S e) volume :=
      (integrable_finset_sum_real AllNear fun S _ => integrable_finset_sum_real Finset.univ fun e _ =>
        ((integral_pos_dot_mul_abs_mol2D_d1_le (by norm_num : (0 : ℝ) < 1 / 125) a (inNorm S e) (hinNorm_unit S e)).1).mul_const _).const_mul Lw
    have heq : (fun h => |mol2D_d1 (1 / 125) a h| *
        (2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e)) =
        fun h => |mol2D_d1 (1 / 125) a h| * (2 * Mw * wastedArea P) +
          Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, (max 0 (dot2 h (inNorm S e)) * |mol2D_d1 (1 / 125) a h|) * weightE S e := by
      funext h; rw [mul_add]; congr 1
      rw [← mul_assoc, mul_comm |mol2D_d1 (1 / 125) a h| Lw, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [heq]; exact h1.add h2
  have hstep_h : ∫ h, |mol2D_d1 (1 / 125) a h| * ∫ x in Sbox, |tileField P w (x - h) - tileField P w x| ≤
      ∫ h, |mol2D_d1 (1 / 125) a h| *
        (2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e) := by
    refine integral_mono hint_lhs_h hint_rhs_h fun h => ?_
    by_cases hh : normSq2 h < (1 / 125 : ℝ) ^ 2
    · exact mul_le_mul_of_nonneg_left (hshift_bd h hh) (abs_nonneg _)
    · push Not at hh
      have h0 : mol2D_d1 (1 / 125) a h = 0 := hp1.2.1 h hh
      rw [h0, abs_zero, zero_mul, zero_mul]
  have hmol_L1 : ∫ h, |mol2D_d1 (1 / 125) a h| ≤ K1_mol2D * 125 := by
    have h := hp1.2.2.2.2; linarith only [h, show K1_mol2D / (1 / 125 : ℝ) = K1_mol2D * 125 by ring]
  have heval_h : ∫ h, |mol2D_d1 (1 / 125) a h| *
      (2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e) ≤
      2 * K1_mol2D * 125 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e := by
    have heq : (fun h => |mol2D_d1 (1 / 125) a h| *
        (2 * Mw * wastedArea P + Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, max 0 (dot2 h (inNorm S e)) * weightE S e)) =
        fun h => |mol2D_d1 (1 / 125) a h| * (2 * Mw * wastedArea P) +
          Lw * ∑ S ∈ AllNear, ∑ e : Fin 4, (max 0 (dot2 h (inNorm S e)) * |mol2D_d1 (1 / 125) a h|) * weightE S e := by
      funext h; rw [mul_add]; congr 1
      rw [← mul_assoc, mul_comm |mol2D_d1 (1 / 125) a h| Lw, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    have h1 : Integrable (fun h => |mol2D_d1 (1 / 125) a h| * (2 * Mw * wastedArea P)) volume :=
      hp1.2.2.2.1.abs.mul_const _
    have h2 : Integrable (fun h => ∑ S ∈ AllNear, ∑ e : Fin 4,
        (max 0 (dot2 h (inNorm S e)) * |mol2D_d1 (1 / 125) a h|) * weightE S e) volume :=
      integrable_finset_sum_real AllNear fun S _ => integrable_finset_sum_real Finset.univ fun e _ =>
        ((integral_pos_dot_mul_abs_mol2D_d1_le (by norm_num : (0 : ℝ) < 1 / 125) a (inNorm S e) (hinNorm_unit S e)).1).mul_const _
    rw [heq, integral_add h1 (h2.const_mul Lw), integral_mul_const, integral_const_mul,
      integral_finset_sum_real AllNear fun S _ => integrable_finset_sum_real Finset.univ fun e _ =>
        ((integral_pos_dot_mul_abs_mol2D_d1_le (by norm_num : (0 : ℝ) < 1 / 125) a (inNorm S e) (hinNorm_unit S e)).1).mul_const _]
    have hA : (∫ h, |mol2D_d1 (1 / 125) a h|) * (2 * Mw * wastedArea P) ≤ 2 * K1_mol2D * 125 * Mw * wastedArea P := by
      have hnn : 0 ≤ 2 * Mw * wastedArea P := mul_nonneg (by positivity) (wastedArea_nonneg P)
      nlinarith only [hmol_L1, hnn]
    have hB : ∑ S ∈ AllNear, ∫ h, ∑ e : Fin 4, (max 0 (dot2 h (inNorm S e)) * |mol2D_d1 (1 / 125) a h|) * weightE S e ≤
        ∑ S ∈ AllNear, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [integral_finset_sum_real Finset.univ fun e _ =>
        ((integral_pos_dot_mul_abs_mol2D_d1_le (by norm_num : (0 : ℝ) < 1 / 125) a (inNorm S e) (hinNorm_unit S e)).1).mul_const _]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [integral_mul_const]
      have hw_nn : 0 ≤ weightE S e := by dsimp only [weightE, cBand1, cBand2]; have := C_loc_pos; positivity
      exact mul_le_mul_of_nonneg_right
        (integral_pos_dot_mul_abs_mol2D_d1_le (by norm_num : (0 : ℝ) < 1 / 125) a (inNorm S e) (hinNorm_unit S e)).2 hw_nn
    nlinarith only [hA, hB, hw.hL_nn]
  -- Step 5: Sum `∑ S ∈ AllNear, ∑ e : Fin 4, (1/2) * weightE S e ≤ C_pair * wastedArea P` via our overlap bounds!
  have hpair_sum : ∑ S ∈ AllNear, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e ≤ C_pair * wastedArea P := by
    have hsub : AllNear ⊆ All := Finset.filter_subset _ _
    have hle_All : ∑ S ∈ AllNear, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e ≤
        ∑ S ∈ All, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => Finset.sum_nonneg fun e _ => by
        dsimp only [weightE, cBand1, cBand2]; have := C_loc_pos; positivity
    have hS_split : ∀ S ∈ All, ∑ e : Fin 4, (1 / 2 : ℝ) * weightE S e =
        2 * cBand1 * (volume (P.void ∩ openBall2 S.center (1074 / 1000))).toReal +
        2 * cBand2 * (volume (P.void ∩ openBall2 S.center (861 / 1000))).toReal +
        (1 / 10 : ℝ) * C_loc * ∑ c : Fin 4, (volume (P.void ∩ openBall2 (cornerPt S c) (3 / 2))).toReal := fun S _ => by
      have he0 : eCornerPos S 0 = cornerPt S 0 ∧ eCornerNeg S 0 = cornerPt S 1 := by
        constructor <;> ext i <;> fin_cases i <;> simp [eCornerPos, eCornerNeg, cornerPt, cornerSign, φEdge]
      have he1 : eCornerPos S 1 = cornerPt S 2 ∧ eCornerNeg S 1 = cornerPt S 0 := by
        constructor <;> ext i <;> fin_cases i <;>
          simp only [eCornerPos, eCornerNeg, cornerPt, cornerSign, φEdge, show ((1 : Fin 4) : ℕ) = 1 from rfl,
            Nat.cast_one, one_mul, rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vec2_zero, vec2_one] <;> ring
      have he2 : eCornerPos S 2 = cornerPt S 3 ∧ eCornerNeg S 2 = cornerPt S 2 := by
        constructor <;> ext i <;> fin_cases i <;>
          simp only [eCornerPos, eCornerNeg, cornerPt, cornerSign, φEdge, show ((2 : Fin 4) : ℕ) = 2 from rfl,
            Nat.cast_ofNat, show S.angle + 2 * (Real.pi / 2) = S.angle + Real.pi by ring,
            rigidEquiv_apply, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
      have he3 : eCornerPos S 3 = cornerPt S 1 ∧ eCornerNeg S 3 = cornerPt S 3 := by
        constructor <;> ext i <;> fin_cases i <;>
          simp only [eCornerPos, eCornerNeg, cornerPt, cornerSign, φEdge, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat,
            show S.angle + 3 * (Real.pi / 2) = (S.angle + Real.pi) + Real.pi / 2 by ring,
            rigidEquiv_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi, vec2_zero, vec2_one] <;> ring
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      dsimp only [weightE]; rw [he0.1, he0.2, he1.1, he1.2, he2.1, he2.2, he3.1, he3.2]; ring
    have hov1 := sum_void_ball_center_le hL (R := 1074 / 1000) (by norm_num) P E hE_disjB hE_disj 9
      (by have hpi := Real.pi_lt_d4; nlinarith only [hpi])
    have hov2 := sum_void_ball_center_le hL (R := 861 / 1000) (by norm_num) P E hE_disjB hE_disj 7
      (by have hpi := Real.pi_lt_d4; nlinarith only [hpi])
    have hovC := sum_void_ball_corners_le hL P E hE_disjB hE_disj
    rw [Finset.sum_congr rfl hS_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hle_All
    have hD := wastedArea_nonneg P
    dsimp only [cBand1, cBand2] at hle_All; unfold C_loc at hle_All; unfold C_pair
    simp only [Nat.cast_ofNat] at hov1 hov2
    nlinarith only [hle_All, hov1, hov2, hovC, hD]
  have hfinal := hfub.trans (hstep_h.trans heval_h)
  nlinarith only [hfinal, hpair_sum, hw.hL_nn]

/-- **2D Tilt-Gradient Bound (`tilt_gradient_bound`)**: for every `L > 0`, every packing
`P : Packing L`, every `C_4`-invariant Lipschitz weight `w` with `w 0 = 0`, and every axis `a`,
`∫ x, |smoothTileField_d1 P w a x| ≤ C_con * Lw * wastedArea P`. -/
theorem tilt_gradient_bound {L : ℝ} (hL : 0 < L) (P : Packing L) (w : ℝ → ℝ) {Lw : ℝ}
    (hw : IsC4TiltWeight w Lw) (a : Fin 2) :
    (∀ x, HasDerivAt (fun s : ℝ => smoothTileField P w (x + s • stdBasis2 a)) (smoothTileField_d1 P w a x) (0 : ℝ)) ∧
    Integrable (smoothTileField_d1 P w a) volume ∧
    ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w a x| ≤ C_con * Lw * wastedArea P := by
  have hMw_bd : ∀ θ, |w θ| ≤ (4 / 5 : ℝ) * Lw := fun θ => by
    have h1 := hw.abs_le θ; have hpi := Real.pi_lt_d4; nlinarith only [h1, hpi, hw.hL_nn]
  rcases tilt_gradient_bound_mw hL P w (by have := hw.hL_nn; positivity) hMw_bd hw a with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  unfold C_con; ring

/-- 1D FTC supremum bound for compactly supported `C^1` functions on `ℝ`. -/
theorem ftc_1d_abs_le_half_L1 {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hcont' : Continuous f')
    (hsupp : ∀ t : ℝ, R ≤ |t| → f t = 0) (t : ℝ) :
    |f t| ≤ (1 / 2 : ℝ) * ∫ s : ℝ, |f' s| := by
  have hint' : Integrable f' volume :=
    hcont'.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R)) fun s hs => by
        by_contra hnot; apply hs
        have hgt : R < |s| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith only [h, hR])]; linarith only [h]
          · rw [abs_of_pos (by linarith only [h, hR])]; linarith only [h]
        have hev : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with u hu
          exact hsupp u hu.le
        exact (hderiv s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev))
  by_cases ht : R ≤ |t|
  · rw [hsupp t ht, abs_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  · push Not at ht
    have hlo : -R ≤ t := (abs_lt.mp ht).1.le
    have hhi : t ≤ R := (abs_lt.mp ht).2.le
    have h1 : f t = ∫ s in (-R)..t, f' s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hcont'.intervalIntegrable (-R) t)
      rw [hsupp (-R) (by rw [abs_neg, abs_of_pos hR]), sub_zero] at h; exact h.symm
    have h2 : -f t = ∫ s in t..R, f' s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hcont'.intervalIntegrable t R)
      rw [hsupp R (by rw [abs_of_pos hR]), zero_sub] at h; exact h.symm
    have hb1 : |f t| ≤ ∫ s in Set.Ioc (-R) t, |f' s| := by
      rw [h1, intervalIntegral.integral_of_le hlo]; exact abs_integral_le_integral_abs
    have hb2 : |f t| ≤ ∫ s in Set.Ioc t R, |f' s| := by
      rw [← abs_neg, h2, intervalIntegral.integral_of_le hhi]; exact abs_integral_le_integral_abs
    have hsum : (∫ s in Set.Ioc (-R) t, |f' s|) + (∫ s in Set.Ioc t R, |f' s|) =
        ∫ s in Set.Ioc (-R) R, |f' s| := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint'.abs.integrableOn hint'.abs.integrableOn, Set.Ioc_union_Ioc_eq_Ioc hlo hhi]
    have hle_all : ∫ s in Set.Ioc (-R) R, |f' s| ≤ ∫ s : ℝ, |f' s| :=
      setIntegral_le_integral hint'.abs (Eventually.of_forall fun _ => abs_nonneg _)
    linarith only [hb1, hb2, hsum, hle_all]

/-- 2D Loomis-Whitney Sobolev inequality: for any compactly supported `C^1` function `u` on `ℝ^2`,
`∫ x, (u x)^2 ≤ (1/4) * (∫ |∂₀ u|) * (∫ |∂₁ u|)`. -/
theorem sobolev_2d_L2_le {u d0 d1 : (Fin 2 → ℝ) → ℝ} {R : ℝ} (hR : 0 < R)
    (hu_c : Continuous u) (hd0_c : Continuous d0) (hd1_c : Continuous d1)
    (hd0 : ∀ x, HasDerivAt (fun s : ℝ => u (x + s • stdBasis2 0)) (d0 x) (0 : ℝ))
    (hd1 : ∀ x, HasDerivAt (fun s : ℝ => u (x + s • stdBasis2 1)) (d1 x) (0 : ℝ))
    (hsupp : ∀ x : Fin 2 → ℝ, x ∉ symBox R → u x = 0) :
    ∫ x : Fin 2 → ℝ, (u x) ^ 2 ≤ (1 / 4 : ℝ) * (∫ x : Fin 2 → ℝ, |d0 x|) * (∫ x : Fin 2 → ℝ, |d1 x|) := by
  have hd_supp : ∀ (a : Fin 2) (da : (Fin 2 → ℝ) → ℝ),
      (∀ x, HasDerivAt (fun s : ℝ => u (x + s • stdBasis2 a)) (da x) (0 : ℝ)) →
      ∀ x, x ∉ symBox (R + 1) → da x = 0 := fun a da hda x hx => by
    have hopen : IsOpen (symBox R)ᶜ :=
      ((isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
        (isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const)).isOpen_compl
    have hxnot : x ∉ symBox R := fun hm => hx ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
    have hev : (fun s => u (x + s • stdBasis2 a)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hc : Continuous (fun s : ℝ => x + s • stdBasis2 a) := continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa using hxnot))] with s hs
      exact hsupp _ hs
    exact (hda x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hK := isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -(R + 1)) (b := R + 1)
  have hsubK : ∀ (g : (Fin 2 → ℝ) → ℝ), (∀ x, x ∉ symBox (R + 1) → g x = 0) →
      Function.support g ⊆ Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-(R + 1)) (R + 1) := fun g hg x hx => by
    by_contra hnot; apply hx; apply hg; intro hm; apply hnot
    intro i _; exact abs_le.mp (by fin_cases i; exact hm.1; exact hm.2)
  have hu2_int : Integrable (fun x : Fin 2 → ℝ => (u x) ^ 2) volume :=
    (hu_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (hsubK _ fun x hx => by change (u x) ^ 2 = 0; rw [hsupp x fun hm => hx ⟨by linarith only [hm.1], by linarith only [hm.2]⟩, zero_pow (by norm_num)]))
  have hd0_int : Integrable (fun x : Fin 2 → ℝ => |d0 x|) volume :=
    hd0_c.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (hsubK _ fun x hx => by rw [hd_supp 0 d0 hd0 x hx, abs_zero]))
  have hd1_int : Integrable (fun x : Fin 2 → ℝ => |d1 x|) volume :=
    hd1_c.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (hsubK _ fun x hx => by rw [hd_supp 1 d1 hd1 x hx, abs_zero]))
  let A : ℝ → ℝ := fun y => ∫ s : ℝ, |d0 (vec2 s y)|
  let B : ℝ → ℝ := fun x => ∫ t : ℝ, |d1 (vec2 x t)|
  have hpt : ∀ x : Fin 2 → ℝ, (u x) ^ 2 ≤ (1 / 4 : ℝ) * B (x 0) * A (x 1) := fun x => by
    have h1 : |u x| ≤ (1 / 2 : ℝ) * A (x 1) := by
      have h' := ftc_1d_abs_le_half_L1 (f := fun s => u (vec2 s (x 1))) (f' := fun s => d0 (vec2 s (x 1))) (by linarith : 0 < R + 1)
        (fun s => by
          refine hasDerivAt_shift_zero ?_
          have hfn : (fun h : ℝ => u (vec2 (s + h) (x 1))) = fun h : ℝ => u (vec2 s (x 1) + h • stdBasis2 0) := by
            funext h; congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn]; exact hd0 (vec2 s (x 1)))
        (hd0_c.comp (continuous_pi fun a => by fin_cases a; exact continuous_id; exact continuous_const))
        (fun s hs => hsupp _ fun hm => by have hm1 : |s| ≤ R := hm.1; linarith only [hs, hm1]) (x 0)
      rwa [vec2_eta] at h'
    have h2 : |u x| ≤ (1 / 2 : ℝ) * B (x 0) := by
      have h' := ftc_1d_abs_le_half_L1 (f := fun t => u (vec2 (x 0) t)) (f' := fun t => d1 (vec2 (x 0) t)) (by linarith : 0 < R + 1)
        (fun t => by
          refine hasDerivAt_shift_zero ?_
          have hfn : (fun h : ℝ => u (vec2 (x 0) (t + h))) = fun h : ℝ => u (vec2 (x 0) t + h • stdBasis2 1) := by
            funext h; congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn]; exact hd1 (vec2 (x 0) t))
        (hd1_c.comp (continuous_pi fun a => by fin_cases a; exact continuous_const; exact continuous_id))
        (fun t ht => hsupp _ fun hm => by have hm2 : |t| ≤ R := hm.2; linarith only [ht, hm2]) (x 1)
      rwa [vec2_eta] at h'
    rw [← sq_abs, sq]
    calc |u x| * |u x| ≤ ((1 / 2 : ℝ) * B (x 0)) * ((1 / 2 : ℝ) * A (x 1)) :=
          mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
      _ = (1 / 4 : ℝ) * B (x 0) * A (x 1) := by ring
  have hd0_prod : Integrable (fun p : ℝ × ℝ => |d0 (vec2 p.1 p.2)|) (volume.prod volume) := by
    have hcomp : (fun x : Fin 2 → ℝ => |d0 x|) = (fun p : ℝ × ℝ => |d0 (vec2 p.1 p.2)|) ∘ fin2EquivProd := by
      funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]
    rw [hcomp] at hd0_int
    exact (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mp hd0_int
  have hd1_prod : Integrable (fun p : ℝ × ℝ => |d1 (vec2 p.1 p.2)|) (volume.prod volume) := by
    have hcomp : (fun x : Fin 2 → ℝ => |d1 x|) = (fun p : ℝ × ℝ => |d1 (vec2 p.1 p.2)|) ∘ fin2EquivProd := by
      funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]
    rw [hcomp] at hd1_int
    exact (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mp hd1_int
  have hBA_prod : Integrable (fun p : ℝ × ℝ => (1 / 4 : ℝ) * B p.1 * A p.2) (volume.prod volume) := by
    simpa [mul_assoc] using (hd1_prod.integral_prod_left.const_mul (1 / 4 : ℝ)).mul_prod hd0_prod.integral_prod_right
  have hBA_int : Integrable (fun x : Fin 2 → ℝ => (1 / 4 : ℝ) * B (x 0) * A (x 1)) volume :=
    (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mpr hBA_prod
  have hmono := integral_mono hu2_int hBA_int hpt
  have hBA_eval : ∫ x : Fin 2 → ℝ, (1 / 4 : ℝ) * B (x 0) * A (x 1) =
      (1 / 4 : ℝ) * (∫ x : Fin 2 → ℝ, |d0 x|) * (∫ x : Fin 2 → ℝ, |d1 x|) := by
    have hcomp : ∫ x : Fin 2 → ℝ, (1 / 4 : ℝ) * B (x 0) * A (x 1) =
        ∫ p : ℝ × ℝ, ((1 / 4 : ℝ) * B p.1) * A p.2 :=
      fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => ((1 / 4 : ℝ) * B p.1) * A p.2)
    rw [hcomp, Measure.volume_eq_prod, integral_prod_mul (f := fun u => (1 / 4 : ℝ) * B u) (g := A), integral_const_mul]
    have hA_val : ∫ y : ℝ, A y = ∫ x : Fin 2 → ℝ, |d0 x| := by
      dsimp only [A]; rw [← integral_prod_symm _ hd0_prod, ← Measure.volume_eq_prod,
        ← fin2EquivProd_measurePreserving.integral_comp']
      congr 1; funext x; simp only [vec2_fin2EquivProd]
    have hB_val : ∫ x : ℝ, B x = ∫ x : Fin 2 → ℝ, |d1 x| := by
      dsimp only [B]; rw [← integral_prod _ hd1_prod, ← Measure.volume_eq_prod,
        ← fin2EquivProd_measurePreserving.integral_comp']
      congr 1; funext x; simp only [vec2_fin2EquivProd]
    rw [hA_val, hB_val]; ring
  linarith only [hmono, hBA_eval]

/-- Explicit universal tilt-energy constant `C_sob := (25 / 64) * C_con ^ 2`. -/
def C_sob : ℝ := (26 / 100 : ℝ) * C_con ^ 2

theorem C_sob_pos : 0 < C_sob := by unfold C_sob; have := C_con_pos; positivity

/-- Truncated sine-tilt weight `s_α(θ) = min (sinTilt θ) α`, `1`-Lipschitz in `angleDistC4`. -/
def truncSinWeight (α : ℝ) (θ : ℝ) : ℝ := min (sinTilt θ) α

theorem truncSinWeight_isC4 {α : ℝ} (hα : 0 ≤ α) : IsC4TiltWeight (truncSinWeight α) 1 where
  hL_nn := zero_le_one
  hZero := by unfold truncSinWeight sinTilt; simp [hα]
  hLip θ1 θ2 := by
    unfold truncSinWeight; rw [one_mul]
    have hmin : |min (sinTilt θ1) α - min (sinTilt θ2) α| ≤ |sinTilt θ1 - sinTilt θ2| := by
      rcases le_total (sinTilt θ1) α with h1 | h1 <;> rcases le_total (sinTilt θ2) α with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_le]
        exact ⟨by linarith [neg_le_abs (sinTilt θ1 - sinTilt θ2)], by linarith [le_abs_self (sinTilt θ1 - sinTilt θ2), abs_nonneg (sinTilt θ1 - sinTilt θ2)]⟩
      · rw [min_eq_right h1, min_eq_left h2, abs_le]
        exact ⟨by linarith [neg_le_abs (sinTilt θ1 - sinTilt θ2), abs_nonneg (sinTilt θ1 - sinTilt θ2)], by linarith [le_abs_self (sinTilt θ1 - sinTilt θ2)]⟩
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    exact hmin.trans (abs_sinTilt_sub_le θ1 θ2)

/-- `smoothTileField P w` equals `w q.angle` identically on `q.innerBox`. -/
theorem smoothTileField_eq_on_innerBox {L : ℝ} (P : Packing L) (w : ℝ → ℝ)
    {q : UnitSquare} (hq : q ∈ P.squares) {x : Fin 2 → ℝ} (hx : x ∈ q.innerBox) :
    smoothTileField P w x = w q.angle := by
  rw [smoothTileField_eq_sum]
  have hball := (q.innerBox_props).2.2.2 x hx
  have hother : ∀ q' ∈ P.squares, q' ≠ q → ∫ y in q'.openRegion, mol2D (1 / 125) (x - y) = 0 := fun q' hq' hne =>
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      by_contra hnz
      have hlt : normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 := by
        by_contra hge; push Not at hge; exact hnz (mol2D_zero_of_normSq_ge (by norm_num) hge)
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hq' hq hne) hy (hball y hlt)
  have hself : ∫ y in q.openRegion, mol2D (1 / 125) (x - y) = 1 := by
    have h1 : ∫ y in q.openRegion, mol2D (1 / 125) (x - y) = ∫ y : Fin 2 → ℝ, mol2D (1 / 125) (x - y) := by
      rw [← integral_indicator q.openRegion_measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ q.openRegion
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_contra hnz
        have hlt : normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 := by
          by_contra hge; push Not at hge; exact hnz (mol2D_zero_of_normSq_ge (by norm_num) hge).symm
        exact hy (hball y hlt)
    rw [h1, integral_sub_left_eq_self (mol2D (1 / 125)) volume x, integral_mol2D (by norm_num)]
  rw [Finset.sum_eq_single q (fun q' hq' hne => by rw [hother q' hq' hne, mul_zero]) (fun h => absurd hq h),
    hself, mul_one]


/-- `smoothTileField P w` equals `w q.angle` identically on `q.innerBox125`. -/
theorem smoothTileField_eq_on_innerBox125 {L : ℝ} (P : Packing L) (w : ℝ → ℝ)
    {q : UnitSquare} (hq : q ∈ P.squares) {x : Fin 2 → ℝ} (hx : x ∈ q.innerBox125) :
    smoothTileField P w x = w q.angle := by
  rw [smoothTileField_eq_sum]
  have hball := (q.innerBox125_props).2.2.2 x hx
  have hother : ∀ q' ∈ P.squares, q' ≠ q → ∫ y in q'.openRegion, mol2D (1 / 125) (x - y) = 0 := fun q' hq' hne =>
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      by_contra hnz
      have hlt : normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 := by
        by_contra hge; push Not at hge; exact hnz (mol2D_zero_of_normSq_ge (by norm_num) hge)
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hq' hq hne) hy (hball y hlt)
  have hself : ∫ y in q.openRegion, mol2D (1 / 125) (x - y) = 1 := by
    have h1 : ∫ y in q.openRegion, mol2D (1 / 125) (x - y) = ∫ y : Fin 2 → ℝ, mol2D (1 / 125) (x - y) := by
      rw [← integral_indicator q.openRegion_measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ q.openRegion
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_contra hnz
        have hlt : normSq2 (x - y) < (1 / 125 : ℝ) ^ 2 := by
          by_contra hge; push Not at hge; exact hnz (mol2D_zero_of_normSq_ge (by norm_num) hge).symm
        exact hy (hball y hlt)
    rw [h1, integral_sub_left_eq_self (mol2D (1 / 125)) volume x, integral_mol2D (by norm_num)]
  rw [Finset.sum_eq_single q (fun q' hq' hne => by rw [hother q' hq' hne, mul_zero]) (fun h => absurd hq h),
    hself, mul_one]

/-- **2D Tilt-Energy Bound (`tilt_energy_bound`)**: for every `L > 0` and every packing `P : Packing L`,
`∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 ≤ C_sob * (wastedArea P) ^ 2`. -/
theorem tilt_energy_bound {L : ℝ} (hL : 0 < L) (P : Packing L) :
    ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 ≤ C_sob * (wastedArea P) ^ 2 := by
  let w := truncSinWeight 1
  have hw := truncSinWeight_isC4 zero_le_one
  have hreg := smoothTileField_regularity P w
  have hg0 := tilt_gradient_bound hL P w hw 0
  have hg1 := tilt_gradient_bound hL P w hw 1
  have hsob := sobolev_2d_L2_le (by linarith : 0 < L + 1) hreg.1 (hreg.2.1 0) (hreg.2.1 1)
    hg0.1 hg1.1 hreg.2.2.2.1
  have hw_eq : ∀ q : UnitSquare, w q.angle = sinTilt q.angle := fun q => by
    unfold w truncSinWeight
    have hb := (sinTilt_bounds q.angle).2.1
    exact min_eq_left (hb.trans (div_le_one_of_le₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _)))
  have hu2_int : Integrable (fun x : Fin 2 → ℝ => (smoothTileField P w x) ^ 2) volume :=
    (hreg.1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -(L + 1)) (b := L + 1)) fun x hx => by
        by_contra hnot; apply hx
        change (smoothTileField P w x) ^ 2 = 0
        rw [hreg.2.2.2.1 x (fun hm => hnot fun i _ => abs_le.mp (by fin_cases i; exact hm.1; exact hm.2)), zero_pow (by norm_num)])
  have hsum_le : (15129 / 15625 : ℝ) * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 ≤
      ∫ x : Fin 2 → ℝ, (smoothTileField P w x) ^ 2 := by
    have hdisj : (P.squares : Set UnitSquare).PairwiseDisjoint UnitSquare.innerBox125 := fun q1 hq1 q2 hq2 hne =>
      (P.pairwiseDisjoint hq1 hq2 hne).mono (q1.innerBox125_props).2.1 (q2.innerBox125_props).2.1
    have hlhs : (15129 / 15625 : ℝ) * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 =
        ∫ x in ⋃ q ∈ P.squares, q.innerBox125, (smoothTileField P w x) ^ 2 := by
      rw [Finset.mul_sum, integral_biUnion_finset P.squares (fun q _ => (q.innerBox125_props).1) hdisj
        (fun q _ => hu2_int.integrableOn)]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [setIntegral_congr_fun (q.innerBox125_props).1 fun x hx => by
        rw [smoothTileField_eq_on_innerBox125 P w hq hx, hw_eq q],
        setIntegral_const, Measure.real, (q.innerBox125_props).2.2.1, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    rw [hlhs]
    exact setIntegral_le_integral hu2_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hD := wastedArea_nonneg P
  have h0 : ∫ x, |smoothTileField_d1 P w 0 x| ≤ C_con * wastedArea P := by simpa [one_mul] using hg0.2.2
  have h1 : ∫ x, |smoothTileField_d1 P w 1 x| ≤ C_con * wastedArea P := by simpa [one_mul] using hg1.2.2
  have hprod : (∫ x, |smoothTileField_d1 P w 0 x|) * (∫ x, |smoothTileField_d1 P w 1 x|) ≤ (C_con * wastedArea P) ^ 2 := by
    have hnn0 : 0 ≤ ∫ x, |smoothTileField_d1 P w 0 x| := integral_nonneg fun _ => abs_nonneg _
    have hnn1 : 0 ≤ ∫ x, |smoothTileField_d1 P w 1 x| := integral_nonneg fun _ => abs_nonneg _
    nlinarith only [mul_le_mul h0 h1 hnn1 (mul_nonneg C_con_pos.le hD)]
  unfold C_sob
  nlinarith only [hsum_le, hsob, hprod, sq_nonneg (C_con * wastedArea P)]

/-- **Slice-supremum bound (`slice_sup_bound`)**: for any `L > 0`, `α ≥ 0`, and `P : Packing L`,
the 1D marginal majorants `M₀(x₁) = 2 * ∫ s, |∂₀(smoothTileField P (truncSinWeight α))(s, x₁)|` and
`M₁(x₀) = 2 * ∫ t, |∂₁(smoothTileField P (truncSinWeight α))(x₀, t)|` dominate `tileField P (truncSinWeight α)`
pointwise and have `L^1(ℝ)` norm at most `2 * C_con * wastedArea P`. -/
theorem slice_sup_bound {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (P : Packing L) :
    ∃ (M0 M1 : ℝ → ℝ),
      Integrable M0 volume ∧ Integrable M1 volume ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ M0 (x 1) ∧ 0 ≤ M1 (x 0) ∧
        tileField P (truncSinWeight α) x ≤ M0 (x 1) ∧
        tileField P (truncSinWeight α) x ≤ M1 (x 0)) ∧
      ∫ y : ℝ, M0 y ≤ 2 * C_con * wastedArea P ∧
      ∫ x : ℝ, M1 x ≤ 2 * C_con * wastedArea P := by
  let w := truncSinWeight α
  have hw := truncSinWeight_isC4 hα
  have hreg := smoothTileField_regularity P w
  have hg0 := tilt_gradient_bound hL P w hw 0
  have hg1 := tilt_gradient_bound hL P w hw 1
  let M0 : ℝ → ℝ := fun y => 2 * ∫ s : ℝ, |smoothTileField_d1 P w 0 (vec2 s y)|
  let M1 : ℝ → ℝ := fun x => 2 * ∫ t : ℝ, |smoothTileField_d1 P w 1 (vec2 x t)|
  have hd0_prod : Integrable (fun p : ℝ × ℝ => |smoothTileField_d1 P w 0 (vec2 p.1 p.2)|) (volume.prod volume) := by
    have hcomp : (fun x : Fin 2 → ℝ => |smoothTileField_d1 P w 0 x|) =
        (fun p : ℝ × ℝ => |smoothTileField_d1 P w 0 (vec2 p.1 p.2)|) ∘ fin2EquivProd := by
      funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]
    exact (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mp (hcomp ▸ hg0.2.1.abs)
  have hd1_prod : Integrable (fun p : ℝ × ℝ => |smoothTileField_d1 P w 1 (vec2 p.1 p.2)|) (volume.prod volume) := by
    have hcomp : (fun x : Fin 2 → ℝ => |smoothTileField_d1 P w 1 x|) =
        (fun p : ℝ × ℝ => |smoothTileField_d1 P w 1 (vec2 p.1 p.2)|) ∘ fin2EquivProd := by
      funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]
    exact (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mp (hcomp ▸ hg1.2.1.abs)
  have hqd_le : ∀ x : Fin 2 → ℝ, tileField P w x ≤ 4 * smoothTileField P w x := fun x => by
    rw [smoothTileField_eq_sum]
    by_cases hex : ∃ q ∈ P.squares, x ∈ q.openRegion
    · rcases hex with ⟨q, hq, hxq⟩
      have htf : tileField P w x = w q.angle := by
        unfold tileField
        rw [Finset.sum_eq_single q (fun q' hq' hne => Set.indicator_of_notMem
          (fun h => Set.disjoint_left.mp (P.pairwiseDisjoint hq' hq hne) h hxq) _) (fun h => absurd hq h),
          Set.indicator_of_mem hxq]
      rw [htf]
      have hw_nn : ∀ q' : UnitSquare, 0 ≤ w q'.angle := fun q' => le_min (sinTilt_bounds q'.angle).1 hα
      have hsingle : w q.angle * ∫ y in q.openRegion, mol2D (1 / 125) (x - y) ≤
          ∑ q' ∈ P.squares, w q'.angle * ∫ y in q'.openRegion, mol2D (1 / 125) (x - y) :=
        Finset.single_le_sum (f := fun q' : UnitSquare => w q'.angle * ∫ y in q'.openRegion, mol2D (1 / 125) (x - y))
          (fun q' _ => mul_nonneg (hw_nn q')
            (setIntegral_nonneg q'.openRegion_measurableSet fun _ _ => mol2D_nonneg (by norm_num) _)) hq
      have hqd := quarter_disk_lemma q (by norm_num : (0 : ℝ) < 1 / 125) (by norm_num) (q.openRegion_subset_closedRegion hxq)
      nlinarith only [hsingle, hqd, hw_nn q]
    · push Not at hex
      have htf : tileField P w x = 0 := Finset.sum_eq_zero fun q hq => Set.indicator_of_notMem (hex q hq) _
      rw [htf]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => mul_nonneg (le_min (sinTilt_bounds q.angle).1 hα)
        (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mol2D_nonneg (by norm_num) _))
  refine ⟨M0, M1, hd0_prod.integral_prod_right.const_mul 2, hd1_prod.integral_prod_left.const_mul 2, ?_, ?_, ?_⟩
  · intro x
    have h0_nn : 0 ≤ M0 (x 1) := mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
    have h1_nn : 0 ≤ M1 (x 0) := mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
    have hftc0 : |smoothTileField P w x| ≤ (1 / 2 : ℝ) * ∫ s, |smoothTileField_d1 P w 0 (vec2 s (x 1))| := by
      have h := ftc_1d_abs_le_half_L1 (f := fun s => smoothTileField P w (vec2 s (x 1)))
        (f' := fun s => smoothTileField_d1 P w 0 (vec2 s (x 1))) (by linarith : 0 < L + 2)
        (fun s => by
          refine hasDerivAt_shift_zero ?_
          have hfn : (fun h : ℝ => smoothTileField P w (vec2 (s + h) (x 1))) =
              fun h : ℝ => smoothTileField P w (vec2 s (x 1) + h • stdBasis2 0) := by
            funext h; congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn]; exact hg0.1 (vec2 s (x 1)))
        ((hreg.2.1 0).comp (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const))
        (fun s hs => hreg.2.2.2.1 _ fun hm => by have hm1 : |s| ≤ L + 1 := hm.1; linarith only [hs, hm1]) (x 0)
      rwa [vec2_eta] at h
    have hftc1 : |smoothTileField P w x| ≤ (1 / 2 : ℝ) * ∫ t, |smoothTileField_d1 P w 1 (vec2 (x 0) t)| := by
      have h := ftc_1d_abs_le_half_L1 (f := fun t => smoothTileField P w (vec2 (x 0) t))
        (f' := fun t => smoothTileField_d1 P w 1 (vec2 (x 0) t)) (by linarith : 0 < L + 2)
        (fun t => by
          refine hasDerivAt_shift_zero ?_
          have hfn : (fun h : ℝ => smoothTileField P w (vec2 (x 0) (t + h))) =
              fun h : ℝ => smoothTileField P w (vec2 (x 0) t + h • stdBasis2 1) := by
            funext h; congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
          rw [hfn]; exact hg1.1 (vec2 (x 0) t))
        ((hreg.2.1 1).comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_id))
        (fun t ht => hreg.2.2.2.1 _ fun hm => by have hm2 : |t| ≤ L + 1 := hm.2; linarith only [ht, hm2]) (x 1)
      rwa [vec2_eta] at h
    exact ⟨h0_nn, h1_nn, by dsimp only [M0]; linarith only [hqd_le x, le_abs_self (smoothTileField P w x), hftc0],
      by dsimp only [M1]; linarith only [hqd_le x, le_abs_self (smoothTileField P w x), hftc1]⟩
  · dsimp only [M0]; rw [integral_const_mul, ← integral_prod_symm _ hd0_prod, ← Measure.volume_eq_prod,
      ← fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => |smoothTileField_d1 P w 0 (vec2 p.1 p.2)|)]
    have heq : (∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w 0 (vec2 (fin2EquivProd x).1 (fin2EquivProd x).2)|) =
        ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w 0 x| :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
    rw [heq]
    have h0 : ∫ x, |smoothTileField_d1 P w 0 x| ≤ C_con * wastedArea P := by simpa [one_mul] using hg0.2.2
    linarith only [h0]
  · dsimp only [M1]; rw [integral_const_mul, ← integral_prod _ hd1_prod, ← Measure.volume_eq_prod,
      ← fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => |smoothTileField_d1 P w 1 (vec2 p.1 p.2)|)]
    have heq : (∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w 1 (vec2 (fin2EquivProd x).1 (fin2EquivProd x).2)|) =
        ∫ x : Fin 2 → ℝ, |smoothTileField_d1 P w 1 x| :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
    rw [heq]
    have h1 : ∫ x, |smoothTileField_d1 P w 1 x| ≤ C_con * wastedArea P := by simpa [one_mul] using hg1.2.2
    linarith only [h1]

/-! ## Section 3: Projection Surplus Inequality and Uniform Waste Floor -/

/-- 1-periodic piecewise-linear sawtooth potential `H(δ, t) ∈ [0, 1 - δ]`. -/
def sawtoothH (δ t : ℝ) : ℝ :=
  let f := Int.fract t
  if f ≤ 1 - δ then f else ((1 - δ) / δ) * (1 - f)

/-- Piecewise-constant derivative `h(δ, t) ∈ {1, -(1-δ)/δ}` of `sawtoothH δ`. -/
def sawtoothh (δ t : ℝ) : ℝ :=
  if Int.fract t < 1 - δ then 1 else -((1 - δ) / δ)

private theorem sawtoothH_props {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (∀ t, 0 ≤ sawtoothH δ t ∧ sawtoothH δ t ≤ 1 - δ) ∧
    (∀ t, sawtoothH δ (t + 1) = sawtoothH δ t) ∧
    sawtoothH δ 0 = 0 ∧
    (∀ k : ℕ, sawtoothH δ ((k : ℝ) - δ) = 1 - δ) ∧
    (∀ t, -((1 - δ) / δ) ≤ sawtoothh δ t ∧ sawtoothh δ t ≤ 1) ∧
    Measurable (sawtoothh δ) ∧
    Continuous (sawtoothH δ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; unfold sawtoothH; dsimp only
    have hf0 := Int.fract_nonneg t; have hf1 := Int.fract_lt_one t
    split_ifs with h
    · exact ⟨hf0, h⟩
    · refine ⟨mul_nonneg (div_nonneg (by linarith only [hδ1]) hδ0.le) (by linarith only [hf1]), ?_⟩
      have : 1 - Int.fract t ≤ δ := by linarith only [not_le.mp h]
      calc ((1 - δ) / δ) * (1 - Int.fract t) ≤ ((1 - δ) / δ) * δ :=
            mul_le_mul_of_nonneg_left this (div_nonneg (by linarith only [hδ1]) hδ0.le)
        _ = 1 - δ := div_mul_cancel₀ _ hδ0.ne'
  · intro t; unfold sawtoothH; rw [Int.fract_add_one]
  · unfold sawtoothH; simp [show (0 : ℝ) ≤ 1 - δ by linarith only [hδ1]]
  · intro k; unfold sawtoothH
    have hf : Int.fract ((k : ℝ) - δ) = 1 - δ := by
      have h1 : (k : ℝ) - δ = (1 - δ) + (((k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith only [hδ1], by linarith only [hδ0]⟩]
    simp [hf]
  · intro t; unfold sawtoothh; split_ifs
    · exact ⟨by have : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le; linarith only [this], le_rfl⟩
    · exact ⟨le_rfl, by have : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le; linarith only [this]⟩
  · unfold sawtoothh
    exact measurable_const.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
  · -- Continuity of `sawtoothH δ` via checking each interval `(n - δ, n + 1 + (1 - δ))`
    rw [continuous_iff_continuousAt]; intro t₀
    let n : ℤ := Int.floor t₀
    have hlocal : ∀ t : ℝ, (n : ℝ) - δ < t → t < (n : ℝ) + 1 + (1 - δ) →
        sawtoothH δ t =
          if t ≤ (n : ℝ) then ((1 - δ) / δ) * ((n : ℝ) - t)
          else if t ≤ (n : ℝ) + 1 then min (t - (n : ℝ)) (((1 - δ) / δ) * ((n : ℝ) + 1 - t))
          else t - ((n : ℝ) + 1) := by
      intro t ht1 ht2
      have hmin_eq : ∀ f : ℝ, (if f ≤ 1 - δ then f else ((1 - δ) / δ) * (1 - f)) =
          min f (((1 - δ) / δ) * (1 - f)) := fun f => by
        by_cases hf : f ≤ 1 - δ
        · simp only [hf, ↓reduceIte]; symm; rw [min_eq_left_iff, div_mul_eq_mul_div, le_div_iff₀ hδ0]
          nlinarith only [hf, hδ0]
        · push Not at hf; have hnot : ¬ (f ≤ 1 - δ) := not_le.mpr hf
          simp only [hnot, ↓reduceIte]; symm; rw [min_eq_right_iff, div_mul_eq_mul_div, div_le_iff₀ hδ0]
          nlinarith only [hf, hδ0]
      unfold sawtoothH; dsimp only
      by_cases h1 : t < (n : ℝ)
      · have hfl : Int.floor t = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht1, hδ1], by push_cast; linarith only [h1]⟩
        have hfr : Int.fract t = t - ((n : ℝ) - 1) := by unfold Int.fract; rw [hfl]; push_cast; ring
        have hgt : ¬ (Int.fract t ≤ 1 - δ) := by rw [hfr]; linarith only [ht1]
        have h1le : t ≤ (n : ℝ) := h1.le
        simp only [hgt, h1le, ↓reduceIte]; rw [hfr]; ring
      · push Not at h1
        by_cases h1eq : t = (n : ℝ)
        · subst h1eq
          have hfr : Int.fract (n : ℝ) = 0 := Int.fract_intCast n
          have h0le : (0 : ℝ) ≤ 1 - δ := by linarith only [hδ1]
          simp only [hfr, h0le, le_rfl, ↓reduceIte]; ring
        · have h1gt : (n : ℝ) < t := lt_of_le_of_ne h1 (Ne.symm h1eq)
          have h1nle : ¬ (t ≤ (n : ℝ)) := not_le.mpr h1gt
          by_cases h2 : t < (n : ℝ) + 1
          · have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨h1, h2⟩
            have hfr : Int.fract t = t - (n : ℝ) := by unfold Int.fract; rw [hfl]
            have h2le : t ≤ (n : ℝ) + 1 := h2.le
            rw [hmin_eq]; simp only [h1nle, h2le, ↓reduceIte, hfr]
            congr 2; ring
          · push Not at h2
            have hfl : Int.floor t = n + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [h2], by push_cast; linarith only [ht2, hδ0]⟩
            have hfr : Int.fract t = t - ((n : ℝ) + 1) := by unfold Int.fract; rw [hfl]; push_cast; ring
            have hle : Int.fract t ≤ 1 - δ := by rw [hfr]; linarith only [ht2]
            simp only [hle, h1nle, ↓reduceIte]
            by_cases h2eq : t = (n : ℝ) + 1
            · subst h2eq; simp only [le_rfl, ↓reduceIte, hfr]; simp
            · have h2nle : ¬ (t ≤ (n : ℝ) + 1) := not_le.mpr (lt_of_le_of_ne h2 (Ne.symm h2eq))
              simp only [h2nle, ↓reduceIte, hfr]
    have hpiece_cont : Continuous (fun t : ℝ =>
        if t ≤ (n : ℝ) then ((1 - δ) / δ) * ((n : ℝ) - t)
        else if t ≤ (n : ℝ) + 1 then min (t - (n : ℝ)) (((1 - δ) / δ) * ((n : ℝ) + 1 - t))
        else t - ((n : ℝ) + 1)) := by
      have hc_mid : Continuous (fun t : ℝ => min (t - (n : ℝ)) (((1 - δ) / δ) * ((n : ℝ) + 1 - t))) :=
        (continuous_id.sub continuous_const).min (continuous_const.mul (continuous_const.sub continuous_id))
      have hc2 : Continuous (fun t : ℝ =>
          if t ≤ (n : ℝ) + 1 then min (t - (n : ℝ)) (((1 - δ) / δ) * ((n : ℝ) + 1 - t))
          else t - ((n : ℝ) + 1)) :=
        Continuous.if_le hc_mid (continuous_id.sub continuous_const) continuous_id continuous_const
          (fun t ht => by rw [ht]; simp)
      exact Continuous.if_le (continuous_const.mul (continuous_const.sub continuous_id)) hc2
        continuous_id continuous_const (fun t ht => by
          rw [ht]; simp only [sub_self, mul_zero, le_add_iff_nonneg_right, zero_le_one, ↓reduceIte]
          symm; exact min_eq_left (mul_nonneg (div_nonneg (by linarith only [hδ1]) hδ0.le) (by norm_num)))
    have hnhds : Set.Ioo ((n : ℝ) - δ) ((n : ℝ) + 1 + (1 - δ)) ∈ 𝓝 t₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [Int.floor_le t₀, hδ0], by linarith [Int.lt_floor_add_one t₀, hδ1]⟩
    exact hpiece_cont.continuousAt.congr (Filter.eventuallyEq_of_mem hnhds fun t ht => (hlocal t ht.1 ht.2).symm)

/-- 1D piecewise integration by parts against the sawtooth derivative `sawtoothh δ`. -/
private theorem sawtooth_ibp_1d {δ a b : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hab : a ≤ b)
    {g g' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    ∫ t in a..b, g t * sawtoothh δ t =
      g b * sawtoothH δ b - g a * sawtoothH δ a - ∫ t in a..b, g' t * sawtoothH δ t := by
  have hsp := sawtoothH_props hδ0 hδ1
  have hg_c : Continuous g := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have h_int_h : ∀ u v : ℝ, IntervalIntegrable (fun t => g t * sawtoothh δ t) volume u v := fun u v => by
    have hbd : ∀ t ∈ Set.uIcc u v, ‖g t * sawtoothh δ t‖ ≤
        (sSup (Set.image (fun s => |g s|) (Set.uIcc u v))) * ((1 - δ) / δ + 1) := fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |g t| ≤ sSup (Set.image (fun s => |g s|) (Set.uIcc u v)) :=
        le_csSup (isCompact_uIcc.image hg_c.abs).bddAbove ⟨t, ht, rfl⟩
      have h2 : |sawtoothh δ t| ≤ (1 - δ) / δ + 1 := by
        rcases hsp.2.2.2.2.1 t with ⟨hl, hu⟩; rw [abs_le]
        have hp : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le
        exact ⟨by linarith only [hl], by linarith only [hu, hp]⟩
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg (g t)).trans h1)
    exact intervalIntegrable_iff.mpr (IntegrableOn.of_bound
      (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      (hg_c.measurable.mul hsp.2.2.2.2.2.1).aestronglyMeasurable
      ((sSup (Set.image (fun s => |g s|) (Set.uIcc u v))) * ((1 - δ) / δ + 1))
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht => hbd t (Set.uIoc_subset_uIcc ht))))
  -- Case of a single unit interval `[n, n+1]`
  have hunit : ∀ (n : ℤ) (u v : ℝ), (n : ℝ) ≤ u → u ≤ v → v ≤ (n : ℝ) + 1 →
      ∫ t in u..v, g t * sawtoothh δ t =
        g v * sawtoothH δ v - g u * sawtoothH δ u - ∫ t in u..v, g' t * sawtoothH δ t := by
    intro n u v hnu huv hvn
    have hleft : ∀ p q : ℝ, (n : ℝ) ≤ p → p ≤ q → q ≤ (n : ℝ) + (1 - δ) →
        ∫ t in p..q, g t * sawtoothh δ t =
          g q * sawtoothH δ q - g p * sawtoothH δ p - ∫ t in p..q, g' t * sawtoothH δ t := by
      intro p q hnp hpq hq
      have hH_eq : ∀ t ∈ Set.Icc p q, sawtoothH δ t = t - (n : ℝ) := fun t ht => by
        have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨by linarith only [hnp, ht.1], by linarith only [hq, ht.2, hδ0]⟩
        unfold sawtoothH Int.fract; dsimp only; rw [hfl]
        have hle : t - (n : ℝ) ≤ 1 - δ := by linarith only [hq, ht.2]
        simp only [hle, ↓reduceIte]
      have hh_ae : ∀ t ∈ Set.Ioo p q, sawtoothh δ t = 1 := fun t ht => by
        have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨by linarith only [hnp, ht.1], by linarith only [hq, ht.2, hδ0]⟩
        unfold sawtoothh Int.fract; rw [hfl]
        have hlt : t - (n : ℝ) < 1 - δ := by linarith only [hq, ht.2]
        simp only [hlt, ↓reduceIte]
      have hI1 : ∫ t in p..q, g t * sawtoothh δ t = ∫ t in p..q, g t := by
        have hioo : volume.restrict (Set.Ioc p q) = volume.restrict (Set.Ioo p q) :=
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq, hioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hh_ae t ht, mul_one]
      have hI2 : ∫ t in p..q, g' t * sawtoothH δ t = ∫ t in p..q, g' t * (t - (n : ℝ)) :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hpq] at ht; rw [hH_eq t ht]
      have hF : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun s => g s * (s - (n : ℝ))) (g' t * (t - (n : ℝ)) + g t) t := fun t _ => by
        have h := (hderiv t).mul ((hasDerivAt_id' t).sub_const (n : ℝ))
        exact h.congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((hg'.mul (continuous_id.sub continuous_const)).add hg_c).intervalIntegrable (μ := volume) p q)
      have hadd := intervalIntegral.integral_add
        (f := fun y => g' y * (y - (n : ℝ))) (g := g)
        ((hg'.mul (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) p q)
        (hg_c.intervalIntegrable (μ := volume) p q)
      rw [hadd] at hftc
      rw [hI1, hI2, hH_eq q ⟨hpq, le_rfl⟩, hH_eq p ⟨le_rfl, hpq⟩]; linarith only [hftc]
    have hright : ∀ p q : ℝ, (n : ℝ) + (1 - δ) ≤ p → p ≤ q → q ≤ (n : ℝ) + 1 →
        ∫ t in p..q, g t * sawtoothh δ t =
          g q * sawtoothH δ q - g p * sawtoothH δ p - ∫ t in p..q, g' t * sawtoothH δ t := by
      intro p q hnp hpq hq
      have hH_eq : ∀ t ∈ Set.Icc p q, sawtoothH δ t = ((1 - δ) / δ) * ((n : ℝ) + 1 - t) := fun t ht => by
        by_cases ht1 : t = (n : ℝ) + 1
        · subst ht1; unfold sawtoothH
          have hf : Int.fract ((n : ℝ) + 1) = 0 := by rw [Int.fract_add_one, Int.fract_intCast]
          simp [hf, show (0 : ℝ) ≤ 1 - δ by linarith only [hδ1]]
        · have hlt : t < (n : ℝ) + 1 := lt_of_le_of_ne (ht.2.trans hq) ht1
          have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨by linarith only [hnp, ht.1, hδ1], hlt⟩
          unfold sawtoothH Int.fract; dsimp only; rw [hfl]
          by_cases hbd : t - (n : ℝ) ≤ 1 - δ
          · simp only [hbd, ↓reduceIte]
            have heq : t - (n : ℝ) = 1 - δ := le_antisymm hbd (by linarith only [hnp, ht.1])
            have h1 : (n : ℝ) + 1 - t = δ := by linarith only [heq]
            rw [heq, h1, div_mul_cancel₀ _ hδ0.ne']
          · simp only [hbd, ↓reduceIte]; ring
      have hh_ae : ∀ t ∈ Set.Ioo p q, sawtoothh δ t = -((1 - δ) / δ) := fun t ht => by
        have hfl : Int.floor t = n := Int.floor_eq_iff.mpr ⟨by linarith only [hnp, ht.1, hδ1], by linarith only [hq, ht.2]⟩
        unfold sawtoothh Int.fract; rw [hfl]
        have hnot : ¬ (t - (n : ℝ) < 1 - δ) := by linarith only [hnp, ht.1]
        simp only [hnot, ↓reduceIte]
      have hI1 : ∫ t in p..q, g t * sawtoothh δ t = ∫ t in p..q, g t * (-((1 - δ) / δ)) := by
        have hioo : volume.restrict (Set.Ioc p q) = volume.restrict (Set.Ioo p q) :=
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm
        rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq, hioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hh_ae t ht]
      have hI2 : ∫ t in p..q, g' t * sawtoothH δ t = ∫ t in p..q, g' t * (((1 - δ) / δ) * ((n : ℝ) + 1 - t)) :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hpq] at ht; rw [hH_eq t ht]
      have hF : ∀ t ∈ Set.uIcc p q,
          HasDerivAt (fun s => g s * (((1 - δ) / δ) * ((n : ℝ) + 1 - s)))
            (g' t * (((1 - δ) / δ) * ((n : ℝ) + 1 - t)) + g t * (-((1 - δ) / δ))) t := fun t _ => by
        have hd2 : HasDerivAt (fun s => ((1 - δ) / δ) * ((n : ℝ) + 1 - s)) (-((1 - δ) / δ)) t := by
          have h := ((hasDerivAt_const t ((n : ℝ) + 1)).sub (hasDerivAt_id' t)).const_mul ((1 - δ) / δ)
          exact h.congr_deriv (by ring)
        exact (hderiv t).mul hd2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((hg'.mul (continuous_const.mul (continuous_const.sub continuous_id))).add
          (hg_c.mul continuous_const)).intervalIntegrable p q)
      have hadd := intervalIntegral.integral_add
        (f := fun y => g' y * (((1 - δ) / δ) * ((n : ℝ) + 1 - y)))
        (g := fun y => g y * (-((1 - δ) / δ)))
        ((hg'.mul (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable (μ := volume) p q)
        ((hg_c.mul continuous_const).intervalIntegrable (μ := volume) p q)
      rw [hadd] at hftc
      rw [hI1, hI2, hH_eq q ⟨hpq, le_rfl⟩, hH_eq p ⟨le_rfl, hpq⟩]; linarith only [hftc]
    let m : ℝ := (n : ℝ) + (1 - δ)
    by_cases h1 : v ≤ m
    · exact hleft u v hnu huv h1
    · by_cases h2 : m ≤ u
      · exact hright u v h2 huv hvn
      · push Not at h1 h2
        have ha1 := intervalIntegral.integral_add_adjacent_intervals (h_int_h u m) (h_int_h m v)
        have ha2 := intervalIntegral.integral_add_adjacent_intervals
          ((hg'.mul hsp.2.2.2.2.2.2).intervalIntegrable (μ := volume) u m)
          ((hg'.mul hsp.2.2.2.2.2.2).intervalIntegrable (μ := volume) m v)
        simp only [Pi.mul_apply] at ha2
        have hL := hleft u m hnu h2.le le_rfl
        have hR := hright m v le_rfl h1.le hvn
        linarith only [ha1, ha2, hL, hR]
  -- Induction on the number of integer steps `N = (Int.ceil b - Int.floor a).toNat`
  have hind : ∀ (N : ℕ) (n0 : ℤ) (u v : ℝ), (n0 : ℝ) ≤ u → u ≤ v → v ≤ (n0 : ℝ) + (N : ℝ) →
      ∫ t in u..v, g t * sawtoothh δ t =
        g v * sawtoothH δ v - g u * sawtoothH δ u - ∫ t in u..v, g' t * sawtoothH δ t := by
    intro N; induction N with
    | zero =>
      intro n0 u v h1 h2 h3
      have heq : u = v := by simp only [Nat.cast_zero, add_zero] at h3; linarith only [h1, h2, h3]
      subst heq; simp
    | succ N ih =>
      intro n0 u v h1 h2 h3
      by_cases hv : v ≤ (n0 : ℝ) + 1
      · exact hunit n0 u v h1 h2 hv
      · push Not at hv
        by_cases hu : (n0 : ℝ) + 1 ≤ u
        · exact ih (n0 + 1) u v (by push_cast; linarith only [hu]) h2 (by push_cast at h3 ⊢; linarith only [h3])
        · push Not at hu
          have ha1 := intervalIntegral.integral_add_adjacent_intervals (h_int_h u ((n0 : ℝ) + 1)) (h_int_h ((n0 : ℝ) + 1) v)
          have ha2 := intervalIntegral.integral_add_adjacent_intervals
            ((hg'.mul hsp.2.2.2.2.2.2).intervalIntegrable (μ := volume) u ((n0 : ℝ) + 1))
            ((hg'.mul hsp.2.2.2.2.2.2).intervalIntegrable (μ := volume) ((n0 : ℝ) + 1) v)
          simp only [Pi.mul_apply] at ha2
          have hL := hunit n0 u ((n0 : ℝ) + 1) h1 hu.le le_rfl
          have hR := ih (n0 + 1) ((n0 : ℝ) + 1) v (by push_cast; rfl) hv.le (by push_cast at h3 ⊢; linarith only [h3])
          linarith only [ha1, ha2, hL, hR]
  let n0 : ℤ := Int.floor a
  let N : ℕ := (Int.ceil b - n0).toNat
  have hN_ge : b ≤ (n0 : ℝ) + (N : ℝ) := by
    have h1 : (n0 : ℝ) ≤ (Int.ceil b : ℝ) := by
      have : (n0 : ℝ) ≤ a := Int.floor_le a
      have : b ≤ (Int.ceil b : ℝ) := Int.le_ceil b
      linarith only [hab, ‹(n0 : ℝ) ≤ a›, ‹b ≤ (Int.ceil b : ℝ)›]
    have h2 : 0 ≤ Int.ceil b - n0 := by
      have : n0 ≤ Int.ceil b := by exact_mod_cast h1
      omega
    have hN_int : (N : ℤ) = Int.ceil b - n0 := Int.toNat_of_nonneg h2
    have h3 : (N : ℝ) = (Int.ceil b : ℝ) - (n0 : ℝ) := by exact_mod_cast hN_int
    linarith only [h3, Int.le_ceil b]
  exact hind N n0 a b (Int.floor_le a) hab hN_ge

/-- Linear ramp `etaLin t = min (max (t - 1) 0) 1`. -/
def etaLin (t : ℝ) : ℝ := min (max (t - 1) 0) 1

theorem etaLin_props (t : ℝ) :
    0 ≤ etaLin t ∧ etaLin t ≤ 1 ∧ (t ≤ 1 → etaLin t = 0) ∧ (2 ≤ t → etaLin t = 1) := by
  unfold etaLin
  refine ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _, fun h => ?_, fun h => ?_⟩
  · rw [max_eq_right (by linarith only [h]), min_eq_left zero_le_one]
  · rw [max_eq_left (by linarith only [h]), min_eq_right (by linarith only [h])]

theorem abs_etaLin_sub_le (x y : ℝ) : |etaLin x - etaLin y| ≤ |x - y| := by
  unfold etaLin
  have h1 : |min (max (x - 1) 0) 1 - min (max (y - 1) 0) 1| ≤ |max (x - 1) 0 - max (y - 1) 0| := by
    set a := max (x - 1) 0; set b := max (y - 1) 0
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_le]
      exact ⟨by linarith [neg_le_abs (a - b)], by linarith [le_abs_self (a - b), abs_nonneg (a - b)]⟩
    · rw [min_eq_right ha, min_eq_left hb, abs_le]
      exact ⟨by linarith [neg_le_abs (a - b), abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |max (x - 1) 0 - max (y - 1) 0| ≤ |(x - 1) - (y - 1)| := by
    rcases le_total (x - 1) 0 with hx | hx <;> rcases le_total (y - 1) 0 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      exact ⟨by linarith [neg_le_abs ((x - 1) - (y - 1))], by linarith [le_abs_self ((x - 1) - (y - 1)), abs_nonneg ((x - 1) - (y - 1))]⟩
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      exact ⟨by linarith [neg_le_abs ((x - 1) - (y - 1)), abs_nonneg ((x - 1) - (y - 1))], by linarith [le_abs_self ((x - 1) - (y - 1))]⟩
    · rw [max_eq_left hx, max_eq_left hy]
  calc |min (max (x - 1) 0) 1 - min (max (y - 1) 0) 1|
      ≤ |max (x - 1) 0 - max (y - 1) 0| := h1
    _ ≤ |(x - 1) - (y - 1)| := h2
    _ = |x - y| := by ring_nf

/-- Explicit projection-surplus constant `C_AS := 4 * C_con`. -/
def C_AS : ℝ := 4 * C_con

theorem C_AS_pos : 0 < C_AS := by unfold C_AS; have := C_con_pos; positivity

/-- **Raw 2D Projection Surplus Inequality (`projection_surplus_raw`)**: for every `k ≥ 2`,
`δ ∈ (0, 1/2]`, `τ ∈ (0, 1/20]`, and packing `P : Packing (k - δ)` with `L = k - δ`, `D = wastedArea P`:
`L ≤ 2 * D + C_AS * (D / τ) + (1 / δ) * ∑_{q ∈ P, unsignedTilt q.angle ≤ 2 τ} (unsignedTilt q.angle)^2`. -/
theorem projection_surplus_raw {k : ℕ} (hk : 2 ≤ k) {δ τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 20)
    (P : Packing ((k : ℝ) - δ)) :
    let L := (k : ℝ) - δ
    let D := wastedArea P
    L ≤ 2 * D + C_AS * (D / τ) +
      (1 / δ) * ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ),
        (unsignedTilt q.angle) ^ 2 := by
  intro L D
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hsp := sawtoothH_props hδ0 hδ1
  let w : ℝ → ℝ := fun α => etaLin (unsignedTilt α / τ)
  have hw : IsC4TiltWeight w (1 / τ) :=
    { hL_nn := div_nonneg zero_le_one hτ0.le
      hZero := by
        dsimp only [w]; rw [show unsignedTilt 0 = 0 by unfold unsignedTilt sinTilt; simp, zero_div]
        exact (etaLin_props 0).2.2.1 zero_le_one
      hLip := fun α β => by
        dsimp only [w]
        calc |etaLin (unsignedTilt α / τ) - etaLin (unsignedTilt β / τ)|
            ≤ |unsignedTilt α / τ - unsignedTilt β / τ| := abs_etaLin_sub_le _ _
          _ = (1 / τ) * |unsignedTilt α - unsignedTilt β| := by
              rw [← sub_div, abs_div, abs_of_pos hτ0]; ring
          _ ≤ (1 / τ) * angleDistC4 α β := mul_le_mul_of_nonneg_left (abs_unsignedTilt_sub_le α β) (by positivity) }
  have hreg := smoothTileField_regularity P w
  have hg0 := tilt_gradient_bound hL_pos P w hw 0
  have hg1 := tilt_gradient_bound hL_pos P w hw 1
  let G : (Fin 2 → ℝ) → ℝ := fun x => 1 - smoothTileField P w x
  let d0G : (Fin 2 → ℝ) → ℝ := fun x => -smoothTileField_d1 P w 0 x
  let d1G : (Fin 2 → ℝ) → ℝ := fun x => -smoothTileField_d1 P w 1 x
  have hG_range : ∀ x, 0 ≤ G x ∧ G x ≤ 1 := fun x => by
    have hs_nn : 0 ≤ smoothTileField P w x := by
      rw [smoothTileField_eq_sum]
      exact Finset.sum_nonneg fun q _ => mul_nonneg (etaLin_props _).1
        (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mol2D_nonneg (by norm_num) _)
    have hs_le1 : smoothTileField P w x ≤ 1 := by
      rw [smoothTileField_eq_sum]
      have hmol_int : Integrable (fun y : Fin 2 → ℝ => mol2D (1 / 125) (x - y)) volume := by
        have h1 : Integrable (mol2D (1 / 125)) volume :=
          (mol2D_continuous (1 / 125)).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
            (isCompact_univ_pi fun _ => isCompact_Icc (a := -(1 / 125 : ℝ)) (b := 1 / 125)) fun u hu => by
              by_contra hnot; apply hu
              simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, not_forall, not_and_or, not_le] at hnot
              rcases hnot with ⟨i, h | h⟩
              · fin_cases i
                · have h0 : u 0 < -(1 / 125 : ℝ) := h
                  exact mol2D_zero_of_normSq_ge (by norm_num) (by nlinarith only [h0, sq_nonneg (u 1)])
                · have h1 : u 1 < -(1 / 125 : ℝ) := h
                  exact mol2D_zero_of_normSq_ge (by norm_num) (by nlinarith only [h1, sq_nonneg (u 0)])
              · fin_cases i
                · have h0 : (1 / 125 : ℝ) < u 0 := h
                  exact mol2D_zero_of_normSq_ge (by norm_num) (by nlinarith only [h0, sq_nonneg (u 1)])
                · have h1 : (1 / 125 : ℝ) < u 1 := h
                  exact mol2D_zero_of_normSq_ge (by norm_num) (by nlinarith only [h1, sq_nonneg (u 0)]))
        exact h1.comp_sub_left x
      calc ∑ q ∈ P.squares, w q.angle * ∫ y in q.openRegion, mol2D (1 / 125) (x - y)
          ≤ ∑ q ∈ P.squares, 1 * ∫ y in q.openRegion, mol2D (1 / 125) (x - y) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (etaLin_props _).2.1
              (setIntegral_nonneg q.openRegion_measurableSet fun _ _ => mol2D_nonneg (by norm_num) _)
        _ = ∫ y in ⋃ q ∈ P.squares, q.openRegion, mol2D (1 / 125) (x - y) := by
            simp_rw [one_mul]; rw [← integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet)
              P.pairwiseDisjoint (fun q _ => hmol_int.integrableOn)]
        _ ≤ ∫ y, mol2D (1 / 125) (x - y) := setIntegral_le_integral hmol_int (Eventually.of_forall fun _ => mol2D_nonneg (by norm_num) _)
        _ = 1 := by rw [integral_sub_left_eq_self (mol2D (1 / 125)) volume x, integral_mol2D (by norm_num)]
    dsimp only [G]; exact ⟨by linarith only [hs_le1], by linarith only [hs_nn]⟩
  have hG_c : Continuous G := continuous_const.sub hreg.1
  have hd0G_c : Continuous d0G := (hreg.2.1 0).neg
  have hd1G_c : Continuous d1G := (hreg.2.1 1).neg
  have hG_d0 : ∀ x, HasDerivAt (fun s : ℝ => G (x + s • stdBasis2 0)) (d0G x) (0 : ℝ) := fun x =>
    (hg0.1 x).const_sub 1
  have hG_d1 : ∀ x, HasDerivAt (fun s : ℝ => G (x + s • stdBasis2 1)) (d1G x) (0 : ℝ) := fun x =>
    (hg1.1 x).const_sub 1
  -- Evaluates `I := ∫ x in box0L L, G x * sawtoothh δ (x 0)` in two ways
  let I : ℝ := ∫ x in box0L L, G x * sawtoothh δ (x 0)
  have hI_int : IntegrableOn (fun x : Fin 2 → ℝ => G x * sawtoothh δ (x 0)) (box0L L) volume := by
    refine IntegrableOn.of_bound (by rw [volume_box0L hL_pos.le]; exact ENNReal.ofReal_lt_top)
      (hG_c.measurable.mul (hsp.2.2.2.2.2.1.comp (measurable_pi_apply 0))).aestronglyMeasurable
      ((1 - δ) / δ + 1) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_range x).1]
    have h2 : |sawtoothh δ (x 0)| ≤ (1 - δ) / δ + 1 := by
      rcases hsp.2.2.2.2.1 (x 0) with ⟨hl, hu⟩; rw [abs_le]
      have hp : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le
      exact ⟨by linarith only [hl], by linarith only [hu, hp]⟩
    exact (mul_le_mul (hG_range x).2 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- 1. Lower bound via centered 1D sawtooth IBP in `x 0` across disjoint `(-2, 0), (0, L), (L, L+2)`
  have hI_low : (1 - δ) * L - (1 / 2 : ℝ) * (1 - δ) * ∫ x, |d0G x| ≤ I := by
    have hbox_eq : I = ∫ y in Set.Icc (0 : ℝ) L, ∫ x0 in (0 : ℝ)..L, G (vec2 x0 y) * sawtoothh δ x0 := by
      have hpre : fin2EquivProd ⁻¹' (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) = box0L L := by
        ext x; change (0 ≤ x 0 ∧ x 0 ≤ L) ∧ (0 ≤ x 1 ∧ x 1 ≤ L) ↔ 0 ≤ x 0 ∧ x 0 ≤ L ∧ 0 ≤ x 1 ∧ x 1 ≤ L; tauto
      have hcomp : (fun x : Fin 2 → ℝ => G x * sawtoothh δ (x 0)) =
          (fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1) ∘ fin2EquivProd := by
        funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]; rfl
      have hint_p : IntegrableOn (fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1)
          (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 := (fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding
          (s := Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) (f := fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1)).mp
        rw [hpre] at h1; exact h1 (hcomp ▸ hI_int)
      have hch : I = ∫ p in Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L, G (vec2 p.1 p.2) * sawtoothh δ p.1 := by
        dsimp only [I]
        rw [← hpre, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb
          fin2EquivProd.measurableEmbedding (fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1)
          (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L)]
        refine setIntegral_congr_fun (fin2EquivProd.measurable (measurableSet_Icc.prod measurableSet_Icc)) fun x _ => ?_
        rw [vec2_fin2EquivProd]; rfl
      rw [hch, Measure.volume_eq_prod, setIntegral_prod_symm_real hint_p]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      have hioc : volume.restrict (Set.Icc (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
      rw [hioc, ← intervalIntegral.integral_of_le hL_pos.le]
    have hd0_prod : Integrable (fun p : ℝ × ℝ => |d0G (vec2 p.1 p.2)|) (volume.prod volume) := by
      have hcomp : (fun x : Fin 2 → ℝ => |d0G x|) = (fun p : ℝ × ℝ => |d0G (vec2 p.1 p.2)|) ∘ fin2EquivProd := by
        funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]
      exact (fin2EquivProd_measurePreserving.integrable_comp_emb fin2EquivProd.measurableEmbedding).mp (hcomp ▸ hg0.2.1.neg.abs)
    have hslice : ∀ y ∈ Set.Icc (0 : ℝ) L,
        (1 - δ) - (1 / 2 : ℝ) * (1 - δ) * ∫ s : ℝ, |d0G (vec2 s y)| ≤
          ∫ x0 in (0 : ℝ)..L, G (vec2 x0 y) * sawtoothh δ x0 := by
      intro y _
      have hd_line : ∀ s, HasDerivAt (fun t => G (vec2 t y)) (d0G (vec2 s y)) s := fun s => by
        refine hasDerivAt_shift_zero ?_
        have hfn : (fun h : ℝ => G (vec2 (s + h) y)) = fun h : ℝ => G (vec2 s y + h • stdBasis2 0) := by
          funext h; congr 1; ext i; fin_cases i <;> simp [vec2, stdBasis2]
        rw [hfn]; exact hG_d0 (vec2 s y)
      have hc_line : Continuous (fun s => d0G (vec2 s y)) :=
        hd0G_c.comp (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
      have hint_l : Integrable (fun s => |d0G (vec2 s y)|) volume :=
        hc_line.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(L + 1)) (b := L + 1)) fun s hs => by
            by_contra hnot; apply hs
            have : d0G (vec2 s y) = 0 := by
              dsimp only [d0G]; rw [hreg.2.2.2.2 0 _ fun hm => hnot (abs_le.mp hm.1), neg_zero]
            dsimp only; rw [this, abs_zero])
      have hibp := sawtooth_ibp_1d hδ0 hδ1 hL_pos.le hd_line hc_line
      rw [hibp, hsp.2.2.1, hsp.2.2.2.1 k, mul_zero, sub_zero]
      have hG_hi : G (vec2 (L + 2) y) = 1 := by
        dsimp only [G]; rw [hreg.2.2.2.1 _ fun hm => by
          have hm1 : |L + 2| ≤ L + 1 := hm.1
          have := abs_le.mp hm1; linarith only [this.2, hL_pos], sub_zero]
      have hG_lo : G (vec2 (-(L + 2)) y) = 1 := by
        dsimp only [G]; rw [hreg.2.2.2.1 _ fun hm => by
          have hm1 : |-(L + 2)| ≤ L + 1 := hm.1
          rw [abs_neg] at hm1; have := abs_le.mp hm1; linarith only [this.2, hL_pos], sub_zero]
      have hftc_0L : G (vec2 L y) - G (vec2 0 y) = ∫ s in (0 : ℝ)..L, d0G (vec2 s y) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_line s) (hc_line.intervalIntegrable 0 L)).symm
      have hbd_R : 1 - G (vec2 L y) ≤ ∫ s in Set.Ioc L (L + 2), |d0G (vec2 s y)| := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_line s) (hc_line.intervalIntegrable L (L + 2))
        rw [hG_hi] at hftc
        calc 1 - G (vec2 L y) = ∫ s in L..(L + 2), d0G (vec2 s y) := hftc.symm
          _ ≤ |∫ s in Set.Ioc L (L + 2), d0G (vec2 s y)| := by rw [intervalIntegral.integral_of_le (by linarith)]; exact le_abs_self _
          _ ≤ ∫ s in Set.Ioc L (L + 2), |d0G (vec2 s y)| := abs_integral_le_integral_abs
      have hbd_L : 1 - G (vec2 0 y) ≤ ∫ s in Set.Ioc (-(L + 2)) 0, |d0G (vec2 s y)| := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_line s) (hc_line.intervalIntegrable (-(L + 2)) 0)
        rw [hG_lo] at hftc
        calc 1 - G (vec2 0 y) = -(∫ s in (-(L + 2))..0, d0G (vec2 s y)) := by linarith only [hftc]
          _ ≤ |∫ s in Set.Ioc (-(L + 2)) 0, d0G (vec2 s y)| := by rw [intervalIntegral.integral_of_le (by linarith)]; exact neg_le_abs _
          _ ≤ ∫ s in Set.Ioc (-(L + 2)) 0, |d0G (vec2 s y)| := abs_integral_le_integral_abs
      have hbd_M : ∫ s in (0 : ℝ)..L, d0G (vec2 s y) * (sawtoothH δ s - (1 - δ) / 2) ≤
          ((1 - δ) / 2) * ∫ s in Set.Ioc (0 : ℝ) L, |d0G (vec2 s y)| := by
        rw [intervalIntegral.integral_of_le hL_pos.le, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hc_line.mul (hsp.2.2.2.2.2.2.sub continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Set.Ioc_subset_Icc_self) (hint_l.const_mul _).integrableOn measurableSet_Ioc fun s _ => ?_
        have hH := hsp.1 s
        have hHc : |sawtoothH δ s - (1 - δ) / 2| ≤ (1 - δ) / 2 := abs_le.mpr ⟨by linarith only [hH.1], by linarith only [hH.2]⟩
        calc d0G (vec2 s y) * (sawtoothH δ s - (1 - δ) / 2)
            ≤ |d0G (vec2 s y) * (sawtoothH δ s - (1 - δ) / 2)| := le_abs_self _
          _ = |d0G (vec2 s y)| * |sawtoothH δ s - (1 - δ) / 2| := abs_mul _ _
          _ ≤ |d0G (vec2 s y)| * ((1 - δ) / 2) := mul_le_mul_of_nonneg_left hHc (abs_nonneg _)
          _ = ((1 - δ) / 2) * |d0G (vec2 s y)| := mul_comm _ _
      have hcenter_sub : (∫ s in (0 : ℝ)..L, d0G (vec2 s y) * (sawtoothH δ s - (1 - δ) / 2)) =
          (∫ s in (0 : ℝ)..L, d0G (vec2 s y) * sawtoothH δ s) - ((1 - δ) / 2) * (G (vec2 L y) - G (vec2 0 y)) := by
        have hpt : ∀ s, d0G (vec2 s y) * (sawtoothH δ s - (1 - δ) / 2) =
            d0G (vec2 s y) * sawtoothH δ s - ((1 - δ) / 2) * d0G (vec2 s y) := fun s => by ring
        simp_rw [hpt]
        have hi1 : IntervalIntegrable (fun s => d0G (vec2 s y) * sawtoothH δ s) volume 0 L :=
          (hc_line.mul hsp.2.2.2.2.2.2).intervalIntegrable 0 L
        have hi2 : IntervalIntegrable (fun s => ((1 - δ) / 2) * d0G (vec2 s y)) volume 0 L :=
          (continuous_const.mul hc_line).intervalIntegrable 0 L
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, ← hftc_0L]
      have hsum_disj : (∫ s in Set.Ioc (-(L + 2)) 0, |d0G (vec2 s y)|) +
          (∫ s in Set.Ioc (0 : ℝ) L, |d0G (vec2 s y)|) +
          (∫ s in Set.Ioc L (L + 2), |d0G (vec2 s y)|) ≤ ∫ s : ℝ, |d0G (vec2 s y)| := by
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_l.integrableOn hint_l.integrableOn,
          Set.Ioc_union_Ioc_eq_Ioc (by linarith only [hL_pos]) hL_pos.le,
          ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_l.integrableOn hint_l.integrableOn,
          Set.Ioc_union_Ioc_eq_Ioc (by linarith only [hL_pos]) (by linarith only [hL_pos])]
        exact setIntegral_le_integral hint_l (Eventually.of_forall fun _ => abs_nonneg _)
      nlinarith only [hbd_R, hbd_L, hbd_M, hcenter_sub, hsum_disj, hδ1]
    rw [hbox_eq]
    have hint_rhs : IntegrableOn (fun y => ∫ x0 in (0 : ℝ)..L, G (vec2 x0 y) * sawtoothh δ x0) (Set.Icc (0 : ℝ) L) volume := by
      have hpre : fin2EquivProd ⁻¹' (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) = box0L L := by
        ext x; change (0 ≤ x 0 ∧ x 0 ≤ L) ∧ (0 ≤ x 1 ∧ x 1 ≤ L) ↔ 0 ≤ x 0 ∧ x 0 ≤ L ∧ 0 ≤ x 1 ∧ x 1 ≤ L; tauto
      have hcomp : (fun x : Fin 2 → ℝ => G x * sawtoothh δ (x 0)) =
          (fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1) ∘ fin2EquivProd := by
        funext x; simp only [Function.comp_apply, vec2_fin2EquivProd]; rfl
      have hint_p : IntegrableOn (fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1)
          (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 := (fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding
          (s := Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) (f := fun p : ℝ × ℝ => G (vec2 p.1 p.2) * sawtoothh δ p.1)).mp
        rw [hpre] at h1; exact h1 (hcomp ▸ hI_int)
      rw [IntegrableOn, ← Measure.prod_restrict] at hint_p
      have h1 : IntegrableOn (fun y => ∫ x0 in Set.Icc (0 : ℝ) L, G (vec2 x0 y) * sawtoothh δ x0) (Set.Icc (0 : ℝ) L) volume :=
        hint_p.integral_prod_right
      refine h1.congr_fun (fun y _ => ?_) measurableSet_Icc
      have hioc : volume.restrict (Set.Icc (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
      dsimp only; rw [hioc, ← intervalIntegral.integral_of_le hL_pos.le]
    have hint_lhs : IntegrableOn (fun y => (1 - δ) - (1 / 2 : ℝ) * (1 - δ) * ∫ s : ℝ, |d0G (vec2 s y)|) (Set.Icc (0 : ℝ) L) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).sub
        (hd0_prod.integral_prod_right.const_mul _).integrableOn
    have hmon := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hslice
    rw [integral_sub (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (hd0_prod.integral_prod_right.const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL_pos.le,
      integral_const_mul] at hmon
    have htot : ∫ y in Set.Icc (0 : ℝ) L, (∫ s : ℝ, |d0G (vec2 s y)|) ≤ ∫ x : Fin 2 → ℝ, |d0G x| := by
      calc ∫ y in Set.Icc (0 : ℝ) L, (∫ s : ℝ, |d0G (vec2 s y)|)
          ≤ ∫ y : ℝ, (∫ s : ℝ, |d0G (vec2 s y)|) :=
            setIntegral_le_integral hd0_prod.integral_prod_right (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
        _ = ∫ x : Fin 2 → ℝ, |d0G x| := by
            rw [← integral_prod_symm _ hd0_prod, ← Measure.volume_eq_prod]
            have h := fin2EquivProd_measurePreserving.integral_comp' (g := fun p : ℝ × ℝ => |d0G (vec2 p.1 p.2)|)
            rw [← h]; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [vec2_fin2EquivProd])
    nlinarith only [hmon, htot, hδ1]
  -- 2. Upper bound via tile decomposition `box0L L = P.void ⊔ ⋃ q ∈ P.squares, q.openRegion`
  have hI_split : I = (∫ x in P.void, G x * sawtoothh δ (x 0)) +
      ∑ q ∈ P.squares, ∫ x in q.openRegion, G x * sawtoothh δ (x 0) := by
    have hsub : (⋃ q ∈ P.squares, q.openRegion) ⊆ box0L L := Set.iUnion₂_subset fun q hq x hx => P.inBox q hq x hx
    have hU_meas : MeasurableSet (⋃ q ∈ P.squares, q.openRegion) :=
      Finset.measurableSet_biUnion _ fun q _ => q.openRegion_measurableSet
    have hdisj : Disjoint P.void (⋃ q ∈ P.squares, q.openRegion) := Set.disjoint_sdiff_left
    have hV_sub : P.void ⊆ box0L L := Set.sdiff_subset
    have hunion : P.void ∪ (⋃ q ∈ P.squares, q.openRegion) = box0L L := Set.sdiff_union_of_subset hsub
    dsimp only [I]
    rw [← hunion, setIntegral_union hdisj hU_meas
      (hI_int.mono_set hV_sub) (hI_int.mono_set hsub),
      integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint
        (fun q hq => hI_int.mono_set fun x hx => P.inBox q hq x hx)]
  have hV_bd : ∫ x in P.void, G x * sawtoothh δ (x 0) ≤ D := by
    have hV_sub : P.void ⊆ box0L L := Set.sdiff_subset
    have hpt : ∀ x ∈ P.void, G x * sawtoothh δ (x 0) ≤ 1 := fun x _ => by
      have hG := hG_range x; have hh := (hsp.2.2.2.2.1 (x 0)).2
      nlinarith only [hG.1, hG.2, hh]
    have h2 := setIntegral_mono_on (hI_int.mono_set hV_sub)
      (integrableOn_const (by rw [(P.volume_void_eq_wastedArea hL_pos.le).2]; exact ENNReal.ofReal_ne_top))
      P.void_measurableSet hpt
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, (P.volume_void_eq_wastedArea hL_pos.le).2,
      ENNReal.toReal_ofReal (wastedArea_nonneg P)] at h2
    exact h2
  -- Per-square upper bound: constant part + collar part
  have hsq_bd : ∀ q ∈ P.squares,
      ∫ x in q.openRegion, G x * sawtoothh δ (x 0) ≤
        ((1 - δ) / δ) * (if unsignedTilt q.angle ≤ 2 * τ then (unsignedTilt q.angle) ^ 2 else 0) +
        (174 / 100 : ℝ) * (1 - δ) * ∫ x in q.openRegion, (|d0G x| + |d1G x|) := by
    intro q hq
    let gq : ℝ := 1 - w q.angle
    let fq : (Fin 2 → ℝ) → ℝ := fun x => G x - gq
    have hfq_zero : ∀ x ∈ q.innerBox125, fq x = 0 := fun x hx => by
      dsimp only [fq, G, gq]; rw [smoothTileField_eq_on_innerBox125 P w hq hx]; ring
    have hint_h : IntegrableOn (fun x : Fin 2 → ℝ => sawtoothh δ (x 0)) q.openRegion volume :=
      IntegrableOn.of_bound (by rw [q.volume_openRegion]; exact ENNReal.one_lt_top)
        (hsp.2.2.2.2.2.1.comp (measurable_pi_apply 0)).aestronglyMeasurable ((1 - δ) / δ + 1)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; rcases hsp.2.2.2.2.1 (x 0) with ⟨hl, hu⟩
          have hp : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le
          rw [abs_le]; exact ⟨by linarith only [hl], by linarith only [hu, hp]⟩)
    have hint_fq : IntegrableOn (fun x : Fin 2 → ℝ => fq x * sawtoothh δ (x 0)) q.openRegion volume :=
      ((hI_int.mono_set fun x hx => P.inBox q hq x hx).sub (hint_h.const_mul gq)).congr_fun
        (fun x _ => by simp only [Pi.sub_apply]; dsimp only [fq]; ring) q.openRegion_measurableSet
    have hsplit_q : ∫ x in q.openRegion, G x * sawtoothh δ (x 0) =
        gq * (∫ x in q.openRegion, sawtoothh δ (x 0)) + ∫ x in q.openRegion, fq x * sawtoothh δ (x 0) := by
      have hpt : ∀ x, G x * sawtoothh δ (x 0) = gq * sawtoothh δ (x 0) + fq x * sawtoothh δ (x 0) := fun x => by
        dsimp only [fq]; ring
      simp_rw [hpt]; rw [integral_add (hint_h.const_mul gq) hint_fq, integral_const_mul]
    -- Use canonical rigid coordinates `e := rigidEquiv q.center (signedTilt q.angle)`!
    let φ := signedTilt q.angle
    let c := cosTilt q.angle
    let s := signedSin q.angle
    have hφp := signedTilt_props q.angle
    have hc_pos : 0 < c := lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))) (sinTilt_bounds q.angle).2.2.1
    have hc_ge : (1 / 2 : ℝ) < c := by
      have hrt_pos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
      have hsq : (1 / 2 : ℝ) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
        calc (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
          _ < 1 / 2 := by norm_num
          _ = (1 / Real.sqrt 2) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      nlinarith only [hsq, (sinTilt_bounds q.angle).2.2.1, hrt_pos]
    let e := rigidEquiv q.center φ
    have he_mp := rigidEquiv_measurePreserving q.center φ
    have hpre_q : e ⁻¹' q.openRegion = stdOpenSquare := q.preimage_canon_openRegion
    have he_vec : ∀ u v : ℝ, e (vec2 u v) = vec2 (q.center 0 + c * u - s * v) (q.center 1 + s * u + c * v) := fun u v => by
      change rigidEquiv q.center φ (vec2 u v) = _
      rw [rigidEquiv_apply]; ext i; fin_cases i <;> simp [φ, c, s, vec2, hφp.2.1, hφp.2.2] <;> ring
    have he_x0 : ∀ u v : ℝ, (e (vec2 u v)) 0 = q.center 0 + c * u - s * v := fun u v => by
      rw [he_vec u v, vec2_zero]
    have he_cont : Continuous (fun p : ℝ × ℝ => e (vec2 p.1 p.2)) := by
      have hfn : (fun p : ℝ × ℝ => e (vec2 p.1 p.2)) =
          fun p => vec2 (q.center 0 + c * p.1 - s * p.2) (q.center 1 + s * p.1 + c * p.2) :=
        funext fun p => he_vec p.1 p.2
      rw [hfn]
      refine continuous_pi fun i => ?_
      fin_cases i
      · change Continuous (fun p : ℝ × ℝ => q.center 0 + c * p.1 - s * p.2)
        exact (continuous_const.add (continuous_const.mul continuous_fst)).sub (continuous_const.mul continuous_snd)
      · change Continuous (fun p : ℝ × ℝ => q.center 1 + s * p.1 + c * p.2)
        exact (continuous_const.add (continuous_const.mul continuous_fst)).add (continuous_const.mul continuous_snd)
    -- Constant part bound
    have hconst_bd : gq * (∫ x in q.openRegion, sawtoothh δ (x 0)) ≤
        ((1 - δ) / δ) * (if unsignedTilt q.angle ≤ 2 * τ then (unsignedTilt q.angle) ^ 2 else 0) := by
      by_cases hθ : unsignedTilt q.angle ≤ 2 * τ
      · simp only [hθ, ↓reduceIte]
        have hgq_bd : 0 ≤ gq ∧ gq ≤ 1 := by
          dsimp only [gq]; rcases etaLin_props (unsignedTilt q.angle / τ) with ⟨a, b, _, _⟩
          exact ⟨by linarith only [b], by linarith only [a]⟩
        have hch := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun x => sawtoothh δ (x 0)) q.openRegion
        rw [hpre_q] at hch; rw [← hch]
        let I0 : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
        have hpre2 : fin2EquivProd ⁻¹' (I0 ×ˢ I0) = stdOpenSquare := by
          ext u; simp only [Set.mem_preimage, Set.mem_prod, I0, stdOpenSquare, Set.mem_pi, Set.mem_univ,
            forall_true_left, fin2EquivProd, MeasurableEquiv.finTwoArrow_apply]
          exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
        have hcomp2 : (fun t : Fin 2 → ℝ => sawtoothh δ ((e t) 0)) =
            (fun p : ℝ × ℝ => sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) ∘ fin2EquivProd := by
          funext t; simp only [Function.comp_apply, ← he_x0, vec2_fin2EquivProd]
        have hint2 : IntegrableOn (fun p : ℝ × ℝ => sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) (I0 ×ˢ I0) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          refine IntegrableOn.of_bound (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            (hsp.2.2.2.2.2.1.comp (continuous_const.add (continuous_const.mul continuous_fst) |>.sub (continuous_const.mul continuous_snd)).measurable).aestronglyMeasurable
            ((1 - δ) / δ + 1) (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs]; rcases hsp.2.2.2.2.1 _ with ⟨hl, hu⟩
              have hp : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le
              rw [abs_le]; exact ⟨by linarith only [hl], by linarith only [hu, hp]⟩)
        have hch2 : ∫ t in stdOpenSquare, sawtoothh δ ((e t) 0) =
            ∫ p in I0 ×ˢ I0, sawtoothh δ (q.center 0 + c * p.1 - s * p.2) := by
          rw [← hpre2, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
            (fun p : ℝ × ℝ => sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) (I0 ×ˢ I0)]
          refine setIntegral_congr_fun (fin2EquivProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)) fun t _ => ?_
          rw [← he_x0, vec2_fin2EquivProd]
        rw [hch2, Measure.volume_eq_prod, setIntegral_prod_symm_real hint2]
        have hslice_u : ∀ v ∈ I0, ∫ u in I0, sawtoothh δ (q.center 0 + c * u - s * v) ≤
            ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 := by
          intro v _
          let sv : ℝ := q.center 0 - s * v
          have hlin : ∀ u, q.center 0 + c * u - s * v = c * u + sv := fun u => by dsimp only [sv]; ring
          simp_rw [hlin]
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
          have hchg_u : ∫ u in (-(1 / 2 : ℝ))..(1 / 2), sawtoothh δ (c * u + sv) =
              c⁻¹ * ∫ t in (sv - c / 2)..(sv + c / 2), sawtoothh δ t := by
            have h := intervalIntegral.integral_comp_mul_add (f := sawtoothh δ) (a := -(1 / 2 : ℝ)) (b := 1 / 2) hc_pos.ne' sv
            rw [show c * (-(1 / 2 : ℝ)) + sv = sv - c / 2 by ring,
              show c * (1 / 2 : ℝ) + sv = sv + c / 2 by ring] at h
            simpa [smul_eq_mul] using h
          rw [hchg_u]
          have hibp := sawtooth_ibp_1d hδ0 hδ1 (by linarith only [hc_pos] : sv - c / 2 ≤ sv + c / 2)
            (g := fun _ => (1 : ℝ)) (g' := fun _ => 0) (fun t => hasDerivAt_const t 1) continuous_const
          simp only [one_mul, zero_mul, intervalIntegral.integral_zero, sub_zero] at hibp
          rw [hibp]
          have hper : sawtoothH δ (sv + c / 2) = sawtoothH δ (sv + c / 2 - 1) := by
            have := hsp.2.1 (sv + c / 2 - 1); rwa [sub_add_cancel] at this
          rw [hper]
          have hc_le1 : c ≤ 1 := (sinTilt_bounds q.angle).2.2.2
          have hibp2 := sawtooth_ibp_1d hδ0 hδ1 (by linarith only [hc_le1] : sv + c / 2 - 1 ≤ sv - c / 2)
            (g := fun _ => (1 : ℝ)) (g' := fun _ => 0) (fun t => hasDerivAt_const t 1) continuous_const
          simp only [one_mul, zero_mul, intervalIntegral.integral_zero, sub_zero] at hibp2
          have hdiff_eq : sawtoothH δ (sv + c / 2 - 1) - sawtoothH δ (sv - c / 2) =
              -(∫ t in (sv + c / 2 - 1)..(sv - c / 2), sawtoothh δ t) := by linarith only [hibp2]
          rw [hdiff_eq]
          have hneg_bd : -(∫ t in (sv + c / 2 - 1)..(sv - c / 2), sawtoothh δ t) ≤ ((1 - δ) / δ) * (1 - c) := by
            have hle_i : ∫ t in (sv + c / 2 - 1)..(sv - c / 2), (-((1 - δ) / δ)) ≤
                ∫ t in (sv + c / 2 - 1)..(sv - c / 2), sawtoothh δ t := by
              refine intervalIntegral.integral_mono_on (by linarith only [hc_le1])
                (continuous_const.intervalIntegrable _ _) ?_ fun t _ => (hsp.2.2.2.2.1 t).1
              exact intervalIntegrable_iff.mpr (IntegrableOn.of_bound
                (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
                hsp.2.2.2.2.2.1.aestronglyMeasurable ((1 - δ) / δ + 1) (Eventually.of_forall fun t => by
                  rw [Real.norm_eq_abs]; rcases hsp.2.2.2.2.1 t with ⟨hl, hu⟩
                  have hp : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith only [hδ1]) hδ0.le
                  rw [abs_le]; exact ⟨by linarith only [hl], by linarith only [hu, hp]⟩))
            rw [intervalIntegral.integral_const, smul_eq_mul] at hle_i
            have hlen : (sv - c / 2) - (sv + c / 2 - 1) = 1 - c := by ring
            rw [hlen] at hle_i; linarith only [hle_i]
          have h1c : (1 - c) / c ≤ (unsignedTilt q.angle) ^ 2 := by
            have hcos : 1 - (unsignedTilt q.angle) ^ 2 / 2 ≤ c := by
              dsimp only [c]; rw [← (unsignedTilt_bounds q.angle).2.2.2.1]; exact Real.one_sub_sq_div_two_le_cos
            rw [div_le_iff₀ hc_pos]; nlinarith only [hcos, hc_ge, sq_nonneg (unsignedTilt q.angle)]
          calc c⁻¹ * -(∫ t in (sv + c / 2 - 1)..(sv - c / 2), sawtoothh δ t)
              ≤ c⁻¹ * (((1 - δ) / δ) * (1 - c)) := mul_le_mul_of_nonneg_left hneg_bd (inv_nonneg.mpr hc_pos.le)
            _ = ((1 - δ) / δ) * ((1 - c) / c) := by ring
            _ ≤ ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 :=
                mul_le_mul_of_nonneg_left h1c (div_nonneg (by linarith only [hδ1]) hδ0.le)
        have htot_q : ∫ v in I0, ∫ u in I0, sawtoothh δ (q.center 0 + c * u - s * v) ≤
            ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 := by
          rw [IntegrableOn, ← Measure.prod_restrict] at hint2
          calc ∫ v in I0, ∫ u in I0, sawtoothh δ (q.center 0 + c * u - s * v)
              ≤ ∫ _v in I0, ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 :=
                setIntegral_mono_on hint2.integral_prod_right
                  (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo hslice_u
            _ = ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
                  show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one, one_mul]
        have hrhs_nn : 0 ≤ ((1 - δ) / δ) * (unsignedTilt q.angle) ^ 2 :=
          mul_nonneg (div_nonneg (by linarith only [hδ1]) hδ0.le) (sq_nonneg _)
        nlinarith only [hgq_bd.1, hgq_bd.2, htot_q, hrhs_nn]
      · push Not at hθ
        have hw1 : w q.angle = 1 := (etaLin_props _).2.2.2 ((le_div_iff₀ hτ0).mpr (by linarith only [hθ]))
        have hgq0 : gq = 0 := by dsimp only [gq]; rw [hw1, sub_self]
        have hnot : ¬ (unsignedTilt q.angle ≤ 2 * τ) := not_le_of_gt hθ
        simp only [hgq0, zero_mul, hnot, ↓reduceIte, mul_zero]; exact le_rfl
    -- Collar part bound via 1D sawtooth IBP in canonical `(u, v)` + disjoint `innerBox125` collar strips!
    have hcollar_bd : ∫ x in q.openRegion, fq x * sawtoothh δ (x 0) ≤
        (174 / 100 : ℝ) * (1 - δ) * ∫ x in q.openRegion, (|d0G x| + |d1G x|) := by
      let F : ℝ × ℝ → ℝ := fun p => fq (e (vec2 p.1 p.2))
      let Fu : ℝ × ℝ → ℝ := fun p => c * d0G (e (vec2 p.1 p.2)) + s * d1G (e (vec2 p.1 p.2))
      let Fv : ℝ × ℝ → ℝ := fun p => -s * d0G (e (vec2 p.1 p.2)) + c * d1G (e (vec2 p.1 p.2))
      let Grad : ℝ × ℝ → ℝ := fun p => |d0G (e (vec2 p.1 p.2))| + |d1G (e (vec2 p.1 p.2))|
      have hFu_le : ∀ p, |Fu p| ≤ Grad p := fun p => by
        have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc_pos]; exact (sinTilt_bounds q.angle).2.2.2
        have hs1 : |s| ≤ 1 := by
          rw [abs_signedSin_eq]; exact (sinTilt_bounds q.angle).2.1.trans (div_le_one_of_le₀
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
        dsimp only [Fu, Grad]
        calc |c * d0G (e (vec2 p.1 p.2)) + s * d1G (e (vec2 p.1 p.2))|
            ≤ |c| * |d0G (e (vec2 p.1 p.2))| + |s| * |d1G (e (vec2 p.1 p.2))| := by
              simpa [abs_mul] using abs_add_le (c * d0G (e (vec2 p.1 p.2))) (s * d1G (e (vec2 p.1 p.2)))
          _ ≤ 1 * |d0G (e (vec2 p.1 p.2))| + 1 * |d1G (e (vec2 p.1 p.2))| :=
              add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
          _ = _ := by ring
      have hFv_le : ∀ p, |Fv p| ≤ Grad p := fun p => by
        have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc_pos]; exact (sinTilt_bounds q.angle).2.2.2
        have hs1 : |s| ≤ 1 := by
          rw [abs_signedSin_eq]; exact (sinTilt_bounds q.angle).2.1.trans (div_le_one_of_le₀
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _))
        dsimp only [Fv, Grad]
        calc |-s * d0G (e (vec2 p.1 p.2)) + c * d1G (e (vec2 p.1 p.2))|
            ≤ |-s| * |d0G (e (vec2 p.1 p.2))| + |c| * |d1G (e (vec2 p.1 p.2))| := by
              simpa [abs_mul] using abs_add_le (-s * d0G (e (vec2 p.1 p.2))) (c * d1G (e (vec2 p.1 p.2)))
          _ ≤ 1 * |d0G (e (vec2 p.1 p.2))| + 1 * |d1G (e (vec2 p.1 p.2))| := by
              rw [abs_neg]; exact add_le_add (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
          _ = _ := by ring
      -- Directional derivative of `G` along any line `t ↦ x0 + t • dir` via total differentiability of `C^1` functions
      have hline_deriv : ∀ (x0 dir : Fin 2 → ℝ) (t : ℝ),
          HasDerivAt (fun τ => fq (x0 + τ • dir)) (dir 0 * d0G (x0 + t • dir) + dir 1 * d1G (x0 + t • dir)) t := by
        intro x0 dir t
        let p := x0 + t • dir
        have hfn : (fun τ => fq (x0 + τ • dir)) = fun τ => fq (p + (τ - t) • dir) := by
          funext τ; congr 1; ext i; simp [p]; ring
        rw [hfn]
        have h0 : HasDerivAt (fun h : ℝ => fq (p + h • dir)) (dir 0 * d0G p + dir 1 * d1G p) 0 := by
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hder0 : HasDerivAt (fun h : ℝ => fq (p + (h * dir 0) • stdBasis2 0)) (dir 0 * d0G p) 0 := by
            have hd : HasDerivAt (fun s : ℝ => fq (p + s • stdBasis2 0)) (d0G p) (0 : ℝ) := (hG_d0 p).sub_const gq
            have hc := (show HasDerivAt (fun s : ℝ => fq (p + s • stdBasis2 0)) (d0G p) ((0 : ℝ) * dir 0) by
              simpa using hd).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const (dir 0))
            simpa [Function.comp_def, mul_comm] using hc
          have hsplit : ∀ h : ℝ, h ≠ 0 →
              h⁻¹ • (fq (p + h • dir) - fq p) =
                (h⁻¹ • (fq (p + (h * dir 0) • stdBasis2 0) - fq p)) +
                (∫ u in (0 : ℝ)..1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) := by
            intro h hh
            have hftc : fq (p + h • dir) - fq (p + (h * dir 0) • stdBasis2 0) =
                ∫ u in (0 : ℝ)..1, (h * dir 1) * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1) := by
              have hdu : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
                  HasDerivAt (fun s : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + (s * h * dir 1) • stdBasis2 1))
                    ((h * dir 1) * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) u := fun u _ => by
                refine hasDerivAt_shift_zero ?_
                have hd : HasDerivAt (fun s : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1 + s • stdBasis2 1))
                    (d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) (0 : ℝ) := (hG_d1 _).sub_const gq
                have hc := (show HasDerivAt (fun s : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1 + s • stdBasis2 1))
                    (d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) ((0 : ℝ) * (h * dir 1)) by
                  simpa using hd).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const (h * dir 1))
                have hfn2 : (fun r : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1 + (r * (h * dir 1)) • stdBasis2 1)) =
                    fun r : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + ((u + r) * h * dir 1) • stdBasis2 1) := by
                  funext r; congr 1; ext i; fin_cases i
                  · simp [stdBasis2]
                  · simp [stdBasis2]; ring
                have hc' : HasDerivAt (fun r : ℝ => fq (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1 + (r * (h * dir 1)) • stdBasis2 1))
                    ((h * dir 1) * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) (0 : ℝ) :=
                  hc.congr_deriv (by ring)
                rwa [hfn2] at hc'
              have hc_i : Continuous (fun u : ℝ => (h * dir 1) * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) :=
                continuous_const.mul (hd1G_c.comp (continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const)))
              have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hdu (hc_i.intervalIntegrable 0 1)
              have he1 : p + (h * dir 0) • stdBasis2 0 + (1 * h * dir 1) • stdBasis2 1 = p + h • dir := by
                ext i; fin_cases i <;> simp [stdBasis2]
              have he0 : p + (h * dir 0) • stdBasis2 0 + (0 * h * dir 1) • stdBasis2 1 = p + (h * dir 0) • stdBasis2 0 := by
                ext i; fin_cases i <;> simp [stdBasis2]
              rw [he1, he0] at hi; exact hi.symm
            have hsc : h⁻¹ * (fq (p + h • dir) - fq (p + (h * dir 0) • stdBasis2 0)) =
                ∫ u in (0 : ℝ)..1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1) := by
              rw [hftc, ← intervalIntegral.integral_const_mul]
              congr 1; funext u; field_simp [hh]
            simp only [smul_eq_mul]; linarith only [hsc, show h⁻¹ * (fq (p + h • dir) - fq p) =
              h⁻¹ * (fq (p + (h * dir 0) • stdBasis2 0) - fq p) + h⁻¹ * (fq (p + h • dir) - fq (p + (h * dir 0) • stdBasis2 0)) by ring]
          have hlim1 := hasDerivAt_iff_tendsto_slope_zero.mp hder0
          have hlim2 : Tendsto (fun h : ℝ => ∫ u in (0 : ℝ)..1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1))
              (𝓝[≠] 0) (𝓝 (dir 1 * d1G p)) := by
            have hcont2 : Continuous (fun h : ℝ => ∫ u in (0 : ℝ)..1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) := by
              obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, |d1G z| ≤ M := by
                have hK1 := isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -(L + 1)) (b := L + 1)
                rcases (hK1.image hd1G_c.abs).bddAbove with ⟨M, hM⟩
                refine ⟨max M 0, fun z => ?_⟩
                by_cases hz : z ∈ symBox (L + 1)
                · exact (hM ⟨z, fun i _ => abs_le.mp (by fin_cases i; exact hz.1; exact hz.2), rfl⟩).trans (le_max_left _ _)
                · dsimp only [d1G]; rw [hreg.2.2.2.2 1 z hz, neg_zero, abs_zero]; exact le_max_right _ _
              have hdom2 := MeasureTheory.continuous_of_dominated (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
                (F := fun (h u : ℝ) => dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1))
                (bound := fun _ => |dir 1| * M)
                (fun h => (continuous_const.mul (hd1G_c.comp (continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const)))).aestronglyMeasurable)
                (fun h => Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
                (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                (Eventually.of_forall fun u => continuous_const.mul (hd1G_c.comp
                  ((continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).add
                    (((continuous_const.mul continuous_id).mul continuous_const).smul continuous_const))))
              have heq_i : (fun h : ℝ => ∫ u in (0 : ℝ)..1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1)) =
                  fun h => ∫ u in Set.Ioc (0 : ℝ) 1, dir 1 * d1G (p + (h * dir 0) • stdBasis2 0 + (u * h * dir 1) • stdBasis2 1) :=
                funext fun h => intervalIntegral.integral_of_le zero_le_one
              rw [heq_i]; exact hdom2
            have hval0 : (∫ u in (0 : ℝ)..1, dir 1 * d1G (p + ((0 : ℝ) * dir 0) • stdBasis2 0 + (u * 0 * dir 1) • stdBasis2 1)) = dir 1 * d1G p := by
              simp
            exact (hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval0])
          refine (hlim1.add hlim2).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h hh
          simp only [zero_add, zero_mul, zero_smul, add_zero]
          exact (hsplit h hh).symm
        refine hasDerivAt_shift_zero ?_
        have hfn2 : (fun h : ℝ => fq (p + (t + h - t) • dir)) = fun h : ℝ => fq (p + h • dir) := by
          funext h; congr 1; ext i; simp [add_sub_cancel_left]
        rw [hfn2]; exact h0
      have hFu_deriv : ∀ v u, HasDerivAt (fun t => F (t, v)) (Fu (u, v)) u := fun v u => by
        have h := hline_deriv (q.center + vec2 (-s * v) (c * v)) (vec2 c s) u
        have hfn : (fun t => fq (q.center + vec2 (-s * v) (c * v) + t • vec2 c s)) = fun t => F (t, v) := by
          funext t; dsimp only [F]; rw [he_vec t v]; congr 1; ext i; fin_cases i <;> simp [vec2] <;> ring
        have hpt : q.center + vec2 (-s * v) (c * v) + u • vec2 c s = e (vec2 u v) := by
          rw [he_vec u v]; ext i; fin_cases i <;> simp [vec2] <;> ring
        rw [hfn, hpt] at h
        simpa [vec2, Fu] using h
      -- Pull back integral to `I0 × I0`
      let I0 : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
      have hpre2 : fin2EquivProd ⁻¹' (I0 ×ˢ I0) = stdOpenSquare := by
        ext u; simp only [Set.mem_preimage, Set.mem_prod, I0, stdOpenSquare, Set.mem_pi, Set.mem_univ,
          forall_true_left, fin2EquivProd, MeasurableEquiv.finTwoArrow_apply]
        exact ⟨fun ⟨a, b⟩ i => by fin_cases i; exact a; exact b, fun h => ⟨h 0, h 1⟩⟩
      have hL_eq : ∫ x in q.openRegion, fq x * sawtoothh δ (x 0) =
          ∫ v in I0, ∫ u in (-(1 / 2 : ℝ))..(1 / 2), F (u, v) * sawtoothh δ (q.center 0 + c * u - s * v) := by
        have hch := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun x => fq x * sawtoothh δ (x 0)) q.openRegion
        rw [hpre_q] at hch; rw [← hch]
        have hcomp : (fun t : Fin 2 → ℝ => fq (e t) * sawtoothh δ ((e t) 0)) =
            (fun p : ℝ × ℝ => F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) ∘ fin2EquivProd := by
          funext t; simp only [Function.comp_apply, F, ← he_x0, vec2_fin2EquivProd]
        have hint2 : IntegrableOn (fun p : ℝ × ℝ => F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) (I0 ×ˢ I0) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          have h2 := (he_mp.integrableOn_comp_preimage e.measurableEmbedding (s := q.openRegion)).mpr hint_fq
          rw [hpre_q, ← hpre2] at h2
          exact (fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding
            (s := I0 ×ˢ I0)).mp (hcomp ▸ h2)
        have hch2 : ∫ t in stdOpenSquare, fq (e t) * sawtoothh δ ((e t) 0) =
            ∫ p in I0 ×ˢ I0, F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2) := by
          rw [← hpre2, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
            (fun p : ℝ × ℝ => F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) (I0 ×ˢ I0)]
          refine setIntegral_congr_fun (fin2EquivProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)) fun t _ => ?_
          dsimp only [F]; rw [← he_x0, vec2_fin2EquivProd]
        rw [hch2, Measure.volume_eq_prod, setIntegral_prod_symm_real hint2]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
        have hioo : volume.restrict I0 = volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc
        rw [hioo, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
      have hGrad_c : Continuous Grad := ((hd0G_c.abs).add (hd1G_c.abs)).comp he_cont
      have hGrad_eq : ∫ x in q.openRegion, (|d0G x| + |d1G x|) = ∫ v in I0, ∫ u in I0, Grad (u, v) := by
        have hch := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun x => |d0G x| + |d1G x|) q.openRegion
        rw [hpre_q] at hch; rw [← hch]
        have hch2 : ∫ t in stdOpenSquare, (|d0G (e t)| + |d1G (e t)|) = ∫ p in I0 ×ˢ I0, Grad p := by
          rw [← hpre2, ← fin2EquivProd_measurePreserving.setIntegral_preimage_emb fin2EquivProd.measurableEmbedding
            Grad (I0 ×ˢ I0)]
          refine setIntegral_congr_fun (fin2EquivProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)) fun t _ => ?_
          dsimp only [Grad]; rw [vec2_fin2EquivProd]
        rw [hch2, Measure.volume_eq_prod, setIntegral_prod_symm_real ((hGrad_c.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))]
      -- Per-slice 1D IBP bound for each `v ∈ I0`
      have hslice_ibp : ∀ v ∈ I0,
          ∫ u in (-(1 / 2 : ℝ))..(1 / 2), F (u, v) * sawtoothh δ (q.center 0 + c * u - s * v) ≤
            (1415 / 2000 : ℝ) * (1 - δ) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v)) := by
        intro v _
        let sv : ℝ := q.center 0 - s * v
        have hlin : ∀ u, q.center 0 + c * u - s * v = c * u + sv := fun u => by dsimp only [sv]; ring
        simp_rw [hlin]
        let gv : ℝ → ℝ := fun t => F ((t - sv) / c, v)
        let gv' : ℝ → ℝ := fun t => c⁻¹ * Fu ((t - sv) / c, v)
        have hgv_d : ∀ t, HasDerivAt gv (gv' t) t := fun t => by
          have hd := (hFu_deriv v ((t - sv) / c)).comp t (((hasDerivAt_id' t).sub_const sv).div_const c)
          exact hd.congr_deriv (by dsimp only [gv']; ring)
        have hFu_c : Continuous (fun u => Fu (u, v)) :=
          (continuous_const.mul (hd0G_c.comp (he_cont.comp (continuous_id.prodMk continuous_const)))).add
            (continuous_const.mul (hd1G_c.comp (he_cont.comp (continuous_id.prodMk continuous_const))))
        have hgv'_c : Continuous gv' :=
          continuous_const.mul (hFu_c.comp ((continuous_id.sub continuous_const).div_const c))
        have hchg : ∫ u in (-(1 / 2 : ℝ))..(1 / 2), F (u, v) * sawtoothh δ (c * u + sv) =
            c⁻¹ * ∫ t in (sv - c / 2)..(sv + c / 2), gv t * sawtoothh δ t := by
          have h1 := intervalIntegral.integral_comp_mul_add (f := fun t => gv t * sawtoothh δ t)
            (a := -(1 / 2 : ℝ)) (b := 1 / 2) hc_pos.ne' sv
          have hsimp : ∀ u : ℝ, gv (c * u + sv) = F (u, v) := fun u => by
            dsimp only [gv]; congr 1; exact Prod.ext (by field_simp [hc_pos.ne']; ring) rfl
          simp_rw [hsimp] at h1
          rw [show c * (-(1 / 2 : ℝ)) + sv = sv - c / 2 by ring,
            show c * (1 / 2 : ℝ) + sv = sv + c / 2 by ring] at h1
          simpa [smul_eq_mul] using h1
        rw [hchg, sawtooth_ibp_1d hδ0 hδ1 (by linarith only [hc_pos]) hgv_d hgv'_c]
        have hgv_hi : gv (sv + c / 2) = F (1 / 2, v) := by
          dsimp only [gv]; congr 1; exact Prod.ext (by field_simp [hc_pos.ne']; ring) rfl
        have hgv_lo : gv (sv - c / 2) = F (-(1 / 2), v) := by
          dsimp only [gv]; congr 1; exact Prod.ext (by field_simp [hc_pos.ne']; ring) rfl
        rw [hgv_hi, hgv_lo]
        have hftc_gv : F (1 / 2, v) - F (-(1 / 2), v) - ∫ t in (sv - c / 2)..(sv + c / 2), gv' t = 0 := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := sv - c / 2) (b := sv + c / 2)
            (fun t _ => hgv_d t) (hgv'_c.intervalIntegrable _ _)
          rw [hgv_hi, hgv_lo] at h; linarith only [h]
        have hcenter_eq : F (1 / 2, v) * sawtoothH δ (sv + c / 2) - F (-(1 / 2), v) * sawtoothH δ (sv - c / 2) -
            ∫ t in (sv - c / 2)..(sv + c / 2), gv' t * sawtoothH δ t =
            F (1 / 2, v) * (sawtoothH δ (sv + c / 2) - (1 - δ) / 2) -
            F (-(1 / 2), v) * (sawtoothH δ (sv - c / 2) - (1 - δ) / 2) -
            ∫ t in (sv - c / 2)..(sv + c / 2), gv' t * (sawtoothH δ t - (1 - δ) / 2) := by
          have hsub_i : ∫ t in (sv - c / 2)..(sv + c / 2), gv' t * (sawtoothH δ t - (1 - δ) / 2) =
              (∫ t in (sv - c / 2)..(sv + c / 2), gv' t * sawtoothH δ t) -
              ((1 - δ) / 2) * ∫ t in (sv - c / 2)..(sv + c / 2), gv' t := by
            have h1 : ∀ t, gv' t * (sawtoothH δ t - (1 - δ) / 2) = gv' t * sawtoothH δ t - ((1 - δ) / 2) * gv' t := fun t => by ring
            simp_rw [h1]
            have hiA : IntervalIntegrable (fun t => gv' t * sawtoothH δ t) volume (sv - c / 2) (sv + c / 2) :=
              (hgv'_c.mul hsp.2.2.2.2.2.2).intervalIntegrable _ _
            have hiB : IntervalIntegrable (fun t => ((1 - δ) / 2) * gv' t) volume (sv - c / 2) (sv + c / 2) :=
              (continuous_const.mul hgv'_c).intervalIntegrable _ _
            rw [intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul]
          rw [hsub_i]; linear_combination ((1 - δ) / 2) * hftc_gv
        have hHc_abs : ∀ t, |sawtoothH δ t - (1 - δ) / 2| ≤ (1 - δ) / 2 := fun t => by
          have hH := hsp.1 t; rw [abs_le]; exact ⟨by linarith only [hH.1], by linarith only [hH.2]⟩
        have h_term1 : F (1 / 2, v) * (sawtoothH δ (sv + c / 2) - (1 - δ) / 2) ≤ ((1 - δ) / 2) * |F (1 / 2, v)| := by
          calc F (1 / 2, v) * (sawtoothH δ (sv + c / 2) - (1 - δ) / 2)
              ≤ |F (1 / 2, v) * (sawtoothH δ (sv + c / 2) - (1 - δ) / 2)| := le_abs_self _
            _ = |F (1 / 2, v)| * |sawtoothH δ (sv + c / 2) - (1 - δ) / 2| := abs_mul _ _
            _ ≤ |F (1 / 2, v)| * ((1 - δ) / 2) := mul_le_mul_of_nonneg_left (hHc_abs _) (abs_nonneg _)
            _ = ((1 - δ) / 2) * |F (1 / 2, v)| := mul_comm _ _
        have h_term2 : -(F (-(1 / 2), v) * (sawtoothH δ (sv - c / 2) - (1 - δ) / 2)) ≤ ((1 - δ) / 2) * |F (-(1 / 2), v)| := by
          calc -(F (-(1 / 2), v) * (sawtoothH δ (sv - c / 2) - (1 - δ) / 2))
              ≤ |F (-(1 / 2), v) * (sawtoothH δ (sv - c / 2) - (1 - δ) / 2)| := neg_le_abs _
            _ = |F (-(1 / 2), v)| * |sawtoothH δ (sv - c / 2) - (1 - δ) / 2| := abs_mul _ _
            _ ≤ |F (-(1 / 2), v)| * ((1 - δ) / 2) := mul_le_mul_of_nonneg_left (hHc_abs _) (abs_nonneg _)
            _ = ((1 - δ) / 2) * |F (-(1 / 2), v)| := mul_comm _ _
        have h_term3 : -(∫ t in (sv - c / 2)..(sv + c / 2), gv' t * (sawtoothH δ t - (1 - δ) / 2)) ≤ ((1 - δ) / 2) * ∫ u in I0, Grad (u, v) := by
          have h3_1 : -(∫ t in (sv - c / 2)..(sv + c / 2), gv' t * (sawtoothH δ t - (1 - δ) / 2)) ≤
              ∫ t in (sv - c / 2)..(sv + c / 2), ((1 - δ) / 2) * |gv' t| := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_mono_on (by linarith only [hc_pos])
              ((hgv'_c.mul (hsp.2.2.2.2.2.2.sub continuous_const)).neg.intervalIntegrable _ _)
              ((continuous_const.mul hgv'_c.abs).intervalIntegrable _ _) fun t _ => ?_
            calc -(gv' t * (sawtoothH δ t - (1 - δ) / 2))
                ≤ |gv' t * (sawtoothH δ t - (1 - δ) / 2)| := neg_le_abs _
              _ = |gv' t| * |sawtoothH δ t - (1 - δ) / 2| := abs_mul _ _
              _ ≤ |gv' t| * ((1 - δ) / 2) := mul_le_mul_of_nonneg_left (hHc_abs t) (abs_nonneg _)
              _ = ((1 - δ) / 2) * |gv' t| := mul_comm _ _
          have h3_2 : ∫ t in (sv - c / 2)..(sv + c / 2), |gv' t| = ∫ u in (-(1 / 2 : ℝ))..(1 / 2), |Fu (u, v)| := by
            have hch2 := intervalIntegral.integral_comp_mul_add (f := fun t => |gv' t|)
              (a := -(1 / 2 : ℝ)) (b := 1 / 2) hc_pos.ne' sv
            have hsimp : ∀ u : ℝ, |gv' (c * u + sv)| = c⁻¹ * |Fu (u, v)| := fun u => by
              dsimp only [gv']; rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
              have hu : (c * u + sv - sv) / c = u := by field_simp [hc_pos.ne']; ring
              rw [hu]
            simp_rw [hsimp, intervalIntegral.integral_const_mul] at hch2
            rw [show c * (-(1 / 2 : ℝ)) + sv = sv - c / 2 by ring,
              show c * (1 / 2 : ℝ) + sv = sv + c / 2 by ring, smul_eq_mul] at hch2
            have hne : c⁻¹ ≠ 0 := (inv_pos.mpr hc_pos).ne'
            exact mul_left_cancel₀ hne hch2.symm
          rw [intervalIntegral.integral_const_mul] at h3_1
          refine h3_1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hδ1]))
          have hioo : volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) = volume.restrict I0 :=
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
          rw [h3_2, intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), hioo]
          refine setIntegral_mono_on ((hFu_c.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
            ((hGrad_c.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
              isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo fun u _ => hFu_le (u, v)
        have hcinv : c⁻¹ ≤ 1415 / 1000 := by
          rw [inv_le_comm₀ hc_pos (by norm_num)]
          have hrt2 : (1000 / 1415 : ℝ) < 1 / Real.sqrt 2 := by
            have hsq : (1000 / 1415 : ℝ) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
              rw [div_pow (1000 : ℝ), div_pow (1 : ℝ), one_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith only [hsq, div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
          have hc_rt2 : 1 / Real.sqrt 2 ≤ c := (sinTilt_bounds q.angle).2.2.1
          linarith only [hc_rt2, hrt2]
        have hsum_nn : 0 ≤ ((1 - δ) / 2) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v)) :=
          mul_nonneg (by linarith only [hδ1]) (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (setIntegral_nonneg measurableSet_Ioo fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
        have hbound_in : F (1 / 2, v) * sawtoothH δ (sv + c / 2) - F (-(1 / 2), v) * sawtoothH δ (sv - c / 2) -
            ∫ t in (sv - c / 2)..(sv + c / 2), gv' t * sawtoothH δ t ≤
            ((1 - δ) / 2) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v)) := by
          rw [hcenter_eq]; linarith only [h_term1, h_term2, h_term3]
        calc c⁻¹ * _ ≤ c⁻¹ * (((1 - δ) / 2) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v))) :=
              mul_le_mul_of_nonneg_left hbound_in (inv_nonneg.mpr hc_pos.le)
          _ ≤ (1415 / 1000 : ℝ) * (((1 - δ) / 2) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v))) :=
              mul_le_mul_of_nonneg_right hcinv hsum_nn
          _ = (1415 / 2000 : ℝ) * (1 - δ) * (|F (1 / 2, v)| + |F (-(1 / 2), v)| + ∫ u in I0, Grad (u, v)) := by ring
      -- Radial FTC from `innerBox125` + two disjoint strip integrals!
      have hbdry_side : ∀ (sgn : ℝ), |sgn| = 1 →
          ∫ v in I0, |F (sgn / 2, v)| ≤
            (145 / 100 : ℝ) * ∫ u in (if 0 < sgn then Set.Ioc (123 / 250 : ℝ) (1 / 2) else Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250))),
              ∫ w in I0, Grad (u, w) := by
        intro sgn hsgn
        have hpt_rad : ∀ v ∈ I0, |F (sgn / 2, v)| ≤
            (114 / 10000 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) := by
          intro v hv
          let x0 := e (vec2 ((123 / 125 : ℝ) * (sgn / 2)) ((123 / 125 : ℝ) * v))
          let dir := e (vec2 (sgn / 2) v) - x0
          have hseg : ∀ t : ℝ, x0 + t • dir = e (vec2 ((123 / 125 + (2 / 125) * t) * (sgn / 2)) ((123 / 125 + (2 / 125) * t) * v)) := fun t => by
            ext i; fin_cases i <;> simp [x0, dir, e, rigidEquiv_apply, vec2] <;> ring
          have hbase_in : x0 ∈ q.innerBox125 := by
            let y0 : Fin 2 → ℝ := q.center + (125 / 123 : ℝ) • (x0 - q.center)
            have hy0_cl : y0 ∈ q.closedRegion := by
              rw [(q.mem_regions_iff_canonLocal y0).2]
              have hy0_eq : y0 = e (vec2 (sgn / 2) v) := by
                dsimp only [y0, x0]; rw [he_vec, he_vec]; ext i; fin_cases i <;> simp [vec2] <;> ring
              rw [hy0_eq]
              have hcan0 : q.canonLocal (e (vec2 (sgn / 2) v)) 0 = sgn / 2 := by
                unfold UnitSquare.canonLocal; rw [he_vec]; simp only [vec2_zero, vec2_one]
                have hcs := cosTilt_sq_add_sinTilt_sq q.angle
                have habs := abs_signedSin_eq q.angle
                have hσ2 : signedSin q.angle ^ 2 = sinTilt q.angle ^ 2 := by rw [← sq_abs, habs]
                dsimp only [c, s]
                linear_combination (sgn / 2) * (by linarith only [hcs, hσ2] : cosTilt q.angle ^ 2 + signedSin q.angle ^ 2 - 1 = 0)
              have hcan1 : q.canonLocal (e (vec2 (sgn / 2) v)) 1 = v := by
                unfold UnitSquare.canonLocal; rw [he_vec]; simp only [vec2_zero, vec2_one]
                have hcs := cosTilt_sq_add_sinTilt_sq q.angle
                have habs := abs_signedSin_eq q.angle
                have hσ2 : signedSin q.angle ^ 2 = sinTilt q.angle ^ 2 := by rw [← sq_abs, habs]
                dsimp only [c, s]
                linear_combination v * (by linarith only [hcs, hσ2] : cosTilt q.angle ^ 2 + signedSin q.angle ^ 2 - 1 = 0)
              rw [hcan0, hcan1, abs_div, hsgn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact ⟨le_rfl, abs_le.mpr ⟨hv.1.le, hv.2.le⟩⟩
            have hpre_cl := q.preimage_closedRegion
            have hy0_std : (rigidEquiv q.center q.angle).symm y0 ∈ stdClosedSquare := by
              rw [← hpre_cl, Set.mem_preimage, (rigidEquiv q.center q.angle).apply_symm_apply]; exact hy0_cl
            intro i _
            have hlin_s : (rigidEquiv q.center q.angle).symm x0 i = (123 / 125 : ℝ) * (rigidEquiv q.center q.angle).symm y0 i := by
              rw [rigidEquiv_symm_apply, rigidEquiv_symm_apply]
              fin_cases i <;> simp only [y0, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                smul_eq_mul, add_sub_cancel_left, vec2, Fin.isValue] <;> split_ifs <;> ring
            rw [hlin_s]
            have hi := hy0_std i (Set.mem_univ i); exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
          have hdir_bd : ∀ i : Fin 2, |dir i| ≤ 114 / 10000 := fun i => by
            have hnorm : normSq2 dir = (2 / 125 : ℝ) ^ 2 * ((sgn / 2) ^ 2 + v ^ 2) := by
              have h1 : dir = e (vec2 (sgn / 2) v) - e (vec2 ((123 / 125 : ℝ) * (sgn / 2)) ((123 / 125 : ℝ) * v)) := rfl
              rw [h1, rigidEquiv_preserves_normSq]; unfold normSq2; simp only [Pi.sub_apply, vec2_zero, vec2_one]; ring
            have hsq : dir i ^ 2 ≤ (114 / 10000 : ℝ) ^ 2 := by
              have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
              have hv2 : v ^ 2 < 1 / 4 := by
                have := abs_lt.mpr hv; rw [← sq_abs]; nlinarith only [this, abs_nonneg v]
              have htot : normSq2 dir ≤ (114 / 10000 : ℝ) ^ 2 := by rw [hnorm]; nlinarith only [hsgn2, hv2]
              unfold normSq2 at htot; fin_cases i
              · change dir 0 ^ 2 ≤ (114 / 10000 : ℝ) ^ 2; nlinarith only [htot, sq_nonneg (dir 1)]
              · change dir 1 ^ 2 ≤ (114 / 10000 : ℝ) ^ 2; nlinarith only [htot, sq_nonneg (dir 0)]
            rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (dir i)]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hline_deriv x0 dir t)
            (((continuous_const.mul (hd0G_c.comp (continuous_const.add (continuous_id.smul continuous_const)))).add
              (continuous_const.mul (hd1G_c.comp (continuous_const.add (continuous_id.smul continuous_const))))).intervalIntegrable 0 1)
          have h0_eq : fq (x0 + (0 : ℝ) • dir) = 0 := by simp [hfq_zero x0 hbase_in]
          have h1_eq : fq (x0 + (1 : ℝ) • dir) = F (sgn / 2, v) := by
            rw [hseg 1]; dsimp only [F]; norm_num
          rw [h0_eq, h1_eq, sub_zero] at hftc
          rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          calc |∫ t in Set.Ioo (0 : ℝ) 1, (dir 0 * d0G (x0 + t • dir) + dir 1 * d1G (x0 + t • dir))|
              ≤ ∫ t in Set.Ioo (0 : ℝ) 1, |dir 0 * d0G (x0 + t • dir) + dir 1 * d1G (x0 + t • dir)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (114 / 10000 : ℝ) * Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) := by
                refine setIntegral_mono_on
                  ((((continuous_const.mul (hd0G_c.comp (continuous_const.add (continuous_id.smul continuous_const)))).add
                    (continuous_const.mul (hd1G_c.comp (continuous_const.add (continuous_id.smul continuous_const))))).abs).continuousOn.integrableOn_compact
                    isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
                  ((continuous_const.mul (hGrad_c.comp
                    (((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const).prodMk
                      ((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const)))).continuousOn.integrableOn_compact
                    isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
                  measurableSet_Ioo fun t _ => ?_
                rw [hseg t]; dsimp only [Grad]
                calc |dir 0 * d0G _ + dir 1 * d1G _|
                    ≤ |dir 0| * |d0G _| + |dir 1| * |d1G _| := by simpa [abs_mul] using abs_add_le (dir 0 * d0G _) (dir 1 * d1G _)
                  _ ≤ (114 / 10000) * |d0G _| + (114 / 10000) * |d1G _| :=
                      add_le_add (mul_le_mul_of_nonneg_right (hdir_bd 0) (abs_nonneg _))
                        (mul_le_mul_of_nonneg_right (hdir_bd 1) (abs_nonneg _))
                  _ = _ := by ring
            _ = _ := integral_const_mul _ _
        have hcomp_c : Continuous (fun p : ℝ × ℝ => Grad ((123 / 125 + (2 / 125) * p.1) * (sgn / 2), (123 / 125 + (2 / 125) * p.1) * p.2)) :=
          hGrad_c.comp (((continuous_const.add (continuous_const.mul continuous_fst)).mul continuous_const).prodMk
            ((continuous_const.add (continuous_const.mul continuous_fst)).mul continuous_snd))
        have hint_p : IntegrableOn (fun p : ℝ × ℝ => Grad ((123 / 125 + (2 / 125) * p.1) * (sgn / 2), (123 / 125 + (2 / 125) * p.1) * p.2))
            (Set.Ioo (0 : ℝ) 1 ×ˢ I0) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hcomp_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
        have hF_c : Continuous (fun v : ℝ => |F (sgn / 2, v)|) :=
          ((hG_c.sub continuous_const).comp (he_cont.comp (continuous_const.prodMk continuous_id))).abs
        have hint_p' : Integrable (fun p : ℝ × ℝ => Grad ((123 / 125 + (2 / 125) * p.1) * (sgn / 2), (123 / 125 + (2 / 125) * p.1) * p.2))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict I0)) := by
          rw [Measure.prod_restrict]; exact hint_p
        have h1 : ∫ v in I0, |F (sgn / 2, v)| ≤
            (114 / 10000 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ v in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) := by
          calc ∫ v in I0, |F (sgn / 2, v)|
              ≤ ∫ v in I0, (114 / 10000 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) :=
                setIntegral_mono_on ((hF_c.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
                  (hint_p'.integral_prod_right.const_mul _) measurableSet_Ioo hpt_rad
            _ = (114 / 10000 : ℝ) * ∫ v in I0, ∫ t in Set.Ioo (0 : ℝ) 1, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) :=
                integral_const_mul _ _
            _ = (114 / 10000 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ v in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) := by
                congr 1; rw [← setIntegral_prod_symm_real hint_p, setIntegral_prod_real hint_p]
        have hscale_v : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ∫ v in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) ≤
              (125 / 123 : ℝ) * ∫ w in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), w) := by
          intro t ht
          let lam : ℝ := 123 / 125 + (2 / 125) * t
          have hlam_lo : 123 / 125 ≤ lam := by dsimp only [lam]; linarith only [ht.1]
          have hlam_hi : lam ≤ 1 := by dsimp only [lam]; linarith only [ht.2]
          have hlam_pos : 0 < lam := by linarith only [hlam_lo]
          have hioo : volume.restrict I0 = volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :=
            Measure.restrict_congr_set Ioo_ae_eq_Ioc
          rw [hioo, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
          have hch := intervalIntegral.integral_comp_mul_left (f := fun w => Grad (lam * (sgn / 2), w))
            (a := -(1 / 2 : ℝ)) (b := 1 / 2) hlam_pos.ne'
          simp only [smul_eq_mul] at hch
          rw [hch, intervalIntegral.integral_of_le (by nlinarith only [hlam_pos])]
          have hsub : Set.Ioc (lam * (-(1 / 2 : ℝ))) (lam * (1 / 2)) ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun w hw =>
            ⟨by nlinarith only [hw.1, hlam_hi], by nlinarith only [hw.2, hlam_hi]⟩
          have hmono := setIntegral_mono_set (f := fun w => Grad (lam * (sgn / 2), w))
            ((hGrad_c.comp ((continuous_const (y := lam * (sgn / 2))).prodMk continuous_id)).continuousOn.integrableOn_compact (μ := volume) isCompact_Icc
              |>.mono_set Set.Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Eventually.of_forall hsub)
          rw [← hioo] at hmono
          have hinv_le : lam⁻¹ ≤ 125 / 123 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith only [hlam_lo]
          have hnn : 0 ≤ ∫ w in I0, Grad (lam * (sgn / 2), w) :=
            setIntegral_nonneg measurableSet_Ioo fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
          calc lam⁻¹ * ∫ w in Set.Ioc (lam * (-(1 / 2 : ℝ))) (lam * (1 / 2)), Grad (lam * (sgn / 2), w)
              ≤ lam⁻¹ * ∫ w in I0, Grad (lam * (sgn / 2), w) := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hlam_pos.le)
            _ ≤ (125 / 123 : ℝ) * ∫ w in I0, Grad (lam * (sgn / 2), w) := mul_le_mul_of_nonneg_right hinv_le hnn
            _ = (125 / 123 : ℝ) * ∫ w in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), w) := by rw [hioo]
        have h2 : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ v in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) ≤
            (125 / 123 : ℝ) * (125 * ∫ u in (if 0 < sgn then Set.Ioc (123 / 250 : ℝ) (1 / 2) else Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250))),
              ∫ w in I0, Grad (u, w)) := by
          have hint_mw : IntegrableOn (fun t : ℝ => ∫ w in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), w)) (Set.Ioo (0 : ℝ) 1) volume := by
            have hcomp_mw : IntegrableOn (fun p : ℝ × ℝ => Grad ((123 / 125 + (2 / 125) * p.1) * (sgn / 2), p.2))
                (Set.Ioo (0 : ℝ) 1 ×ˢ I0) (volume.prod volume) := by
              rw [← Measure.volume_eq_prod]
              exact ((hGrad_c.comp (((continuous_const.add (continuous_const.mul continuous_fst)).mul continuous_const).prodMk continuous_snd)).continuousOn.integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
            rw [IntegrableOn, ← Measure.prod_restrict] at hcomp_mw
            exact hcomp_mw.integral_prod_left
          have hstep1 : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ v in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), (123 / 125 + (2 / 125) * t) * v) ≤
              (125 / 123 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, ∫ w in I0, Grad ((123 / 125 + (2 / 125) * t) * (sgn / 2), w) := by
            rw [← integral_const_mul]
            exact setIntegral_mono_on hint_p'.integral_prod_left (hint_mw.const_mul _) measurableSet_Ioo hscale_v
          refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          have hsgn_ne : sgn / 125 ≠ 0 := by
            rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> norm_num
          have hlin_u : ∀ t : ℝ, (123 / 125 + (2 / 125) * t) * (sgn / 2) = (sgn / 125) * t + (123 * sgn / 250) := fun t => by ring
          simp_rw [hlin_u]
          have hioo01 : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
            Measure.restrict_congr_set Ioo_ae_eq_Ioc
          rw [hioo01, ← intervalIntegral.integral_of_le zero_le_one]
          have hch_t := intervalIntegral.integral_comp_mul_add (f := fun u => ∫ w in I0, Grad (u, w))
            (a := (0 : ℝ)) (b := 1) hsgn_ne (123 * sgn / 250)
          simp only [smul_eq_mul] at hch_t
          rw [hch_t]
          rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
          · norm_num
            rw [intervalIntegral.integral_of_le (by norm_num : (123 / 250 : ℝ) ≤ 1 / 2)]
          · norm_num
            rw [intervalIntegral.integral_symm, mul_neg, neg_neg, intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ -(123 / 250))]
        have hnn : 0 ≤ ∫ u in (if 0 < sgn then Set.Ioc (123 / 250 : ℝ) (1 / 2) else Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250))),
            ∫ w in I0, Grad (u, w) :=
          setIntegral_nonneg (by split_ifs <;> exact measurableSet_Ioc) fun _ _ =>
            setIntegral_nonneg measurableSet_Ioo fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith only [h1, h2, hnn]
      rw [hL_eq, hGrad_eq]
      have hF_c1 : Continuous (fun v : ℝ => |F (1 / 2, v)|) :=
        ((hG_c.sub continuous_const).comp (he_cont.comp (continuous_const.prodMk continuous_id))).abs
      have hF_c2 : Continuous (fun v : ℝ => |F (-(1 / 2), v)|) :=
        ((hG_c.sub continuous_const).comp (he_cont.comp (continuous_const.prodMk continuous_id))).abs
      have hint_L : IntegrableOn (fun v => ∫ u in (-(1 / 2 : ℝ))..(1 / 2), F (u, v) * sawtoothh δ (q.center 0 + c * u - s * v)) I0 volume := by
        have hcomp : (fun t : Fin 2 → ℝ => fq (e t) * sawtoothh δ ((e t) 0)) =
            (fun p : ℝ × ℝ => F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) ∘ fin2EquivProd := by
          funext t; simp only [Function.comp_apply, F, ← he_x0, vec2_fin2EquivProd]
        have h2 := (he_mp.integrableOn_comp_preimage e.measurableEmbedding (s := q.openRegion)).mpr hint_fq
        rw [hpre_q, ← hpre2] at h2
        have h3 : IntegrableOn (fun p : ℝ × ℝ => F p * sawtoothh δ (q.center 0 + c * p.1 - s * p.2)) (I0 ×ˢ I0) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (fin2EquivProd_measurePreserving.integrableOn_comp_preimage fin2EquivProd.measurableEmbedding (s := I0 ×ˢ I0)).mp (hcomp ▸ h2)
        rw [IntegrableOn, ← Measure.prod_restrict] at h3
        have h3' : IntegrableOn (fun v => ∫ u in I0, F (u, v) * sawtoothh δ (q.center 0 + c * u - s * v)) I0 volume :=
          h3.integral_prod_right
        refine h3'.congr_fun (fun v _ => ?_) measurableSet_Ioo
        have hioo : volume.restrict I0 = volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :=
          Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))
        dsimp only; rw [hioo, ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
      have hGrad_int2 : IntegrableOn Grad (I0 ×ˢ I0) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hGrad_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      have hint_R1 : IntegrableOn (fun v => |F (1 / 2, v)|) I0 volume :=
        (hF_c1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have hint_R2 : IntegrableOn (fun v => |F (-(1 / 2), v)|) I0 volume :=
        (hF_c2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have hint_R3 : IntegrableOn (fun v => ∫ u in I0, Grad (u, v)) I0 volume := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hGrad_int2
        exact hGrad_int2.integral_prod_right
      have hmon := setIntegral_mono_on hint_L (((hint_R1.add hint_R2).add hint_R3).const_mul _) measurableSet_Ioo hslice_ibp
      simp only [Pi.add_apply] at hmon
      rw [integral_const_mul,
        integral_add (show IntegrableOn (fun v => |F (1 / 2, v)| + |F (-(1 / 2), v)|) I0 volume from hint_R1.add hint_R2) hint_R3,
        integral_add hint_R1 hint_R2] at hmon
      have hb1 := hbdry_side 1 (by norm_num)
      have hb2 := hbdry_side (-1) (by norm_num)
      norm_num at hb1 hb2
      have hGrad_ioc : IntegrableOn (fun u => ∫ w in I0, Grad (u, w)) (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
        have h1 : IntegrableOn Grad (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ I0) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hGrad_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
        rw [IntegrableOn, ← Measure.prod_restrict] at h1
        exact h1.integral_prod_left
      have hdisj_sum : (∫ u in Set.Ioc (123 / 250 : ℝ) (1 / 2), ∫ w in I0, Grad (u, w)) +
          (∫ u in Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250)), ∫ w in I0, Grad (u, w)) ≤
          ∫ v in I0, ∫ u in I0, Grad (u, v) := by
        have hsub1 : Set.Ioc (123 / 250 : ℝ) (1 / 2) ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun u hu => ⟨by linarith only [hu.1], hu.2⟩
        have hsub2 : Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250)) ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun u hu => ⟨hu.1, by linarith only [hu.2]⟩
        have hdisj : Disjoint (Set.Ioc (123 / 250 : ℝ) (1 / 2)) (Set.Ioc (-(1 / 2 : ℝ)) (-(123 / 250))) :=
          Set.disjoint_left.mpr fun u h1 h2 => by linarith only [h1.1, h2.2]
        rw [← setIntegral_union hdisj measurableSet_Ioc (hGrad_ioc.mono_set hsub1) (hGrad_ioc.mono_set hsub2)]
        have hmono_u := setIntegral_mono_set hGrad_ioc
          (Eventually.of_forall fun _ => setIntegral_nonneg measurableSet_Ioo fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Eventually.of_forall (Set.union_subset hsub1 hsub2))
        have hioo_half : volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) = volume.restrict I0 :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [hioo_half] at hmono_u
        have hswap : ∫ u in I0, ∫ w in I0, Grad (u, w) = ∫ v in I0, ∫ u in I0, Grad (u, v) := by
          rw [← setIntegral_prod_real hGrad_int2, setIntegral_prod_symm_real hGrad_int2]
        exact hmono_u.trans_eq hswap
      have hgrad_nn : 0 ≤ ∫ v in I0, ∫ u in I0, Grad (u, v) :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ => setIntegral_nonneg measurableSet_Ioo fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith only [hmon, hb1, hb2, hdisj_sum, hδ1, hgrad_nn]
    rw [hsplit_q]; linarith only [hconst_bd, hcollar_bd]
  -- Sum over all `q ∈ P.squares` and compare `hI_low` with `hI_split`
  have hsum_bd : ∑ q ∈ P.squares, ∫ x in q.openRegion, G x * sawtoothh δ (x 0) ≤
      ((1 - δ) / δ) * (∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2) +
      (174 / 100 : ℝ) * (1 - δ) * ((∫ x, |d0G x|) + (∫ x, |d1G x|)) := by
    have h1 := Finset.sum_le_sum hsq_bd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter] at h1
    have hsum_grad : ∑ q ∈ P.squares, ∫ x in q.openRegion, (|d0G x| + |d1G x|) ≤ (∫ x, |d0G x|) + (∫ x, |d1G x|) := by
      have hi0 : Integrable (fun x => |d0G x|) volume := hg0.2.1.neg.abs
      have hi1 : Integrable (fun x => |d1G x|) volume := hg1.2.1.neg.abs
      have hint_sum : Integrable (fun x => |d0G x| + |d1G x|) volume := hi0.add hi1
      rw [← integral_biUnion_finset P.squares (fun q _ => q.openRegion_measurableSet) P.pairwiseDisjoint
        (fun q _ => hint_sum.integrableOn)]
      exact (setIntegral_le_integral hint_sum (Eventually.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (integral_add hi0 hi1)
    nlinarith only [h1, hsum_grad, hδ1]
  have hd0_le : ∫ x, |d0G x| ≤ C_con * (D / τ) := by
    have h := hg0.2.2
    have heq : (fun x => |d0G x|) = fun x => |smoothTileField_d1 P w 0 x| := funext fun x => abs_neg _
    rw [heq]; calc ∫ x, |smoothTileField_d1 P w 0 x| ≤ C_con * (1 / τ) * D := h
      _ = C_con * (D / τ) := by ring
  have hd1_le : ∫ x, |d1G x| ≤ C_con * (D / τ) := by
    have h := hg1.2.2
    have heq : (fun x => |d1G x|) = fun x => |smoothTileField_d1 P w 1 x| := funext fun x => abs_neg _
    rw [heq]; calc ∫ x, |smoothTileField_d1 P w 1 x| ≤ C_con * (1 / τ) * D := h
      _ = C_con * (D / τ) := by ring
  have hcomb : (1 - δ) * L ≤ D + 4 * (1 - δ) * C_con * (D / τ) +
      ((1 - δ) / δ) * ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 := by
    have h0nn : 0 ≤ C_con * (D / τ) := mul_nonneg C_con_pos.le (div_nonneg (wastedArea_nonneg P) hτ0.le)
    nlinarith only [hI_low, hI_split, hV_bd, hsum_bd, hd0_le, hd1_le, hδ1, h0nn]
  have h1d : 1 / 2 ≤ 1 - δ := by linarith only [hδ1]
  have h1d_pos : 0 < 1 - δ := by linarith only [h1d]
  have hdiv := div_le_div_of_nonneg_right hcomb h1d_pos.le
  rw [mul_div_cancel_left₀ _ h1d_pos.ne'] at hdiv
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  have hD2 : D / (1 - δ) ≤ 2 * D := by rw [div_le_iff₀ h1d_pos]; nlinarith only [hD_nn, h1d]
  have hterm2 : 4 * (1 - δ) * C_con * (D / τ) / (1 - δ) ≤ C_AS * (D / τ) := by
    rw [show 4 * (1 - δ) * C_con * (D / τ) / (1 - δ) = 4 * C_con * (D / τ) by field_simp [h1d_pos.ne']]
    unfold C_AS; nlinarith only [C_con_pos, div_nonneg hD_nn hτ0.le]
  have hterm3 : ((1 - δ) / δ) * (∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2) / (1 - δ) =
      (1 / δ) * ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 := by
    field_simp [h1d_pos.ne', hδ0.ne']
  rw [add_div, add_div, hterm3] at hdiv
  linarith only [hdiv, hD2, hterm2]

/-- **Projection Surplus Inequality (`projection_surplus_ineq`)**: setting `τ := 4 * C_AS * D / L`,
whenever `τ ≤ 1 / 20`, we have `(3 / 4) * L * δ ≤ D + ∑_{unsignedTilt ≤ 2 τ} (unsignedTilt)^2`. -/
theorem projection_surplus_ineq {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ))
    (hD_pos : 0 < wastedArea P)
    (hτ1 : 4 * C_AS * wastedArea P / ((k : ℝ) - δ) ≤ 1 / 20) :
    let L := (k : ℝ) - δ
    let D := wastedArea P
    let τ := 4 * C_AS * D / L
    (3 / 4 : ℝ) * L * δ ≤ D +
      ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ),
        (unsignedTilt q.angle) ^ 2 := by
  intro L D τ
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hτ0 : 0 < τ := div_pos (mul_pos (mul_pos (by norm_num) C_AS_pos) hD_pos) hL_pos
  have hraw := projection_surplus_raw hk hδ0 hδ1 hτ0 hτ1 P
  dsimp only at hraw
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hcancel : C_AS * (D / τ) = L / 4 := by
    dsimp only [τ]; field_simp [C_AS_pos.ne', hD_ne, hL_pos.ne']
  change L ≤ 2 * D + C_AS * (D / τ) + _ at hraw
  rw [hcancel] at hraw
  have hmul := mul_le_mul_of_nonneg_left hraw hδ0.le
  have hsum_c : δ * (1 / δ * ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2) =
      ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 := by
    rw [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul]
  rw [mul_add, mul_add, hsum_c] at hmul
  have h2d : δ * (2 * D) ≤ D := by nlinarith only [hδ1, hD_pos]
  linarith only [hmul, h2d]

/-- Explicit uniform waste floor constant `c_floor`. -/
def c_floor : ℝ := min (1 / 2) (min (3 / (160 * C_AS)) (min (1 / 16) (1 / (5 * C_con))))

theorem c_floor_pos : 0 < c_floor := by
  unfold c_floor
  have h1 := C_AS_pos; have h2 := C_con_pos
  exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))

/-- **Uniform Wasted-Area Floor (`wastedArea_pos_floor`)**: for every `k ≥ 2`, `δ ∈ (0, 1/2]`,
and packing `P : Packing (k - δ)`, `c_floor ≤ wastedArea P`. -/
theorem wastedArea_pos_floor {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (P : Packing ((k : ℝ) - δ)) : c_floor ≤ wastedArea P := by
  let L : ℝ := (k : ℝ) - δ
  let D : ℝ := wastedArea P
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_ge : (3 / 2 : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hD_nn : 0 ≤ D := wastedArea_nonneg P
  -- Case 1: `δ ≤ 1 / (4 * k)` — integer cardinality forces `|P.squares| ≤ k^2 - 1`
  by_cases htiny : δ ≤ 1 / (4 * (k : ℝ))
  · have hL2_lt : L ^ 2 < (k : ℝ) ^ 2 := by dsimp only [L]; nlinarith only [hkR, hδ0, hδ1]
    have hcard_lt : (P.squares.card : ℝ) < (k : ℝ) ^ 2 := by
      have : (P.squares.card : ℝ) ≤ L ^ 2 := by unfold D wastedArea at hD_nn; linarith only [hD_nn]
      linarith only [this, hL2_lt]
    have hcard_nat : P.squares.card < k ^ 2 := by exact_mod_cast hcard_lt
    have hcard_le : (P.squares.card : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
      have h1 : P.squares.card + 1 ≤ k ^ 2 := hcard_nat
      have h2 : (P.squares.card : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by exact_mod_cast h1
      linarith only [h2]
    have hL2_gt : (k : ℝ) ^ 2 - 1 / 2 ≤ L ^ 2 := by
      have hkδ : 2 * (k : ℝ) * δ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left htiny (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
        have hcalc : 2 * (k : ℝ) * (1 / (4 * (k : ℝ))) = 1 / 2 := by field_simp [(by linarith only [hkR] : (k : ℝ) ≠ 0)]; ring
        linarith only [this, hcalc]
      dsimp only [L]; nlinarith only [hkδ, sq_nonneg δ]
    have hD_half : 1 / 2 ≤ D := by unfold D wastedArea; linarith only [hcard_le, hL2_gt]
    exact (min_le_left _ _).trans hD_half
  -- Case 2: `δ > 1 / (4 * k)`
  push Not at htiny
  have hD_pos : 0 < D := by
    by_contra h0; push Not at h0
    have hD0 : D = 0 := le_antisymm h0 hD_nn
    -- If `D = 0`, then `L^2 = P.squares.card ∈ ℕ`, but `(k - 1)^2 < L^2 < k^2` fails only if `L^2 = m` — wait, use `projection_surplus_raw` with `τ = 1/20`!
    have hraw := projection_surplus_raw hk hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 20) le_rfl P
    have hsob := tilt_energy_bound hL_pos P
    rw [show wastedArea P = 0 from hD0] at hraw hsob
    have hsin0 : ∀ q ∈ P.squares, sinTilt q.angle = 0 := fun q hq => by
      have h1 : (sinTilt q.angle) ^ 2 ≤ ∑ q' ∈ P.squares, (sinTilt q'.angle) ^ 2 :=
        Finset.single_le_sum (f := fun q' : UnitSquare => (sinTilt q'.angle) ^ 2) (fun _ _ => sq_nonneg _) hq
      have h2 : (sinTilt q.angle) ^ 2 ≤ 0 := by linarith only [h1, hsob]
      nlinarith only [h2, sq_nonneg (sinTilt q.angle)]
    have hθ0 : ∀ q ∈ P.squares, unsignedTilt q.angle = 0 := fun q hq => by
      have hb := unsignedTilt_bounds q.angle
      have h1 := hb.2.2.2.2.2; rw [hsin0 q hq, mul_zero] at h1
      linarith only [hb.1, h1]
    have hsum0 : ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * (1 / 20 : ℝ)), (unsignedTilt q.angle) ^ 2 = 0 :=
      Finset.sum_eq_zero fun q hq => by rw [hθ0 q (Finset.mem_filter.mp hq).1, zero_pow (by norm_num)]
    rw [hsum0] at hraw; norm_num at hraw; linarith only [hraw, hL_pos]
  let τ := 4 * C_AS * D / L
  by_cases hτ_big : (1 / 20 : ℝ) < τ
  · have hD_big : 3 / (160 * C_AS) ≤ D := by
      have h1 : (1 / 20 : ℝ) * L < 4 * C_AS * D := (lt_div_iff₀ hL_pos).mp hτ_big
      rw [div_le_iff₀ (mul_pos (by norm_num) C_AS_pos)]
      nlinarith only [h1, hL_ge, C_AS_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans hD_big
  · push Not at hτ_big
    have hps := projection_surplus_ineq hk hδ0 hδ1 P hD_pos hτ_big
    have hsob := tilt_energy_bound hL_pos P
    have hθ_sin : ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2 ≤
        4 * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 := by
      calc ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (unsignedTilt q.angle) ^ 2
          ≤ ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), 4 * (sinTilt q.angle) ^ 2 :=
            Finset.sum_le_sum fun q _ => by
              have hb := unsignedTilt_bounds q.angle
              have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
              have hle : unsignedTilt q.angle ≤ 2 * sinTilt q.angle := by nlinarith only [hb.2.2.2.2.2, hpi, (sinTilt_bounds q.angle).1]
              nlinarith only [hb.1, hle]
        _ = 4 * ∑ q ∈ P.squares.filter (fun q => unsignedTilt q.angle ≤ 2 * τ), (sinTilt q.angle) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 4 * ∑ q ∈ P.squares, (sinTilt q.angle) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (by norm_num)
    have hLδ_ge : (9 / 64 : ℝ) ≤ (3 / 4 : ℝ) * L * δ := by
      have hL_k : (3 / 4 : ℝ) * (k : ℝ) ≤ L := by dsimp only [L]; linarith only [hkR, hδ1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
      have h1 : (1 / 4 : ℝ) < (k : ℝ) * δ := by
        have := mul_lt_mul_of_pos_left htiny hk_pos
        rwa [show (k : ℝ) * (1 / (4 * (k : ℝ))) = 1 / 4 by field_simp [hk_pos.ne']] at this
      nlinarith only [hL_k, h1, hδ0]
    have hquad : (9 / 64 : ℝ) ≤ D + 4 * C_sob * D ^ 2 := by linarith only [hLδ_ge, hps, hθ_sin, hsob]
    by_contra hlt; push Not at hlt
    have hD1 : D < 1 / 16 := hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hD2 : D < 1 / (5 * C_con) := hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hprod : 4 * C_sob * D ^ 2 ≤ (1 / 16 : ℝ) := by
      have h1 : D * (5 * C_con) < 1 := (lt_div_iff₀ (by have := C_con_pos; positivity)).mp hD2
      have hnn : 0 ≤ D * (5 * C_con) := mul_nonneg hD_nn (by have := C_con_pos; positivity)
      have hsq : (D * (5 * C_con)) ^ 2 ≤ 1 := by nlinarith only [h1, hnn]
      unfold C_sob
      have heq_s : 4 * ((26 / 100 : ℝ) * C_con ^ 2) * D ^ 2 = (26 / 625 : ℝ) * (D * (5 * C_con)) ^ 2 := by ring
      nlinarith only [hsq, heq_s]
    linarith only [hquad, hD1, hprod]

end SquarePacking
