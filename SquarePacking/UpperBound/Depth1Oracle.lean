module

public import SquarePacking.UpperBound.OdeGlide

/-!
# Depth-1 ODE-Glide Affine Wall Oracles (`SquarePacking.UpperBound.Depth1Oracle`)

Instantiates the ODE-glide integer trapezoid engine (`OdeCfg.packTrapezoidInt_ode`) with
parameters `nm = 3`, `r = 46/100`, `T0 = (7/5) * √z_w`, backed by `wallOracleLin_depth0`, to
produce three concrete Depth-1 affine wall oracles across slope cutoffs `1/100`, `1/225`, and
`1/2500`:
- `wallOracleLin_depth1_wide` (`s_hi ≤ 1 / 100`): `χ_min = 16 / s_lo`, `c_w = (75 / 10) √s_hi`, `ov_w = 18 / s_lo`;
- `wallOracleLin_depth1_mid` (`s_hi ≤ 1 / 225`): `χ_min = 16 / s_lo`, `c_w = (63 / 10) √s_hi`, `ov_w = 14 / s_lo`;
- `wallOracleLin_depth1` (`s_hi ≤ 1 / 2500`): `χ_min = 16 / s_lo`, `c_w = (56 / 10) √s_hi`, `ov_w = 11 / s_lo`.
-/

@[expose] public section

noncomputable section

namespace SquarePacking.UpperBound

open Set BigOperators

/-- Flat rational certificate decoupling intermediate bounds in `odeCfg_depth1_eval` so each
cutoff (`1/100`, `1/225`, `1/2500`) discharges by fast depth-1 `norm_num`. -/
private structure D1Cert where
  u_max : ℝ
  q_lo : ℝ
  sMin_lo : ℝ
  beta_hi : ℝ
  err_c : ℝ
  Pz_lo : ℝ
  PzAdv_lo : ℝ
  M0_z : ℝ
  M1Lo_z : ℝ
  M1Hi_z : ℝ
  MKHi_z : ℝ
  wEta_hi : ℝ
  eRT_hi : ℝ
  wRCap_u : ℝ
  wSlab_z : ℝ
  LSeg_u3 : ℝ
  chi_bd : ℝ
  c_bd : ℝ
  w_bd : ℝ

private structure D1Cert.Valid (p : D1Cert) : Prop where
  hu_pos : 0 < p.u_max
  hu_le : p.u_max ≤ 1 / 10
  hq_lo_ge : 49 / 100 ≤ p.q_lo
  hq_lo_le : p.q_lo ≤ 1 / ((1 + (49 / 50 : ℝ) * p.u_max ^ 2) * (2 + (49 / 50 : ℝ) * p.u_max ^ 2))
  hsMin_ge : 93 / 100 ≤ p.sMin_lo
  hsMin_le : p.sMin_lo ≤ 1 - ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3) / (7 / 5 : ℝ)) * p.u_max
  hbeta_lo : 1 + (7 / 10 : ℝ) * p.u_max + ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3) / (7 / 5 : ℝ)) * p.u_max ≤ p.beta_hi
  hbeta_le : p.beta_hi ≤ 115 / 100
  herr_lo : (49 / 50 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3) + (7 / 5 : ℝ) * p.beta_hi * p.u_max +
    2 * ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3)) ≤ p.err_c
  herr_le : p.err_c ≤ 31 / 10
  hPz_ge : 29 / 10 ≤ p.Pz_lo
  hPz_le : p.Pz_lo ≤ (1 - p.u_max ^ 2 * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) / (3 - p.err_c * p.u_max ^ 2)) *
    (3 - p.err_c * p.u_max ^ 2) / (1 + (49 / 50 : ℝ) * p.u_max ^ 2)
  hPzAdv_ge : 28 / 10 ≤ p.PzAdv_lo
  hPzAdv_le : p.PzAdv_lo ≤ p.Pz_lo - (14 / 5 : ℝ) * p.u_max ^ 3
  hM0_lo : (3 / 2 : ℝ) / (p.q_lo * (49 / 25 : ℝ)) + p.u_max ^ 2 ≤ p.M0_z
  hM1Lo_le : p.M1Lo_z ≤ (3 - p.err_c * p.u_max ^ 2) / (49 / 50 : ℝ) - p.u_max ^ 2
  hM1Hi_lo : (3 + p.u_max ^ 2) / (p.q_lo * ((7 / 5 : ℝ) * p.sMin_lo) ^ 2) + p.u_max ^ 2 ≤ p.M1Hi_z
  hMKHi_lo : (3 + p.u_max ^ 2) / (p.q_lo * (637 / 1000 : ℝ) ^ 2) + p.u_max ^ 2 ≤ p.MKHi_z
  hwEta_lo : 1 + (7 / 10 : ℝ) * p.u_max * (1 + (7 / 5 : ℝ) * p.u_max ^ 3) ≤ p.wEta_hi
  heRT_lo : p.wEta_hi + p.u_max ^ 2 * p.beta_hi ≤ p.eRT_hi
  hwRCap_lo : 2 * p.u_max + p.beta_hi * ((7 / 5 : ℝ) * p.u_max ^ 2) + (7 / 5 : ℝ) * (p.MKHi_z + 2 * p.u_max ^ 2) ≤ p.wRCap_u
  hwSlab_nn : 0 ≤ p.wSlab_z
  hwSlab_lo :
    p.M0_z * p.beta_hi * ((7 / 5 : ℝ) * p.u_max) +
    ((3 / 2 : ℝ) + (49 / 50 : ℝ) * p.u_max ^ 2) * ((7 / 5 : ℝ) * p.u_max) * p.wEta_hi +
    (1 / 2 : ℝ) * (p.eRT_hi * ((7 / 5 : ℝ) * p.u_max)) ^ 2 +
    (((3 + p.u_max ^ 2) + (49 / 50 : ℝ) * p.u_max ^ 2) * p.wEta_hi + p.beta_hi * p.u_max ^ 2 +
      (1 / 2 : ℝ) * p.eRT_hi ^ 2 * ((7 / 5 : ℝ) * p.u_max)) / p.q_lo ^ 2 * (489 / 500 : ℝ) +
    (3 + p.u_max ^ 2) * p.beta_hi / p.q_lo ^ 3 * (727 / 500 : ℝ) +
    (1 / 2 + (7 / 5 : ℝ) * p.u_max) * (p.MKHi_z - p.M1Lo_z) +
    p.u_max / p.q_lo ^ 2 * (1169 / 1000 : ℝ) +
    1 / (8 * p.sMin_lo * p.q_lo ^ 2) * (727 / 500 : ℝ) +
    ((1 / 2 : ℝ) * ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3)) + 49 / 50 +
      (1 / 2 : ℝ) * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) ^ 2) * p.u_max ^ 4 +
    (1 / 2 + (7 / 5 : ℝ) * p.u_max) * (p.M1Hi_z + 2 * p.u_max ^ 2 + (p.MKHi_z + 2 * p.u_max ^ 2)) +
    4 * (p.u_max ^ 2 + p.u_max / (8 * (637 / 1000 : ℝ))) +
    (1 + p.u_max ^ 2) * p.u_max ^ 2 +
    p.wRCap_u * ((1 + (7 / 5 : ℝ) * p.u_max ^ 3) * p.u_max + (1 / 2 : ℝ) * p.wRCap_u * p.u_max ^ 2) +
    (7 / 5 : ℝ) * p.u_max ^ 3 ≤ p.wSlab_z
  hLSeg_pos : 0 < p.LSeg_u3
  hLSeg_le : p.LSeg_u3 ≤ (p.PzAdv_lo / ((1 / 4 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3))) *
    (3 * p.sMin_lo ^ 3 / (1 + p.sMin_lo + p.sMin_lo ^ 2)) *
    ((1 / ((46 / 100 : ℝ) * (7 / 5 : ℝ)) ^ 3 - 1 / ((7 / 5 : ℝ) * p.sMin_lo) ^ 3) / 3)
  hchi_bd : (1 + (7 / 5 : ℝ) * p.u_max ^ 3) * (p.MKHi_z + 4 * p.u_max ^ 2) +
    2 * p.u_max ^ 4 + 4 * p.u_max ^ 2 ≤ p.chi_bd
  hcFull_bd : p.wSlab_z / p.LSeg_u3 ≤ p.c_bd
  hcPart_bd :
    (1 + (49 / 50 : ℝ) * p.u_max ^ 2) * p.wEta_hi * (7 / 5 : ℝ) +
    p.beta_hi * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) / (p.q_lo * (637 / 1000 : ℝ)) +
    (1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * p.u_max / p.Pz_lo +
    ((1 + (49 / 50 : ℝ) * p.u_max ^ 2) * p.wEta_hi * ((7 / 5 : ℝ) * p.u_max ^ 2) +
      p.beta_hi * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) * p.u_max ^ 2 / (p.q_lo * (637 / 1000 : ℝ)) +
      p.u_max + 1 / (8 * (637 / 1000 : ℝ))) / p.Pz_lo +
    (1 / 2 + (7 / 5 : ℝ) * p.u_max) * ((3 + p.u_max ^ 2) * (7 / 5 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3) / (p.sMin_lo ^ 2 * p.Pz_lo) +
      (p.err_c + 1) * p.u_max / (p.q_lo * (637 / 1000 : ℝ) ^ 2 * p.Pz_lo) + p.u_max / p.Pz_lo) ≤ p.c_bd
  hwFix1_bd :
    (1 + (49 / 50 : ℝ) * p.u_max ^ 2) * p.wEta_hi * ((7 / 5 : ℝ) * p.u_max ^ 3) +
    p.beta_hi * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) * p.u_max ^ 3 / (p.q_lo * (7 / 5 : ℝ)) +
    (1 / 2 : ℝ) * (p.eRT_hi * ((7 / 5 : ℝ) * p.u_max)) ^ 2 +
    ((1 / 2 : ℝ) * ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3)) + 49 / 50 +
      (1 / 2 : ℝ) * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) ^ 2) * p.u_max ^ 4 +
    (1 / 2 + (7 / 5 : ℝ) * p.u_max) * (p.M1Hi_z + 2 * p.u_max ^ 2 + (p.MKHi_z + 2 * p.u_max ^ 2)) +
    4 * (p.u_max ^ 2 + p.u_max / (8 * (637 / 1000 : ℝ))) +
    (1 + p.u_max ^ 2) * p.u_max ^ 2 +
    p.wRCap_u * ((1 + (7 / 5 : ℝ) * p.u_max ^ 3) * p.u_max + (1 / 2 : ℝ) * p.wRCap_u * p.u_max ^ 2) +
    (7 / 5 : ℝ) * p.u_max ^ 3 ≤ p.w_bd
  hwFix2_bd :
    (1 + (1 / 2 : ℝ) * p.u_max ^ 2) *
    (((7 / 5 : ℝ) * (p.M0_z + 2 * p.u_max ^ 2) + p.beta_hi * ((7 / 5 : ℝ) * p.u_max ^ 2) + 8 * p.u_max) * p.u_max) ≤ p.w_bd

/-- Depth-1 ODE configuration at slope `z_w` (`nm = 3`, `r = 46/100`, `T0 = (7/5) √z_w`). -/
private def d1Cfg (z_w : ℝ) : OdeCfg :=
  { T0 := (7 / 5 : ℝ) * Real.sqrt z_w
    r := 46 / 100
    nm := 3
    z := z_w
    χ_w := 0
    c_w := 1 / 2 + (7 / 5 : ℝ) * Real.sqrt z_w
    ov_w := 1 + 1 / (8 * ((637 / 1000 : ℝ) * Real.sqrt z_w)) }

private structure D1Core (p : D1Cert) (z_w : ℝ) : Prop where
  hV : (d1Cfg z_w).Valid
  hlam_ge1 : 1 < (d1Cfg z_w).lam0
  hlam_le : (d1Cfg z_w).lam0 ≤ 1 + (49 / 50 : ℝ) * p.u_max ^ 2
  hqLoC_ge : p.q_lo ≤ (d1Cfg z_w).qLoC
  hd0_ge1 : 1 ≤ (d1Cfg z_w).d0
  hd0_le : (d1Cfg z_w).d0 ≤ 1 + (7 / 5 : ℝ) * p.u_max ^ 3
  hsMin_ge : p.sMin_lo ≤ (d1Cfg z_w).sMin
  hTend_ge : (637 / 1000 : ℝ) * Real.sqrt z_w ≤ (d1Cfg z_w).TendLo
  hbeta_le : (d1Cfg z_w).betaT ≤ p.beta_hi
  herr_le : (d1Cfg z_w).errHi ≤ p.err_c * Real.sqrt z_w ^ 2
  herr_nn : 0 ≤ (d1Cfg z_w).errHi
  hnmHi_eq : (d1Cfg z_w).nmHi = 3 + z_w
  hnmHi_le : (d1Cfg z_w).nmHi ≤ 3 + p.u_max ^ 2
  hPz_ge : p.Pz_lo ≤ (d1Cfg z_w).PzLo
  hM0_z : (d1Cfg z_w).M0Hi * z_w ≤ p.M0_z
  hchi_le : (d1Cfg z_w).chiNeed ≤ p.chi_bd / z_w
  hwEta_le : (d1Cfg z_w).wEtaT ≤ p.wEta_hi
  hwEta_nn : 0 ≤ (d1Cfg z_w).wEtaT
  heRT_le : (d1Cfg z_w).eRT ≤ p.eRT_hi
  heRT_nn : 0 ≤ (d1Cfg z_w).eRT
  hwTerm_le : (d1Cfg z_w).wTerm * z_w ≤
    ((1 / 2 : ℝ) * ((2401 / 2500 : ℝ) * (1 + (7 / 5 : ℝ) * p.u_max ^ 3)) + 49 / 50 +
      (1 / 2 : ℝ) * (1 + (49 / 50 : ℝ) * p.u_max ^ 2) ^ 2) * p.u_max ^ 4
  hwWall_le : (d1Cfg z_w).wWall * z_w ≤
    (1 / 2 + (7 / 5 : ℝ) * p.u_max) * (p.M1Hi_z + 2 * p.u_max ^ 2 + (p.MKHi_z + 2 * p.u_max ^ 2)) +
      4 * (p.u_max ^ 2 + p.u_max / (8 * (637 / 1000 : ℝ)))
  hwCap_le : (d1Cfg z_w).wCap * z_w ≤
    (1 + p.u_max ^ 2) * p.u_max ^ 2 +
      p.wRCap_u * ((1 + (7 / 5 : ℝ) * p.u_max ^ 3) * p.u_max + (1 / 2 : ℝ) * p.wRCap_u * p.u_max ^ 2) +
      (7 / 5 : ℝ) * p.u_max ^ 3
  hcFull_le : (d1Cfg z_w).cFull ≤ (p.wSlab_z / p.LSeg_u3) * Real.sqrt z_w

private theorem d1Cfg_core (p : D1Cert) (hp : p.Valid) {z_w : ℝ} (hz0 : 0 < z_w)
    (hzw_le : z_w ≤ p.u_max ^ 2) : D1Core p z_w := by
  let u : ℝ := Real.sqrt z_w
  let u_max : ℝ := p.u_max
  let lam_hi : ℝ := 1 + (49 / 50 : ℝ) * u_max ^ 2
  let q_lo : ℝ := p.q_lo
  let d0_hi : ℝ := 1 + (7 / 5 : ℝ) * u_max ^ 3
  let kap_c : ℝ := (2401 / 2500 : ℝ) * d0_hi
  let rho_hi : ℝ := (kap_c / (7 / 5 : ℝ)) * u_max
  let sMin_lo : ℝ := p.sMin_lo
  let Tend_c : ℝ := 637 / 1000
  let beta_hi : ℝ := p.beta_hi
  let err_c : ℝ := p.err_c
  let err_hi : ℝ := err_c * u_max ^ 2
  let nmLo_lo : ℝ := 3 - err_hi
  let nmHi_hi : ℝ := 3 + u_max ^ 2
  let MZ_lo : ℝ := nmLo_lo / (u_max ^ 2 * lam_hi)
  let Pz_lo : ℝ := p.Pz_lo
  let PzAdv_lo : ℝ := p.PzAdv_lo
  let M0_z : ℝ := p.M0_z
  let M1Lo_z : ℝ := p.M1Lo_z
  let M1Hi_z : ℝ := p.M1Hi_z
  let MKHi_z : ℝ := p.MKHi_z
  let I3_z : ℝ := 489 / 500
  let I4_u3 : ℝ := 1169 / 1000
  let I5_u4 : ℝ := 727 / 500
  let wEta_hi : ℝ := p.wEta_hi
  let eRT_hi : ℝ := p.eRT_hi
  let wBlk0_z : ℝ := M0_z * beta_hi * ((7 / 5 : ℝ) * u_max) +
    ((3 / 2 : ℝ) + (49 / 50 : ℝ) * u_max ^ 2) * ((7 / 5 : ℝ) * u_max) * wEta_hi +
    (1 / 2 : ℝ) * (eRT_hi * ((7 / 5 : ℝ) * u_max)) ^ 2
  let cI3_hi : ℝ := ((nmHi_hi + (49 / 50 : ℝ) * u_max ^ 2) * wEta_hi +
    beta_hi * u_max ^ 2 + (1 / 2 : ℝ) * eRT_hi ^ 2 * ((7 / 5 : ℝ) * u_max)) / q_lo ^ 2
  let cI5_z : ℝ := nmHi_hi * beta_hi / q_lo ^ 3
  let wSeam_z : ℝ := (1 / 2 + (7 / 5 : ℝ) * u_max) * (MKHi_z - M1Lo_z) +
    (u_max / q_lo ^ 2) * I4_u3 + (1 / (8 * sMin_lo * q_lo ^ 2)) * I5_u4
  let wTerm_z : ℝ := ((1 / 2 : ℝ) * kap_c + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u_max ^ 4
  let hR_z : ℝ := MKHi_z + 2 * u_max ^ 2
  let wWall_z : ℝ := (1 / 2 + (7 / 5 : ℝ) * u_max) * (M1Hi_z + 2 * u_max ^ 2 + hR_z) +
    4 * (u_max ^ 2 + u_max / (8 * Tend_c))
  let wRCap_u : ℝ := p.wRCap_u
  let wCap_z : ℝ := (1 + u_max ^ 2) * u_max ^ 2 +
    wRCap_u * (d0_hi * u_max + (1 / 2 : ℝ) * wRCap_u * u_max ^ 2) + (7 / 5 : ℝ) * u_max ^ 3
  let wSlab_z : ℝ := p.wSlab_z
  let odeLo_lo : ℝ := 3 * sMin_lo ^ 3 / (1 + sMin_lo + sMin_lo ^ 2)
  let LSeg_u3 : ℝ := p.LSeg_u3
  let chi_z : ℝ := d0_hi * (MKHi_z + 4 * u_max ^ 2) + 2 * u_max ^ 4 + 4 * u_max ^ 2
  have hum_pos : 0 < u_max := hp.hu_pos
  have hum_le : u_max ≤ 1 / 10 := hp.hu_le
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hz0
  have hu_sq : u ^ 2 = z_w := Real.sq_sqrt hz0.le
  have hu_le : u ≤ u_max := by
    calc u = Real.sqrt z_w := rfl
      _ ≤ Real.sqrt (u_max ^ 2) := Real.sqrt_le_sqrt hzw_le
      _ = u_max := Real.sqrt_sq hum_pos.le
  have hu_le10 : u ≤ 1 / 10 := hu_le.trans hum_le
  have hu2_le : u ^ 2 ≤ u_max ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
  have hu3_le : u ^ 3 ≤ u_max ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
  have hu4_le : u ^ 4 ≤ u_max ^ 4 := pow_le_pow_left₀ hu_pos.le hu_le 4
  have hum2_le : u_max ^ 2 ≤ 1 / 100 := by nlinarith only [hum_pos, hum_le]
  have hum3_le : u_max ^ 3 ≤ 1 / 1000 := by nlinarith only [hum_pos, hum_le, hum2_le]
  let cfg : OdeCfg := d1Cfg z_w
  have hT0_def : cfg.T0 = (7 / 5 : ℝ) * u := rfl
  have hr_def : cfg.r = 46 / 100 := rfl
  have hz_def : cfg.z = z_w := rfl
  have hT0_pos : 0 < cfg.T0 := by rw [hT0_def]; positivity
  have hT0_le : cfg.T0 ≤ 1 / 4 := by rw [hT0_def]; linarith only [hu_le10]
  have hlam_ge1 : 1 < cfg.lam0 := by
    unfold OdeCfg.lam0
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (1 + cfg.T0 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith only [hT0_pos])
  have hlam_pos : 0 < cfg.lam0 := by linarith only [hlam_ge1]
  have hlam_le : cfg.lam0 ≤ lam_hi := by
    unfold OdeCfg.lam0; dsimp only [lam_hi]
    have hsq : 1 + cfg.T0 ^ 2 ≤ (1 + (49 / 50 : ℝ) * u_max ^ 2) ^ 2 := by
      rw [hT0_def]; nlinarith only [hu2_le, sq_nonneg (u_max ^ 2)]
    calc Real.sqrt (1 + cfg.T0 ^ 2) ≤ Real.sqrt ((1 + (49 / 50 : ℝ) * u_max ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + (49 / 50 : ℝ) * u_max ^ 2 := Real.sqrt_sq (by positivity)
  have hlam_hi_le : lam_hi ≤ 101 / 100 := by dsimp only [lam_hi]; linarith only [hum2_le]
  have hq_lo_ge : (49 / 100 : ℝ) ≤ q_lo := hp.hq_lo_ge
  have hq_lo_pos : 0 < q_lo := by linarith only [hq_lo_ge]
  have hqLoC_ge : q_lo ≤ cfg.qLoC := by
    unfold OdeCfg.qLoC
    have h1 : q_lo ≤ 1 / (lam_hi * (lam_hi + 1)) := by
      calc q_lo ≤ 1 / ((1 + (49 / 50 : ℝ) * u_max ^ 2) * (2 + (49 / 50 : ℝ) * u_max ^ 2)) := hp.hq_lo_le
        _ = 1 / (lam_hi * (lam_hi + 1)) := by dsimp only [lam_hi]; ring
    exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hlam_ge1, hlam_le]))
  have hqLoC_pos : 0 < cfg.qLoC := lt_of_lt_of_le hq_lo_pos hqLoC_ge
  have hd0_ge1 : 1 ≤ cfg.d0 := by
    unfold OdeCfg.d0; rw [hT0_def, hz_def]
    have hnn : 0 ≤ z_w * ((7 / 5 : ℝ) * u) := by positivity
    linarith only [hnn]
  have hd0_le : cfg.d0 ≤ d0_hi := by
    unfold OdeCfg.d0; dsimp only [d0_hi]; rw [hT0_def, hz_def, ← hu_sq]
    nlinarith only [hu3_le]
  have hd0_hi_le : d0_hi ≤ 1002 / 1000 := by dsimp only [d0_hi]; linarith only [hum3_le]
  have hd0_hi_ge1 : 1 ≤ d0_hi := by dsimp only [d0_hi]; nlinarith only [hum_pos, sq_nonneg u_max]
  have hd0_hi_pos : 0 < d0_hi := by linarith only [hd0_hi_ge1]
  have hkap_c_le : kap_c ≤ 963 / 1000 := by dsimp only [kap_c]; linarith only [hd0_hi_le]
  have hkap_c_pos : 0 < kap_c := by dsimp only [kap_c]; positivity
  have hkap_le : cfg.kap0Max ≤ kap_c * u ^ 2 := by
    unfold OdeCfg.kap0Max; dsimp only [kap_c]; rw [hT0_def, hz_def, ← hu_sq]
    have heq : (1 / 4 : ℝ) * ((7 / 5 : ℝ) * u) ^ 4 * cfg.d0 / u ^ 2 = (2401 / 2500 : ℝ) * cfg.d0 * u ^ 2 := by
      field_simp [hu_pos.ne']; ring
    rw [heq]; nlinarith only [hd0_le, sq_nonneg u]
  have hrho_le : cfg.rhoMax ≤ (kap_c / (7 / 5 : ℝ)) * u := by
    unfold OdeCfg.rhoMax; rw [hT0_def, div_le_iff₀ (by positivity)]
    have : (kap_c / (7 / 5 : ℝ)) * u * ((7 / 5 : ℝ) * u) = kap_c * u ^ 2 := by ring
    linarith only [hkap_le, this]
  have hrho_hi_le : rho_hi ≤ 7 / 100 := by
    dsimp only [rho_hi]; nlinarith only [hkap_c_le, hum_le, hum_pos]
  have hrho_le_hi : cfg.rhoMax ≤ rho_hi := hrho_le.trans (by dsimp only [rho_hi]; nlinarith only [hu_le, hkap_c_pos])
  have hsMin_lo_ge : (93 / 100 : ℝ) ≤ sMin_lo := hp.hsMin_ge
  have hsMin_lo_pos : 0 < sMin_lo := by linarith only [hsMin_lo_ge]
  have hsMin_ge : sMin_lo ≤ cfg.sMin := by
    unfold OdeCfg.sMin
    have h1 : sMin_lo ≤ 1 - rho_hi := hp.hsMin_le
    linarith only [h1, hrho_le_hi]
  have hT1_ge : (7 / 5 : ℝ) * sMin_lo * u ≤ cfg.T1Lo := by
    unfold OdeCfg.T1Lo
    have h1 : cfg.kap0Max = cfg.rhoMax * cfg.T0 := (div_mul_cancel₀ _ hT0_pos.ne').symm
    have h2 : cfg.T0 - cfg.kap0Max = cfg.sMin * cfg.T0 := by unfold OdeCfg.sMin; linarith only [h1]
    rw [h2, hT0_def]; nlinarith only [hsMin_ge, hu_pos]
  have hTend_ge : Tend_c * u ≤ cfg.TendLo := by
    unfold OdeCfg.TendLo OdeCfg.Tlo; dsimp only [Tend_c]; rw [hr_def, hT0_def, hz_def, ← hu_sq]
    have h1 : (1 / 4 : ℝ) * ((46 / 100 : ℝ) * ((7 / 5 : ℝ) * u)) ^ 4 * cfg.d0 / u ^ 2 =
        (46 / 100 : ℝ) ^ 4 * (2401 / 2500 : ℝ) * cfg.d0 * u ^ 2 := by
      field_simp [hu_pos.ne']; ring
    rw [h1]
    have h2 : (46 / 100 : ℝ) ^ 4 * (2401 / 2500 : ℝ) * cfg.d0 * u ^ 2 ≤ (7 / 1000 : ℝ) * u := by
      have h3 : (46 / 100 : ℝ) ^ 4 * (2401 / 2500 : ℝ) * cfg.d0 ≤ 5 / 100 := by
        linarith only [hd0_le, hd0_hi_le]
      nlinarith only [h3, hu_pos, hu_le10]
    linarith only [h2]
  have hbeta_le : cfg.betaT ≤ beta_hi := by
    unfold OdeCfg.betaT; rw [hT0_def]
    have h1 : 1 + (7 / 10 : ℝ) * u_max + rho_hi ≤ beta_hi := hp.hbeta_lo
    linarith only [h1, hu_le, hrho_le_hi]
  have hbeta_hi_le : beta_hi ≤ 115 / 100 := hp.hbeta_le
  have hbeta_hi_ge1 : 1 ≤ beta_hi := by
    have h1 : 1 + (7 / 10 : ℝ) * u_max + rho_hi ≤ beta_hi := hp.hbeta_lo
    have h2 : 0 ≤ rho_hi := by dsimp only [rho_hi]; positivity
    linarith only [h1, h2, hum_pos]
  have hbeta_hi_pos : 0 < beta_hi := by linarith only [hbeta_hi_ge1]
  have herr_le : cfg.errHi ≤ err_c * u ^ 2 := by
    unfold OdeCfg.errHi; rw [hT0_def, hz_def, ← hu_sq]
    have h1 : (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2 * cfg.d0 ≤ (49 / 50 : ℝ) * d0_hi * u ^ 2 := by
      nlinarith only [hd0_le, sq_nonneg u]
    have h2 : u ^ 2 * cfg.betaT * ((7 / 5 : ℝ) * u) ≤ (7 / 5 : ℝ) * beta_hi * u_max * u ^ 2 := by
      have hbu : cfg.betaT * u ≤ beta_hi * u_max := mul_le_mul hbeta_le hu_le hu_pos.le hbeta_hi_pos.le
      nlinarith only [hbu, sq_nonneg u]
    have h3 : (49 / 50 : ℝ) * d0_hi + (7 / 5 : ℝ) * beta_hi * u_max + 2 * kap_c ≤ err_c := hp.herr_lo
    nlinarith only [h1, h2, hkap_le, h3, sq_nonneg u]
  have herr_c_pos : 0 < err_c := by
    have h1 : (49 / 50 : ℝ) * d0_hi + (7 / 5 : ℝ) * beta_hi * u_max + 2 * kap_c ≤ err_c := hp.herr_lo
    nlinarith only [h1, hd0_hi_pos, hbeta_hi_pos, hum_pos, hkap_c_pos]
  have herr_c_le : err_c ≤ 31 / 10 := hp.herr_le
  have herr_le_hi : cfg.errHi ≤ err_hi := herr_le.trans (by dsimp only [err_hi]; nlinarith only [hu2_le, herr_c_pos])
  have herr_hi_le : err_hi ≤ 31 / 1000 := by dsimp only [err_hi]; nlinarith only [herr_c_le, hum2_le, herr_c_pos]
  have hnmLo_ge : nmLo_lo ≤ cfg.nmLo := by
    unfold OdeCfg.nmLo; dsimp only [nmLo_lo]
    have : (cfg.nm : ℝ) = 3 := by norm_num [cfg, d1Cfg]
    linarith only [this, herr_le_hi]
  have hnmLo_lo_ge : (296 / 100 : ℝ) ≤ nmLo_lo := by dsimp only [nmLo_lo]; linarith only [herr_hi_le]
  have hnmHi_eq : cfg.nmHi = 3 + z_w := by unfold OdeCfg.nmHi; norm_num [cfg, d1Cfg]
  have hnmHi_le : cfg.nmHi ≤ nmHi_hi := by rw [hnmHi_eq]; dsimp only [nmHi_hi]; linarith only [hzw_le]
  have hnmHi_hi_pos : 0 < nmHi_hi := by dsimp only [nmHi_hi]; positivity
  have hMZ_ge : MZ_lo ≤ cfg.MZMin := by
    unfold OdeCfg.MZMin; dsimp only [MZ_lo]; rw [hz_def]
    exact div_le_div₀ (by linarith only [hnmLo_ge, hnmLo_lo_ge]) hnmLo_ge (by positivity)
      (mul_le_mul hzw_le hlam_le hlam_pos.le (by positivity))
  have hMZ_lo_ge : (290 : ℝ) ≤ MZ_lo := by
    dsimp only [MZ_lo]; rw [le_div_iff₀ (by positivity)]
    nlinarith only [hnmLo_lo_ge, hum2_le, hlam_hi_le]
  have hPz_ge : Pz_lo ≤ cfg.PzLo := by
    unfold OdeCfg.PzLo OdeCfg.PFracLo
    have hMZ_lo_pos : 0 < MZ_lo := by linarith only [hMZ_lo_ge]
    have h1 : 1 - 1 / MZ_lo ≤ 1 - 1 / cfg.MZMin := by
      have := div_le_div_of_nonneg_left zero_le_one hMZ_lo_pos hMZ_ge
      linarith only [this]
    have h1_nn : 0 ≤ 1 - 1 / cfg.MZMin := by
      have : 1 / MZ_lo ≤ 1 / 290 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hMZ_lo_ge
      linarith only [this, h1]
    have h2 : (1 - 1 / MZ_lo) * nmLo_lo ≤ (1 - 1 / cfg.MZMin) * cfg.nmLo :=
      mul_le_mul h1 hnmLo_ge (by linarith only [hnmLo_lo_ge]) h1_nn
    have h2_nn : 0 ≤ (1 - 1 / cfg.MZMin) * cfg.nmLo :=
      mul_nonneg h1_nn (by linarith only [hnmLo_ge, hnmLo_lo_ge])
    have h3 : (1 - 1 / MZ_lo) * nmLo_lo / lam_hi ≤ (1 - 1 / cfg.MZMin) * cfg.nmLo / cfg.lam0 :=
      div_le_div₀ h2_nn h2 hlam_pos hlam_le
    have hMZ_inv : 1 / MZ_lo = u_max ^ 2 * lam_hi / nmLo_lo := by
      dsimp only [MZ_lo]; rw [one_div_div]
    have h4 : Pz_lo ≤ (1 - 1 / MZ_lo) * nmLo_lo / lam_hi := by
      rw [hMZ_inv]; exact hp.hPz_le
    exact h4.trans h3
  have hPz_lo_ge : (29 / 10 : ℝ) ≤ Pz_lo := hp.hPz_ge
  have hPzAdv_ge : PzAdv_lo ≤ cfg.PzAdvLo := by
    unfold OdeCfg.PzAdvLo; rw [hT0_def, hz_def, ← hu_sq]
    have hnm : (cfg.nm : ℝ) = 3 := by norm_num [cfg, d1Cfg]
    have h1 : PzAdv_lo ≤ Pz_lo - (14 / 5 : ℝ) * u_max ^ 3 := hp.hPzAdv_le
    rw [hnm]; nlinarith only [h1, hPz_ge, hu3_le]
  have hPzAdv_lo_pos : (28 / 10 : ℝ) ≤ PzAdv_lo := hp.hPzAdv_ge
  have hTend_c_pos : 0 < Tend_c := by dsimp only [Tend_c]; norm_num
  have hTend_pos : 0 < cfg.TendLo := lt_of_lt_of_le (mul_pos hTend_c_pos hu_pos) hTend_ge
  -- Prove `cfg.Valid`
  have hV : cfg.Valid := by
    refine
      { hT0_pos := hT0_pos
        hT0_le := hT0_le
        hr_pos := by rw [hr_def]; norm_num
        hr_lt1 := by rw [hr_def]; norm_num
        hnm_ge2 := by norm_num [cfg, d1Cfg]
        hz_pos := hz0
        hz_lt_Tlo := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def, hz_def, ← hu_sq]; nlinarith only [hu_pos, hu_le10]
        hχw_nn := le_rfl
        hcw_nn := by dsimp only [cfg, d1Cfg]; positivity
        hovw_nn := by dsimp only [cfg, d1Cfg]; positivity
        hrho_lt := by linarith only [hrho_le_hi, hrho_hi_le]
        hnmLo_pos := by linarith only [hnmLo_ge, hnmLo_lo_ge]
        hT1_gt := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def]; nlinarith only [hT1_ge, hsMin_lo_ge, hu_pos]
        hTend_pos := by unfold OdeCfg.Tlo; rw [hr_def, hT0_def]; dsimp only [Tend_c] at hTend_ge; nlinarith only [hTend_ge, hu_pos]
        hMZ_ge := by linarith only [hMZ_ge, hMZ_lo_ge]
        hPzAdv_pos := by linarith only [hPzAdv_ge, hPzAdv_lo_pos]
        hDrop0 := by
          have hnm : (cfg.nm : ℝ) = 3 := by norm_num [cfg, d1Cfg]
          rw [hnm, le_div_iff₀ (by positivity), hT0_def]
          nlinarith only [hnmLo_ge, hnmLo_lo_ge, hu_pos, hu_le10]
        hDropStep := ?_
        hP0_gt := ?_
        hDropY0 := by
          rw [hz_def, hT0_def, ← hu_sq]; change 3 + u ^ 2 * (0 + 1) ≤ _
          rw [le_div_iff₀ (by positivity)]
          have hu2_100 : u ^ 2 ≤ 1 / 100 := by nlinarith only [hu_pos, hu_le10]
          nlinarith only [hu2_100, sq_nonneg u]
        hLSeg_pos := ?_ }
    · have hnm : (cfg.nm : ℝ) = 3 := by norm_num [cfg, d1Cfg]
      rw [hnm]
      have ht1 : cfg.d0 / (2 * cfg.qLoC) ≤ (1002 / 1000 : ℝ) / (2 * (49 / 100 : ℝ)) :=
        div_le_div₀ (by norm_num) (hd0_le.trans hd0_hi_le) (by positivity) (by linarith only [hqLoC_ge, hq_lo_ge])
      have ht2 : cfg.z * cfg.betaT / (cfg.qLoC * cfg.TendLo) ≤ (115 / 100 : ℝ) * (1 / 10 : ℝ) / ((49 / 100 : ℝ) * Tend_c) := by
        rw [hz_def, ← hu_sq]
        calc u ^ 2 * cfg.betaT / (cfg.qLoC * cfg.TendLo)
            ≤ u ^ 2 * (115 / 100 : ℝ) / ((49 / 100 : ℝ) * (Tend_c * u)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hbeta_le.trans hbeta_hi_le) (sq_nonneg u))
                (by positivity) (mul_le_mul (hq_lo_ge.trans hqLoC_ge) hTend_ge (by positivity) (by linarith only [hq_lo_ge, hqLoC_ge]))
          _ = (115 / 100 : ℝ) * u / ((49 / 100 : ℝ) * Tend_c) := by field_simp [hu_pos.ne', hTend_c_pos.ne']
          _ ≤ (115 / 100 : ℝ) * (1 / 10 : ℝ) / ((49 / 100 : ℝ) * Tend_c) :=
              div_le_div_of_nonneg_right (by linarith only [hu_le10]) (by positivity)
      have ht3 : cfg.T0 ^ 2 * cfg.d0 / cfg.z ≤ (49 / 25 : ℝ) * (1002 / 1000 : ℝ) := by
        rw [hT0_def, hz_def, ← hu_sq]
        have : ((7 / 5 : ℝ) * u) ^ 2 * cfg.d0 / u ^ 2 = (49 / 25 : ℝ) * cfg.d0 := by field_simp [hu_pos.ne']; ring
        rw [this]; linarith only [hd0_le, hd0_hi_le]
      have ht4 : cfg.z / (cfg.qLoC * cfg.TendLo ^ 2) ≤ 1 / ((49 / 100 : ℝ) * Tend_c ^ 2) := by
        rw [hz_def, ← hu_sq]
        calc u ^ 2 / (cfg.qLoC * cfg.TendLo ^ 2)
            ≤ u ^ 2 / ((49 / 100 : ℝ) * (Tend_c * u) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
                (mul_le_mul (hq_lo_ge.trans hqLoC_ge) (pow_le_pow_left₀ (by positivity) hTend_ge 2) (by positivity) (by linarith only [hq_lo_ge, hqLoC_ge]))
          _ = 1 / ((49 / 100 : ℝ) * Tend_c ^ 2) := by field_simp [hu_pos.ne', hTend_c_pos.ne']
      have hrhs : (16 : ℝ) ≤ cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * cfg.z) := by
        rw [hz_def, ← hu_sq]
        have hnm_s_nn : 0 ≤ cfg.nmLo * cfg.sMin :=
          mul_nonneg (by linarith only [hnmLo_lo_ge, hnmLo_ge]) (by linarith only [hsMin_lo_ge, hsMin_ge])
        have hnum : (296 / 100 : ℝ) * (93 / 100 : ℝ) * (Tend_c * u) ≤ cfg.nmLo * cfg.sMin * cfg.TendLo :=
          mul_le_mul (mul_le_mul (hnmLo_lo_ge.trans hnmLo_ge) (hsMin_lo_ge.trans hsMin_ge) (by norm_num) (by linarith only [hnmLo_lo_ge, hnmLo_ge]))
            hTend_ge (by positivity) hnm_s_nn
        have hden : cfg.lam0 ^ 3 * u ^ 2 ≤ (101 / 100 : ℝ) ^ 3 * u ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le (hlam_le.trans hlam_hi_le) 3) (sq_nonneg u)
        calc (16 : ℝ) ≤ (296 / 100 : ℝ) * (93 / 100 : ℝ) * Tend_c / ((101 / 100 : ℝ) ^ 3 * (1 / 10 : ℝ)) := by
              dsimp only [Tend_c]; norm_num
          _ ≤ (296 / 100 : ℝ) * (93 / 100 : ℝ) * Tend_c / ((101 / 100 : ℝ) ^ 3 * u) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hu_le10])
          _ = (296 / 100 : ℝ) * (93 / 100 : ℝ) * (Tend_c * u) / ((101 / 100 : ℝ) ^ 3 * u ^ 2) := by
              field_simp [hu_pos.ne']
          _ ≤ cfg.nmLo * cfg.sMin * cfg.TendLo / (cfg.lam0 ^ 3 * u ^ 2) :=
              div_le_div₀ (mul_nonneg hnm_s_nn hTend_pos.le) hnum (mul_pos (pow_pos hlam_pos 3) (sq_pos_of_pos hu_pos)) hden
      have hsum_bd : (1002 / 1000 : ℝ) / (2 * (49 / 100 : ℝ)) +
          (115 / 100 : ℝ) * (1 / 10 : ℝ) / ((49 / 100 : ℝ) * Tend_c) +
          (49 / 25 : ℝ) * (1002 / 1000 : ℝ) + 1 / ((49 / 100 : ℝ) * Tend_c ^ 2) + 3 + 1 ≤ 16 := by
        dsimp only [Tend_c]; norm_num
      linarith only [ht1, ht2, ht3, ht4, hrhs, hsum_bd]
    · unfold OdeCfg.M0Hi; rw [hT0_def, hz_def, ← hu_sq]
      have h1 : (7 / 5 : ℝ) * u * ((3 / 2 : ℝ) / (cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2)) ≤
          (3 / 2 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ) * u) := by
        have hq : (49 / 100 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2 ≤ cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2 :=
          mul_le_mul_of_nonneg_right (hq_lo_ge.trans hqLoC_ge) (sq_nonneg _)
        calc (7 / 5 : ℝ) * u * ((3 / 2 : ℝ) / (cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2))
            ≤ (7 / 5 : ℝ) * u * ((3 / 2 : ℝ) / ((49 / 100 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hq) (by positivity)
          _ = (3 / 2 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ) * u) := by field_simp [hu_pos.ne']
      have h2 : (1 / 2 : ℝ) / ((101 / 100 : ℝ) * u ^ 2) ≤ (1 / 2 : ℝ) / (u ^ 2 * cfg.lam0) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hu_pos) hlam_pos)
          (by nlinarith only [hlam_le, hlam_hi_le, sq_nonneg u])
      have h3 : (3 / 2 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ) * u) + (7 / 5 : ℝ) * u + 3 ≤
          (1 / 2 : ℝ) / ((101 / 100 : ℝ) * u ^ 2) := by
        have hu2p : 0 < (101 / 100 : ℝ) * u ^ 2 := by positivity
        rw [le_div_iff₀ hu2p]
        have heq : (3 / 2 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ) * u) * ((101 / 100 : ℝ) * u ^ 2) =
            (3 / 2 : ℝ) * (101 / 100 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ)) * u := by
          field_simp [hu_pos.ne']
        have hmul : ((3 / 2 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ) * u) + (7 / 5 : ℝ) * u + 3) * ((101 / 100 : ℝ) * u ^ 2) =
            (3 / 2 : ℝ) * (101 / 100 : ℝ) / ((7 / 5 : ℝ) * (49 / 100 : ℝ)) * u +
              (7 / 5 : ℝ) * (101 / 100 : ℝ) * u ^ 3 + 3 * (101 / 100 : ℝ) * u ^ 2 := by
          rw [add_mul, add_mul, heq]; ring
        rw [hmul]; nlinarith only [hu_pos, hu_le10]
      linarith only [h1, h2, h3, show (7 / 5 : ℝ) * u * ((3 / 2 : ℝ) / (cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2) + 1) =
        (7 / 5 : ℝ) * u * ((3 / 2 : ℝ) / (cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2)) + (7 / 5 : ℝ) * u by ring]
    · unfold OdeCfg.LSegLo OdeCfg.cPAdv OdeCfg.odeLoFac OdeCfg.Tlo
      have hPzA : 0 < cfg.PzAdvLo := by linarith only [hPzAdv_ge, hPzAdv_lo_pos]
      have hsM : 0 < cfg.sMin := by linarith only [hsMin_ge, hsMin_lo_ge]
      have hTlo_pos : 0 < cfg.r * cfg.T0 := by rw [hr_def]; positivity
      have hTlo_lt : cfg.r * cfg.T0 < cfg.T1Lo := by rw [hr_def, hT0_def]; nlinarith only [hT1_ge, hsMin_lo_ge, hu_pos]
      have hdiff : 0 < 1 / (cfg.r * cfg.T0) ^ 3 - 1 / cfg.T1Lo ^ 3 := by
        have h1 : 1 / cfg.T1Lo ^ 3 < 1 / (cfg.r * cfg.T0) ^ 3 :=
          one_div_lt_one_div_of_lt (pow_pos hTlo_pos 3) (pow_lt_pow_left₀ hTlo_lt hTlo_pos.le (by norm_num))
        linarith only [h1]
      positivity
  have hbeta_pos : 0 < cfg.betaT := by unfold OdeCfg.betaT; linarith only [hT0_pos, hV.basics.2.2.1.2]
  have hnmHi_pos : 0 < cfg.nmHi := by rw [hnmHi_eq]; positivity
  have herr_nn : 0 ≤ cfg.errHi := by
    unfold OdeCfg.errHi; rw [hz_def]
    linarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2) (by linarith only [hd0_ge1] : 0 ≤ cfg.d0),
      mul_nonneg (mul_nonneg hz0.le hbeta_pos.le) hT0_pos.le, hV.basics.2.2.1.1]
  have hMKHi_nn : 0 ≤ cfg.MKHi := by unfold OdeCfg.MKHi; positivity
  have hM0_z : cfg.M0Hi * z_w ≤ M0_z := by
    unfold OdeCfg.M0Hi; rw [hT0_def, ← hu_sq]
    have h1 : (3 / 2 : ℝ) / (cfg.qLoC * ((7 / 5 : ℝ) * u) ^ 2) * u ^ 2 = (3 / 2 : ℝ) / (cfg.qLoC * (49 / 25 : ℝ)) := by
      field_simp [hu_pos.ne']; ring
    have h2 : (3 / 2 : ℝ) / (cfg.qLoC * (49 / 25 : ℝ)) ≤ (3 / 2 : ℝ) / (q_lo * (49 / 25 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hqLoC_ge])
    rw [add_mul, one_mul, h1]; linarith only [h2, hu2_le, hp.hM0_lo]
  have hM0_z_nn : 0 ≤ M0_z := le_trans (mul_nonneg (by unfold OdeCfg.M0Hi; positivity) hz0.le) hM0_z
  have hM1Lo_z : M1Lo_z ≤ cfg.M1Lo * z_w := by
    unfold OdeCfg.M1Lo; rw [hT0_def, ← hu_sq]
    have h1 : cfg.nmLo / ((1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) * u ^ 2 = cfg.nmLo / (49 / 50 : ℝ) := by
      field_simp [hu_pos.ne']; ring
    have h2 : M1Lo_z ≤ nmLo_lo / (49 / 50 : ℝ) - u_max ^ 2 := hp.hM1Lo_le
    rw [sub_mul, one_mul, h1]; linarith only [h2, hnmLo_ge, hu2_le]
  have hM1Hi_z : cfg.M1Hi * z_w ≤ M1Hi_z := by
    unfold OdeCfg.M1Hi; rw [← hu_sq]
    have h1 : cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) * u ^ 2 ≤ nmHi_hi / (q_lo * ((7 / 5 : ℝ) * sMin_lo) ^ 2) := by
      have hden : q_lo * ((7 / 5 : ℝ) * sMin_lo * u) ^ 2 ≤ cfg.qLoC * cfg.T1Lo ^ 2 :=
        mul_le_mul hqLoC_ge (pow_le_pow_left₀ (by positivity) hT1_ge 2) (by positivity) hqLoC_pos.le
      calc cfg.nmHi / (cfg.qLoC * cfg.T1Lo ^ 2) * u ^ 2
          ≤ nmHi_hi / (q_lo * ((7 / 5 : ℝ) * sMin_lo * u) ^ 2) * u ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div₀ hnmHi_hi_pos.le hnmHi_le (by positivity) hden) (sq_nonneg u)
        _ = nmHi_hi / (q_lo * ((7 / 5 : ℝ) * sMin_lo) ^ 2) := by field_simp [hu_pos.ne']
    have h2 : nmHi_hi / (q_lo * ((7 / 5 : ℝ) * sMin_lo) ^ 2) + u_max ^ 2 ≤ M1Hi_z := hp.hM1Hi_lo
    rw [add_mul, one_mul]; linarith only [h1, h2, hu2_le]
  have hMKHi_z : cfg.MKHi * z_w ≤ MKHi_z := by
    unfold OdeCfg.MKHi; rw [← hu_sq]
    have h1 : cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) * u ^ 2 ≤ nmHi_hi / (q_lo * Tend_c ^ 2) := by
      have hden : q_lo * (Tend_c * u) ^ 2 ≤ cfg.qLoC * cfg.TendLo ^ 2 :=
        mul_le_mul hqLoC_ge (pow_le_pow_left₀ (by positivity) hTend_ge 2) (by positivity) hqLoC_pos.le
      calc cfg.nmHi / (cfg.qLoC * cfg.TendLo ^ 2) * u ^ 2
          ≤ nmHi_hi / (q_lo * (Tend_c * u) ^ 2) * u ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div₀ hnmHi_hi_pos.le hnmHi_le (by positivity) hden) (sq_nonneg u)
        _ = nmHi_hi / (q_lo * Tend_c ^ 2) := by field_simp [hu_pos.ne']
    have h2 : nmHi_hi / (q_lo * Tend_c ^ 2) + u_max ^ 2 ≤ MKHi_z := hp.hMKHi_lo
    rw [add_mul, one_mul]; linarith only [h1, h2, hu2_le]
  have hchi_le : cfg.chiNeed ≤ p.chi_bd / z_w := by
    have h1 : cfg.chiNeed ≤ chi_z / z_w := by
      rw [le_div_iff₀ hz0]; unfold OdeCfg.chiNeed; dsimp only [chi_z]
      change (cfg.d0 * (cfg.MKHi + 4) + z_w * (0 + 2) + 4) * z_w ≤ _
      have ha : cfg.d0 * (cfg.MKHi + 4) * z_w = cfg.d0 * (cfg.MKHi * z_w + 4 * z_w) := by ring
      have hb : cfg.d0 * (cfg.MKHi * z_w + 4 * z_w) ≤ d0_hi * (MKHi_z + 4 * u_max ^ 2) :=
        mul_le_mul hd0_le (by linarith only [hMKHi_z, hzw_le]) (by positivity) hd0_hi_pos.le
      nlinarith only [ha, hb, hzw_le, hz0]
    exact h1.trans (div_le_div_of_nonneg_right hp.hchi_bd hz0.le)
  have hI3_z : cfg.I3 * z_w ≤ I3_z := by
    unfold OdeCfg.I3; dsimp only [I3_z]; rw [hT0_def, ← hu_sq]
    have h1 : 1 / cfg.TendLo ^ 2 ≤ 1 / (Tend_c * u) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 2)
    have h2 : (1 / (Tend_c * u) ^ 2 - 1 / ((7 / 5 : ℝ) * u) ^ 2) / 2 * u ^ 2 = (1 / Tend_c ^ 2 - 25 / 49) / 2 := by
      field_simp [hu_pos.ne', hTend_c_pos.ne']; ring
    have h3 : (1 / Tend_c ^ 2 - 25 / 49) / 2 ≤ 489 / 500 := by dsimp only [Tend_c]; norm_num
    nlinarith only [h1, h2, h3, sq_nonneg u]
  have hI4_u3 : cfg.I4 * u ^ 3 ≤ I4_u3 := by
    unfold OdeCfg.I4; dsimp only [I4_u3]; rw [hT0_def]
    have h1 : 1 / cfg.TendLo ^ 3 ≤ 1 / (Tend_c * u) ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 3)
    have h2 : (1 / (Tend_c * u) ^ 3 - 1 / ((7 / 5 : ℝ) * u) ^ 3) / 3 * u ^ 3 = (1 / Tend_c ^ 3 - 125 / 343) / 3 := by
      field_simp [hu_pos.ne', hTend_c_pos.ne']; ring
    have h3 : (1 / Tend_c ^ 3 - 125 / 343) / 3 ≤ 1169 / 1000 := by dsimp only [Tend_c]; norm_num
    nlinarith only [h1, h2, h3, pow_pos hu_pos 3]
  have hI5_u4 : cfg.I5 * u ^ 4 ≤ I5_u4 := by
    unfold OdeCfg.I5; dsimp only [I5_u4]; rw [hT0_def]
    have h1 : 1 / cfg.TendLo ^ 4 ≤ 1 / (Tend_c * u) ^ 4 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hTend_ge 4)
    have h2 : (1 / (Tend_c * u) ^ 4 - 1 / ((7 / 5 : ℝ) * u) ^ 4) / 4 * u ^ 4 = (1 / Tend_c ^ 4 - 625 / 2401) / 4 := by
      field_simp [hu_pos.ne', hTend_c_pos.ne']; ring
    have h3 : (1 / Tend_c ^ 4 - 625 / 2401) / 4 ≤ 727 / 500 := by dsimp only [Tend_c]; norm_num
    nlinarith only [h1, h2, h3, pow_pos hu_pos 4]
  have hwEta_le : cfg.wEtaT ≤ wEta_hi := by
    unfold OdeCfg.wEtaT; rw [hT0_def]
    have h1 : u * cfg.d0 ≤ u_max * d0_hi := mul_le_mul hu_le hd0_le (by linarith only [hd0_ge1]) hum_pos.le
    have h2 : 1 + (7 / 10 : ℝ) * u_max * d0_hi ≤ wEta_hi := hp.hwEta_lo
    linarith only [h1, h2]
  have hwEta_nn : 0 ≤ cfg.wEtaT := by unfold OdeCfg.wEtaT; linarith only [mul_nonneg hT0_pos.le (by linarith only [hd0_ge1] : 0 ≤ cfg.d0)]
  have hwEta_hi_ge1 : 1 ≤ wEta_hi := by
    have h1 : 1 + (7 / 10 : ℝ) * u_max * d0_hi ≤ wEta_hi := hp.hwEta_lo
    nlinarith only [h1, hum_pos, hd0_hi_pos]
  have hwEta_hi_pos : 0 < wEta_hi := by linarith only [hwEta_hi_ge1]
  have heRT_le : cfg.eRT ≤ eRT_hi := by
    unfold OdeCfg.eRT
    have h1' : wEta_hi + u_max ^ 2 * beta_hi ≤ eRT_hi := hp.heRT_lo
    refine max_le ?_ ?_
    · rw [hz_def, ← hu_sq]
      calc u ^ 2 / cfg.TendLo ≤ u ^ 2 / (Tend_c * u) := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hTend_ge
        _ = u / Tend_c := by field_simp [hu_pos.ne', hTend_c_pos.ne']
        _ ≤ 1 := by rw [div_le_one hTend_c_pos]; dsimp only [Tend_c]; linarith only [hu_le10]
        _ ≤ eRT_hi := by nlinarith only [h1', hwEta_hi_ge1, hbeta_hi_ge1, sq_nonneg u_max]
    · rw [hz_def]
      have h1 : z_w * cfg.betaT ≤ u_max ^ 2 * beta_hi :=
        mul_le_mul hzw_le hbeta_le hbeta_pos.le (sq_nonneg u_max)
      linarith only [hwEta_le, h1, h1']
  have heRT_nn : 0 ≤ cfg.eRT :=
    le_trans (div_nonneg (by rw [hz_def]; exact hz0.le) hTend_pos.le) (le_max_left _ _)
  have hwBlk0_le : cfg.wBlk0 * z_w ≤ wBlk0_z := by
    unfold OdeCfg.wBlk0; dsimp only [wBlk0_z]; rw [hT0_def, hz_def]
    have ht1 : cfg.M0Hi * cfg.betaT * ((7 / 5 : ℝ) * u) * z_w ≤ M0_z * beta_hi * ((7 / 5 : ℝ) * u_max) := by
      have heq : cfg.M0Hi * cfg.betaT * ((7 / 5 : ℝ) * u) * z_w = (cfg.M0Hi * z_w) * (cfg.betaT * ((7 / 5 : ℝ) * u)) := by ring
      rw [heq]
      have hM0nn : 0 ≤ cfg.M0Hi * z_w := by unfold OdeCfg.M0Hi; positivity
      have hbnn : 0 ≤ cfg.betaT * ((7 / 5 : ℝ) * u) := mul_nonneg hbeta_pos.le (by positivity)
      have hbt : cfg.betaT * ((7 / 5 : ℝ) * u) ≤ beta_hi * ((7 / 5 : ℝ) * u_max) :=
        mul_le_mul hbeta_le (by linarith only [hu_le]) (by positivity) hbeta_hi_pos.le
      exact (mul_le_mul hM0_z hbt hbnn hM0_z_nn).trans_eq (by ring)
    have ht2 : ((3 / 2 : ℝ) + (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) / z_w * (((7 / 5 : ℝ) * u) * cfg.wEtaT) * z_w ≤
        ((3 / 2 : ℝ) + (49 / 50 : ℝ) * u_max ^ 2) * ((7 / 5 : ℝ) * u_max) * wEta_hi := by
      have heq : ((3 / 2 : ℝ) + (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) / z_w * (((7 / 5 : ℝ) * u) * cfg.wEtaT) * z_w =
          ((3 / 2 : ℝ) + (49 / 50 : ℝ) * u ^ 2) * ((7 / 5 : ℝ) * u) * cfg.wEtaT := by field_simp [hz0.ne']; ring
      rw [heq]
      have h1 : ((3 / 2 : ℝ) + (49 / 50 : ℝ) * u ^ 2) * ((7 / 5 : ℝ) * u) ≤
          ((3 / 2 : ℝ) + (49 / 50 : ℝ) * u_max ^ 2) * ((7 / 5 : ℝ) * u_max) :=
        mul_le_mul (by linarith only [hu2_le]) (by linarith only [hu_le]) (by positivity) (by positivity)
      exact mul_le_mul h1 hwEta_le hwEta_nn (by positivity)
    have ht3 : (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w) * z_w ≤ (1 / 2 : ℝ) * (eRT_hi * ((7 / 5 : ℝ) * u_max)) ^ 2 := by
      have heq : (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w) * z_w = (1 / 2 : ℝ) * (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 := by
        field_simp [hz0.ne']
      rw [heq]
      have h1 : cfg.eRT * ((7 / 5 : ℝ) * u) ≤ eRT_hi * ((7 / 5 : ℝ) * u_max) :=
        mul_le_mul heRT_le (by linarith only [hu_le]) (by positivity) (by linarith only [heRT_nn, heRT_le])
      have h2 := pow_le_pow_left₀ (mul_nonneg heRT_nn (by positivity)) h1 2
      linarith only [h2]
    linarith only [ht1, ht2, ht3, show (cfg.M0Hi * cfg.betaT * ((7 / 5 : ℝ) * u) +
      ((3 / 2 : ℝ) + (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) / z_w * (((7 / 5 : ℝ) * u) * cfg.wEtaT) +
      (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w)) * z_w =
      cfg.M0Hi * cfg.betaT * ((7 / 5 : ℝ) * u) * z_w +
      ((3 / 2 : ℝ) + (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) / z_w * (((7 / 5 : ℝ) * u) * cfg.wEtaT) * z_w +
      (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w) * z_w by ring]
  have hcI3_le : cfg.cI3 ≤ cI3_hi := by
    unfold OdeCfg.cI3; dsimp only [cI3_hi]; rw [hT0_def, hz_def]
    have hnum1 : (cfg.nmHi + (1 / 2 : ℝ) * ((7 / 5 : ℝ) * u) ^ 2) * cfg.wEtaT ≤
        (nmHi_hi + (49 / 50 : ℝ) * u_max ^ 2) * wEta_hi :=
      mul_le_mul (by linarith only [hnmHi_le, hu2_le]) hwEta_le hwEta_nn (by dsimp only [nmHi_hi]; positivity)
    have hnum2 : cfg.betaT * z_w ≤ beta_hi * u_max ^ 2 :=
      mul_le_mul hbeta_le hzw_le hz0.le hbeta_hi_pos.le
    have hnum3 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * ((7 / 5 : ℝ) * u) ≤ (1 / 2 : ℝ) * eRT_hi ^ 2 * ((7 / 5 : ℝ) * u_max) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heRT_nn heRT_le 2) (by norm_num))
        (by linarith only [hu_le]) (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) (by linarith only [hnum1, hnum2, hnum3])
      (sq_pos_of_pos hq_lo_pos) (pow_le_pow_left₀ hq_lo_pos.le hqLoC_ge 2)
  have hcI5_le : cfg.cI5 * cfg.I5 * z_w ≤ cI5_z * I5_u4 := by
    unfold OdeCfg.cI5; dsimp only [cI5_z]; rw [hz_def, ← hu_sq]
    have h1 : cfg.nmHi * cfg.betaT / cfg.qLoC ^ 3 ≤ nmHi_hi * beta_hi / q_lo ^ 3 :=
      div_le_div₀ (by positivity)
        (mul_le_mul hnmHi_le hbeta_le hbeta_pos.le hnmHi_hi_pos.le)
        (pow_pos hq_lo_pos 3) (pow_le_pow_left₀ hq_lo_pos.le hqLoC_ge 3)
    have hI5_nn : 0 ≤ cfg.I5 * u ^ 4 := by
      unfold OdeCfg.I5; have h1' : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
          (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 4)
      have h2' : 0 ≤ (1 / cfg.TendLo ^ 4 - 1 / cfg.T0 ^ 4) / 4 := by linarith only [h1']
      exact mul_nonneg h2' (pow_nonneg hu_pos.le 4)
    have heq : cfg.nmHi * cfg.betaT * u ^ 2 / cfg.qLoC ^ 3 * cfg.I5 * u ^ 2 =
        (cfg.nmHi * cfg.betaT / cfg.qLoC ^ 3) * (cfg.I5 * u ^ 4) := by ring
    rw [heq]; exact mul_le_mul h1 hI5_u4 hI5_nn (by positivity)
  have hwSeam_le : cfg.wSeam * z_w ≤ wSeam_z := by
    unfold OdeCfg.wSeam; dsimp only [wSeam_z]; rw [hT0_def, hz_def, ← hu_sq]
    have hdiff_nn : 0 ≤ cfg.MKHi * u ^ 2 - cfg.M1Lo * u ^ 2 := by
      have h1 : cfg.M1Lo ≤ cfg.MKHi := by
        unfold OdeCfg.M1Lo OdeCfg.MKHi
        have hq : cfg.qLoC * cfg.TendLo ^ 2 ≤ (1 / 2 : ℝ) * cfg.T0 ^ 2 :=
          mul_le_mul hV.basics.1.2.2.2 (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 2)
            (sq_nonneg _) (by norm_num)
        have hnm : cfg.nmLo ≤ cfg.nmHi := by unfold OdeCfg.nmLo OdeCfg.nmHi; rw [hz_def]; linarith only [herr_nn, hz0]
        have := div_le_div₀ hnmHi_pos.le hnm (mul_pos hqLoC_pos (sq_pos_of_pos hTend_pos)) hq
        linarith only [this]
      nlinarith only [h1, sq_nonneg u]
    have ht1 : (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.MKHi - cfg.M1Lo) * u ^ 2 ≤ (1 / 2 + (7 / 5 : ℝ) * u_max) * (MKHi_z - M1Lo_z) := by
      rw [show (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.MKHi - cfg.M1Lo) * u ^ 2 =
        (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.MKHi * u ^ 2 - cfg.M1Lo * u ^ 2) by ring]
      exact mul_le_mul (by linarith only [hu_le]) (by rw [hu_sq]; linarith only [hMKHi_z, hM1Lo_z]) hdiff_nn (by positivity)
    have ht2 : u ^ 2 / cfg.qLoC ^ 2 * cfg.I4 * u ^ 2 ≤ u_max / q_lo ^ 2 * I4_u3 := by
      have heq : u ^ 2 / cfg.qLoC ^ 2 * cfg.I4 * u ^ 2 = (u / cfg.qLoC ^ 2) * (cfg.I4 * u ^ 3) := by ring
      rw [heq]
      have hI4_nn : 0 ≤ cfg.I4 * u ^ 3 := by
        unfold OdeCfg.I4
        have h1' : 1 / cfg.T0 ^ 3 ≤ 1 / cfg.TendLo ^ 3 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 3)
            (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 3)
        exact mul_nonneg (by linarith only [h1']) (pow_nonneg hu_pos.le 3)
      exact mul_le_mul (div_le_div₀ hum_pos.le hu_le (sq_pos_of_pos hq_lo_pos) (pow_le_pow_left₀ hq_lo_pos.le hqLoC_ge 2))
        hI4_u3 hI4_nn (by positivity)
    have ht3 : u ^ 2 / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * u ^ 2 ≤ 1 / (8 * sMin_lo * q_lo ^ 2) * I5_u4 := by
      have heq : u ^ 2 / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * u ^ 2 =
          (1 / (8 * cfg.sMin * cfg.qLoC ^ 2)) * (cfg.I5 * u ^ 4) := by ring
      rw [heq]
      have hI5_nn : 0 ≤ cfg.I5 * u ^ 4 := by
        unfold OdeCfg.I5
        have h1' : 1 / cfg.T0 ^ 4 ≤ 1 / cfg.TendLo ^ 4 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 4)
            (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 4)
        exact mul_nonneg (by linarith only [h1']) (pow_nonneg hu_pos.le 4)
      have hden : 8 * sMin_lo * q_lo ^ 2 ≤ 8 * cfg.sMin * cfg.qLoC ^ 2 :=
        mul_le_mul (by linarith only [hsMin_ge]) (pow_le_pow_left₀ hq_lo_pos.le hqLoC_ge 2) (by positivity) (by linarith only [hsMin_lo_ge, hsMin_ge])
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) hI5_u4 hI5_nn (by positivity)
    linarith only [ht1, ht2, ht3, show ((1 / 2 + (7 / 5 : ℝ) * u) * (cfg.MKHi - cfg.M1Lo) +
      u ^ 2 / cfg.qLoC ^ 2 * cfg.I4 + u ^ 2 / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5) * u ^ 2 =
      (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.MKHi - cfg.M1Lo) * u ^ 2 +
      u ^ 2 / cfg.qLoC ^ 2 * cfg.I4 * u ^ 2 + u ^ 2 / (8 * cfg.sMin * cfg.qLoC ^ 2) * cfg.I5 * u ^ 2 by ring]
  have hwTerm_le : cfg.wTerm * z_w ≤ wTerm_z := by
    unfold OdeCfg.wTerm; dsimp only [wTerm_z]; rw [hT0_def, hz_def, ← hu_sq]
    have hlam2 : cfg.lam0 ^ 2 ≤ lam_hi ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_le 2
    have h1 : (1 / 2 : ℝ) * cfg.kap0Max + ((7 / 5 : ℝ) * u) ^ 2 / 2 + u ^ 2 * cfg.lam0 ^ 2 / 2 ≤
        ((1 / 2 : ℝ) * kap_c + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u ^ 2 := by
      nlinarith only [hkap_le, hlam2, sq_nonneg u]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
    have h3 : ((1 / 2 : ℝ) * kap_c + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u ^ 2 * u ^ 2 =
        ((1 / 2 : ℝ) * kap_c + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u ^ 4 := by ring
    nlinarith only [h2, h3, hu4_le, hkap_c_pos, sq_nonneg lam_hi]
  have hhR_z : cfg.hRMax * z_w ≤ hR_z := by
    unfold OdeCfg.hRMax; dsimp only [hR_z]; linarith only [hMKHi_z, hzw_le]
  have hwWall_le : cfg.wWall * z_w ≤ wWall_z := by
    unfold OdeCfg.wWall; dsimp only [wWall_z]
    change ((1 / 2 + (7 / 5 : ℝ) * u) * (cfg.M1Hi + 2 + cfg.hRMax) + 4 * (1 + 1 / (8 * (Tend_c * u)))) * z_w ≤ _
    have ht1 : (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.M1Hi + 2 + cfg.hRMax) * z_w ≤
        (1 / 2 + (7 / 5 : ℝ) * u_max) * (M1Hi_z + 2 * u_max ^ 2 + hR_z) := by
      rw [show (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.M1Hi + 2 + cfg.hRMax) * z_w =
        (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.M1Hi * z_w + 2 * z_w + cfg.hRMax * z_w) by ring]
      have hnn : 0 ≤ cfg.M1Hi * z_w + 2 * z_w + cfg.hRMax * z_w := by
        unfold OdeCfg.M1Hi OdeCfg.hRMax; positivity
      exact mul_le_mul (by linarith only [hu_le]) (by linarith only [hM1Hi_z, hzw_le, hhR_z]) hnn (by positivity)
    have ht2 : 4 * (1 + 1 / (8 * (Tend_c * u))) * z_w ≤ 4 * (u_max ^ 2 + u_max / (8 * Tend_c)) := by
      rw [← hu_sq]
      have heq : 4 * (1 + 1 / (8 * (Tend_c * u))) * u ^ 2 = 4 * (u ^ 2 + u / (8 * Tend_c)) := by
        field_simp [hu_pos.ne', hTend_c_pos.ne']
      rw [heq]
      have hdiv : u / (8 * Tend_c) ≤ u_max / (8 * Tend_c) := div_le_div_of_nonneg_right hu_le (by positivity)
      linarith only [hu2_le, hdiv]
    linarith only [ht1, ht2]
  have hwRCap_u : cfg.wRCap * u ≤ wRCap_u := by
    unfold OdeCfg.wRCap
    change (0 + 2 + cfg.betaT * ((7 / 5 : ℝ) * u) + ((7 / 5 : ℝ) * u) * cfg.hRMax) * u ≤ _
    have h1 : cfg.betaT * ((7 / 5 : ℝ) * u) * u ≤ beta_hi * ((7 / 5 : ℝ) * u_max ^ 2) := by
      have : cfg.betaT * ((7 / 5 : ℝ) * u) * u = cfg.betaT * ((7 / 5 : ℝ) * u ^ 2) := by ring
      rw [this]; exact mul_le_mul hbeta_le (by linarith only [hu2_le]) (by positivity) hbeta_hi_pos.le
    have h2 : ((7 / 5 : ℝ) * u) * cfg.hRMax * u ≤ (7 / 5 : ℝ) * hR_z := by
      rw [show ((7 / 5 : ℝ) * u) * cfg.hRMax * u = (7 / 5 : ℝ) * (cfg.hRMax * u ^ 2) by ring, hu_sq]
      linarith only [hhR_z]
    have h3 : 2 * u_max + beta_hi * ((7 / 5 : ℝ) * u_max ^ 2) + (7 / 5 : ℝ) * hR_z ≤ wRCap_u := hp.hwRCap_lo
    linarith only [hu_le, h1, h2, h3]
  have hwCap_le : cfg.wCap * z_w ≤ wCap_z := by
    unfold OdeCfg.wCap OdeCfg.wLCap; dsimp only [wCap_z]; rw [hT0_def, hz_def, ← hu_sq]
    change ((0 + 1) * (1 + u ^ 2 * (0 + 1)) + cfg.wRCap * (cfg.d0 + 1 / 2 * u ^ 2 * cfg.wRCap) + 7 / 5 * u) * u ^ 2 ≤ _
    have ht1 : (0 + 1) * (1 + u ^ 2 * (0 + 1)) * u ^ 2 ≤ (1 + u_max ^ 2) * u_max ^ 2 := by
      nlinarith only [hu2_le, sq_nonneg u]
    have ht2 : cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * u ^ 2 * cfg.wRCap) * u ^ 2 ≤
        wRCap_u * (d0_hi * u_max + (1 / 2 : ℝ) * wRCap_u * u_max ^ 2) := by
      rw [show cfg.wRCap * (cfg.d0 + (1 / 2 : ℝ) * u ^ 2 * cfg.wRCap) * u ^ 2 =
        (cfg.wRCap * u) * (cfg.d0 * u + (1 / 2 : ℝ) * (cfg.wRCap * u) * u ^ 2) by ring]
      have hRC_nn : 0 ≤ cfg.wRCap * u := by
        unfold OdeCfg.wRCap OdeCfg.hRMax; have hχ0 : 0 ≤ cfg.χ_w := le_rfl; positivity
      have hdu : cfg.d0 * u ≤ d0_hi * u_max := mul_le_mul hd0_le hu_le hu_pos.le hd0_hi_pos.le
      have hru : (cfg.wRCap * u) * u ^ 2 ≤ wRCap_u * u_max ^ 2 :=
        mul_le_mul hwRCap_u hu2_le (sq_nonneg u) (le_trans hRC_nn hwRCap_u)
      exact mul_le_mul hwRCap_u (by linarith only [hdu, hru]) (by nlinarith only [hd0_ge1, hu_pos, hRC_nn, sq_nonneg u])
        (le_trans hRC_nn hwRCap_u)
    have ht3 : (7 / 5 : ℝ) * u * u ^ 2 ≤ (7 / 5 : ℝ) * u_max ^ 3 := by nlinarith only [hu3_le]
    linarith only [ht1, ht2, ht3]
  have hwSlab_le : cfg.wSlab * z_w ≤ wSlab_z := by
    unfold OdeCfg.wSlab
    have hc3_mul : cfg.cI3 * cfg.I3 * z_w ≤ cI3_hi * I3_z := by
      have hI3_nn : 0 ≤ cfg.I3 * z_w := by
        unfold OdeCfg.I3
        have h1' : 1 / cfg.T0 ^ 2 ≤ 1 / cfg.TendLo ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hTend_pos 2)
            (pow_le_pow_left₀ hTend_pos.le (by linarith only [hV.basics.2.1.2.2.2, hV.basics.2.2.2.2.1]) 2)
        exact mul_nonneg (by linarith only [h1']) hz0.le
      rw [mul_assoc]
      exact mul_le_mul hcI3_le hI3_z hI3_nn (by dsimp only [cI3_hi]; positivity)
    have hsum_le : wBlk0_z + cI3_hi * I3_z + cI5_z * I5_u4 + wSeam_z + wTerm_z + wWall_z + wCap_z ≤ wSlab_z := by
      simpa only [wBlk0_z, cI3_hi, I3_z, cI5_z, I5_u4, wSeam_z, I4_u3, wTerm_z, wWall_z, hR_z, wCap_z,
        wSlab_z, lam_hi, d0_hi, kap_c, nmHi_hi, Tend_c, u_max, q_lo, sMin_lo, beta_hi, M0_z, M1Lo_z,
        M1Hi_z, MKHi_z, wEta_hi, eRT_hi, wRCap_u, add_assoc] using hp.hwSlab_lo
    linarith only [hwBlk0_le, hc3_mul, hcI5_le, hwSeam_le, hwTerm_le, hwWall_le, hwCap_le, hsum_le]
  have hLSeg_ge : LSeg_u3 ≤ cfg.LSegLo * u ^ 3 := by
    unfold OdeCfg.LSegLo OdeCfg.cPAdv OdeCfg.odeLoFac OdeCfg.Tlo
    have h1 : PzAdv_lo / ((1 / 4 : ℝ) * d0_hi) ≤ cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0) :=
      div_le_div₀ (by linarith only [hPzAdv_ge, hPzAdv_lo_pos]) hPzAdv_ge (by positivity) (by linarith only [hd0_le])
    have h2 : odeLo_lo ≤ 3 * cfg.sMin ^ 3 / (1 + cfg.sMin + cfg.sMin ^ 2) := by
      dsimp only [odeLo_lo]
      have hsM_pos : 0 < cfg.sMin := by linarith only [hsMin_ge, hsMin_lo_ge]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 3 * cfg.sMin ^ 3 * (1 + sMin_lo + sMin_lo ^ 2) - 3 * sMin_lo ^ 3 * (1 + cfg.sMin + cfg.sMin ^ 2) =
          3 * (cfg.sMin - sMin_lo) * (cfg.sMin ^ 2 + cfg.sMin * sMin_lo + sMin_lo ^ 2 +
            cfg.sMin * sMin_lo * (cfg.sMin + sMin_lo) + cfg.sMin ^ 2 * sMin_lo ^ 2) := by ring
      have hnn : 0 ≤ 3 * (cfg.sMin - sMin_lo) * (cfg.sMin ^ 2 + cfg.sMin * sMin_lo + sMin_lo ^ 2 +
            cfg.sMin * sMin_lo * (cfg.sMin + sMin_lo) + cfg.sMin ^ 2 * sMin_lo ^ 2) := by
        have hpos_fac : 0 ≤ cfg.sMin ^ 2 + cfg.sMin * sMin_lo + sMin_lo ^ 2 +
            cfg.sMin * sMin_lo * (cfg.sMin + sMin_lo) + cfg.sMin ^ 2 * sMin_lo ^ 2 := by positivity
        exact mul_nonneg (by linarith only [hsMin_ge]) hpos_fac
      linarith only [hdiff, hnn]
    have h3 : (1 / ((46 / 100 : ℝ) * (7 / 5 : ℝ)) ^ 3 - 1 / ((7 / 5 : ℝ) * sMin_lo) ^ 3) / 3 ≤
        (1 / (cfg.r * cfg.T0) ^ 3 - 1 / cfg.T1Lo ^ 3) / 3 * u ^ 3 := by
      rw [hr_def, hT0_def]
      have hT1_inv : 1 / cfg.T1Lo ^ 3 ≤ 1 / ((7 / 5 : ℝ) * sMin_lo * u) ^ 3 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hT1_ge 3)
      have heq : (1 / ((46 / 100 : ℝ) * ((7 / 5 : ℝ) * u)) ^ 3 - 1 / ((7 / 5 : ℝ) * sMin_lo * u) ^ 3) / 3 * u ^ 3 =
          (1 / ((46 / 100 : ℝ) * (7 / 5 : ℝ)) ^ 3 - 1 / ((7 / 5 : ℝ) * sMin_lo) ^ 3) / 3 := by
        field_simp [hu_pos.ne', hsMin_lo_pos.ne']
      nlinarith only [hT1_inv, heq, pow_pos hu_pos 3]
    have h3_nn : 0 ≤ (1 / ((46 / 100 : ℝ) * (7 / 5 : ℝ)) ^ 3 - 1 / ((7 / 5 : ℝ) * sMin_lo) ^ 3) / 3 := by
      have hlt : (46 / 100 : ℝ) * (7 / 5 : ℝ) ≤ (7 / 5 : ℝ) * sMin_lo := by linarith only [hsMin_lo_ge]
      have h := div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) hlt 3)
      linarith only [h]
    have hprod_le : PzAdv_lo / ((1 / 4 : ℝ) * d0_hi) * odeLo_lo *
        ((1 / ((46 / 100 : ℝ) * (7 / 5 : ℝ)) ^ 3 - 1 / ((7 / 5 : ℝ) * sMin_lo) ^ 3) / 3) ≤
        cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0) * (3 * cfg.sMin ^ 3 / (1 + cfg.sMin + cfg.sMin ^ 2)) *
        ((1 / (cfg.r * cfg.T0) ^ 3 - 1 / cfg.T1Lo ^ 3) / 3 * u ^ 3) := by
      have hPzA_nn : 0 ≤ cfg.PzAdvLo / ((1 / 4 : ℝ) * cfg.d0) :=
        div_nonneg (by linarith only [hPzAdv_ge, hPzAdv_lo_pos]) (by positivity)
      have hsM_pos : 0 < cfg.sMin := by linarith only [hsMin_ge, hsMin_lo_ge]
      have h12 := mul_le_mul h1 h2 (by dsimp only [odeLo_lo]; positivity) hPzA_nn
      exact mul_le_mul h12 h3 h3_nn (mul_nonneg hPzA_nn (by positivity))
    rw [mul_assoc]
    exact hp.hLSeg_le.trans hprod_le
  have hcFull_le : cfg.cFull ≤ (wSlab_z / LSeg_u3) * u := by
    unfold OdeCfg.cFull
    have h1 : cfg.wSlab / cfg.LSegLo = (cfg.wSlab * u ^ 2) / (cfg.LSegLo * u ^ 3) * u := by
      field_simp [hu_pos.ne', hV.hLSeg_pos.ne']
    rw [h1, hu_sq]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ hp.hwSlab_nn hwSlab_le hp.hLSeg_pos hLSeg_ge) hu_pos.le
  exact ⟨hV, hlam_ge1, hlam_le, hqLoC_ge, hd0_ge1, hd0_le, hsMin_ge, hTend_ge, hbeta_le, herr_le,
    herr_nn, hnmHi_eq, hnmHi_le, hPz_ge, hM0_z, hchi_le, hwEta_le, hwEta_nn, heRT_le, heRT_nn,
    hwTerm_le, hwWall_le, hwCap_le, hcFull_le⟩

/-- Uniform parametric Depth-1 ODE-glide instantiation (`nm = 3`, `r = 46/100`, `T0 = (7/5) √z_w`)
for any slope `0 < z_w ≤ p.u_max^2` backed by a flat rational certificate `p : D1Cert`. -/
private theorem odeCfg_depth1_eval (p : D1Cert) (hp : p.Valid) {z_w χ_w : ℝ} (hz0 : 0 < z_w)
    (hzw_le : z_w ≤ p.u_max ^ 2) (L_w : ℕ) (hχ_ge : p.chi_bd / z_w ≤ χ_w) :
    ∃ P : RegionPacking (rightTrapezoid χ_w z_w (L_w : ℝ)),
      rightTrapezoidArea χ_w z_w (L_w : ℝ) - (P.card : ℝ) ≤
        p.c_bd * Real.sqrt z_w * (L_w : ℝ) + p.w_bd / z_w := by
  have c := d1Cfg_core p hp hz0 hzw_le
  let cfg : OdeCfg := d1Cfg z_w
  let u : ℝ := Real.sqrt z_w
  let u_max : ℝ := p.u_max
  let lam_hi : ℝ := 1 + (49 / 50 : ℝ) * u_max ^ 2
  let d0_hi : ℝ := 1 + (7 / 5 : ℝ) * u_max ^ 3
  let Tend_c : ℝ := 637 / 1000
  let nmHi_hi : ℝ := 3 + u_max ^ 2
  have hT0_def : cfg.T0 = (7 / 5 : ℝ) * u := rfl
  have hz_def : cfg.z = z_w := rfl
  have hum_pos : 0 < u_max := hp.hu_pos
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hz0
  have hu_sq : u ^ 2 = z_w := Real.sq_sqrt hz0.le
  have hu_le : u ≤ u_max := by
    calc u = Real.sqrt z_w := rfl
      _ ≤ Real.sqrt (u_max ^ 2) := Real.sqrt_le_sqrt hzw_le
      _ = u_max := Real.sqrt_sq hum_pos.le
  have hu_le10 : u ≤ 1 / 10 := hu_le.trans hp.hu_le
  have hu2_le : u ^ 2 ≤ u_max ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
  have hu3_le : u ^ 3 ≤ u_max ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
  have hT0_pos : 0 < cfg.T0 := c.hV.hT0_pos
  have hlam_hi_ge1 : 1 ≤ lam_hi := by dsimp only [lam_hi]; nlinarith only [sq_nonneg u_max]
  have hd0_hi_ge1 : 1 ≤ d0_hi := by dsimp only [d0_hi]; nlinarith only [hum_pos, sq_nonneg u_max]
  have hd0_hi_pos : 0 < d0_hi := by linarith only [hd0_hi_ge1]
  have hq_lo_pos : 0 < p.q_lo := by linarith only [hp.hq_lo_ge]
  have hqLoC_pos : 0 < cfg.qLoC := lt_of_lt_of_le hq_lo_pos c.hqLoC_ge
  have hsMin_lo_pos : 0 < p.sMin_lo := by linarith only [hp.hsMin_ge]
  have hPz_lo_pos : 0 < p.Pz_lo := by linarith only [hp.hPz_ge]
  have hTend_c_pos : 0 < Tend_c := by dsimp only [Tend_c]; norm_num
  have hTend_pos : 0 < cfg.TendLo := lt_of_lt_of_le (mul_pos hTend_c_pos hu_pos) c.hTend_ge
  have hbeta_hi_ge1 : 1 ≤ p.beta_hi := by
    have hnn : 0 ≤ (7 / 10 : ℝ) * u_max + ((2401 / 2500 : ℝ) * d0_hi / (7 / 5 : ℝ)) * u_max := by positivity
    have h1 := hp.hbeta_lo
    dsimp only [u_max, d0_hi] at hnn; linarith only [h1, hnn]
  have hbeta_hi_pos : 0 < p.beta_hi := by linarith only [hbeta_hi_ge1]
  have herr_c_pos : 0 < p.err_c := by
    have h1 := hp.herr_lo
    have hnn : 0 < (49 / 50 : ℝ) * d0_hi + (7 / 5 : ℝ) * p.beta_hi * u_max + 2 * ((2401 / 2500 : ℝ) * d0_hi) := by positivity
    dsimp only [u_max, d0_hi] at hnn; linarith only [h1, hnn]
  have hwEta_hi_pos : 0 < p.wEta_hi := by
    have h1 := hp.hwEta_lo
    have hnn : 0 ≤ (7 / 10 : ℝ) * u_max * d0_hi := by positivity
    dsimp only [u_max, d0_hi] at hnn; linarith only [h1, hnn]
  have heRT_hi_pos : 0 < p.eRT_hi := by
    have h1 := hp.heRT_lo
    have hnn : 0 ≤ u_max ^ 2 * p.beta_hi := by positivity
    dsimp only [u_max] at hnn; linarith only [h1, hnn, hwEta_hi_pos]
  have hbeta_pos : 0 < cfg.betaT := by unfold OdeCfg.betaT; linarith only [hT0_pos, c.hV.basics.2.2.1.2]
  have hM0_nn : 0 ≤ cfg.M0Hi := by unfold OdeCfg.M0Hi; positivity
  have hM0_z_nn : 0 ≤ p.M0_z := le_trans (mul_nonneg hM0_nn hz0.le) c.hM0_z
  have hnmHi_hi_pos : 0 < nmHi_hi := by dsimp only [nmHi_hi]; positivity
  -- Bound `cfg.cPart ≤ p.c_bd * u`
  have hcPart_le : cfg.cPart ≤ p.c_bd * u := by
    have h1 : cfg.cPart ≤
        (lam_hi * p.wEta_hi * (7 / 5 : ℝ) +
          p.beta_hi * lam_hi / (p.q_lo * Tend_c) +
          (1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * u_max / p.Pz_lo +
          (lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 2) + p.beta_hi * lam_hi * u_max ^ 2 / (p.q_lo * Tend_c) +
            u_max + 1 / (8 * Tend_c)) / p.Pz_lo +
          (1 / 2 + (7 / 5 : ℝ) * u_max) * (nmHi_hi * (7 / 5 : ℝ) * d0_hi / (p.sMin_lo ^ 2 * p.Pz_lo) +
            (p.err_c + 1) * u_max / (p.q_lo * Tend_c ^ 2 * p.Pz_lo) + u_max / p.Pz_lo)) * u := by
      unfold OdeCfg.cPart; rw [hT0_def, hz_def, ← hu_sq]
      have ht1 : cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) ≤ lam_hi * p.wEta_hi * (7 / 5 : ℝ) * u := by
        have h : cfg.lam0 * cfg.wEtaT ≤ lam_hi * p.wEta_hi :=
          mul_le_mul c.hlam_le c.hwEta_le c.hwEta_nn (by linarith only [hlam_hi_ge1])
        nlinarith only [h, hu_pos]
      have ht2 : cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * u ^ 2 ≤ p.beta_hi * lam_hi / (p.q_lo * Tend_c) * u := by
        have hnum : cfg.betaT * cfg.lam0 ≤ p.beta_hi * lam_hi :=
          mul_le_mul c.hbeta_le c.hlam_le (by linarith only [c.hlam_ge1]) hbeta_hi_pos.le
        have hden : p.q_lo * (Tend_c * u) ≤ cfg.qLoC * cfg.TendLo :=
          mul_le_mul c.hqLoC_ge c.hTend_ge (by positivity) hqLoC_pos.le
        calc cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * u ^ 2
            ≤ p.beta_hi * lam_hi / (p.q_lo * (Tend_c * u)) * u ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum (by positivity) hden) (sq_nonneg u)
          _ = p.beta_hi * lam_hi / (p.q_lo * Tend_c) * u := by field_simp [hu_pos.ne', hq_lo_pos.ne', hTend_c_pos.ne']
      have ht3 : (1 / 2 : ℝ) * cfg.eRT ^ 2 * ((7 / 5 : ℝ) * u) ^ 2 / cfg.PzLo ≤
          (1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * u_max / p.Pz_lo * u := by
        have hnum : (1 / 2 : ℝ) * cfg.eRT ^ 2 * ((7 / 5 : ℝ) * u) ^ 2 ≤
            ((1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * u_max) * u := by
          have he2 : cfg.eRT ^ 2 ≤ p.eRT_hi ^ 2 := pow_le_pow_left₀ c.heRT_nn c.heRT_le 2
          have hmul2 : cfg.eRT ^ 2 * u * u ≤ p.eRT_hi ^ 2 * u_max * u :=
            mul_le_mul_of_nonneg_right (mul_le_mul he2 hu_le hu_pos.le (sq_nonneg p.eRT_hi)) hu_pos.le
          have ha : (1 / 2 : ℝ) * cfg.eRT ^ 2 * ((7 / 5 : ℝ) * u) ^ 2 = (1 / 2 : ℝ) * (49 / 25 : ℝ) * (cfg.eRT ^ 2 * u * u) := by ring
          have hb : ((1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * u_max) * u = (1 / 2 : ℝ) * (49 / 25 : ℝ) * (p.eRT_hi ^ 2 * u_max * u) := by ring
          linarith only [hmul2, ha, hb]
        calc _ ≤ ((1 / 2 : ℝ) * p.eRT_hi ^ 2 * (49 / 25 : ℝ) * u_max) * u / p.Pz_lo :=
              div_le_div₀ (by positivity) hnum hPz_lo_pos c.hPz_ge
          _ = _ := by ring
      have ht4 : (cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) + cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * cfg.TendLo) +
          1 + 1 / (8 * cfg.TendLo)) * (u ^ 2 / cfg.PzLo) ≤
          (lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 2) + p.beta_hi * lam_hi * u_max ^ 2 / (p.q_lo * Tend_c) +
            u_max + 1 / (8 * Tend_c)) / p.Pz_lo * u := by
        have ha : cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) * u ≤ lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 2) := by
          calc cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) * u
              ≤ (lam_hi * p.wEta_hi * (7 / 5 : ℝ) * u) * u := mul_le_mul_of_nonneg_right ht1 hu_pos.le
            _ = lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u ^ 2) := by ring
            _ ≤ lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [hu2_le]) (by positivity)
        have hb : cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * cfg.TendLo) * u ≤ p.beta_hi * lam_hi * u_max ^ 2 / (p.q_lo * Tend_c) := by
          have h1' : cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * cfg.TendLo) * u =
              (cfg.betaT * cfg.lam0 / (cfg.qLoC * cfg.TendLo) * u ^ 2) * u := by ring
          rw [h1']
          calc _ ≤ (p.beta_hi * lam_hi / (p.q_lo * Tend_c) * u) * u := mul_le_mul_of_nonneg_right ht2 hu_pos.le
            _ = p.beta_hi * lam_hi * u ^ 2 / (p.q_lo * Tend_c) := by ring
            _ ≤ p.beta_hi * lam_hi * u_max ^ 2 / (p.q_lo * Tend_c) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu2_le (by positivity)) (by positivity)
        have hc : (1 / (8 * cfg.TendLo)) * u ≤ 1 / (8 * Tend_c) := by
          have hTg : Tend_c * u ≤ cfg.TendLo := c.hTend_ge
          calc (1 / (8 * cfg.TendLo)) * u ≤ (1 / (8 * (Tend_c * u))) * u :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hTg])) hu_pos.le
            _ = 1 / (8 * Tend_c) := by field_simp [hu_pos.ne', hTend_c_pos.ne']
        have heq : (cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) + cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * cfg.TendLo) +
            1 + 1 / (8 * cfg.TendLo)) * (u ^ 2 / cfg.PzLo) =
            (cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) * u + cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * cfg.TendLo) * u +
              u + 1 / (8 * cfg.TendLo) * u) / cfg.PzLo * u := by ring
        rw [heq]
        refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (by linarith only [ha, hb, hu_le, hc])
          hPz_lo_pos c.hPz_ge) hu_pos.le
      have ht5 : (1 / 2 + (7 / 5 : ℝ) * u) * (cfg.nmHi * ((7 / 5 : ℝ) * u) * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
          (cfg.errHi + u ^ 2) * u ^ 2 / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + u ^ 2 / cfg.PzLo) ≤
          (1 / 2 + (7 / 5 : ℝ) * u_max) * (nmHi_hi * (7 / 5 : ℝ) * d0_hi / (p.sMin_lo ^ 2 * p.Pz_lo) +
            (p.err_c + 1) * u_max / (p.q_lo * Tend_c ^ 2 * p.Pz_lo) + u_max / p.Pz_lo) * u := by
        have ha : cfg.nmHi * ((7 / 5 : ℝ) * u) * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) ≤
            (nmHi_hi * (7 / 5 : ℝ) * d0_hi / (p.sMin_lo ^ 2 * p.Pz_lo)) * u := by
          have hnum : cfg.nmHi * (7 / 5 : ℝ) * cfg.d0 ≤ nmHi_hi * (7 / 5 : ℝ) * d0_hi :=
            mul_le_mul (by linarith only [c.hnmHi_le]) c.hd0_le (by linarith only [c.hd0_ge1]) (by positivity)
          have hden : p.sMin_lo ^ 2 * p.Pz_lo ≤ cfg.sMin ^ 2 * cfg.PzLo :=
            mul_le_mul (pow_le_pow_left₀ hsMin_lo_pos.le c.hsMin_ge 2) c.hPz_ge hPz_lo_pos.le (by positivity)
          rw [show cfg.nmHi * ((7 / 5 : ℝ) * u) * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) =
            (cfg.nmHi * (7 / 5 : ℝ) * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo)) * u by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum (by positivity) hden) hu_pos.le
        have hb : (cfg.errHi + u ^ 2) * u ^ 2 / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) ≤
            ((p.err_c + 1) * u_max / (p.q_lo * Tend_c ^ 2 * p.Pz_lo)) * u := by
          have hnum : (cfg.errHi + u ^ 2) * u ^ 2 ≤ ((p.err_c + 1) * u_max) * u ^ 3 := by
            have h1' : cfg.errHi + u ^ 2 ≤ (p.err_c + 1) * u ^ 2 := by linarith only [c.herr_le]
            have h2' : (cfg.errHi + u ^ 2) * u ^ 2 ≤ ((p.err_c + 1) * u ^ 2) * u ^ 2 :=
              mul_le_mul_of_nonneg_right h1' (sq_nonneg u)
            have h3' : ((p.err_c + 1) * u ^ 2) * u ^ 2 = ((p.err_c + 1) * u) * u ^ 3 := by ring
            have h4' : ((p.err_c + 1) * u) * u ^ 3 ≤ ((p.err_c + 1) * u_max) * u ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le (by linarith only [herr_c_pos])) (pow_nonneg hu_pos.le 3)
            linarith only [h2', h3', h4']
          have hden : p.q_lo * (Tend_c * u) ^ 2 * p.Pz_lo ≤ cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo :=
            mul_le_mul (mul_le_mul c.hqLoC_ge (pow_le_pow_left₀ (by positivity) c.hTend_ge 2) (by positivity) hqLoC_pos.le)
              c.hPz_ge hPz_lo_pos.le (by positivity)
          calc (cfg.errHi + u ^ 2) * u ^ 2 / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo)
              ≤ ((p.err_c + 1) * u_max) * u ^ 3 / (p.q_lo * (Tend_c * u) ^ 2 * p.Pz_lo) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = ((p.err_c + 1) * u_max / (p.q_lo * Tend_c ^ 2 * p.Pz_lo)) * u := by
                field_simp [hu_pos.ne', hq_lo_pos.ne', hTend_c_pos.ne', hPz_lo_pos.ne']
        have hc : u ^ 2 / cfg.PzLo ≤ (u_max / p.Pz_lo) * u := by
          rw [show u ^ 2 / cfg.PzLo = (u / cfg.PzLo) * u by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div₀ hum_pos.le hu_le hPz_lo_pos c.hPz_ge) hu_pos.le
        have hsum_nn : 0 ≤ cfg.nmHi * ((7 / 5 : ℝ) * u) * cfg.d0 / (cfg.sMin ^ 2 * cfg.PzLo) +
            (cfg.errHi + u ^ 2) * u ^ 2 / (cfg.qLoC * cfg.TendLo ^ 2 * cfg.PzLo) + u ^ 2 / cfg.PzLo := by
          have hnmP : 0 < cfg.nmHi := by rw [c.hnmHi_eq]; positivity
          have hd0P : 0 < cfg.d0 := by linarith only [c.hd0_ge1]
          have hsMP : 0 < cfg.sMin := by linarith only [c.hsMin_ge, hp.hsMin_ge]
          have hPzP : 0 < cfg.PzLo := by linarith only [c.hPz_ge, hp.hPz_ge]
          have hEN : 0 ≤ cfg.errHi := c.herr_nn
          positivity
        have hmul := mul_le_mul (by linarith only [hu_le] : 1 / 2 + (7 / 5 : ℝ) * u ≤ 1 / 2 + (7 / 5 : ℝ) * u_max)
          (by linarith only [ha, hb, hc] : _ ≤ (nmHi_hi * (7 / 5 : ℝ) * d0_hi / (p.sMin_lo ^ 2 * p.Pz_lo) +
            (p.err_c + 1) * u_max / (p.q_lo * Tend_c ^ 2 * p.Pz_lo) + u_max / p.Pz_lo) * u)
          hsum_nn (by positivity)
        exact hmul.trans_eq (by ring)
      linarith only [ht1, ht2, ht3, ht4, ht5]
    exact h1.trans (mul_le_mul_of_nonneg_right hp.hcPart_bd hu_pos.le)
  -- Bound `cfg.wFix ≤ p.w_bd / z_w`
  have hwFix_le : cfg.wFix ≤ p.w_bd / z_w := by
    rw [le_div_iff₀ hz0]; unfold OdeCfg.wFix
    rw [max_mul_of_nonneg _ _ hz0.le]
    refine max_le ?_ ?_
    · have ha : cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) * z_w ≤ lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 3) := by
        rw [← hu_sq, show cfg.lam0 * cfg.wEtaT * ((7 / 5 : ℝ) * u) * u ^ 2 = (cfg.lam0 * cfg.wEtaT) * ((7 / 5 : ℝ) * u ^ 3) by ring]
        exact mul_le_mul (mul_le_mul c.hlam_le c.hwEta_le c.hwEta_nn (by linarith only [hlam_hi_ge1]))
          (by linarith only [hu3_le]) (by positivity) (by positivity)
      have hb : cfg.betaT * cfg.lam0 * z_w / (cfg.qLoC * ((7 / 5 : ℝ) * u)) * z_w ≤
          p.beta_hi * lam_hi * u_max ^ 3 / (p.q_lo * (7 / 5 : ℝ)) := by
        rw [← hu_sq]
        have heq : cfg.betaT * cfg.lam0 * u ^ 2 / (cfg.qLoC * ((7 / 5 : ℝ) * u)) * u ^ 2 =
            cfg.betaT * cfg.lam0 * u ^ 3 / (cfg.qLoC * (7 / 5 : ℝ)) := by field_simp [hu_pos.ne']
        rw [heq]
        exact div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul c.hbeta_le c.hlam_le (by linarith only [c.hlam_ge1]) hbeta_hi_pos.le)
            hu3_le (pow_nonneg hu_pos.le 3) (by positivity))
          (by positivity) (by linarith only [c.hqLoC_ge])
      have hc : (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w) * z_w ≤
          (1 / 2 : ℝ) * (p.eRT_hi * ((7 / 5 : ℝ) * u_max)) ^ 2 := by
        have heq : (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 / (2 * z_w) * z_w = (1 / 2 : ℝ) * (cfg.eRT * ((7 / 5 : ℝ) * u)) ^ 2 := by
          field_simp [hz0.ne']
        rw [heq]
        have h1 : cfg.eRT * ((7 / 5 : ℝ) * u) ≤ p.eRT_hi * ((7 / 5 : ℝ) * u_max) :=
          mul_le_mul c.heRT_le (by linarith only [hu_le]) (by positivity) heRT_hi_pos.le
        linarith only [pow_le_pow_left₀ (mul_nonneg c.heRT_nn (by positivity)) h1 2]
      have hwB0F : cfg.wBlk0Fix * z_w ≤
          lam_hi * p.wEta_hi * ((7 / 5 : ℝ) * u_max ^ 3) +
          p.beta_hi * lam_hi * u_max ^ 3 / (p.q_lo * (7 / 5 : ℝ)) +
          (1 / 2 : ℝ) * (p.eRT_hi * ((7 / 5 : ℝ) * u_max)) ^ 2 +
          ((1 / 2 : ℝ) * ((2401 / 2500 : ℝ) * d0_hi) + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u_max ^ 4 := by
        unfold OdeCfg.wBlk0Fix; rw [hT0_def, hz_def]
        have hwt : cfg.wTerm * z_w ≤
            ((1 / 2 : ℝ) * ((2401 / 2500 : ℝ) * d0_hi) + 49 / 50 + (1 / 2 : ℝ) * lam_hi ^ 2) * u_max ^ 4 := c.hwTerm_le
        linarith only [ha, hb, hc, hwt]
      dsimp only [lam_hi, d0_hi, u_max] at hwB0F
      have h1 := c.hwWall_le
      have h2 := c.hwCap_le
      linarith only [hwB0F, h1, h2, hp.hwFix1_bd]
    · have hwSm : cfg.wSmallThresh * z_w ≤
          ((7 / 5 : ℝ) * (p.M0_z + 2 * u_max ^ 2) + p.beta_hi * ((7 / 5 : ℝ) * u_max ^ 2) + 8 * u_max) * u_max := by
        unfold OdeCfg.wSmallThresh; rw [hT0_def]
        change (2 * 0 + (7 / 5 : ℝ) * u * (cfg.M0Hi + 2) + cfg.betaT * ((7 / 5 : ℝ) * u) + 8) * z_w ≤ _
        rw [← hu_sq]
        have heq : (2 * 0 + (7 / 5 : ℝ) * u * (cfg.M0Hi + 2) + cfg.betaT * ((7 / 5 : ℝ) * u) + 8) * u ^ 2 =
            ((7 / 5 : ℝ) * (cfg.M0Hi * u ^ 2 + 2 * u ^ 2) + cfg.betaT * ((7 / 5 : ℝ) * u ^ 2) + 8 * u) * u := by ring
        rw [heq]
        have h1 : cfg.M0Hi * u ^ 2 ≤ p.M0_z := by rw [hu_sq]; exact c.hM0_z
        have h2 : cfg.betaT * ((7 / 5 : ℝ) * u ^ 2) ≤ p.beta_hi * ((7 / 5 : ℝ) * u_max ^ 2) :=
          mul_le_mul c.hbeta_le (by linarith only [hu2_le]) (by positivity) hbeta_hi_pos.le
        have hnn : 0 ≤ (7 / 5 : ℝ) * (cfg.M0Hi * u ^ 2 + 2 * u ^ 2) + cfg.betaT * ((7 / 5 : ℝ) * u ^ 2) + 8 * u := by
          positivity
        have hnn_rhs : 0 ≤ (7 / 5 : ℝ) * (p.M0_z + 2 * u_max ^ 2) + p.beta_hi * ((7 / 5 : ℝ) * u_max ^ 2) + 8 * u_max := by
          positivity
        exact mul_le_mul (by linarith only [h1, hu2_le, h2, hu_le]) hu_le hu_pos.le hnn_rhs
      have hnn : 0 ≤ cfg.wSmallThresh * z_w := by
        have hwt : 0 ≤ cfg.wSmallThresh := by
          unfold OdeCfg.wSmallThresh
          have h1 : 0 ≤ cfg.T0 * (cfg.M0Hi + 2) := by positivity
          have h2 : 0 ≤ cfg.betaT * cfg.T0 := by positivity
          have h3 : 0 ≤ cfg.χ_w := le_rfl
          linarith only [h1, h2, h3]
        exact mul_nonneg hwt hz0.le
      rw [mul_assoc, hz_def]
      have h1z : 1 + z_w / 2 ≤ 1 + (1 / 2 : ℝ) * u_max ^ 2 := by
        dsimp only [u_max]; linarith only [hzw_le]
      exact (mul_le_mul h1z hwSm hnn (by positivity)).trans hp.hwFix2_bd
  -- Invoke `packTrapezoidInt_ode` with `wallOracleLin_depth0` on `[TendLo, T0]`
  have hO0 : WallOracleLin cfg.TendLo cfg.T0 cfg.χ_w cfg.c_w cfg.ov_w := by
    have h0 := wallOracleLin_depth0 (s_lo := Tend_c * u) (s_hi := (7 / 5 : ℝ) * u) (by positivity) (by linarith only [hu_le10])
    intro χ' z' L' hχ' hχm hz1' hz2'
    exact h0 χ' z' L' hχ' hχm (c.hTend_ge.trans hz1') (by rw [← hT0_def]; exact hz2')
  have hχ_need : cfg.chiNeed ≤ χ_w := c.hchi_le.trans hχ_ge
  rcases cfg.packTrapezoidInt_ode c.hV hO0 hχ_need L_w with ⟨P, hP⟩
  refine ⟨P, (hP.trans (min_le_right _ _)).trans ?_⟩
  have hmax_le : max cfg.cFull cfg.cPart ≤ p.c_bd * u :=
    max_le (c.hcFull_le.trans (mul_le_mul_of_nonneg_right hp.hcFull_bd hu_pos.le)) hcPart_le
  have hmul := mul_le_mul_of_nonneg_right hmax_le (Nat.cast_nonneg (α := ℝ) L_w)
  linarith only [hmul, hwFix_le]

private def d1Cert_wide : D1Cert :=
  { u_max := 1 / 10, q_lo := 4927 / 10000, sMin_lo := 9313 / 10000, beta_hi := 11387 / 10000
    err_c := 613 / 200, Pz_lo := 5861 / 2000, PzAdv_lo := 29277 / 10000
    M0_z := 391 / 250, M1Lo_z := 3019 / 1000, M1Hi_z := 901 / 250, MKHi_z := 7533 / 500
    wEta_hi := 10701 / 10000, eRT_hi := 2163 / 2000, wRCap_u := 214 / 10
    wSlab_z := 811 / 10, LSeg_u3 := 111 / 10, chi_bd := 16, c_bd := 75 / 10, w_bd := 18 }

private theorem d1Cert_wide_valid : d1Cert_wide.Valid := by
  refine ⟨by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide],
    by norm_num [d1Cert_wide], by norm_num [d1Cert_wide], by norm_num [d1Cert_wide]⟩

private def d1Cert_mid : D1Cert :=
  { u_max := 1 / 15, q_lo := 4967 / 10000, sMin_lo := 4771 / 5000, beta_hi := 437 / 400
    err_c := 751 / 250, Pz_lo := 7423 / 2500, PzAdv_lo := 29683 / 10000
    M0_z := 773 / 500, M1Lo_z := 3043 / 1000, M1Hi_z := 1697 / 500, MKHi_z := 1864 / 125
    wEta_hi := 10467 / 10000, eRT_hi := 2629 / 2500, wRCap_u := 211 / 10
    wSlab_z := 735 / 10, LSeg_u3 := 119 / 10, chi_bd := 16, c_bd := 63 / 10, w_bd := 14 }

private theorem d1Cert_mid_valid : d1Cert_mid.Valid := by
  refine ⟨by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid],
    by norm_num [d1Cert_mid], by norm_num [d1Cert_mid], by norm_num [d1Cert_mid]⟩

private def d1Cert_sharp : D1Cert :=
  { u_max := 1 / 50, q_lo := 4997 / 10000, sMin_lo := 4931 / 5000, beta_hi := 5139 / 5000
    err_c := 293 / 100, Pz_lo := 7493 / 2500, PzAdv_lo := 29971 / 10000
    M0_z := 383 / 250, M1Lo_z := 3059 / 1000, M1Hi_z := 3151 / 1000, MKHi_z := 7399 / 500
    wEta_hi := 10141 / 10000, eRT_hi := 5073 / 5000, wRCap_u := 208 / 10
    wSlab_z := 651 / 10, LSeg_u3 := 13, chi_bd := 16, c_bd := 56 / 10, w_bd := 11 }

private theorem d1Cert_sharp_valid : d1Cert_sharp.Valid := by
  refine ⟨by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp],
    by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp], by norm_num [d1Cert_sharp]⟩

/-- Depth-1 ODE-glide affine wall oracle (wide range `s_hi ≤ 1 / 100`):
`χ_min = 16 / s_lo`, slope `c_w = (75 / 10) * √s_hi`, overhead `ov_w = 18 / s_lo`. -/
theorem wallOracleLin_depth1_wide {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hhi : s_hi ≤ 1 / 100) :
    WallOracleLin s_lo s_hi (16 / s_lo) ((75 / 10) * Real.sqrt s_hi) (18 / s_lo) := by
  intro χ_w z_w L_w _ hχ_ge hz_lo hz_hi
  have hz0 : 0 < z_w := lt_of_lt_of_le hlo hz_lo
  have hχ_z : d1Cert_wide.chi_bd / z_w ≤ χ_w := by
    change 16 / z_w ≤ χ_w
    exact (div_le_div_of_nonneg_left (by norm_num) hlo hz_lo).trans hχ_ge
  rcases odeCfg_depth1_eval d1Cert_wide d1Cert_wide_valid hz0
    (by change z_w ≤ (1 / 10 : ℝ) ^ 2; linarith only [hz_hi, hhi]) L_w hχ_z with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  change (75 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) + 18 / z_w ≤ _
  have h1 : (75 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) ≤ (75 / 10 : ℝ) * Real.sqrt s_hi * (L_w : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_hi) (by norm_num)) (Nat.cast_nonneg _)
  have h2 : 18 / z_w ≤ 18 / s_lo := div_le_div_of_nonneg_left (by norm_num) hlo hz_lo
  linarith only [h1, h2]

/-- Depth-1 ODE-glide affine wall oracle (medium range `s_hi ≤ 1 / 225`):
`χ_min = 16 / s_lo`, slope `c_w = (63 / 10) * √s_hi`, overhead `ov_w = 14 / s_lo`. -/
theorem wallOracleLin_depth1_mid {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hhi : s_hi ≤ 1 / 225) :
    WallOracleLin s_lo s_hi (16 / s_lo) ((63 / 10) * Real.sqrt s_hi) (14 / s_lo) := by
  intro χ_w z_w L_w _ hχ_ge hz_lo hz_hi
  have hz0 : 0 < z_w := lt_of_lt_of_le hlo hz_lo
  have hχ_z : d1Cert_mid.chi_bd / z_w ≤ χ_w := by
    change 16 / z_w ≤ χ_w
    exact (div_le_div_of_nonneg_left (by norm_num) hlo hz_lo).trans hχ_ge
  rcases odeCfg_depth1_eval d1Cert_mid d1Cert_mid_valid hz0
    (by change z_w ≤ (1 / 15 : ℝ) ^ 2; linarith only [hz_hi, hhi]) L_w hχ_z with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  change (63 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) + 14 / z_w ≤ _
  have h1 : (63 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) ≤ (63 / 10 : ℝ) * Real.sqrt s_hi * (L_w : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_hi) (by norm_num)) (Nat.cast_nonneg _)
  have h2 : 14 / z_w ≤ 14 / s_lo := div_le_div_of_nonneg_left (by norm_num) hlo hz_lo
  linarith only [h1, h2]

/-- Depth-1 ODE-glide affine wall oracle (sharp range `s_hi ≤ 1 / 2500`):
`χ_min = 16 / s_lo`, slope `c_w = (56 / 10) * √s_hi`, overhead `ov_w = 11 / s_lo`. -/
theorem wallOracleLin_depth1 {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hhi : s_hi ≤ 1 / 2500) :
    WallOracleLin s_lo s_hi (16 / s_lo) ((56 / 10) * Real.sqrt s_hi) (11 / s_lo) := by
  intro χ_w z_w L_w _ hχ_ge hz_lo hz_hi
  have hz0 : 0 < z_w := lt_of_lt_of_le hlo hz_lo
  have hχ_z : d1Cert_sharp.chi_bd / z_w ≤ χ_w := by
    change 16 / z_w ≤ χ_w
    exact (div_le_div_of_nonneg_left (by norm_num) hlo hz_lo).trans hχ_ge
  rcases odeCfg_depth1_eval d1Cert_sharp d1Cert_sharp_valid hz0
    (by change z_w ≤ (1 / 50 : ℝ) ^ 2; linarith only [hz_hi, hhi]) L_w hχ_z with ⟨P, hP⟩
  refine ⟨P, hP.trans ?_⟩
  change (56 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) + 11 / z_w ≤ _
  have h1 : (56 / 10 : ℝ) * Real.sqrt z_w * (L_w : ℝ) ≤ (56 / 10 : ℝ) * Real.sqrt s_hi * (L_w : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz_hi) (by norm_num)) (Nat.cast_nonneg _)
  have h2 : 11 / z_w ≤ 11 / s_lo := div_le_div_of_nonneg_left (by norm_num) hlo hz_lo
  linarith only [h1, h2]

end SquarePacking.UpperBound
