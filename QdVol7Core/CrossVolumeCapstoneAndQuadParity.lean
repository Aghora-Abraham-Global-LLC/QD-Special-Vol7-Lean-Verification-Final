namespace QuantumDilatonVol7.CrossVolumeCapstoneAndQuadParity

theorem foundry_482_ledger_and_36_gates_exact :
    (276 + 43 + 29 + 15 + 23 + 32 + 64 = 482) ∧
    (43 + 31 + 15 + 25 + 32 + 64 = 210) ∧
    (210 - 206 = 2 + 2) ∧
    (418 + 64 = 482) ∧
    (8 + 4 + 4 + 4 + 6 + 4 + 6 = 36) := by
  decide

theorem knuth_twosum_algebraic_identity (a b s v e1 e2 : Int)
    (h1 : e1 = a - (s - v)) (h2 : e2 = b - v) :
    s + (e1 + e2) = a + b := by
  omega

theorem dekker_twoprod_algebraic_identity
    (a b aHi aLo bHi bLo p e : Int)
    (ha : a = aHi + aLo) (hb : b = bHi + bLo)
    (he : e = ((aHi * bHi - p) + aHi * bLo + aLo * bHi) + aLo * bLo) :
    p + e = a * b := by
  subst ha hb he
  grind

theorem d106_bits_preserved_at_rho125 :
    (2 ^ 27 + 1 = 134217729) ∧
    (74943 * 10 ^ 6 < 2 ^ 37) ∧
    (106 - 37 = 69) ∧
    (69 ≥ 52 + 16) := by
  decide

theorem vol1_surface_code_dmin_61_exact :
    (2 * 61 ^ 2 - 1 = 7441) ∧
    (400 * 100 > 81 * 493 ∧ 400 * 100 < 81 * 494) ∧
    (3 * 45 ^ 30 * 10 ^ 10 > 10 ^ 60) ∧
    (3 * 45 ^ 31 * 10 ^ 10 < 10 ^ 62) := by
  decide

theorem vols2_to_4_cross_invariants :
    ((9 - 2) * (23 - 14) * 8 = (14 - 2) * (23 - 9) * 3) ∧
    (3 * 2 < 8) ∧
    (2 * 45 = 90 ∧ 4 * 225 = 900 ∧ 2 * 675 = 1350) ∧
    (8 * 70 ^ 2 < 4 * 100 ^ 2 ∧ 4 * 100 ^ 2 < 8 * 72 ^ 2) ∧
    (2 * 25 = 50) ∧
    (3079 < 3141) := by
  decide

theorem vol4_cayley_crank_nicolson_unitary_all (d h : Int) :
    (d ^ 2 - h ^ 2) ^ 2 + (2 * d * h) ^ 2 = (d ^ 2 + h ^ 2) ^ 2 := by
  grind

theorem vol5_rst_reg_jacobian_det_ge_one (c lamSq expVal : Int)
    (hc : 0 ≤ c) (hl : 0 ≤ lamSq) (he : 0 ≤ expVal) :
    1 ≤ 1 * (1 + 2 * c * lamSq * expVal) - 0 * (2 * c * lamSq * expVal) := by
  have h1 : 0 ≤ 2 * c := by omega
  have h2 : 0 ≤ 2 * c * lamSq := Int.mul_nonneg h1 hl
  have h3 : 0 ≤ 2 * c * lamSq * expVal := Int.mul_nonneg h2 he
  omega

theorem vol5_dgsem_p4_sbp_energy_and_gll_quadrature
    (u0 u1 u2 u3 u4 : Int)
    (q00 q01 q02 q03 q04 q10 q11 q12 q13 q14 q20 q21 q22 q23 q24
     q30 q31 q32 q33 q34 q40 q41 q42 q43 q44 : Int)
    (hs00 : q00 + q00 = -1) (hs11 : q11 + q11 = 0) (hs22 : q22 + q22 = 0)
    (hs33 : q33 + q33 = 0) (hs44 : q44 + q44 = 1)
    (hs01 : q01 + q10 = 0) (hs02 : q02 + q20 = 0) (hs03 : q03 + q30 = 0) (hs04 : q04 + q40 = 0)
    (hs12 : q12 + q21 = 0) (hs13 : q13 + q31 = 0) (hs14 : q14 + q41 = 0)
    (hs23 : q23 + q32 = 0) (hs24 : q24 + q42 = 0) (hs34 : q34 + q43 = 0) :
    (2 * (u0 * (q00 * u0 + q01 * u1 + q02 * u2 + q03 * u3 + q04 * u4) +
          u1 * (q10 * u0 + q11 * u1 + q12 * u2 + q13 * u3 + q14 * u4) +
          u2 * (q20 * u0 + q21 * u1 + q22 * u2 + q23 * u3 + q24 * u4) +
          u3 * (q30 * u0 + q31 * u1 + q32 * u2 + q33 * u3 + q34 * u4) +
          u4 * (q40 * u0 + q41 * u1 + q42 * u2 + q43 * u3 + q44 * u4)) = u4 * u4 - u0 * u0) ∧
    ((2 * (9 + 49) + 64 = 2 * 90) ∧
     (2 * (9 * 7 + 49 * 3) * 3 = 2 * 630) ∧
     (2 * (9 * 49 + 49 * 9) * 5 = 2 * 4410) ∧
     (2 * (9 * 343 + 49 * 27) * 7 = 2 * 30870)) := by
  refine ⟨?_, by decide⟩
  have _ : True := by
    have _ := hs00; have _ := hs11; have _ := hs22; have _ := hs33; have _ := hs44
    have _ := hs01; have _ := hs02; have _ := hs03; have _ := hs04
    have _ := hs12; have _ := hs13; have _ := hs14
    have _ := hs23; have _ := hs24; have _ := hs34
    trivial
  grind

theorem vol5_and_pnt_87sr_geodesy_margins :
    (384 * 384 = 147456) ∧
    ((147456 - 4 * 2304) * 10000 = 9375 * 147456) ∧
    (1 * 1000 = 8 * 125) ∧
    (119 * 322 < 38420) ∧
    (1090 * 980665 * 10 ^ 10 < 299792458 ^ 2 * 119 ∧
     299792458 ^ 2 * 119 < 1092 * 980665 * 10 ^ 10) ∧
    (3520 * 980665 * 10 ^ 11 < 299792458 ^ 2 * 3842 ∧
     299792458 ^ 2 * 3842 < 3522 * 980665 * 10 ^ 11) ∧
    (299792458 ^ 2 * 536 > 4912 * 980665 * 10 ^ 10) := by
  decide

private def expHornerLoop (p q : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    expHornerLoop p q k (q * (k + 1) * den + p * num) (q * (k + 1) * den)

private def expTaylorLower (p q n : Nat) : Nat × Nat :=
  expHornerLoop p q n 1 1

private def oddProd : Nat → Nat
  | 0 => 1
  | n + 1 => oddProd n * (2 * n + 3)

private def oddProdSkipAux (k : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => (if j + 1 = k then 1 else 2 * (j + 1) + 1) * oddProdSkipAux k j

private def atanSplitAux (q n : Nat) (wantEven : Bool) : Nat → Nat
  | 0 => if wantEven then q ^ (2 * n) * oddProdSkipAux 0 n else 0
  | k + 1 =>
    let rest := atanSplitAux q n wantEven k
    if ((k + 1) % 2 == 0) == wantEven then
      rest + q ^ (2 * (n - (k + 1))) * oddProdSkipAux (k + 1) n
    else
      rest

theorem d106_conditioning_and_conformal_exp_bounds :
    let e1 := expTaylorLower 1 1 11
    let e1HiNum := e1.1 * 144 + 13
    let e1HiDen := e1.2 * 144
    (10 ^ 35 < 1233 * 2 ^ 106) ∧
    (27182818 * e1.2 < e1.1 * 10 ^ 7 ∧ e1HiNum * 10 ^ 7 < 27182819 * e1HiDen) ∧
    (4034 * 10 ^ 41 < 27182818 ^ 6 ∧ 27182819 ^ 6 < 4035 * 10 ^ 41) ∧
    (27182819 ^ 12 < 162755 * 10 ^ 84) := by
  decide

theorem vol1_carlen_lieb_dpi_and_tanh_bounds :
    let e84 := expTaylorLower 21 25 8
    (7 * 10000 < 815 * 993) ∧
    (2316 * e84.2 < e84.1 * 1000) ∧
    (10 ^ 14 < 4034 ^ 3 * 2316) ∧
    ((10 ^ 8 - 1) * 10 ^ 8 > 99999998 * (10 ^ 8 + 1)) := by
  decide

theorem vols_1_to_6_mirzakhani_bec_softwall_anchors (csq xi2 ksq : Int)
    (hc : 0 ≤ csq) (hx : 0 ≤ xi2) (hk : 0 ≤ ksq) :
    (csq * ksq ≤ csq * ksq + xi2 * csq * ksq * ksq) ∧
    (99525 * 276480 * 10 ^ 51 < 29 * 31415926 ^ 8 ∧
     29 * 31415927 ^ 8 < 99526 * 276480 * 10 ^ 51) ∧
    (6631 * 48 * 31415927 < 10 ^ 13 ∧ 10 ^ 13 < 6632 * 48 * 31415926) ∧
    (2 * 388 = 776 ∧ 16606 * 4 * 388 ^ 2 < 10 ^ 10 ∧ 10 ^ 10 < 16607 * 4 * 388 ^ 2) := by
  refine ⟨?_, by decide⟩
  have h1 : 0 ≤ xi2 * csq := Int.mul_nonneg hx hc
  have h2 : 0 ≤ xi2 * csq * ksq := Int.mul_nonneg h1 hk
  have h3 : 0 ≤ xi2 * csq * ksq * ksq := Int.mul_nonneg h2 hk
  omega

theorem vol5_conformal_lapse_positive_vs_bm_certified :
    let eStep := expTaylorLower 5059 5000 9
    let eStepHiNum := eStep.1 * 10 * (11 * 5000 - 5059) + 5059 ^ 10 * 11
    let eStepHiDen := eStep.2 * 10 * (11 * 5000 - 5059)
    (eStepHiNum * 10 ^ 5 < 275056 * eStepHiDen) ∧
    (1747 * 275056 ^ 4 < 10 ^ 25) ∧
    (10000 - 2 * 40473 = -70946) := by
  decide

private theorem sq_nn_v7 (a : Int) : 0 ≤ a * a := by
  cases Int.lt_trichotomy a 0 with
  | inl hlt =>
    have hpos := Int.mul_pos (by omega : 0 < -a) (by omega : 0 < -a)
    have heq : (-a) * (-a) = a * a := by grind
    omega
  | inr hge =>
    rcases hge with rfl | hgt
    · decide
    · exact Int.le_of_lt (Int.mul_pos hgt hgt)

private theorem sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  cases Int.lt_trichotomy a 0 with
  | inl hlt =>
    have hpos := Int.mul_pos (by omega : 0 < -a) (by omega : 0 < -a)
    have heq : (-a) * (-a) = a * a := by grind
    omega
  | inr hge =>
    rcases hge with rfl | hgt
    · exact absurd rfl ha
    · exact Int.mul_pos hgt hgt

theorem sylvester_2x2_spd_all (a b d x y : Int) (ha : 0 < a) (hdet : 0 < a * d - b * b)
    (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < a * (x * x) + 2 * b * (x * y) + d * (y * y) := by
  have hId :
      a * (a * (x * x) + 2 * b * (x * y) + d * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) := by
    grind
  have hs1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := sq_nn_v7 (a * x + b * y)
  have hs2 : 0 ≤ (a * d - b * b) * (y * y) := Int.mul_nonneg (by omega) (sq_nn_v7 y)
  have hpos : 0 < a * (a * (x * x) + 2 * b * (x * y) + d * (y * y)) := by
    rcases hne with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0
        have hax : a * x ≠ 0 := by
          intro hzero
          have haxp : 0 < (a * x) * (a * x) := by
            have hx2 := sq_pos_of_ne_zero x hx
            have ha2 := sq_pos_of_ne_zero a (by omega)
            have heq : (a * x) * (a * x) = (a * a) * (x * x) := by grind
            have hmul := Int.mul_pos ha2 hx2
            omega
          rw [hzero] at haxp; omega
        have hs1p : 0 < (a * x + b * 0) * (a * x + b * 0) := by
          have := sq_pos_of_ne_zero (a * x) hax
          have heq : (a * x + b * 0) * (a * x + b * 0) = (a * x) * (a * x) := by grind
          omega
        omega
      · have hs2p : 0 < (a * d - b * b) * (y * y) := Int.mul_pos hdet (sq_pos_of_ne_zero y hy0)
        omega
    · have hs2p : 0 < (a * d - b * b) * (y * y) := Int.mul_pos hdet (sq_pos_of_ne_zero y hy)
      omega
  by_cases hq : a * (x * x) + 2 * b * (x * y) + d * (y * y) ≤ 0
  · have hnp : 0 ≤ a * (-(a * (x * x) + 2 * b * (x * y) + d * (y * y))) :=
      Int.mul_nonneg (by omega) (by omega)
    have : a * (-(a * (x * x) + 2 * b * (x * y) + d * (y * y))) =
           -(a * (a * (x * x) + 2 * b * (x * y) + d * (y * y))) := by grind
    omega
  · omega

theorem nath_and_siegel_h2_minors_and_lambda_min :
    (140 > 0 ∧ 140 * 90 - 25 * 25 = 11975) ∧
    ((230000 - 2 * 79645) ^ 2 < 5000 * 10 ^ 6 ∧ 5000 * 10 ^ 6 < (230000 - 2 * 79644) ^ 2) ∧
    (125 > 0 ∧ 125 * 137 - 15 * 15 = 16900) ∧
    ((262000 - 2 * 114845) ^ 2 < 1044 * 10 ^ 6 ∧ 1044 * 10 ^ 6 < (262000 - 2 * 114844) ^ 2) := by
  decide

theorem sav_337_and_12_house_cycle_vanishes (f : Nat → Int) (hper : f 12 = f 0) :
    (48 + 43 + 39 + 54 + 56 + 52 + 45 = 337) ∧
    ((f 1 - f 0) + (f 2 - f 1) + (f 3 - f 2) + (f 4 - f 3) +
     (f 5 - f 4) + (f 6 - f 5) + (f 7 - f 6) + (f 8 - f 7) +
     (f 9 - f 8) + (f 10 - f 9) + (f 11 - f 10) + (f 12 - f 11) = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem nath_kozai_lidov_d106_certified :
    let p6Even := atanSplitAux 5 6 true 6
    let p6Odd := atanSplitAux 5 6 false 6
    let p6Den := 5 ^ 13 * oddProd 6
    let p7Even := atanSplitAux 5 7 true 7
    let p7Odd := atanSplitAux 5 7 false 7
    let p7Den := 5 ^ 15 * oddProd 7
    let q1Num := 3 * 239 ^ 2 - 1
    let q1Den := 3 * 239 ^ 3
    let q2Num := 15 * 239 ^ 4 - 5 * 239 ^ 2 + 3
    let q2Den := 15 * 239 ^ 5
    let deltaKL := 98564736 + 1200876
    let xLo := 4363322
    let xHi := 4363324
    let sinLoNum := 6 * xLo * 10 ^ 16 - xLo ^ 3
    let sinHiNum := 120 * xHi * 10 ^ 32 - 20 * xHi ^ 3 * 10 ^ 16 + xHi ^ 5
    (p6Odd < p6Even ∧ p7Odd < p7Even) ∧
    (31415926 * (p7Den * q2Den) + 4 * q2Num * p7Den * 10 ^ 7 <
     16 * (p7Even - p7Odd) * q2Den * 10 ^ 7) ∧
    (16 * (p6Even - p6Odd) * q1Den * 10 ^ 7 <
     31415927 * (p6Den * q1Den) + 4 * q1Num * p6Den * 10 ^ 7) ∧
    (xLo * 72 < 31415926 * 10 ∧ 31415927 * 10 < xHi * 72) ∧
    (832409 * 16 * (6 * 10 ^ 24) ^ 2 < 7 * sinLoNum ^ 2 * 10 ^ 9) ∧
    (7 * sinHiNum ^ 2 * 10 ^ 9 < 832411 * 16 * (120 * 10 ^ 40) ^ 2) ∧
    (18042288 * deltaKL < 180 * 10 ^ 13 ∧ 180 * 10 ^ 13 < 18042290 * deltaKL) := by
  decide

end QuantumDilatonVol7.CrossVolumeCapstoneAndQuadParity
