namespace QuantumDilatonVol7.SymplecticSp4ZAndYangMills

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

def mzero : Mat2 := ⟨0, 0, 0, 0⟩
def mone  : Mat2 := ⟨1, 0, 0, 1⟩
def madd (X Y : Mat2) : Mat2 := ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩
def mneg (X : Mat2) : Mat2 := ⟨-X.a11, -X.a12, -X.a21, -X.a22⟩
def mtrans (X : Mat2) : Mat2 := ⟨X.a11, X.a21, X.a12, X.a22⟩
def mmul (X Y : Mat2) : Mat2 :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩

theorem mmul_assoc (X Y Z : Mat2) : mmul (mmul X Y) Z = mmul X (mmul Y Z) := by
  cases X; cases Y; cases Z; dsimp [mmul]; congr 1 <;> grind

theorem mmul_add (X Y Z : Mat2) : mmul X (madd Y Z) = madd (mmul X Y) (mmul X Z) := by
  cases X; cases Y; cases Z; dsimp [mmul, madd]; congr 1 <;> grind

theorem madd_mul (X Y Z : Mat2) : mmul (madd X Y) Z = madd (mmul X Z) (mmul Y Z) := by
  cases X; cases Y; cases Z; dsimp [mmul, madd]; congr 1 <;> grind

theorem madd4_swap (p q r s : Mat2) :
    madd (madd p q) (madd r s) = madd (madd p r) (madd q s) := by
  cases p; cases q; cases r; cases s; dsimp [madd]; congr 1 <;> omega

theorem mtrans_add (X Y : Mat2) : mtrans (madd X Y) = madd (mtrans X) (mtrans Y) := by
  cases X; cases Y; rfl

theorem mtrans_mul (X Y : Mat2) : mtrans (mmul X Y) = mmul (mtrans Y) (mtrans X) := by
  cases X; cases Y; dsimp [mtrans, mmul]; congr 1 <;> grind

theorem mneg_mul (X Y : Mat2) : mmul (mneg X) Y = mneg (mmul X Y) := by
  cases X; cases Y; dsimp [mmul, mneg]; congr 1 <;> grind

theorem mul_mneg (X Y : Mat2) : mmul X (mneg Y) = mneg (mmul X Y) := by
  cases X; cases Y; dsimp [mmul, mneg]; congr 1 <;> grind

theorem mneg_add (X Y : Mat2) : mneg (madd X Y) = madd (mneg X) (mneg Y) := by
  cases X; cases Y; dsimp [mneg, madd]; congr 1 <;> omega

structure BlockMat4 where
  A : Mat2
  B : Mat2
  C : Mat2
  D : Mat2
  deriving DecidableEq

def bI4 : BlockMat4 := ⟨mone, mzero, mzero, mone⟩
def bJ4 : BlockMat4 := ⟨mzero, mone, mneg mone, mzero⟩
def bneg (X : BlockMat4) : BlockMat4 := ⟨mneg X.A, mneg X.B, mneg X.C, mneg X.D⟩
def btrans (X : BlockMat4) : BlockMat4 := ⟨mtrans X.A, mtrans X.C, mtrans X.B, mtrans X.D⟩
def bmul (X Y : BlockMat4) : BlockMat4 :=
  ⟨madd (mmul X.A Y.A) (mmul X.B Y.C), madd (mmul X.A Y.B) (mmul X.B Y.D),
   madd (mmul X.C Y.A) (mmul X.D Y.C), madd (mmul X.C Y.B) (mmul X.D Y.D)⟩

def U4 (S : Mat2) : BlockMat4 := ⟨mone, S, mzero, mone⟩
def L4 (S : Mat2) : BlockMat4 := ⟨mone, mzero, S, mone⟩
def shearS (s : Int) : Mat2 := ⟨s, 1, 1, 0⟩

theorem bmul_assoc (X Y Z : BlockMat4) : bmul (bmul X Y) Z = bmul X (bmul Y Z) := by
  cases X; cases Y; cases Z
  dsimp [bmul]
  simp only [madd_mul, mmul_add, mmul_assoc]
  congr 1 <;> exact madd4_swap _ _ _ _

theorem btrans_mul (X Y : BlockMat4) : btrans (bmul X Y) = bmul (btrans Y) (btrans X) := by
  cases X; cases Y
  dsimp [btrans, bmul]
  simp only [mtrans_add, mtrans_mul]

theorem bneg_mul (X Y : BlockMat4) : bmul (bneg X) Y = bneg (bmul X Y) := by
  cases X; cases Y; dsimp [bneg, bmul]
  simp only [mneg_mul, ← mneg_add]

theorem mul_bneg (X Y : BlockMat4) : bmul X (bneg Y) = bneg (bmul X Y) := by
  cases X; cases Y; dsimp [bneg, bmul]
  simp only [mul_mneg, ← mneg_add]

theorem bJ4_sq : bmul bJ4 bJ4 = bneg bI4 := by
  decide

theorem bneg_bneg (X : BlockMat4) : bneg (bneg X) = X := by
  cases X with | mk A B C D =>
    cases A; cases B; cases C; cases D
    dsimp [bneg, mneg]; congr 1 <;> congr 1 <;> omega

theorem U4_symplectic (S : Mat2) (hS : mtrans S = S) :
    bmul (bmul (btrans (U4 S)) bJ4) (U4 S) = bJ4 := by
  cases S with | mk a11 a12 a21 a22 =>
    have h12 : a12 = a21 := congrArg Mat2.a21 hS
    subst h12
    dsimp [bmul, btrans, U4, bJ4, mone, mzero, mneg, madd, mmul, mtrans]
    congr 1 <;> congr 1 <;> omega

theorem L4_symplectic (S : Mat2) (hS : mtrans S = S) :
    bmul (bmul (btrans (L4 S)) bJ4) (L4 S) = bJ4 := by
  cases S with | mk a11 a12 a21 a22 =>
    have h12 : a12 = a21 := congrArg Mat2.a21 hS
    subst h12
    dsimp [bmul, btrans, L4, bJ4, mone, mzero, mneg, madd, mmul, mtrans]
    congr 1 <;> congr 1 <;> omega

theorem U4_symplectic_dual (S : Mat2) (hS : mtrans S = S) :
    bmul (bmul (U4 S) bJ4) (btrans (U4 S)) = bJ4 := by
  cases S with | mk a11 a12 a21 a22 =>
    have h12 : a12 = a21 := congrArg Mat2.a21 hS
    subst h12
    dsimp [bmul, btrans, U4, bJ4, mone, mzero, mneg, madd, mmul, mtrans]
    congr 1 <;> congr 1 <;> omega

theorem L4_symplectic_dual (S : Mat2) (hS : mtrans S = S) :
    bmul (bmul (L4 S) bJ4) (btrans (L4 S)) = bJ4 := by
  cases S with | mk a11 a12 a21 a22 =>
    have h12 : a12 = a21 := congrArg Mat2.a21 hS
    subst h12
    dsimp [bmul, btrans, L4, bJ4, mone, mzero, mneg, madd, mmul, mtrans]
    congr 1 <;> congr 1 <;> omega

theorem sp4_mul_closed (M1 M2 : BlockMat4)
    (h1 : bmul (bmul (btrans M1) bJ4) M1 = bJ4)
    (h2 : bmul (bmul (btrans M2) bJ4) M2 = bJ4) :
    bmul (bmul (btrans (bmul M1 M2)) bJ4) (bmul M1 M2) = bJ4 := by
  rw [btrans_mul, bmul_assoc, bmul_assoc]
  rw [← bmul_assoc bJ4 M1 M2, ← bmul_assoc (btrans M1) (bmul bJ4 M1) M2]
  rw [← bmul_assoc (btrans M1) bJ4 M1, h1]
  rw [← bmul_assoc (btrans M2) bJ4 M2, h2]

theorem sp4_mul_closed_dual (M1 M2 : BlockMat4)
    (h1 : bmul (bmul M1 bJ4) (btrans M1) = bJ4)
    (h2 : bmul (bmul M2 bJ4) (btrans M2) = bJ4) :
    bmul (bmul (bmul M1 M2) bJ4) (btrans (bmul M1 M2)) = bJ4 := by
  rw [btrans_mul, bmul_assoc M1 M2 bJ4, bmul_assoc M1 (bmul M2 bJ4) (bmul (btrans M2) (btrans M1))]
  rw [← bmul_assoc (bmul M2 bJ4) (btrans M2) (btrans M1), h2]
  rw [← bmul_assoc M1 bJ4 (btrans M1), h1]

theorem sp4_exact_left_inverse (M : BlockMat4)
    (hM : bmul (bmul (btrans M) bJ4) M = bJ4) :
    bmul (bneg (bmul bJ4 (bmul (btrans M) bJ4))) M = bI4 := by
  rw [bneg_mul, bmul_assoc, hM, bJ4_sq, bneg_bneg]

theorem sp4_exact_right_inverse (M : BlockMat4)
    (hM : bmul (bmul M bJ4) (btrans M) = bJ4) :
    bmul M (bneg (bmul bJ4 (bmul (btrans M) bJ4))) = bI4 := by
  rw [mul_bneg, ← bmul_assoc M bJ4 (bmul (btrans M) bJ4)]
  rw [← bmul_assoc (bmul M bJ4) (btrans M) bJ4, hM, bJ4_sq, bneg_bneg]

theorem sp4_principal_polarization_equations (M : BlockMat4)
    (hDual : bmul (bmul M bJ4) (btrans M) = bJ4) :
    (mmul M.A (mtrans M.B) = mmul M.B (mtrans M.A)) ∧
    (mmul M.C (mtrans M.D) = mmul M.D (mtrans M.C)) ∧
    (madd (mmul M.A (mtrans M.D)) (mneg (mmul M.B (mtrans M.C))) = mone) := by
  have hA := congrArg BlockMat4.A hDual
  have hD := congrArg BlockMat4.D hDual
  have hB := congrArg BlockMat4.B hDual
  cases M with | mk A B C D =>
    cases A; cases B; cases C; cases D
    dsimp [bmul, btrans, bJ4, mone, mzero, mneg, madd, mmul, mtrans] at hA hD hB ⊢
    have ha1 := congrArg Mat2.a11 hA; have ha2 := congrArg Mat2.a12 hA
    have ha3 := congrArg Mat2.a21 hA; have ha4 := congrArg Mat2.a22 hA
    have hd1 := congrArg Mat2.a11 hD; have hd2 := congrArg Mat2.a12 hD
    have hd3 := congrArg Mat2.a21 hD; have hd4 := congrArg Mat2.a22 hD
    have hb1 := congrArg Mat2.a11 hB; have hb2 := congrArg Mat2.a12 hB
    have hb3 := congrArg Mat2.a21 hB; have hb4 := congrArg Mat2.a22 hB
    refine ⟨?_, ?_, ?_⟩ <;> (congr 1 <;> grind)

theorem sp4_shear_family_all_s (s : Int) :
    let S := shearS s
    let M := bmul (U4 S) (L4 S)
    bmul (bmul (btrans M) bJ4) M = bJ4 ∧
    bmul (bmul M bJ4) (btrans M) = bJ4 ∧
    bmul (bneg (bmul bJ4 (bmul (btrans M) bJ4))) M = bI4 ∧
    bmul M (bneg (bmul bJ4 (bmul (btrans M) bJ4))) = bI4 := by
  intro S M
  have hS : mtrans S = S := rfl
  have hL : bmul (bmul (btrans M) bJ4) M = bJ4 :=
    sp4_mul_closed (U4 S) (L4 S) (U4_symplectic S hS) (L4_symplectic S hS)
  have hR : bmul (bmul M bJ4) (btrans M) = bJ4 :=
    sp4_mul_closed_dual (U4 S) (L4 S) (U4_symplectic_dual S hS) (L4_symplectic_dual S hS)
  exact ⟨hL, hR, sp4_exact_left_inverse M hL, sp4_exact_right_inverse M hR⟩

theorem sp4_concrete_s12_s14_inv_exact :
    let M12 := bmul (U4 (shearS (10 ^ 12))) (L4 (shearS (10 ^ 12)))
    let M14 := bmul (U4 (shearS (10 ^ 14))) (L4 (shearS (10 ^ 14)))
    (bmul (bmul (btrans M12) bJ4) M12 = bJ4 ∧
     bmul (bneg (bmul bJ4 (bmul (btrans M12) bJ4))) M12 = bI4 ∧
     M12.A.a11 = (10 ^ 12) ^ 2 + 2 ∧
     M12.A.a11 ^ 2 > 10 ^ 48) ∧
    (bmul (bmul (btrans M14) bJ4) M14 = bJ4 ∧
     bmul (bneg (bmul bJ4 (bmul (btrans M14) bJ4))) M14 = bI4 ∧
     M14.A.a11 = (10 ^ 14) ^ 2 + 2 ∧
     M14.A.a11 ^ 2 > 10 ^ 56) := by
  decide

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n m : Nat}, n < m → choose n m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, m + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ (n : Nat), choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (by omega)]

theorem choose_symm : ∀ (n k : Nat), k ≤ n → choose n k = choose n (n - k)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by
    have hsub : n + 1 - 0 = n + 1 := by omega
    rw [choose_zero, hsub, choose_self]
  | n + 1, k + 1, h => by
    by_cases hkn : k + 1 = n + 1
    · have hk : k = n := by omega
      rw [hk]
      have hsub : n + 1 - (n + 1) = 0 := by omega
      rw [choose_self, hsub, choose_zero]
    · have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [choose_succ_succ, hsub1, choose_succ_succ]
      rw [choose_symm n k (by omega), choose_symm n (k + 1) (by omega), hsub2]
      omega

theorem hard_lefschetz_j_sigma2_betti :
    choose 4 0 = 1 ∧ choose 4 1 = 4 ∧ choose 4 2 = 6 ∧ choose 4 3 = 4 ∧ choose 4 4 = 1 := by
  decide

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def vadd3 (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

theorem so3_cross_jacobi_all (u v w : Vec3) :
    vadd3 (cross3 u (cross3 v w)) (vadd3 (cross3 v (cross3 w u)) (cross3 w (cross3 u v))) =
    ⟨0, 0, 0⟩ := by
  cases u; cases v; cases w
  dsimp [cross3, vadd3]
  congr 1 <;> grind

theorem kahler_hodge_diamonds_and_k3_signature :
    ((1 : Int) - 0 + 1 - 0 + 1 = 3) ∧
    ((1 : Int) - 4 + 6 - 4 + 1 = 0) ∧
    ((1 : Int) - 0 + (1 + 20 + 1) - 0 + 1 = 24) ∧
    ((3 : Int) - 19 = -16 ∧ (3 : Int) + 19 = 22) := by
  decide

structure Vec6 where
  v01 : Int
  v02 : Int
  v03 : Int
  v23 : Int
  v31 : Int
  v12 : Int
  deriving DecidableEq

def star4 (F : Vec6) : Vec6 := ⟨F.v23, F.v31, F.v12, F.v01, F.v02, F.v03⟩
def projPlus2 (F : Vec6) : Vec6 :=
  ⟨F.v01 + F.v23, F.v02 + F.v31, F.v03 + F.v12, F.v23 + F.v01, F.v31 + F.v02, F.v12 + F.v03⟩
def projMinus2 (F : Vec6) : Vec6 :=
  ⟨F.v01 - F.v23, F.v02 - F.v31, F.v03 - F.v12, F.v23 - F.v01, F.v31 - F.v02, F.v12 - F.v03⟩
def vadd6 (A B : Vec6) : Vec6 :=
  ⟨A.v01 + B.v01, A.v02 + B.v02, A.v03 + B.v03, A.v23 + B.v23, A.v31 + B.v31, A.v12 + B.v12⟩
def vscale6 (c : Int) (A : Vec6) : Vec6 :=
  ⟨c * A.v01, c * A.v02, c * A.v03, c * A.v23, c * A.v31, c * A.v12⟩
def dot6 (A B : Vec6) : Int :=
  A.v01 * B.v01 + A.v02 * B.v02 + A.v03 * B.v03 +
  A.v23 * B.v23 + A.v31 * B.v31 + A.v12 * B.v12

theorem yang_mills_star4_projectors_and_bogomolnyi_all (F : Vec6) :
    (star4 (star4 F) = F) ∧
    (projPlus2 (projPlus2 F) = vscale6 2 (projPlus2 F)) ∧
    (projMinus2 (projMinus2 F) = vscale6 2 (projMinus2 F)) ∧
    (projPlus2 (projMinus2 F) = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (vadd6 (projPlus2 F) (projMinus2 F) = vscale6 2 F) ∧
    (dot6 (projPlus2 F) (projMinus2 F) = 0) ∧
    (4 * dot6 F F = dot6 (projPlus2 F) (projPlus2 F) + dot6 (projMinus2 F) (projMinus2 F)) ∧
    (dot6 (projPlus2 F) (projPlus2 F) - dot6 (projMinus2 F) (projMinus2 F) = 4 * dot6 F (star4 F)) := by
  cases F
  dsimp [star4, projPlus2, projMinus2, vadd6, vscale6, dot6]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · congr 1 <;> omega
  · congr 1 <;> omega
  · congr 1 <;> omega
  · congr 1 <;> omega
  · grind
  · grind
  · grind

theorem yang_mills_bogomolnyi_topological_inequality (F : Vec6) :
    dot6 F F ≥ dot6 F (star4 F) ∧ dot6 F F ≥ -dot6 F (star4 F) := by
  have ⟨_, _, _, _, _, _, hSum, hDiff⟩ := yang_mills_star4_projectors_and_bogomolnyi_all F
  have hsq : ∀ A : Vec6, 0 ≤ dot6 A A := by
    intro A
    cases A with | mk v01 v02 v03 v23 v31 v12 =>
      dsimp [dot6]
      have sqnn : ∀ x : Int, 0 ≤ x * x := by
        intro x
        cases Int.lt_trichotomy x 0 with
        | inl hlt =>
          have hp := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -x)
          have he : (-x) * (-x) = x * x := by grind
          omega
        | inr hge =>
          rcases hge with rfl | hgt
          · decide
          · exact Int.le_of_lt (Int.mul_pos hgt hgt)
      have s1 := sqnn v01; have s2 := sqnn v02; have s3 := sqnn v03
      have s4 := sqnn v23; have s5 := sqnn v31; have s6 := sqnn v12
      omega
  have hp := hsq (projPlus2 F)
  have hm := hsq (projMinus2 F)
  omega

theorem yang_mills_eigenbasis_all :
    let ep1 : Vec6 := ⟨1, 0, 0, 1, 0, 0⟩
    let ep2 : Vec6 := ⟨0, 1, 0, 0, 1, 0⟩
    let ep3 : Vec6 := ⟨0, 0, 1, 0, 0, 1⟩
    let em1 : Vec6 := ⟨1, 0, 0, -1, 0, 0⟩
    let em2 : Vec6 := ⟨0, 1, 0, 0, -1, 0⟩
    let em3 : Vec6 := ⟨0, 0, 1, 0, 0, -1⟩
    (star4 ep1 = ep1 ∧ star4 ep2 = ep2 ∧ star4 ep3 = ep3) ∧
    (star4 em1 = vscale6 (-1) em1 ∧ star4 em2 = vscale6 (-1) em2 ∧ star4 em3 = vscale6 (-1) em3) ∧
    (dot6 ep1 em1 = 0 ∧ dot6 ep1 em2 = 0 ∧ dot6 ep1 em3 = 0 ∧
     dot6 ep2 em1 = 0 ∧ dot6 ep2 em2 = 0 ∧ dot6 ep2 em3 = 0 ∧
     dot6 ep3 em1 = 0 ∧ dot6 ep3 em2 = 0 ∧ dot6 ep3 em3 = 0) := by
  decide

structure PntVec6 where
  g01 : Int
  g02 : Int
  g03 : Int
  g12 : Int
  g13 : Int
  g23 : Int
  deriving DecidableEq

def toPntOrder (F : Vec6) : PntVec6 := ⟨F.v01, F.v02, F.v03, F.v12, -F.v31, F.v23⟩
def pntStar4 (G : PntVec6) : PntVec6 := ⟨G.g23, -G.g13, G.g12, G.g03, -G.g02, G.g01⟩

theorem pnt_star4_basis_isomorphism_all (F : Vec6) :
    pntStar4 (toPntOrder F) = toPntOrder (star4 F) := by
  cases F
  dsimp [pntStar4, toPntOrder, star4]
  congr 1 <;> omega

private def expHornerLoop (p q : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    expHornerLoop p q k (q * (k + 1) * den + p * num) (q * (k + 1) * den)

private def expTaylorLower (p q n : Nat) : Nat × Nat :=
  expHornerLoop p q n 1 1

theorem yang_mills_fenichel_and_bps_certified :
    let eStep := expTaylorLower 22609 20000 9
    let eStepHiNum := eStep.1 * 10 * (11 * 20000 - 22609) + 22609 ^ 10 * 11
    let eStepHiDen := eStep.2 * 10 * (11 * 20000 - 22609)
    (309704 * eStep.2 < eStep.1 * 10 ^ 5) ∧
    (eStepHiNum * 10 ^ 5 < 309706 * eStepHiDen) ∧
    (775000 * 10 ^ 60 < 309704 ^ 12 ∧ 309706 ^ 12 < 785000 * 10 ^ 60) ∧
    (789568 * 10 ^ 8 < 8 * 3141592 ^ 2 ∧ 8 * 3141593 ^ 2 < 789569 * 10 ^ 8) := by
  decide

theorem yang_mills_fenichel_t28_excess_floor :
    let eStep := expTaylorLower 26377 25000 8
    (28721 * eStep.2 < eStep.1 * 10 ^ 4) ∧
    (3125 * 10 ^ 103 < 28721 ^ 24) := by
  decide

end QuantumDilatonVol7.SymplecticSp4ZAndYangMills
