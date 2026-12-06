namespace QuantumDilatonVol7.DecHodgeAndReggeWhitney

theorem dec_torus_euler_zero_all_n (n : Nat) :
    ((n * n : Nat) : Int) - ((2 * n * n : Nat) : Int) + ((n * n : Nat) : Int) = 0 := by
  grind

def d0Horiz (n : Nat) (alpha : Nat → Nat → Int) (i j : Nat) : Int :=
  alpha ((i + 1) % n) (j % n) - alpha (i % n) (j % n)

def d0Vert (n : Nat) (alpha : Nat → Nat → Int) (i j : Nat) : Int :=
  alpha (i % n) ((j + 1) % n) - alpha (i % n) (j % n)

def d1Apply (n : Nat) (eh ev : Nat → Nat → Int) (i j : Nat) : Int :=
  eh (i % n) (j % n) + ev ((i + 1) % n) (j % n) -
  eh (i % n) ((j + 1) % n) - ev (i % n) (j % n)

theorem dec_torus_d1_d0_zero_all_n (n : Nat) (alpha : Nat → Nat → Int) (i j : Nat) :
    d1Apply n (d0Horiz n alpha) (d0Vert n alpha) i j = 0 := by
  unfold d1Apply d0Horiz d0Vert
  rw [Nat.mod_mod, Nat.mod_mod]
  grind

theorem hodge_star_primal_dual_involution (r x : Int) (hr : r ≠ 0) :
    let eVs := r * x
    let eHs := -x
    ((-1) * eVs = -(r * x)) ∧ (r * eHs = -(r * x)) ∧ (r * (-1) = -r) := by
  intro eVs eHs
  dsimp only [eVs, eHs]
  let _ := hr
  exact ⟨by grind, by grind, by grind⟩

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

def sumGrid (n : Nat) (g : Nat → Nat → Int) : Int :=
  sumNat n (fun j => sumNat n (fun i => g i j))

theorem sumNat_zero (m : Nat) : sumNat m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => change sumNat k (fun _ => 0) + 0 = 0; rw [ih]; omega

theorem sumNat_add (m : Nat) (f g : Nat → Int) :
    sumNat m (fun k => f k + g k) = sumNat m f + sumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change sumNat k (fun r => f r + g r) + (f k + g k) = (sumNat k f + f k) + (sumNat k g + g k)
    rw [ih]; omega

theorem sumNat_sub (m : Nat) (f g : Nat → Int) :
    sumNat m (fun k => f k - g k) = sumNat m f - sumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change sumNat k (fun r => f r - g r) + (f k - g k) = (sumNat k f + f k) - (sumNat k g + g k)
    rw [ih]; omega

theorem sumNat_congr (m : Nat) (f g : Nat → Int) (h : ∀ k < m, f k = g k) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change sumNat k f + f k = sumNat k g + g k
    rw [ih (fun r hr => h r (by omega)), h k (by omega)]

theorem sumNat_nonneg (m : Nat) (f : Nat → Int) (hf : ∀ k < m, 0 ≤ f k) :
    0 ≤ sumNat m f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change 0 ≤ sumNat k f + f k
    have h1 := ih (fun r hr => hf r (by omega))
    have h2 := hf k (by omega)
    omega

theorem sumNat_mul_const (m : Nat) (c : Int) (f : Nat → Int) :
    sumNat m (fun k => c * f k) = c * sumNat m f := by
  induction m with
  | zero => change 0 = c * 0; grind
  | succ k ih =>
    change sumNat k (fun r => c * f r) + c * f k = c * (sumNat k f + f k)
    rw [ih]; grind

private theorem sumNat_prefix_shift (m : Nat) (f : Nat → Int) :
    sumNat (m + 1) f = f 0 + sumNat m (fun k => f (k + 1)) := by
  induction m with
  | zero => change 0 + f 0 = f 0 + 0; omega
  | succ k ih =>
    change sumNat (k + 1) f + f (k + 1) = f 0 + (sumNat k (fun r => f (r + 1)) + f (k + 1))
    rw [ih]; omega

theorem sumNat_cyclic_shift (n : Nat) (hn : 0 < n) (f : Nat → Int) :
    sumNat n (fun i => f ((i + 1) % n)) = sumNat n (fun i => f (i % n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : sumNat m (fun i => f ((i + 1) % (m + 1))) = sumNat m (fun i => f (i + 1)) := by
    apply sumNat_congr
    intro r hr
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2 : sumNat (m + 1) (fun i => f (i % (m + 1))) = sumNat (m + 1) f := by
    apply sumNat_congr
    intro r hr
    rw [Nat.mod_eq_of_lt hr]
  change sumNat m (fun i => f ((i + 1) % (m + 1))) + f ((m + 1) % (m + 1)) =
         sumNat (m + 1) (fun i => f (i % (m + 1)))
  rw [h1, h2, Nat.mod_self, sumNat_prefix_shift]
  omega

private theorem pred_succ_mod (n j : Nat) (hn : 0 < n) :
    (((j + 1) % n) + n - 1) % n = j % n := by
  have hlt : j % n < n := Nat.mod_lt j hn
  have hadd : (j + 1) % n = (j % n + 1) % n := by
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hadd]
  by_cases hwrap : j % n + 1 < n
  · rw [Nat.mod_eq_of_lt hwrap]
    have hsum : j % n + 1 + n - 1 = j % n + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have heq : j % n + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have hsub : 0 + n - 1 = j % n := by omega
    rw [hsub, Nat.mod_eq_of_lt hlt]

theorem sumNat_pred_shift (n : Nat) (hn : 0 < n) (f : Nat → Int) :
    sumNat n (fun i => f ((i + n - 1) % n)) = sumNat n (fun i => f (i % n)) := by
  have h := sumNat_cyclic_shift n hn (fun k => f ((k + n - 1) % n))
  have hlhs : sumNat n (fun i => f (((i + 1) % n + n - 1) % n)) =
              sumNat n (fun i => f (i % n)) := by
    apply sumNat_congr
    intro i _; rw [pred_succ_mod n i hn]
  have hrhs : sumNat n (fun i => f (((i % n) + n - 1) % n)) =
              sumNat n (fun i => f ((i + n - 1) % n)) := by
    apply sumNat_congr
    intro i _
    have hm : ((i % n) + n - 1) % n = (i + n - 1) % n := by
      have h1 : 1 ≤ n := hn
      have h2 : i % n + n - 1 = i % n + (n - 1) := by omega
      have h3 : i + n - 1 = i + (n - 1) := by omega
      rw [h2, h3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hm]
  rw [hlhs, hrhs] at h
  exact h.symm

theorem sumNat_swap (m n : Nat) (g : Nat → Nat → Int) :
    sumNat m (fun j => sumNat n (fun i => g i j)) =
    sumNat n (fun i => sumNat m (fun j => g i j)) := by
  induction m with
  | zero =>
    change 0 = sumNat n (fun _ => 0)
    exact (sumNat_zero n).symm
  | succ k ih =>
    change sumNat k (fun j => sumNat n (fun i => g i j)) + sumNat n (fun i => g i k) =
           sumNat n (fun i => sumNat k (fun j => g i j) + g i k)
    rw [ih, ← sumNat_add]

theorem dec_torus_dirichlet_energy_nonneg_all_n
    (n : Nat) (m1H m1V alpha : Nat → Nat → Int)
    (hmH : ∀ i j, 0 ≤ m1H i j) (hmV : ∀ i j, 0 ≤ m1V i j) :
    0 ≤ sumGrid n (fun i j =>
      m1H i j * (d0Horiz n alpha i j * d0Horiz n alpha i j) +
      m1V i j * (d0Vert n alpha i j * d0Vert n alpha i j)) := by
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
  unfold sumGrid
  apply sumNat_nonneg; intro j _
  apply sumNat_nonneg; intro i _
  dsimp only
  have h1 := Int.mul_nonneg (hmH i j) (sqnn (d0Horiz n alpha i j))
  have h2 := Int.mul_nonneg (hmV i j) (sqnn (d0Vert n alpha i j))
  exact Int.add_nonneg h1 h2

theorem dec_torus_ker_d0_constant_all_n
    (n : Nat) (alpha : Nat → Nat → Int)
    (hHoriz : ∀ i j, d0Horiz n alpha i j = 0)
    (hVert : ∀ i j, d0Vert n alpha i j = 0) :
    ∀ i j, alpha (i % n) (j % n) = alpha 0 0 := by
  have hH : ∀ i j, alpha (i % n) (j % n) = alpha 0 (j % n) := by
    intro i j
    induction i with
    | zero => rw [Nat.zero_mod]
    | succ k ih =>
      have hd := hHoriz k j
      unfold d0Horiz at hd
      omega
  have hV : ∀ j, alpha 0 (j % n) = alpha 0 0 := by
    intro j
    induction j with
    | zero => rw [Nat.zero_mod]
    | succ k ih =>
      have hd := hVert 0 k
      unfold d0Vert at hd
      rw [Nat.zero_mod] at hd
      omega
  intro i j
  rw [hH i j, hV j]

theorem dec_torus_exact_periods_zero_all_n
    (n : Nat) (hn : 0 < n) (alpha : Nat → Nat → Int) (i j : Nat) :
    (sumNat n (fun k => d0Horiz n alpha k j) = 0) ∧
    (sumNat n (fun k => d0Vert n alpha i k) = 0) := by
  constructor
  · unfold d0Horiz
    rw [sumNat_sub, sumNat_cyclic_shift n hn (fun k => alpha k (j % n))]
    omega
  · unfold d0Vert
    rw [sumNat_sub, sumNat_cyclic_shift n hn (fun k => alpha (i % n) k)]
    omega

def z1H (n : Nat) (i _ : Nat) : Int := if i % n = 0 then 1 else 0
def z2V (n : Nat) (_ j : Nat) : Int := if j % n = 0 then 1 else 0

theorem dec_torus_z1_z2_closed_all_n (n i j : Nat) :
    d1Apply n (z1H n) (fun _ _ => 0) i j = 0 ∧
    d1Apply n (fun _ _ => 0) (z2V n) i j = 0 := by
  dsimp [d1Apply, z1H, z2V]
  constructor <;> omega

theorem sumNat_indicator_zero (n : Nat) (hn : 0 < n) :
    sumNat n (fun i => if i % n = 0 then (1 : Int) else 0) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sumNat_prefix_shift]
  have h0 : (if 0 % (m + 1) = 0 then (1 : Int) else 0) = 1 := by simp
  have hrest : sumNat m (fun k => if (k + 1) % (m + 1) = 0 then (1 : Int) else 0) = 0 := by
    have hcongr : sumNat m (fun k => if (k + 1) % (m + 1) = 0 then (1 : Int) else 0) =
                  sumNat m (fun _ => 0) := by
      apply sumNat_congr
      intro k hk
      rw [Nat.mod_eq_of_lt (by omega)]
      simp
    rw [hcongr, sumNat_zero]
  rw [h0, hrest]
  decide

theorem dec_torus_h1_generators_non_exact_all_n
    (n : Nat) (hn : 0 < n) (c1 c2 : Int) (alpha : Nat → Nat → Int)
    (hH : ∀ i j, c1 * z1H n i j = d0Horiz n alpha i j)
    (hV : ∀ i j, c2 * z2V n i j = d0Vert n alpha i j) :
    c1 = 0 ∧ c2 = 0 := by
  have hsH : sumNat n (fun i => c1 * z1H n i 0) = sumNat n (fun i => d0Horiz n alpha i 0) :=
    sumNat_congr n _ _ (fun i _ => hH i 0)
  have hsV : sumNat n (fun j => c2 * z2V n 0 j) = sumNat n (fun j => d0Vert n alpha 0 j) :=
    sumNat_congr n _ _ (fun j _ => hV 0 j)
  dsimp [z1H] at hsH
  dsimp [z2V] at hsV
  rw [sumNat_mul_const, sumNat_indicator_zero n hn,
      (dec_torus_exact_periods_zero_all_n n hn alpha 0 0).1] at hsH
  rw [sumNat_mul_const, sumNat_indicator_zero n hn,
      (dec_torus_exact_periods_zero_all_n n hn alpha 0 0).2] at hsV
  omega

theorem dec_torus_exact_coexact_orthogonal_all_n
    (n : Nat) (hn : 0 < n) (alpha beta : Nat → Nat → Int) :
    sumGrid n (fun i j =>
      d0Horiz n alpha i j * (beta (i % n) (j % n) - beta (i % n) ((j + n - 1) % n)) +
      d0Vert n alpha i j * (beta ((i + n - 1) % n) (j % n) - beta (i % n) (j % n))) = 0 := by
  have hSumMod : ∀ i j,
      d0Horiz n alpha i j = d0Horiz n alpha (i % n) (j % n) ∧
      d0Vert n alpha i j = d0Vert n alpha (i % n) (j % n) := by
    intro i j
    unfold d0Horiz d0Vert
    have hm1 : ((i % n) + 1) % n = (i + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hm2 : ((j % n) + 1) % n = (j + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mod_mod, Nat.mod_mod, hm1, hm2]
    exact ⟨rfl, rfl⟩
  have hH_split :
      sumGrid n (fun i j => d0Horiz n alpha i j * (beta (i % n) (j % n) - beta (i % n) ((j + n - 1) % n))) =
      sumGrid n (fun i j => beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n))) := by
    unfold sumGrid
    have hs1 : sumNat n (fun j => sumNat n (fun i =>
        d0Horiz n alpha i j * (beta (i % n) (j % n) - beta (i % n) ((j + n - 1) % n)))) =
        sumNat n (fun j => sumNat n (fun i => beta (i % n) (j % n) * d0Horiz n alpha (i % n) (j % n))) -
        sumNat n (fun j => sumNat n (fun i => beta (i % n) ((j + n - 1) % n) * d0Horiz n alpha (i % n) (j % n))) := by
      rw [← sumNat_sub]
      apply sumNat_congr; intro j _
      rw [← sumNat_sub]
      apply sumNat_congr; intro i _
      rw [(hSumMod i j).1]; grind
    have hs2 : sumNat n (fun j => sumNat n (fun i =>
        beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n)))) =
        sumNat n (fun j => sumNat n (fun i => beta (i % n) (j % n) * d0Horiz n alpha (i % n) (j % n))) -
        sumNat n (fun j => sumNat n (fun i => beta (i % n) (j % n) * d0Horiz n alpha (i % n) ((j + 1) % n))) := by
      rw [← sumNat_sub]
      apply sumNat_congr; intro j _
      rw [← sumNat_sub]
      apply sumNat_congr; intro i _; grind
    rw [hs1, hs2]
    have hshift :
        sumNat n (fun j => sumNat n (fun i => beta (i % n) ((j + n - 1) % n) * d0Horiz n alpha (i % n) (j % n))) =
        sumNat n (fun j => sumNat n (fun i => beta (i % n) (j % n) * d0Horiz n alpha (i % n) ((j + 1) % n))) := by
      have hp := sumNat_pred_shift n hn (fun k => sumNat n (fun i =>
        beta (i % n) (k % n) * d0Horiz n alpha (i % n) ((k + 1) % n)))
      have hL :
          sumNat n (fun j => sumNat n (fun i =>
            beta (i % n) (((j + n - 1) % n) % n) * d0Horiz n alpha (i % n) ((((j + n - 1) % n) + 1) % n))) =
          sumNat n (fun j => sumNat n (fun i => beta (i % n) ((j + n - 1) % n) * d0Horiz n alpha (i % n) (j % n))) := by
        apply sumNat_congr; intro j _
        apply sumNat_congr; intro i _
        have h1m : ((j + n - 1) % n) % n = (j + n - 1) % n := Nat.mod_mod _ n
        have h2m : (((j + n - 1) % n) + 1) % n = j % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j + n - 1 + 1 = j + n := by omega
          rw [this, Nat.add_mod_right]
        rw [h1m, h2m]
      have hR :
          sumNat n (fun j => sumNat n (fun i =>
            beta (i % n) ((j % n) % n) * d0Horiz n alpha (i % n) (((j % n) + 1) % n))) =
          sumNat n (fun j => sumNat n (fun i => beta (i % n) (j % n) * d0Horiz n alpha (i % n) ((j + 1) % n))) := by
        apply sumNat_congr; intro j _
        apply sumNat_congr; intro i _
        have h2m : ((j % n) + 1) % n = (j + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.mod_mod, h2m]
      rw [hL, hR] at hp
      exact hp
    rw [hshift]
  have hV_split :
      sumGrid n (fun i j => d0Vert n alpha i j * (beta ((i + n - 1) % n) (j % n) - beta (i % n) (j % n))) =
      sumGrid n (fun i j => beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n))) := by
    unfold sumGrid
    rw [sumNat_swap, sumNat_swap n n (fun i j => beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n)))]
    have hs1 : sumNat n (fun i => sumNat n (fun j =>
        d0Vert n alpha i j * (beta ((i + n - 1) % n) (j % n) - beta (i % n) (j % n)))) =
        sumNat n (fun i => sumNat n (fun j => beta ((i + n - 1) % n) (j % n) * d0Vert n alpha (i % n) (j % n))) -
        sumNat n (fun i => sumNat n (fun j => beta (i % n) (j % n) * d0Vert n alpha (i % n) (j % n))) := by
      rw [← sumNat_sub]
      apply sumNat_congr; intro i _
      rw [← sumNat_sub]
      apply sumNat_congr; intro j _
      rw [(hSumMod i j).2]; grind
    have hs2 : sumNat n (fun i => sumNat n (fun j =>
        beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n)))) =
        sumNat n (fun i => sumNat n (fun j => beta (i % n) (j % n) * d0Vert n alpha ((i + 1) % n) (j % n))) -
        sumNat n (fun i => sumNat n (fun j => beta (i % n) (j % n) * d0Vert n alpha (i % n) (j % n))) := by
      rw [← sumNat_sub]
      apply sumNat_congr; intro i _
      rw [← sumNat_sub]
      apply sumNat_congr; intro j _; grind
    rw [hs1, hs2]
    have hshift :
        sumNat n (fun i => sumNat n (fun j => beta ((i + n - 1) % n) (j % n) * d0Vert n alpha (i % n) (j % n))) =
        sumNat n (fun i => sumNat n (fun j => beta (i % n) (j % n) * d0Vert n alpha ((i + 1) % n) (j % n))) := by
      have hp := sumNat_pred_shift n hn (fun k => sumNat n (fun j =>
        beta (k % n) (j % n) * d0Vert n alpha ((k + 1) % n) (j % n)))
      have hL :
          sumNat n (fun i => sumNat n (fun j =>
            beta (((i + n - 1) % n) % n) (j % n) * d0Vert n alpha ((((i + n - 1) % n) + 1) % n) (j % n))) =
          sumNat n (fun i => sumNat n (fun j => beta ((i + n - 1) % n) (j % n) * d0Vert n alpha (i % n) (j % n))) := by
        apply sumNat_congr; intro i _
        apply sumNat_congr; intro j _
        have h1m : ((i + n - 1) % n) % n = (i + n - 1) % n := Nat.mod_mod _ n
        have h2m : (((i + n - 1) % n) + 1) % n = i % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i + n - 1 + 1 = i + n := by omega
          rw [this, Nat.add_mod_right]
        rw [h1m, h2m]
      have hR :
          sumNat n (fun i => sumNat n (fun j =>
            beta ((i % n) % n) (j % n) * d0Vert n alpha (((i % n) + 1) % n) (j % n))) =
          sumNat n (fun i => sumNat n (fun j => beta (i % n) (j % n) * d0Vert n alpha ((i + 1) % n) (j % n))) := by
        apply sumNat_congr; intro i _
        apply sumNat_congr; intro j _
        have h2m : ((i % n) + 1) % n = (i + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.mod_mod, h2m]
      rw [hL, hR] at hp
      exact hp
    rw [hshift]
  have hCombine :
      sumGrid n (fun i j =>
        d0Horiz n alpha i j * (beta (i % n) (j % n) - beta (i % n) ((j + n - 1) % n)) +
        d0Vert n alpha i j * (beta ((i + n - 1) % n) (j % n) - beta (i % n) (j % n))) =
      sumGrid n (fun i j => d0Horiz n alpha i j * (beta (i % n) (j % n) - beta (i % n) ((j + n - 1) % n))) +
      sumGrid n (fun i j => d0Vert n alpha i j * (beta ((i + n - 1) % n) (j % n) - beta (i % n) (j % n))) := by
    unfold sumGrid
    rw [← sumNat_add]
    apply sumNat_congr; intro j _
    rw [← sumNat_add]
  rw [hCombine, hH_split, hV_split]
  unfold sumGrid
  rw [← sumNat_add]
  have hZeroRow : ∀ j < n, sumNat n (fun i =>
      beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n)) +
      beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n))) = 0 := by
    intro j _
    have hpt : ∀ i < n,
        beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n)) +
        beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n)) = 0 := by
      intro i _
      have hd := dec_torus_d1_d0_zero_all_n n alpha i j
      unfold d1Apply at hd
      have hfac :
          beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n)) +
          beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n)) =
          beta (i % n) (j % n) *
            (d0Horiz n alpha (i % n) (j % n) + d0Vert n alpha ((i + 1) % n) (j % n) -
             d0Horiz n alpha (i % n) ((j + 1) % n) - d0Vert n alpha (i % n) (j % n)) := by
        grind
      rw [hfac, hd]; grind
    rw [sumNat_congr n _ (fun _ => 0) hpt, sumNat_zero]
  have hOuter : sumNat n (fun j =>
      sumNat n (fun i => beta (i % n) (j % n) * (d0Horiz n alpha (i % n) (j % n) - d0Horiz n alpha (i % n) ((j + 1) % n))) +
      sumNat n (fun i => beta (i % n) (j % n) * (d0Vert n alpha ((i + 1) % n) (j % n) - d0Vert n alpha (i % n) (j % n)))) =
      sumNat n (fun _ => 0) := by
    apply sumNat_congr; intro j hj
    rw [← sumNat_add]
    exact hZeroRow j hj
  rw [hOuter, sumNat_zero]

theorem regge_closed_2manifold_euler_identity (V E F : Int) (hTri : 3 * F = 2 * E) :
    2 * V - F = 2 * (V - E + F) := by
  omega

def edgeCirc8 (px py pz qx qy qz : Int) : Int :=
  (-4 * (py + qy)) * (qx - px) +
  (4 * (px + qx) + 2 * (pz + qz)) * (qy - py) +
  (py + qy) * (qz - pz)

theorem whitney_affine_stokes_all_triangles_3d
    (ax ay az bx by_ bz cx cy cz : Int) :
    let ux := bx - ax; let uy := by_ - ay; let uz := bz - az
    let vx := cx - ax; let vy := cy - ay; let vz := cz - az
    let nx := uy * vz - uz * vy
    let nz := ux * vy - uy * vx
    edgeCirc8 ax ay az bx by_ bz +
    edgeCirc8 bx by_ bz cx cy cz +
    edgeCirc8 cx cy cz ax ay az = (-1) * nx + 8 * nz := by
  intro ux uy uz vx vy vz nx nz
  unfold edgeCirc8
  dsimp only [ux, uy, uz, vx, vy, vz, nx, nz]
  grind

theorem hodge_series_01_to_03_bounds :
    (((16 : Int) - 32 + 16 = 0) ∧ ((6 : Int) - 12 + 8 = 2) ∧ 3 * 8 = 2 * 12 ∧ ((2 : Int) * 6 - 8 = 2 * 2)) ∧
    (148 * 10 ^ 13 < 111 * 10 ^ 29) ∧
    (12566370 * 1000 < 4 * 31415926 * 100 ∧ 4 * 31415927 * 100 < 12566371 * 1000) ∧
    (125 ^ 2 + 75 ^ 2 = 21250) := by
  decide

end QuantumDilatonVol7.DecHodgeAndReggeWhitney
