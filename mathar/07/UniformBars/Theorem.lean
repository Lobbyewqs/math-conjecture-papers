import UniformBars.Counting

namespace UniformBars

theorem den_F_zero {k : Nat} (hk : 0 < k) :
    den k (F k 0) = plus one (shift k one) := by
  unfold den
  rw [diff_F_zero hk, congrArg (shift k) (G_zero hk), shift_plus, shift_shift]
  funext n
  simp only [plus, minus]
  omega

theorem den_G_zero {k : Nat} (hk : 0 < k) : den k (G k 0) = one := by
  unfold den
  rw [congrArg diff (G_zero hk), diff_plus, diff_shift, diff_F_zero hk,
      shift_plus, shift_shift, Nat.add_comm 1 k]
  funext n
  simp only [diff, minus, plus]
  omega

theorem den_F_succ {k : Nat} (hk : 0 < k) (r : Nat) :
    den k (F k (r+1)) = shift (k+k) (G k r) := by
  unfold den
  rw [diff_F_succ hk, G_succ hk, shift_plus, shift_shift, shift_shift]
  funext n
  simp only [minus, plus]
  omega

theorem den_G_succ {k : Nat} (hk : 0 < k) (r : Nat) :
    den k (G k (r+1)) = shift k (diff (G k r)) := by
  unfold den
  rw [congrArg diff (G_succ hk r), diff_plus, diff_shift, diff_shift,
      diff_F_succ hk, shift_shift, Nat.add_comm 1 k]
  funext n
  simp only [minus, plus]
  omega

/-- Q^(r+1) G_r = z^(kr) (1-z)^r for every seam count r. -/
theorem conditioned_all {k : Nat} (hk : 0 < k) (r : Nat) :
    iterate (den k) (r+1) (G k r) = shift (k*r) (iterate diff r one) := by
  induction r with
  | zero => simp [iterate, den_G_zero hk, shift_zero]
  | succ r ih =>
    change iterate (den k) (r+1) (den k (G k (r+1))) = _
    rw [den_G_succ hk, iterate_comm _ _ (den_shift k k),
        iterate_comm _ _ (den_diff k), ih, diff_shift, shift_shift,
        iterate_succ diff r, Nat.mul_succ, Nat.add_comm k (k*r)]

/-- Zero crossings: (1-z-z^(k+1)) T_0 = 1+z^k. -/
theorem uniform_zero {k : Nat} (hk : 2 ≤ k) :
    den k (tilingSeries k 0) = plus one (shift k one) := by
  have h := tiling_seams hk 0
  rw [Nat.mul_zero] at h
  rw [h]
  exact den_F_zero (by omega)

/-- With r+1 horizontal-to-horizontal seams the exact crossing number is (k-1)(r+1).
The cleared identity gives numerator z^(k(r+2))(1-z)^r and denominator Q^(r+2). -/
theorem uniform_positive {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    iterate (den k) (r+2) (tilingSeries k ((k-1)*(r+1))) =
      shift (k*(r+2)) (iterate diff r one) := by
  rw [tiling_seams hk]
  change iterate (den k) (r+1) (den k (F k (r+1))) = _
  rw [den_F_succ (by omega), iterate_comm _ _ (den_shift k (k+k)),
      conditioned_all (by omega), shift_shift]
  have e : k+k+k*r = k*(r+2) := by rw [Nat.mul_add, Nat.mul_two]; omega
  rw [e]

theorem uniform_unique {k : Nat} (hk : 2 ≤ k) (r : Nat) (f : Series) :
    (iterate (den k) (r+2) f = shift (k*(r+2)) (iterate diff r one)) ↔
      f = tilingSeries k ((k-1)*(r+1)) := by
  constructor
  · intro h
    exact den_power_injective k (r+2) _ _ (h.trans (uniform_positive hk r).symm)
  · rintro rfl
    exact uniform_positive hk r

/-- Positive powers of u in
    (Q_k - u z^k (1-z)) F(z,u) = 1 + z^k - u z^k.
    Here u marks a seam, or k-1 physical four-corner points. -/
theorem bivariate_succ {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    minus (den k (tilingSeries k ((k-1)*(r+1))))
      (shift k (diff (tilingSeries k ((k-1)*r)))) =
    if r = 0 then minus (fun _ => 0) (shift k one) else fun _ => 0 := by
  rw [tiling_seams hk, tiling_seams hk, den_F_succ (by omega)]
  cases r with
  | zero =>
    rw [diff_F_zero (by omega), shift_plus, shift_shift, if_pos rfl]
    funext n
    simp only [minus, plus]
    omega
  | succ r =>
    rw [diff_F_succ (by omega), shift_shift, if_neg (Nat.succ_ne_zero r)]
    funext n
    simp [minus]

/-- Original Conjecture 7, equation (30), with its odd and positive-even clauses. -/
theorem mathar7 (t : Nat) :
    (t % 2 = 1 → tilingSeries 3 t = fun _ => 0) ∧
    (0 < t → t % 2 = 0 →
      iterate (den 3) (t/2+1) (tilingSeries 3 t) =
        shift (3*(t/2+1)) (iterate diff (t/2-1) one)) := by
  constructor
  · intro h
    apply tiling_impossible
    change ¬ 2 ∣ t
    omega
  · intro ht he
    let r := t/2-1
    have hx : (3-1)*(r+1) = t := by dsimp [r]; omega
    have hd : r+2 = t/2+1 := by dsimp [r]; omega
    have h := uniform_positive (k := 3) (by decide) r
    rw [hx, hd] at h
    exact h

end UniformBars
