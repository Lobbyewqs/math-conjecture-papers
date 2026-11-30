import Std

namespace UniformBars

/-- Ordinary formal power series over the integers, represented by their coefficients. -/
abbrev Series := Nat → Int
def one : Series := fun n => if n = 0 then 1 else 0
def plus (f g : Series) : Series := fun n => f n + g n
def minus (f g : Series) : Series := fun n => f n - g n
/-- Multiplication by z^s. -/
def shift (s : Nat) (f : Series) : Series := fun n => if s ≤ n then f (n-s) else 0
/-- Multiplication by 1-z. -/
def diff (f : Series) := minus f (shift 1 f)
/-- Multiplication by Q_k = 1-z-z^(k+1). -/
def den (k : Nat) (f : Series) := minus (diff f) (shift (k+1) f)

theorem shift_zero (f : Series) : shift 0 f = f := by funext n; simp [shift]

theorem shift_shift (a b : Nat) (f : Series) : shift a (shift b f) = shift (a+b) f := by
  funext n
  by_cases h : a+b ≤ n
  · have ha : a ≤ n := by omega
    have hb : b ≤ n-a := by omega
    simp only [shift, if_pos h, if_pos ha, if_pos hb, Nat.sub_sub]
  · by_cases ha : a ≤ n
    · have hb : ¬ b ≤ n-a := by omega
      simp [shift, h, ha, hb]
    · simp [shift, h, ha]

theorem shift_plus (s : Nat) (f g : Series) : shift s (plus f g) = plus (shift s f) (shift s g) := by
  funext n
  by_cases h : s ≤ n <;> simp [shift, plus, h]

theorem shift_minus (s : Nat) (f g : Series) : shift s (minus f g) = minus (shift s f) (shift s g) := by
  funext n
  by_cases h : s ≤ n <;> simp [shift, minus, h]

theorem shift_swap (a b : Nat) (f : Series) : shift a (shift b f) = shift b (shift a f) := by
  rw [shift_shift, shift_shift, Nat.add_comm]

theorem diff_shift (s : Nat) (f : Series) : diff (shift s f) = shift s (diff f) := by
  unfold diff
  rw [shift_minus, shift_swap 1 s]

theorem diff_plus (f g : Series) : diff (plus f g) = plus (diff f) (diff g) := by
  unfold diff
  rw [shift_plus]
  funext n
  simp only [plus, minus]
  omega

theorem diff_minus (f g : Series) : diff (minus f g) = minus (diff f) (diff g) := by
  unfold diff
  rw [shift_minus]
  funext n
  simp only [minus]
  omega

theorem den_shift (k s : Nat) (f : Series) : den k (shift s f) = shift s (den k f) := by
  unfold den
  rw [diff_shift, shift_minus, shift_swap (k+1) s]

theorem den_diff (k : Nat) (f : Series) : den k (diff f) = diff (den k f) := by
  unfold den
  rw [diff_minus, diff_shift]

def iterate (op : Series → Series) : Nat → Series → Series
  | 0, f => f
  | r+1, f => iterate op r (op f)

theorem iterate_comm (op other : Series → Series) (comm : ∀ f, op (other f) = other (op f))
    (r : Nat) (f : Series) : iterate op r (other f) = other (iterate op r f) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [iterate, comm, ih, iterate]

theorem iterate_succ (op : Series → Series) (r : Nat) (f : Series) :
    iterate op (r+1) f = op (iterate op r f) := iterate_comm op op (fun _ => rfl) r f

private theorem smaller_shift {a n : Nat} {f g : Series} (ha : 0 < a)
    (h : ∀ i, i < n → f i = g i) : shift a f n = shift a g n := by
  by_cases hs : a ≤ n
  · simp only [shift, if_pos hs]
    exact h _ (by omega)
  · simp [shift, hs]

theorem den_injective (k : Nat) (f g : Series) (he : den k f = den k g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrFun he n
    simp only [den, diff, minus] at e
    rw [smaller_shift (a := 1) (by omega) ih, smaller_shift (a := k+1) (by omega) ih] at e
    omega

theorem den_power_injective (k r : Nat) (f g : Series)
    (he : iterate (den k) r f = iterate (den k) r g) : f = g := by
  induction r generalizing f g with
  | zero => exact he
  | succ r ih => exact den_injective k f g (ih _ _ he)

end UniformBars
