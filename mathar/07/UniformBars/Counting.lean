import UniformBars.Geometry
import UniformBars.Series

namespace UniformBars

def counted (p : Bool) (r : Nat) (ws : List Word) : Int :=
  (ws.countP fun w => decide (seams p w = r) : Nat)

def state (k : Nat) (p : Bool) (r : Nat) : Series :=
  fun n => counted p r (words k n)
abbrev F (k : Nat) := state k false
abbrev G (k : Nat) := state k true

/-- Empty-word contribution to the indicated seam count. -/
def initial (r : Nat) : Series := if r = 0 then one else fun _ => 0

def afterH (k : Nat) : Bool → Nat → Series
  | false, r => G k r
  | true, 0 => fun _ => 0
  | true, r+1 => G k r

private theorem counted_v (p : Bool) (r : Nat) (ws : List Word) :
    counted p r (ws.map (Bar.v :: ·)) = counted false r ws := by
  simp [counted, Function.comp_def, seams]

private theorem counted_h (p : Bool) (r : Nat) (ws : List Word) :
    counted p r (ws.map (Bar.h :: ·)) =
      (match p, r with
       | false, j => counted true j ws
       | true, 0 => 0
       | true, j+1 => counted true j ws) := by
  cases p <;> cases r <;> simp [counted, Function.comp_def, seams, Nat.add_comm 1]

private theorem counted_append (p : Bool) (r : Nat) (xs ys : List Word) :
    counted p r (xs ++ ys) = counted p r xs + counted p r ys := by simp [counted]

/-- The first brick either resets the previous-horizontal flag or consumes a horizontal seam. -/
theorem state_eq {k : Nat} (hk : 0 < k) (p : Bool) (r : Nat) :
    state k p r = plus (plus (initial r) (shift 1 (F k r))) (shift k (afterH k p r)) := by
  funext n
  cases n with
  | zero =>
    cases r <;> simp [state, counted, words, initial, shift, plus, one, seams, Nat.ne_of_gt hk]
  | succ n =>
    change counted p r (words k (n+1)) = _
    rw [words]
    by_cases hb : k ≤ n+1
    · rw [dif_pos ⟨hk,hb⟩, counted_append, counted_v, counted_h]
      cases p <;> cases r <;> simp [initial, plus, shift, hb, one, afterH, state]
    · rw [dif_neg (fun h => hb h.2), List.append_nil, counted_v]
      cases r <;> simp [initial, plus, shift, hb, one, state]

theorem diff_F_zero {k : Nat} (hk : 0 < k) :
    diff (F k 0) = plus one (shift k (G k 0)) := by
  funext n
  have e := congrFun (state_eq hk false 0) n
  change F k 0 n - shift 1 (F k 0) n = one n + shift k (G k 0) n
  change F k 0 n = one n + shift 1 (F k 0) n + shift k (G k 0) n at e
  omega

theorem diff_F_succ {k : Nat} (hk : 0 < k) (r : Nat) :
    diff (F k (r+1)) = shift k (G k (r+1)) := by
  funext n
  have e := congrFun (state_eq hk false (r+1)) n
  change F k (r+1) n - shift 1 (F k (r+1)) n = shift k (G k (r+1)) n
  change F k (r+1) n = 0 + shift 1 (F k (r+1)) n + shift k (G k (r+1)) n at e
  omega

theorem G_zero {k : Nat} (hk : 0 < k) : G k 0 = plus one (shift 1 (F k 0)) := by
  funext n
  have e := congrFun (state_eq hk true 0) n
  have hz : shift k (afterH k true 0) n = 0 := by simp [shift, afterH]
  change G k 0 n = (one n + shift 1 (F k 0) n) + _ at e
  rw [hz, Int.add_zero] at e
  exact e

theorem G_succ {k : Nat} (hk : 0 < k) (r : Nat) :
    G k (r+1) = plus (shift 1 (F k (r+1))) (shift k (G k r)) := by
  funext n
  have e := congrFun (state_eq hk true (r+1)) n
  change G k (r+1) n = (0 + shift 1 (F k (r+1)) n) + shift k (G k r) n at e
  simpa only [Int.zero_add] using e

/-- Count geometric drawings after testing their actual row-interface intersection sizes. -/
def tilingSeries (k t : Nat) : Series := fun n =>
  ((drawings k n).countP fun d => decide (crossings k d = t) : Nat)

theorem tiling_seams {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    tilingSeries k ((k-1)*r) = F k r := by
  funext n
  unfold tilingSeries drawings F state counted
  rw [List.countP_map]
  apply congrArg (fun a : Nat => (a : Int))
  apply List.countP_congr
  intro w _
  simp only [Function.comp_apply, decide_eq_true_eq, crossings_lay]
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega), congrArg ((k-1) * ·)⟩

theorem tiling_impossible {k t : Nat} (h : ¬ (k-1) ∣ t) :
    tilingSeries k t = fun _ => 0 := by
  funext n
  have hz : (drawings k n).countP (fun d => decide (crossings k d = t)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro d hd
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
    simp only [decide_eq_true_eq, crossings_lay]
    exact fun he => h ⟨_, he.symm⟩
  simp [tilingSeries, hz]

end UniformBars
