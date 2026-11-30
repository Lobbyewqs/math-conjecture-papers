import StaggeredBars.Weights

namespace StaggeredBars
open Bi

/-! Polynomial form of the joint-counting function. x=z^4, u=y^3,
b=1-xu, a=b+x, B=b^3, A=x a^3. All polynomial operations are sparse,
normalized operations on integer coefficients. -/
def bPoly := sub (term 0 0) (term 4 3)
def aPoly := add bPoly (term 4 0)
def Bcube := pow bPoly 3
def Ablock := move 4 0 (pow aPoly 3)
def hFactor := sub (term 0 0) (term 4 4)
def vFactor := add hFactor (term 4 1)
def totalD := sub (mul hFactor (sub Bcube (add Ablock (move 0 1 Ablock))))
                  (mul (term 4 2 2) Ablock)
def horizontalP := add Bcube (sub (move 0 1 Ablock) Ablock)
def totalP := add totalD (add (move 4 0 horizontalP) (mul (term 0 0 2) (mul Ablock vFactor)))

def witness : Node → Poly
  | .origin => totalP
  | .aligned i => move (3-i.val) 0 horizontalP
  | .vertical _ i => move (3-i.val) 0 (mul (mul (pow aPoly (3-i.val)) (pow bPoly i.val)) vFactor)
  | .staggered _ i g => move (3-i.val+(3-g.val)) 0
      (mul (mul (pow aPoly (2-g.val)) (pow bPoly g.val)) vFactor)

def sumPolys : List (Node × Nat) → Poly
  | [] => []
  | (q,w)::es => add (move 1 w (witness q)) (sumPolys es)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- Exact finite polynomial identities, checked by kernel reduction.
The degrees in both variables remain symbolic in the theorem derived below. -/
theorem local_witness (s : Node) : norm (witness s) =
    add (if terminal s = 1 then totalD else []) (sumPolys (weightedEdges s)) := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical b i => revert b i; decide
  | staggered b i g => revert b i g; decide

def outgoing : List (Node × Nat) → (Node → Series) → Series
  | [], _ => zero
  | (q,w)::es,f => addS (shift 1 w (f q)) (outgoing es f)

def pathSeries (s : Node) : Series := fun n t => weightedWays n s t

private theorem out_at_zero (es : List (Node × Nat)) (f : Node → Series) (t : Nat) :
    outgoing es f 0 t = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e; simp [outgoing,addS,shift,ih]

private theorem out_at_succ (es : List (Node × Nat)) (f : Node → Series) (n t : Nat) :
    outgoing es f (n+1) t = mass es (fun e => pay e.2 t (f e.1 n)) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e; simp [outgoing,addS,shift,pay,mass,ih]

theorem path_equation (s : Node) : pathSeries s =
    addS (scale (terminal s) unit) (outgoing (weightedEdges s) pathSeries) := by
  funext n t
  cases n with
  | zero => by_cases h : t=0 <;> simp [pathSeries,weightedWays,addS,scale,unit,out_at_zero,h]
  | succ n => simp [pathSeries,weightedWays,addS,unit,scale,out_at_succ]; rfl

private theorem act_out (p : Poly) (es : List (Node × Nat)) (f : Node → Series) :
    act p (outgoing es f) = outgoing es (fun s => act p (f s)) := by
  induction es with
  | nil => exact act_zero p
  | cons e es ih => cases e; rw [outgoing,act_series_add,act_shift,ih,outgoing]

private theorem value_sum (es : List (Node × Nat)) :
    value (sumPolys es) = outgoing es (fun s => value (witness s)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e; simp only [value,sumPolys,act_poly_add,act_move,outgoing] at *; rw [ih]

private theorem terminal_binary (s : Node) : terminal s=0 ∨ terminal s=1 := by
  cases s <;> simp only [terminal] <;> first | decide | (split <;> simp)

private theorem response_equation (s : Node) : act totalD (pathSeries s) =
    addS (scale (terminal s) (value totalD))
      (outgoing (weightedEdges s) (fun q => act totalD (pathSeries q))) := by
  exact (congrArg (act totalD) (path_equation s)).trans (by rw [act_series_add,act_scale,act_out]; rfl)

private theorem witness_equation (s : Node) : value (witness s) =
    addS (scale (terminal s) (value totalD))
      (outgoing (weightedEdges s) (fun q => value (witness q))) := by
  have hn (p : Poly) : value (norm p) = value p := by funext n t; simp [value,act,lin_norm]
  rw [← hn (witness s),local_witness]
  unfold value
  rw [act_poly_add]
  change addS _ (value (sumPolys (weightedEdges s))) = _
  rw [value_sum]
  rcases terminal_binary s with h|h <;> simp only [h] <;> funext n t <;>
    simp [scale,act_nil,zero,addS,value]

private theorem out_congr_succ (es : List (Node × Nat)) (f g : Node → Series)
    (n t : Nat) (h : ∀ s j, f s n j = g s n j) : outgoing es f (n+1) t = outgoing es g (n+1) t := by
  rw [out_at_succ,out_at_succ]
  apply mass_congr
  intro e; unfold pay; split <;> simp [h]

theorem all_weighted_rows (s : Node) : act totalD (pathSeries s) = value (witness s) := by
  funext n t
  induction n generalizing s t with
  | zero => rw [response_equation,witness_equation]; simp [addS,out_at_zero]
  | succ n ih =>
    have lhs := congrFun (congrFun (response_equation s) (n+1)) t
    have rhs := congrFun (congrFun (witness_equation s) (n+1)) t
    simp only [addS] at lhs rhs
    rw [lhs,rhs,out_congr_succ _ _ _ n t (fun q j => ih q j)]

theorem joint_formula : act totalD jointCount = value totalP := by
  have hg : jointCount = pathSeries .origin := by
    funext n t; exact weighted_geometry n .origin t
  rw [hg]; exact all_weighted_rows .origin

private theorem positive_tail (p : Poly) (f g : Series) (n t : Nat)
    (hp : ∀ a ∈ p, 0 < a.width) (h : ∀ i, i<n → ∀ j, f i j = g i j) :
    act p f n t = act p g n t := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := hp a (by simp)
    have ht := ih (fun b hb => hp b (by simp [hb]))
    simp only [act_cons,addS,scale,ht,shift]
    by_cases hw : a.width ≤ n ∧ a.joints ≤ t
    · rw [if_pos hw,if_pos hw,h _ (by omega)]
    · rw [if_neg hw,if_neg hw]

theorem joint_unique (f : Series) : act totalD f = value totalP ↔ f = jointCount := by
  constructor
  · intro hf
    have he := hf.trans joint_formula.symm
    have hd : totalD = ⟨0,0,1⟩ :: totalD.tail := by decide
    have hp : ∀ a ∈ totalD.tail, 0 < a.width := by decide
    funext n t
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      have h := congrFun (congrFun he n) t
      rw [hd,act_cons,act_cons] at h
      simp only [addS,scale,shift,Nat.zero_le,true_and,if_true,Nat.sub_zero,Int.one_mul] at h
      rw [positive_tail _ _ _ n t hp ih] at h
      omega
  · rintro rfl; exact joint_formula

end StaggeredBars
