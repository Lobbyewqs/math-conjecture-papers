import StaggeredBars.Transfer
import StaggeredBars.Bivariate

namespace StaggeredBars
open Bi

/-- Geometric choices before imposing any condition on four-way joints. -/
def allChoices (prev : Option Column) : List Column :=
  let p := previousEdge prev
  ([.horizontal p, .freeTop p.a, .freeBottom p.e] : List Column).filter (fun c => p = leftEdge c)

theorem mem_allChoices (p : Option Column) (c : Column) :
    c ∈ allChoices p ↔ previousEdge p = leftEdge c := by
  simp only [allChoices,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro h
  cases c with
  | horizontal f => simp only [leftEdge] at h; simp [h]
  | freeTop i => have ha := congrArg Profile.a h; simp [leftEdge] at ha; simp [ha]
  | freeBottom i => have he := congrArg Profile.e h; simp [leftEdge] at he; simp [he]

theorem allChoices_nodup (p : Option Column) : (allChoices p).Nodup := by
  unfold allChoices; apply List.Pairwise.filter; simp [List.Nodup,List.Pairwise]

def contacts (p : Option Column) (c : Column) : Nat :=
  ((previousCorners p).filter fun y => (corners false 0 (slices c)).contains y).length

def fits (p : Option Column) : List Column → Prop
  | [] => previousEdge p = flatEdge
  | c::cs => previousEdge p = leftEdge c ∧ fits (some c) cs

def joints (p : Option Column) : List Column → Nat
  | [] => 0
  | c::cs => contacts p c + joints (some c) cs

def drawingsWith : Nat → Option Column → Nat → List (List Column)
  | 0,p,t => if previousEdge p = flatEdge ∧ t=0 then [[]] else []
  | n+1,p,t => (allChoices p).flatMap fun c =>
    (if contacts p c ≤ t then drawingsWith n (some c) (t-contacts p c) else []).map (c :: ·)

theorem weighted_spec (n : Nat) (p : Option Column) (t : Nat) (cs : List Column) :
    cs ∈ drawingsWith n p t ↔ cs.length = n ∧ fits p cs ∧ joints p cs = t := by
  induction n generalizing p t cs with
  | zero =>
    cases cs <;> by_cases he : previousEdge p = flatEdge <;> by_cases ht : t = 0 <;>
      simp [drawingsWith,fits,joints,he,ht] <;> omega
  | succ n ih =>
    cases cs with
    | nil => simp [drawingsWith, List.mem_flatMap, List.mem_map]
    | cons c cs =>
      simp only [drawingsWith,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.add_right_cancel_iff,fits,joints,mem_allChoices]
      constructor
      · rintro ⟨_,hf,_,hm,rfl,rfl⟩
        split at hm
        next hw =>
          obtain ⟨hl,ht,hj⟩ := (ih _ _ _).mp hm
          exact ⟨hl,⟨hf,ht⟩,by omega⟩
        next => simp at hm
      · rintro ⟨hl,⟨hf,ht⟩,hj⟩
        have hw : contacts p c ≤ t := by omega
        refine ⟨c,hf,cs,?_,rfl,rfl⟩
        rw [if_pos hw]
        exact (ih _ _ _).mpr ⟨hl,ht,by omega⟩

theorem weighted_nodup (n : Nat) (p : Option Column) (t : Nat) : (drawingsWith n p t).Nodup := by
  induction n generalizing p t with
  | zero => simp only [drawingsWith]; split <;> simp
  | succ n ih =>
    simp only [drawingsWith]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      split
      next => apply List.pairwise_map.mpr; exact (ih _ _).imp fun h e => h (List.cons.inj e).2
      next => simp
    · exact (allChoices_nodup p).imp fun h => different_heads h _ _

def weightedEdges : Node → List (Node × Nat)
  | .origin => [(.aligned 0,0),(.vertical true 0,0),(.vertical false 0,0)]
  | .aligned i => if i.val < 3 then [(.aligned (advance i),0)] else
      [(.aligned 0,4),(.vertical true 0,1),(.vertical false 0,1)]
  | .vertical top i =>
    if h : i.val < 3 then [(.staggered top 0 ⟨i.val,h⟩,0),(.vertical top (advance i),0)]
    else [(.aligned 0,1),(.vertical true 0,if top then 1 else 0),
                          (.vertical false 0,if top then 0 else 1)]
  | .staggered top i g => if i.val < 3 then [(.staggered top (advance i) g,0)] else
      [(.staggered top 0 g,3),(.vertical top (gapPhase g),0)]

theorem exact_weights (s : Node) :
    (allChoices (decode s)).map (fun c => (some c,contacts (decode s) c)) =
    (weightedEdges s).map (fun e => (decode e.1,e.2)) := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

def pay (w t : Nat) (f : Nat → Int) : Int := if w ≤ t then f (t-w) else 0

def weightedWays : Nat → Node → Nat → Int
  | 0,s,t => if t = 0 then terminal s else 0
  | n+1,s,t => mass (weightedEdges s) fun e => pay e.2 t (weightedWays n e.1)

private theorem branchesWith (n t : Nat) (p : Option Column) (xs : List Column) :
    (((xs.flatMap fun c =>
      (if contacts p c ≤ t then drawingsWith n (some c) (t-contacts p c) else []).map (c :: ·)).length) : Int) =
    mass (xs.map (fun c => (some c,contacts p c)))
      (fun e => pay e.2 t (fun j => ((drawingsWith n e.1 j).length : Int))) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.flatMap_cons,List.length_append,Int.natCast_add,List.length_map,List.map_cons,mass,ih]
    by_cases h : contacts p c ≤ t <;> simp [h,pay]

theorem weighted_geometry (n : Nat) (s : Node) (t : Nat) :
    ((drawingsWith n (decode s) t).length : Int) = weightedWays n s t := by
  induction n generalizing s t with
  | zero =>
    by_cases h : t=0
    · simp only [drawingsWith, h, and_true, weightedWays, if_true, ← exact_boundary]
      split <;> rfl
    · simp [drawingsWith,weightedWays,h]
  | succ n ih =>
    rw [drawingsWith,branchesWith,exact_weights,mass_map,weightedWays]
    apply mass_congr
    intro e; unfold pay; split <;> simp [ih]

def jointCount : Series := fun n t => ((drawingsWith n none t).length : Int)

theorem tatami_iff_zero (p : Option Column) (cs : List Column) :
    Valid p cs ↔ fits p cs ∧ joints p cs = 0 := by
  induction cs generalizing p with
  | nil => simp [Valid,fits,joints]
  | cons c cs ih =>
    have hz : contacts p c = 0 ↔ ∀ y ∈ previousCorners p, y ∉ corners false 0 (slices c) := by
      simp [contacts]
    have add0 (a b : Nat) : a+b=0 ↔ a=0 ∧ b=0 := by omega
    simp [Valid,Allowed,fits,joints,ih,add0,hz,and_assoc,and_comm,and_left_comm]

private theorem membership_count {α : Type} [DecidableEq α] (a : α) (xs : List α) (h : xs.Nodup) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp h
    by_cases he : b=a
    · subst b; simp [List.count_eq_zero_of_not_mem hb]
    · have h' := Ne.symm he
      simp [List.count_cons_of_ne he,h',ih ht]

theorem joint_zero (n : Nat) : jointCount n 0 = count n := by
  have hm (cs : List Column) : cs ∈ drawingsWith n none 0 ↔ cs ∈ drawings n none := by
    rw [weighted_spec,drawings_spec,tatami_iff_zero]
  have perm : (drawingsWith n none 0).Perm (drawings n none) := by
    apply List.perm_iff_count.mpr
    intro cs
    simp only [membership_count _ _ (weighted_nodup n none 0),
               membership_count _ _ (drawings_nodup n none),hm]
    by_cases h : cs ∈ drawings n none <;> simp [h]
  exact congrArg Int.ofNat perm.length_eq

end StaggeredBars
