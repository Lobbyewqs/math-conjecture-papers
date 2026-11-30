import StaggeredBars.Geometry

namespace StaggeredBars

inductive Node where
  | origin
  | aligned (core : Phase)
  | vertical (topFree : Bool) (outer : Phase)
  | staggered (topFree : Bool) (core : Phase) (gap : Fin 3)
  deriving DecidableEq, Repr

def gapPhase (g : Fin 3) : Phase := ⟨g.val+1, by omega⟩

def decode : Node → Option Column
  | .origin => none
  | .aligned i => some (.horizontal ⟨i,i,i,i,i⟩)
  | .vertical true i => some (.freeTop i)
  | .vertical false i => some (.freeBottom i)
  | .staggered top i g =>
    let outer := i + gapPhase g
    some (.horizontal (if top then ⟨outer,i,i,i,i⟩ else ⟨i,i,i,i,outer⟩))

def next : Node → List Node
  | .origin => [.aligned 0, .vertical true 0, .vertical false 0]
  | .aligned i => if i.val < 3 then [.aligned (advance i)] else []
  | .vertical top i =>
    if h : i.val < 3 then [.staggered top 0 ⟨i.val,h⟩, .vertical top (advance i)]
    else [.vertical (!top) 0]
  | .staggered top i g =>
    if i.val < 3 then [.staggered top (advance i) g] else [.vertical top (gapPhase g)]

def terminal : Node → Int
  | .origin => 1
  | .aligned i | .vertical _ i => if i.val = 3 then 1 else 0
  | .staggered .. => 0

/-- Finite geometric transition certificate. Both sides list actual columns
in the same order. All legal drawings from the empty left edge are covered. -/
theorem exact_edges (s : Node) :
    (options (decode s)).map some = (next s).map decode := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

theorem exact_boundary (s : Node) :
    (if previousEdge (decode s) = flatEdge then (1:Int) else 0) = terminal s := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

def mass {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: xs, f => f a + mass xs f

theorem mass_map {α β : Type} (f : α → β) (xs : List α) (g : β → Int) :
    mass (xs.map f) g = mass xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [mass, ih]

theorem mass_congr {α : Type} (xs : List α) (f g : α → Int) (h : ∀ a, f a = g a) :
    mass xs f = mass xs g := by rw [funext h]

theorem mass_zero {α : Type} (xs : List α) : mass xs (fun _ => 0) = 0 := by
  induction xs <;> simp [mass, *]

theorem mass_linear {α : Type} (xs : List α) (a : Int) (f g : α → Int) :
    mass xs (fun q => a * f q + g q) = a * mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons _ _ ih => simp only [mass, ih, Int.mul_add]; omega

def ways : Nat → Node → Int
  | 0, s => terminal s
  | n+1, s => mass (next s) (ways n)

private theorem branch_count (n : Nat) (cs : List Column) :
    (((cs.flatMap fun c => (drawings n (some c)).map (c :: ·)).length) : Int) =
      mass (cs.map some) (fun p => ((drawings n p).length : Int)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
                              Int.natCast_add, List.map_cons, mass, ih]

theorem geometric_count (n : Nat) (s : Node) :
    ((drawings n (decode s)).length : Int) = ways n s := by
  induction n generalizing s with
  | zero =>
    rw [ways, ← exact_boundary, drawings]
    split <;> rfl
  | succ n ih =>
    rw [drawings, branch_count, exact_edges, mass_map, ways]
    exact mass_congr _ _ _ ih

theorem count_eq (n : Nat) : count n = ways n .origin := geometric_count n .origin

end StaggeredBars
