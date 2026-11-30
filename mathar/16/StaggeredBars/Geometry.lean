import Std

/-! Width-four bars on a five-row rectangle. A column records the horizontal
offset of every horizontal tile and the position of a vertical tile, if any.
All four offsets in a horizontal tile are distinguished. -/
namespace StaggeredBars

abbrev Phase := Fin 4

structure Profile where
  a : Phase
  b : Phase
  c : Phase
  d : Phase
  e : Phase
  deriving DecidableEq, Repr

def flatEdge : Profile := ⟨0,0,0,0,0⟩

inductive Column where
  | horizontal (offsets : Profile)
  | freeTop (offset : Phase)
  | freeBottom (offset : Phase)
  deriving DecidableEq, Repr

/-- A slice is the part of one rectangle lying in this unit-wide column. -/
inductive Slice where
  | across (offset : Phase)
  | upright
  deriving DecidableEq, Repr

def slices : Column → List Slice
  | .horizontal p => [.across p.a, .across p.b, .across p.c, .across p.d, .across p.e]
  | .freeTop a => [.across a, .upright]
  | .freeBottom e => [.upright, .across e]

def height : Slice → Nat | .across _ => 1 | .upright => 4

/-- Every stack of actual height-one or height-four slices filling one column
has one of the three declared column shapes, including all choices of offsets. -/
theorem shapes_exhaustive (ss : List Slice) :
    (ss.map height).sum = 5 ↔ ∃ c : Column, slices c = ss := by
  constructor
  · intro h
    cases ss with
    | nil => simp at h
    | cons x xs =>
      cases x with
      | upright =>
        cases xs with
        | nil => simp [height] at h
        | cons y ys =>
          cases y with
          | upright => simp [height] at h; omega
          | across e =>
            cases ys with
            | nil => exact ⟨.freeBottom e, rfl⟩
            | cons z zs => cases z <;> simp [height] at h <;> omega
      | across a =>
        cases xs with
        | nil => simp [height] at h
        | cons y ys =>
          cases y with
          | upright =>
            cases ys with
            | nil => exact ⟨.freeTop a, rfl⟩
            | cons z zs => cases z <;> simp [height] at h <;> omega
          | across b =>
            cases ys with
            | nil => simp [height] at h
            | cons z zs =>
              cases z with
              | upright => simp [height] at h; omega
              | across c =>
                cases zs with
                | nil => simp [height] at h
                | cons u us =>
                  cases u with
                  | upright => simp [height] at h; omega
                  | across d =>
                    cases us with
                    | nil => simp [height] at h
                    | cons v vs =>
                      cases v with
                      | upright => simp [height] at h; omega
                      | across e =>
                        cases vs with
                        | nil => exact ⟨.horizontal ⟨a,b,c,d,e⟩, rfl⟩
                        | cons w ws => cases w <;> simp [height] at h <;> omega
  · rintro ⟨c,rfl⟩
    cases c <;> rfl

theorem slices_injective {p q : Column} (h : slices p = slices q) : p = q := by
  cases p <;> cases q <;> simp [slices] at h ⊢
  · obtain ⟨ha,hb,hc,hd,he⟩ := h
    cases ‹Profile›; cases ‹Profile› <;> simp_all
  · exact h
  · exact h

def advance (i : Phase) : Phase := i + 1

/-- Zero means no tile crosses the cut in that row. Nonzero entries give
the displacement from the left edge of its unique crossing rectangle. -/
def leftEdge : Column → Profile
  | .horizontal p => p
  | .freeTop i => ⟨i,0,0,0,0⟩
  | .freeBottom i => ⟨0,0,0,0,i⟩

def rightEdge : Column → Profile
  | .horizontal p => ⟨advance p.a, advance p.b, advance p.c, advance p.d, advance p.e⟩
  | .freeTop i => ⟨advance i,0,0,0,0⟩
  | .freeBottom i => ⟨0,0,0,0,advance i⟩

def previousEdge (p : Option Column) := p.elim flatEdge rightEdge

def endsAt (right : Bool) : Slice → Bool
  | .upright => true
  | .across i => if right then i == 3 else i == 0

/-- Heights at which two distinct rectangles both have a corner on this side. -/
def corners (right : Bool) : Nat → List Slice → List Nat
  | _, [] | _, [_] => []
  | y, s :: t :: tail =>
    let level := y + height s
    let rest := corners right level (t :: tail)
    if endsAt right s && endsAt right t then level :: rest else rest

theorem corners_ordered (r : Bool) (y : Nat) (ss : List Slice) :
    (corners r y ss).Pairwise (· < ·) ∧ ∀ j ∈ corners r y ss, y < j := by
  induction ss generalizing y with
  | nil => simp [corners]
  | cons s tail ih =>
    cases tail with
    | nil => simp [corners]
    | cons t ts =>
      obtain ⟨hp,hb⟩ := ih (y+height s)
      have hh : 0 < height s := by cases s <;> simp [height]
      simp only [corners]
      split
      · exact ⟨List.pairwise_cons.mpr ⟨hb,hp⟩,fun j hj => by
          rcases List.mem_cons.mp hj with rfl|h
          · omega
          · have := hb j h; omega⟩
      · exact ⟨hp,fun j hj => by have := hb j hj; omega⟩

def previousCorners (p : Option Column) : List Nat :=
  p.elim [] (fun c => corners true 0 (slices c))

def Allowed (p : Option Column) (c : Column) : Prop :=
  previousEdge p = leftEdge c ∧
    ∀ y ∈ previousCorners p, y ∉ corners false 0 (slices c)

instance (p : Option Column) (c : Column) : Decidable (Allowed p c) := by
  unfold Allowed
  infer_instance

/-- A geometric drawing, specified by edge continuity, corner incidence and
right-hand boundary closure. The left boundary is represented by `none`. -/
def Valid (p : Option Column) : List Column → Prop
  | [] => previousEdge p = flatEdge
  | c :: rest => Allowed p c ∧ Valid (some c) rest

def options (prev : Option Column) : List Column :=
  let p := previousEdge prev
  ([.horizontal p, .freeTop p.a, .freeBottom p.e] : List Column).filter (Allowed prev)

theorem mem_options (p : Option Column) (c : Column) : c ∈ options p ↔ Allowed p c := by
  simp only [options, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  have he := h.1
  cases c with
  | horizontal f => simp only [leftEdge] at he; simp [he]
  | freeTop i => have ha := congrArg Profile.a he; simp [leftEdge] at ha; simp [ha]
  | freeBottom i => have he' := congrArg Profile.e he; simp [leftEdge] at he'; simp [he']

theorem options_nodup (p : Option Column) : (options p).Nodup := by
  unfold options
  apply List.Pairwise.filter
  simp [List.Nodup, List.Pairwise]

def drawings : Nat → Option Column → List (List Column)
  | 0, p => if previousEdge p = flatEdge then [[]] else []
  | n+1, p => (options p).flatMap fun c => (drawings n (some c)).map (c :: ·)

theorem drawings_spec (n : Nat) (p : Option Column) (cs : List Column) :
    cs ∈ drawings n p ↔ cs.length = n ∧ Valid p cs := by
  induction n generalizing p cs with
  | zero =>
    cases cs <;> by_cases h : previousEdge p = flatEdge <;> simp [drawings, Valid, h]
  | succ n ih =>
    cases cs with
    | nil => simp [drawings, List.mem_flatMap, List.mem_map]
    | cons c cs =>
      simp [drawings, List.mem_flatMap, List.mem_map, mem_options, ih, Valid, and_comm,
        and_left_comm, and_assoc]

theorem different_heads {a b : Column} (hab : a ≠ b)
    (A B : List (List Column)) :
    ∀ x ∈ A.map (a :: ·), ∀ y ∈ B.map (b :: ·), x ≠ y := by
  intro x hx y hy hxy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact hab (List.cons.inj hxy).1

theorem drawings_nodup (n : Nat) (p : Option Column) : (drawings n p).Nodup := by
  induction n generalizing p with
  | zero => simp only [drawings]; split <;> simp
  | succ n ih =>
    simp only [drawings]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      apply List.pairwise_map.mpr
      exact (ih (some c)).imp fun h e => h (List.cons.inj e).2
    · exact (options_nodup p).imp fun h => different_heads h _ _

def count (n : Nat) : Int := ((drawings n none).length : Int)

end StaggeredBars
