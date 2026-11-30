import Std

/-! Column-by-column, geometric model of grid-aligned rectangular tilings. -/
namespace StripProofs

inductive Board | bars | bricks deriving DecidableEq, Repr
inductive Kind | a | b deriving DecidableEq, Repr

def height : Board → Nat | .bars => 4 | .bricks => 6
def tileWidth : Board → Kind → Nat
  | .bars, .a => 1 | .bars, .b => 4 | .bricks, .a => 2 | .bricks, .b => 3
def tileHeight : Board → Kind → Nat
  | .bars, .a => 4 | .bars, .b => 1 | .bricks, .a => 3 | .bricks, .b => 2

/-- The horizontal offset is measured from the left edge of the actual brick. -/
structure Slice where
  kind : Kind
  offset : Nat
  deriving DecidableEq, Repr
abbrev Column := List Slice

def candidates (b : Board) : List Slice :=
  ((List.range (tileWidth b .a)).map (fun i => ⟨.a, i⟩)) ++
  ((List.range (tileWidth b .b)).map (fun i => ⟨.b, i⟩))

theorem mem_candidates (b : Board) (s : Slice) :
    s ∈ candidates b ↔ s.offset < tileWidth b s.kind := by
  obtain ⟨k, i⟩ := s
  cases k <;> simp [candidates, List.mem_map]

def span (b : Board) : Column → Nat
  | [] => 0
  | s :: rest => tileHeight b s.kind + span b rest

private def emptyAt (h : Nat) : List Column := if h = 0 then [[]] else []

def fill (b : Board) : Nat → Nat → List Column
  | 0, h => emptyAt h
  | fuel+1, h => emptyAt h ++ (candidates b).flatMap (fun s =>
      if tileHeight b s.kind ≤ h then
        (fill b fuel (h - tileHeight b s.kind)).map (s :: ·) else [])

private theorem mem_emptyAt (c : Column) (h : Nat) :
    c ∈ emptyAt h ↔ c = [] ∧ h = 0 := by
  by_cases hc : h = 0 <;> simp [emptyAt, hc]

theorem mem_fill (b : Board) (fuel h : Nat) (c : Column) :
    c ∈ fill b fuel h ↔ c.length ≤ fuel ∧ span b c = h ∧
      ∀ s ∈ c, s.offset < tileWidth b s.kind := by
  induction fuel generalizing h c with
  | zero =>
    cases c <;> simp [fill, mem_emptyAt, span] <;> omega
  | succ fuel ih =>
    cases c with
    | nil =>
      simp [fill, mem_emptyAt, List.mem_flatMap, span]
      omega
    | cons s tail =>
      simp only [fill, List.mem_append, mem_emptyAt, List.cons_ne_nil, false_and,
        false_or, List.mem_flatMap, List.length_cons, span]
      constructor
      · rintro ⟨x, hx, hm⟩
        split at hm
        next hfit =>
          obtain ⟨t, ht, heq⟩ := List.mem_map.mp hm
          cases heq
          obtain ⟨hl, hh, ho⟩ := (ih _ _).mp ht
          refine ⟨by omega, by omega, ?_⟩
          simpa using And.intro ((mem_candidates b _).mp hx) ho
        next => simp at hm
      · rintro ⟨hl, hh, ho⟩
        have hp := ho s (by simp)
        have hfit : tileHeight b s.kind ≤ h := by omega
        refine ⟨s, (mem_candidates b s).mpr hp, ?_⟩
        rw [if_pos hfit]
        apply List.mem_map.mpr
        refine ⟨tail, (ih _ _).mpr ⟨by omega, by omega, ?_⟩, rfl⟩
        exact fun x hx => ho x (by simp [hx])

def columns (b : Board) := fill b (height b) (height b)

private theorem length_le_span (b : Board) (c : Column) : c.length ≤ span b c := by
  induction c with
  | nil => simp [span]
  | cons s rest ih =>
    have hp : 0 < tileHeight b s.kind := by cases b <;> cases s.kind <;> decide
    simp only [span, List.length_cons]
    omega

theorem mem_columns (b : Board) (c : Column) :
    c ∈ columns b ↔ span b c = height b ∧ ∀ s ∈ c, s.offset < tileWidth b s.kind := by
  rw [columns, mem_fill]
  constructor
  · exact fun h => h.2
  · rintro ⟨hh, ho⟩
    exact ⟨hh ▸ length_le_span b c, hh, ho⟩

/-- Coordinates and offsets of all bricks crossing the selected vertical edge.
    Crossing bricks have the same records on the two sides of a legal cut. -/
def edge (b : Board) (right : Bool) : Nat → Column → List (Nat × Kind × Nat)
  | _, [] => []
  | y, s :: rest =>
    let next := s.offset + (if right then 1 else 0)
    let more := edge b right (y + tileHeight b s.kind) rest
    if 0 < next ∧ next < tileWidth b s.kind then (y, s.kind, next) :: more else more

def endsHere (b : Board) (right : Bool) (s : Slice) : Bool :=
  if right then s.offset + 1 == tileWidth b s.kind else s.offset == 0

/-- Internal heights at which two tile corners meet on this side of the cut. -/
def corners (b : Board) (right : Bool) : Nat → Column → List Nat
  | _, [] => []
  | _, [_] => []
  | y, s :: t :: rest =>
    let level := y + tileHeight b s.kind
    let more := corners b right level (t :: rest)
    if endsHere b right s && endsHere b right t then level :: more else more

def meets (b : Board) (left right : Column) : Nat :=
  ((corners b true 0 left).filter (fun y => (corners b false 0 right).contains y)).length

def following (b : Board) (c : Column) : List (Column × Nat) :=
  ((columns b).filter (fun d => decide (edge b true 0 c = edge b false 0 d))).map
    (fun d => (d, meets b c d))

def closes (b : Board) (c : Column) : Bool := (edge b true 0 c).isEmpty

/-- A geometric path records every unit column, not just an orientation word. -/
def drawings (b : Board) : Nat → Column → Nat → List (List Column)
  | 0, prev, t => if closes b prev && t == 0 then [[]] else []
  | n+1, prev, t => (following b prev).flatMap (fun (next, cost) =>
      if cost ≤ t then (drawings b n next (t-cost)).map (next :: ·) else [])

def tilingCount (b : Board) (n t : Nat) : Int := ((drawings b n [] t).length : Int)

/-- The endpoint and the five possible fully aligned column phases. -/
inductive State | start | s0 | s1 | s2 | s3 | s4 deriving DecidableEq, Repr
open State

def decode : Board → State → Column
  | _, .start => []
  | .bars, .s0 => [⟨.a,0⟩]
  | .bars, .s1 => List.replicate 4 ⟨.b,0⟩
  | .bars, .s2 => List.replicate 4 ⟨.b,1⟩
  | .bars, .s3 => List.replicate 4 ⟨.b,2⟩
  | .bars, .s4 => List.replicate 4 ⟨.b,3⟩
  | .bricks, .s0 => List.replicate 2 ⟨.a,0⟩
  | .bricks, .s1 => List.replicate 2 ⟨.a,1⟩
  | .bricks, .s2 => List.replicate 3 ⟨.b,0⟩
  | .bricks, .s3 => List.replicate 3 ⟨.b,1⟩
  | .bricks, .s4 => List.replicate 3 ⟨.b,2⟩

def steps : Board → State → List (State × Nat)
  | .bars, .start | .bars, .s0 => [(s0,0), (s1,0)]
  | .bars, .s1 => [(s2,0)]
  | .bars, .s2 => [(s3,0)]
  | .bars, .s3 => [(s4,0)]
  | .bars, .s4 => [(s0,0), (s1,3)]
  | .bricks, .start => [(s0,0), (s2,0)]
  | .bricks, .s0 => [(s1,0)]
  | .bricks, .s1 => [(s0,1), (s2,0)]
  | .bricks, .s2 => [(s3,0)]
  | .bricks, .s3 => [(s4,0)]
  | .bricks, .s4 => [(s0,0), (s2,2)]

def finished : Board → State → Bool
  | _, .start | _, .s4 | .bars, .s0 | .bricks, .s1 => true
  | _, _ => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem geometric_edges (b : Board) (s : State) :
    following b (decode b s) = (steps b s).map (fun e => (decode b e.1, e.2)) := by
  cases b <;> cases s <;> decide

theorem geometric_boundary (b : Board) (s : State) :
    closes b (decode b s) = finished b s := by cases b <;> cases s <;> decide

def edgeSum {α : Type} : List (α × Nat) → (α → Nat → Int) → Nat → Int
  | [], _, _ => 0
  | (q,w)::es, f, t => (if w ≤ t then f q (t-w) else 0) + edgeSum es f t

def ways (b : Board) : Nat → State → Nat → Int
  | 0, s, t => if finished b s && t == 0 then 1 else 0
  | n+1, s, t => edgeSum (steps b s) (ways b n) t

private theorem count_branches (b : Board) (n t : Nat) (es : List (State × Nat))
    (ih : ∀ s u, ((drawings b n (decode b s) u).length : Int) = ways b n s u) :
    (((es.map (fun e => (decode b e.1, e.2))).flatMap (fun (next, cost) =>
      if cost ≤ t then (drawings b n next (t-cost)).map (next :: ·) else [])).length : Int)
      = edgeSum es (ways b n) t := by
  induction es with
  | nil => rfl
  | cons hd tl hi =>
    obtain ⟨q,w⟩ := hd
    simp only [List.map_cons, List.flatMap_cons, List.length_append, Int.natCast_add, edgeSum]
    rw [hi]
    by_cases h : w ≤ t <;> simp [h, ih]

theorem drawings_eq_ways (b : Board) (n : Nat) (s : State) (t : Nat) :
    ((drawings b n (decode b s) t).length : Int) = ways b n s t := by
  induction n generalizing s t with
  | zero => simp only [drawings, ways, geometric_boundary]; split <;> rfl
  | succ n ih =>
    simp only [drawings, ways, geometric_edges]
    exact count_branches b n t (steps b s) ih

theorem count_eq_ways (b : Board) (n t : Nat) : tilingCount b n t = ways b n .start t := by
  cases b <;> exact drawings_eq_ways _ n .start t

end StripProofs
