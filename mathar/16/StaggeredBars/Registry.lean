import StaggeredBars.Geometry

/-! A second specification uses arbitrary stacks of physical rectangle slices.
There are no state numbers, transfer equations or count formulas in it. -/
namespace StaggeredBars

def profileRows (p : Profile) : List Phase := [p.a,p.b,p.c,p.d,p.e]

theorem profileRows_injective {p q : Profile} (h : profileRows p = profileRows q) : p = q := by
  cases p; cases q; simp_all [profileRows]

def slicePhase (right : Bool) : Slice → Phase
  | .upright => 0
  | .across i => if right then advance i else i

/-- Traverse the rectangles in vertical order, producing one continuation
offset per occupied grid cell on the selected edge. -/
def edgeRows (right : Bool) (ss : List Slice) : List Phase :=
  ss.flatMap fun s => List.replicate (height s) (slicePhase right s)

theorem edges_of_slices (c : Column) :
    edgeRows false (slices c) = profileRows (leftEdge c) ∧
    edgeRows true (slices c) = profileRows (rightEdge c) := by
  cases c <;> constructor <;> rfl

/-- Rectangular tiling in unit-column slices. Both exterior sides close every
bar, consecutive slices continue exactly the same horizontal bar in each row,
and each interior lattice vertex is tested for four incident tile corners. -/
def RawValid (incoming : List Phase) (previous : List Nat) : List (List Slice) → Prop
  | [] => incoming = profileRows flatEdge
  | ss :: rest =>
    (ss.map height).sum = 5 ∧ incoming = edgeRows false ss ∧
    (∀ y ∈ previous, y ∉ corners false 0 ss) ∧
    RawValid (edgeRows true ss) (corners true 0 ss) rest

def rawDrawings (n : Nat) : List (List (List Slice)) :=
  (drawings n none).map (List.map slices)

theorem raw_encoding (p : Option Column) (ss : List (List Slice)) :
    RawValid (profileRows (previousEdge p)) (previousCorners p) ss ↔
    ∃ cs, cs.map slices = ss ∧ Valid p cs := by
  induction ss generalizing p with
  | nil =>
    simp only [RawValid, List.map_eq_nil_iff]
    constructor
    · intro h; exact ⟨[],rfl,profileRows_injective h⟩
    · rintro ⟨_,rfl,h⟩; exact congrArg profileRows h
  | cons head rest ih =>
    constructor
    · rintro ⟨hh,he,hc,hr⟩
      obtain ⟨c,rfl⟩ := (shapes_exhaustive head).mp hh
      rw [(edges_of_slices c).2] at hr
      obtain ⟨tail,ht,vt⟩ := (ih (some c)).mp hr
      refine ⟨c::tail, by simp [ht], ⟨⟨?_,hc⟩,vt⟩⟩
      rw [(edges_of_slices c).1] at he
      exact profileRows_injective he
    · rintro ⟨cs,h,v⟩
      cases cs with
      | nil => simp at h
      | cons c tail =>
        change slices c :: tail.map slices = head :: rest at h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        obtain ⟨⟨he,hc⟩,vt⟩ := v
        refine ⟨(shapes_exhaustive _).mpr ⟨c,rfl⟩, ?_,hc,?_⟩
        · rw [(edges_of_slices c).1, he]
        · rw [(edges_of_slices c).2]
          exact (ih (some c)).mpr ⟨tail,rfl,vt⟩

theorem raw_spec (n : Nat) (ss : List (List Slice)) :
    ss ∈ rawDrawings n ↔ ss.length = n ∧ RawValid (profileRows flatEdge) [] ss := by
  rw [rawDrawings, List.mem_map]
  constructor
  · rintro ⟨cs,h,rfl⟩
    obtain ⟨hl,hv⟩ := (drawings_spec _ _ _).mp h
    exact ⟨by simpa using hl, (raw_encoding none _).mpr ⟨cs,rfl,hv⟩⟩
  · rintro ⟨hl,hv⟩
    obtain ⟨cs,rfl,h⟩ := (raw_encoding none _).mp hv
    exact ⟨cs, (drawings_spec _ _ _).mpr ⟨by simpa using hl,h⟩, rfl⟩

private theorem injective_drawing {cs ds : List Column} (h : cs.map slices = ds.map slices) :
    cs = ds := by
  induction cs generalizing ds with
  | nil => simpa using h.symm
  | cons a as ih =>
    cases ds with
    | nil => simp at h
    | cons b bs =>
      have ⟨hab,ht⟩ := List.cons.inj h
      rw [slices_injective hab, ih ht]

theorem raw_nodup (n : Nat) : (rawDrawings n).Nodup := by
  apply List.pairwise_map.mpr
  exact (drawings_nodup n none).imp fun h e => h (injective_drawing e)

theorem raw_count (n : Nat) : ((rawDrawings n).length : Int) = count n := by
  simp [rawDrawings, count]

end StaggeredBars
