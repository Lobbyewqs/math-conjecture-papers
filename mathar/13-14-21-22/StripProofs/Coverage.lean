import StripProofs.Geometry

/-! Soundness, exhaustiveness and absence of double counting in the geometric model. -/
namespace StripProofs

/-- Independent local conditions on a completed grid drawing. -/
def ValidDrawing (b : Board) (prev : Column) : List Column → Nat → Prop
  | [], t => edge b true 0 prev = [] ∧ t = 0
  | c :: cs, t =>
    span b c = height b ∧ (∀ s ∈ c, s.offset < tileWidth b s.kind) ∧
    edge b true 0 prev = edge b false 0 c ∧ meets b prev c ≤ t ∧
    ValidDrawing b c cs (t - meets b prev c)

theorem mem_following (b : Board) (p c : Column) (w : Nat) :
    (c,w) ∈ following b p ↔
      (span b c = height b ∧ ∀ s ∈ c, s.offset < tileWidth b s.kind) ∧
      edge b true 0 p = edge b false 0 c ∧ meets b p c = w := by
  simp only [following, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    mem_columns]
  constructor
  · rintro ⟨d, ⟨hd, he⟩, rfl, rfl⟩
    exact ⟨hd, he, rfl⟩
  · rintro ⟨hc, he, rfl⟩
    exact ⟨c, ⟨hc, he⟩, rfl, rfl⟩

theorem drawings_spec (b : Board) (n : Nat) (p : Column) (t : Nat) (cs : List Column) :
    cs ∈ drawings b n p t ↔ cs.length = n ∧ ValidDrawing b p cs t := by
  induction n generalizing p t cs with
  | zero =>
    cases cs with
    | nil =>
      simp [drawings, ValidDrawing, closes, Bool.and_eq_true, List.isEmpty_iff,
        beq_iff_eq]
    | cons c cs =>
      simp only [drawings]
      split <;> simp
  | succ n ih =>
    cases cs with
    | nil =>
      simp only [drawings, List.mem_flatMap, List.length_nil, Nat.zero_ne_add_one,
        false_and, iff_false]
      rintro ⟨⟨c,w⟩, _, hm⟩
      split at hm <;> simp at hm
    | cons c cs =>
      simp only [drawings, List.mem_flatMap, List.length_cons, Nat.add_right_cancel_iff,
        ValidDrawing]
      constructor
      · rintro ⟨⟨d,w⟩, he, hm⟩
        obtain ⟨⟨hh, ho⟩, hf, rfl⟩ := (mem_following b p d w).mp he
        split at hm
        next hw =>
          obtain ⟨tail, ht, eq⟩ := List.mem_map.mp hm
          cases eq
          obtain ⟨hl, hv⟩ := (ih _ _ _).mp ht
          exact ⟨hl, hh, ho, hf, hw, hv⟩
        next => simp at hm
      · rintro ⟨hl, hh, ho, hf, hw, hv⟩
        refine ⟨(c,meets b p c), (mem_following _ _ _ _).mpr ⟨⟨hh,ho⟩,hf,rfl⟩, ?_⟩
        simp only [if_pos hw]
        exact List.mem_map.mpr ⟨cs, (ih _ _ _).mpr ⟨hl,hv⟩, rfl⟩

private theorem prepend_nodup (c : Column) (xs : List (List Column)) (h : xs.Nodup) :
    (xs.map (c :: ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun hne heq => hne (List.cons.inj heq).2)

private theorem distinct_edges (b : Board) (s : State) :
    (steps b s).Pairwise (fun x y => decode b x.1 ≠ decode b y.1) := by
  cases b <;> cases s <;> decide

private def branch (b : Board) (n t : Nat) (e : State × Nat) : List (List Column) :=
  if e.2 ≤ t then
    (drawings b n (decode b e.1) (t-e.2)).map (decode b e.1 :: ·) else []

private theorem branch_head {b : Board} {n t : Nat} {e : State × Nat} {x : List Column}
    (hx : x ∈ branch b n t e) : x.head? = some (decode b e.1) := by
  unfold branch at hx
  split at hx
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    rfl
  · simp at hx

theorem drawings_nodup (b : Board) (n : Nat) (s : State) (t : Nat) :
    (drawings b n (decode b s) t).Nodup := by
  induction n generalizing s t with
  | zero => simp only [drawings]; split <;> simp
  | succ n ih =>
    simp only [drawings, geometric_edges, List.flatMap_map]
    change ((steps b s).flatMap (branch b n t)).Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro e _
      unfold branch
      split
      · exact prepend_nodup _ _ (ih _ _)
      · simp
    · apply (distinct_edges b s).imp
      intro a d h x hx y hy heq
      apply h
      rw [heq] at hx
      exact Option.some.inj ((branch_head hx).symm.trans (branch_head hy))

theorem tilings_nodup (b : Board) (n t : Nat) : (drawings b n [] t).Nodup := by
  cases b <;> exact drawings_nodup _ n .start t

end StripProofs
