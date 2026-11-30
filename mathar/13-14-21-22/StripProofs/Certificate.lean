import StripProofs.Coverage

/-! A recurrence certificate for a formal power-series identity, coefficient by coefficient. -/
namespace StripProofs

/-- Dot product with f(k), f(k+1), ... in the order of the list. -/
def window : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | x :: xs, f, k => x * f k + window xs f (k+1)

/-- Coefficient of z^n in D(z) times the series with coefficients f.
    The list D is stored in ascending degree. -/
def productCoeff (D : List Int) (f : Nat → Int) (n : Nat) : Int :=
  let coeffs := D.take (n+1)
  window coeffs.reverse f (n+1-coeffs.length)

def polyCoeff (P : List Int) (n : Nat) : Int := (P[n]?).getD 0

/-- Ordinary Cauchy coefficient: d₀ fₙ + d₁ fₙ₋₁ + ... . -/
def cauchy : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a :: _, f, 0 => a * f 0
  | a :: p, f, n+1 => a * f (n+1) + cauchy p f n

private theorem window_append_one (p : List Int) (a : Int) (f : Nat → Int) (k : Nat) :
    window (p ++ [a]) f k = window p f k + a * f (k + p.length) := by
  induction p generalizing k with
  | nil => simp [window]
  | cons c cs ih =>
    simp only [List.cons_append, window, ih, List.length_cons]
    rw [show k+1+cs.length = k+(cs.length+1) by omega]
    omega

theorem productCoeff_cauchy (p : List Int) (f : Nat → Int) (n : Nat) :
    productCoeff p f n = cauchy p f n := by
  induction p generalizing n with
  | nil => simp [productCoeff, cauchy, window]
  | cons a p ih =>
    cases n with
    | zero => simp [productCoeff, cauchy, window]
    | succ n =>
      rw [cauchy, ← ih]
      simp only [productCoeff, List.take_succ_cons, List.reverse_cons,
        List.length_cons, Nat.succ_sub_succ_eq_sub, window_append_one, List.length_reverse]
      have hlen : (p.take (n+1)).length ≤ n+1 := by
        rw [List.length_take]
        exact Nat.min_le_left _ _
      rw [Nat.sub_add_cancel hlen]
      exact Int.add_comm _ _

/-- The finite Cauchy product of two polynomials in ascending coefficient order. -/
def mulPoly (p q : List Int) : List Int :=
  (List.range (p.length + q.length - 1)).map (productCoeff p (polyCoeff q))
def square (p : List Int) := mulPoly p p
def cube (p : List Int) := mulPoly (square p) p
def shiftPoly (k : Nat) (p : List Int) := List.replicate k 0 ++ p

def SeriesIdentity (b : Board) (t : Nat) (D P : List Int) : Prop :=
  ∀ n, cauchy D (fun k => tilingCount b k t) n = polyCoeff P n

private theorem cauchy_congr_to (D : List Int) (f g : Nat → Int) (n : Nat)
    (h : ∀ k, k ≤ n → f k = g k) : cauchy D f n = cauchy D g n := by
  induction D generalizing n with
  | nil => rfl
  | cons c tail ih =>
    cases n with
    | zero => simp only [cauchy, h 0 (Nat.le_refl 0)]
    | succ n =>
      simp only [cauchy, h (n+1) (Nat.le_refl _),
        ih n (fun k hk => h k (Nat.le_trans hk (Nat.le_succ n)))]

/-- A denominator of constant coefficient one determines at most one expansion. -/
theorem cauchy_unit_injective (D : List Int) (unit : polyCoeff D 0 = 1)
    (f g : Nat → Int) (h : ∀ n, cauchy D f n = cauchy D g n) : f = g := by
  cases D with
  | nil => simp [polyCoeff] at unit
  | cons c tail =>
    have hc : c = 1 := by simpa [polyCoeff] using unit
    subst c
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => simpa [cauchy] using h 0
      | succ n =>
        have low := cauchy_congr_to tail f g n (fun k hk => ih k (by omega))
        have eqn := h (n+1)
        simp only [cauchy, Int.one_mul, low] at eqn
        omega

/-- Characterize the geometric counts as the unique expansion of P / D. -/
def UniqueExpansion (b : Board) (t : Nat) (D P : List Int) : Prop :=
  ∀ f : Nat → Int, (∀ n, cauchy D f n = polyCoeff P n) ↔ f = fun n => tilingCount b n t

theorem SeriesIdentity.uniqueExpansion {b : Board} {t : Nat} {D P : List Int}
    (h : SeriesIdentity b t D P) (unit : polyCoeff D 0 = 1) : UniqueExpansion b t D P := by
  intro f
  constructor
  · intro hf
    exact cauchy_unit_injective D unit _ _ (fun n => (hf n).trans (h n).symm)
  · rintro rfl
    exact h

private theorem edge_linear {α} (es : List (α × Nat)) (f g : α → Nat → Int)
    (c : Int) (t : Nat) :
    c * edgeSum es f t + edgeSum es g t =
      edgeSum es (fun q u => c * f q u + g q u) t := by
  induction es with
  | nil => simp [edgeSum]
  | cons e rest ih =>
    obtain ⟨q,w⟩ := e
    by_cases hw : w ≤ t
    · simp only [edgeSum, if_pos hw, Int.mul_add]
      omega
    · simpa [edgeSum, hw] using ih

private theorem edge_zero_of {α} (es : List (α × Nat)) (f : α → Nat → Int)
    (t : Nat) (h : ∀ q u, u ≤ t → f q u = 0) : edgeSum es f t = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨q,w⟩ := e
    by_cases hw : w ≤ t <;> simp [edgeSum, hw, h, ih]

private theorem window_step (b : Board) (v : List Int) (s : State) (t k : Nat) :
    window v (fun n => ways b n s t) (k+1) =
      edgeSum (steps b s) (fun q u => window v (fun n => ways b n q u) k) t := by
  induction v generalizing k with
  | nil => exact (edge_zero_of _ _ _ (fun _ _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [window]
    rw [ih, ways]
    exact edge_linear _ _ _ _ _

private theorem persistent_zero (b : Board) (v : List Int) (start maxT : Nat)
    (base : ∀ s u, u ≤ maxT → window v (fun n => ways b n s u) start = 0) :
    ∀ j s u, u ≤ maxT → window v (fun n => ways b n s u) (start+j) = 0 := by
  intro j
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro s u hu
    rw [Nat.add_succ, window_step]
    exact edge_zero_of _ _ _ (fun q k hk => ih q k (Nat.le_trans hk hu))

theorem certify (b : Board) (t pivot : Nat) (D P : List Int)
    (hd : D.length ≤ pivot+1) (hp : P.length ≤ pivot)
    (low : ∀ i : Fin pivot,
      productCoeff D (fun k => ways b k .start t) i.val = polyCoeff P i.val)
    (tail : ∀ s (u : Fin (t+1)),
      window D.reverse (fun k => ways b k s u.val) (pivot+1-D.length) = 0) :
    SeriesIdentity b t D P := by
  intro n
  rw [← productCoeff_cauchy]
  simp only [count_eq_ways]
  by_cases hn : n < pivot
  · exact low ⟨n, hn⟩
  · have hdn : D.length ≤ n+1 := by omega
    have hpn : P.length ≤ n := by omega
    have hz := persistent_zero b D.reverse (pivot+1-D.length) t
      (fun s u hu => tail s ⟨u, by omega⟩) (n-pivot) .start t (Nat.le_refl t)
    have hoff : (pivot+1-D.length)+(n-pivot) = n+1-D.length := by omega
    rw [hoff] at hz
    simpa [productCoeff, List.take_of_length_le hdn, polyCoeff,
      List.getElem?_eq_none hpn] using hz

end StripProofs
