import StaggeredBars.Transfer
import StaggeredBars.Registry

namespace StaggeredBars

def coeff (p : List Int) (n : Nat) : Int := (p[n]?).getD 0

/-- Coefficient of z^n in the polynomial p times the integer series f. -/
def cauchy : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a :: _, f, 0 => a * f 0
  | a :: p, f, n+1 => a * f (n+1) + cauchy p f n

theorem cauchy_zero (p : List Int) (f : Nat → Int) : cauchy p f 0 = coeff p 0 * f 0 := by
  cases p <;> simp [cauchy, coeff]

/-- D F_s satisfies the transfer equations with forcing term D at each
terminal state, for every polynomial D, including negative coefficients. -/
theorem transfer_cauchy (p : List Int) (s : Node) (n : Nat) :
    cauchy p (fun i => ways i s) (n+1) = coeff p (n+1) * terminal s +
      mass (next s) (fun t => cauchy p (fun i => ways i t) n) := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [cauchy, coeff, mass_zero]
    | cons a p =>
      simp only [cauchy, cauchy_zero, ways, coeff, List.getElem?_cons_succ]
      have h := mass_linear (next s) a terminal (fun _ => 0)
      simp only [Int.add_zero, mass_zero] at h
      rw [h, Int.add_comm]
  | succ n ih =>
    cases p with
    | nil => simp [cauchy, coeff, mass_zero]
    | cons a p =>
      simp only [cauchy, coeff, List.getElem?_cons_succ]
      rw [ih p, mass_linear, ways]
      simp only [coeff]
      omega

def spaced : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: 0 :: 0 :: 0 :: spaced (b :: rest)

/-- Coefficients in ascending powers of z; x denotes z^4 in comments. -/
def denominator : List Int := spaced [1,-1,-3,-3,-1]
def numerator : List Int := spaced [1,2,2,0,-2,-1]

/-- Row witnesses for (1+x)^j, j = 0,1,2,3. -/
def binomialRow : Nat → List Int
  | 0 => [1]
  | 1 => spaced [1,1]
  | 2 => spaced [1,2,1]
  | _+3 => spaced [1,3,3,1]

def monomialShift (m : Nat) (p : List Int) := List.replicate m 0 ++ p

def rowPolynomial : Node → List Int
  | .origin => numerator
  | .aligned i => monomialShift (3-i.val) denominator
  | .vertical _ i => monomialShift (3-i.val) (binomialRow (3-i.val))
  | .staggered _ i g => monomialShift (3-i.val + (3-g.val)) (binomialRow (2-g.val))

private theorem row_length (s : Node) : (rowPolynomial s).length ≤ 21 := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

private theorem row_zero (s : Node) :
    coeff (rowPolynomial s) 0 = coeff denominator 0 * terminal s := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

private def RowStep (s : Node) (n : Nat) : Prop :=
  coeff (rowPolynomial s) (n+1) = coeff denominator (n+1) * terminal s +
    mass (next s) (fun t => coeff (rowPolynomial t) n)

private instance (s : Node) (n : Nat) : Decidable (RowStep s n) := by
  unfold RowStep; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem row_small (s : Node) : ∀ n : Fin 21, RowStep s n.val := by
  cases s with
  | origin => decide
  | aligned i => revert i; decide
  | vertical t i => revert t i; decide
  | staggered t i g => revert t i g; decide

theorem coefficient_outside (p : List Int) (n : Nat) (h : p.length ≤ n) : coeff p n = 0 := by
  simp [coeff, List.getElem?_eq_none h]

private theorem row_step (s : Node) (n : Nat) : RowStep s n := by
  by_cases h : n < 21
  · exact row_small s ⟨n,h⟩
  · have hz (q : Node) : coeff (rowPolynomial q) n = 0 :=
      coefficient_outside _ _ (by have := row_length q; omega)
    have hd : denominator.length = 17 := by decide
    unfold RowStep
    rw [coefficient_outside _ (n+1) (by have := row_length s; omega),
        coefficient_outside denominator (n+1) (by omega),
        mass_congr _ _ (fun _ => 0) hz, mass_zero]
    simp

theorem all_rows (s : Node) (n : Nat) :
    cauchy denominator (fun i => ways i s) n = coeff (rowPolynomial s) n := by
  induction n generalizing s with
  | zero => rw [cauchy_zero, ways, row_zero]
  | succ n ih =>
    rw [transfer_cauchy, mass_congr _ _ _ ih]
    exact (row_step s n).symm

/-- D T = N for all coefficients of the series of actual tatami drawings,
D = 1-x-3x²-3x³-x⁴ and N = (x-1)D+2, with x=z^4. -/
theorem mathar16 (n : Nat) : cauchy denominator count n = coeff numerator n := by
  rw [show count = fun j => ways j .origin from funext count_eq]
  exact all_rows .origin n

private theorem cauchy_congr_prefix (p : List Int) (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → f i = g i) : cauchy p f n = cauchy p g n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    cases n with
    | zero => simp [cauchy, h 0 (Nat.le_refl _)]
    | succ n =>
      simp only [cauchy, h (n+1) (Nat.le_refl _), ih n (fun i hi => h i (by omega))]

/-- A unit constant coefficient determines a unique quotient in Z[[z]]. -/
theorem unique_quotient (tail : List Int) (f g : Nat → Int)
    (eqn : ∀ n, cauchy (1 :: tail) f n = cauchy (1 :: tail) g n) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [cauchy] using eqn 0
    | succ n =>
      have he := eqn (n+1)
      have low := cauchy_congr_prefix tail f g n (fun i hi => ih i (by omega))
      simp only [cauchy, Int.one_mul, low] at he
      omega

theorem mathar16_unique (f : Nat → Int) :
    (∀ n, cauchy denominator f n = coeff numerator n) ↔ f = count := by
  constructor
  · intro h
    apply unique_quotient denominator.tail
    exact fun n => (h n).trans (mathar16 n).symm
  · rintro rfl; exact mathar16

/-- Constant and shifted coefficients of the right hand side after clearing
the denominator in the published expression -1 + z^4 + 2/D. -/
def printedRHS (n : Nat) : Int :=
  (if n = 0 then 2 else 0) - coeff denominator n +
    (if 4 ≤ n then coeff denominator (n-4) else 0)

theorem numerator_as_printed (n : Nat) : coeff numerator n = printedRHS n := by
  by_cases h : n < 21
  · exact (by decide : ∀ i : Fin 21, coeff numerator i.val = printedRHS i.val) ⟨n,h⟩
  · have hp : numerator.length = 21 := by decide
    have hd : denominator.length = 17 := by decide
    simp [printedRHS, coefficient_outside numerator n (by omega),
      coefficient_outside denominator n (by omega),
      coefficient_outside denominator (n-4) (by omega), show n ≠ 0 by omega]

/-- The unique formal series in equation (40) counts exactly the legal grids
in the arbitrary-slice specification, at every nonnegative board width. -/
theorem equation40 (f : Nat → Int) :
    (∀ n, cauchy denominator f n = printedRHS n) ↔
    f = (fun n => ((rawDrawings n).length : Int)) := by
  simp only [← numerator_as_printed, raw_count]
  exact mathar16_unique f

end StaggeredBars
