import Std

namespace StaggeredBars.Bi

abbrev Series := Nat → Nat → Int
def zero : Series := fun _ _ => 0
def unit : Series := fun n t => if n = 0 ∧ t = 0 then 1 else 0
def addS (f g : Series) : Series := fun n t => f n t + g n t
def scale (a : Int) (f : Series) : Series := fun n t => a * f n t
def shift (w j : Nat) (f : Series) : Series := fun n t =>
  if w ≤ n ∧ j ≤ t then f (n-w) (t-j) else 0

theorem shift_add (w j : Nat) (f g : Series) :
    shift w j (addS f g) = addS (shift w j f) (shift w j g) := by
  funext n t; by_cases h : w ≤ n ∧ j ≤ t <;> simp [shift, addS, h]

theorem shift_scale (w j : Nat) (a : Int) (f : Series) :
    shift w j (scale a f) = scale a (shift w j f) := by
  funext n t; by_cases h : w ≤ n ∧ j ≤ t <;> simp [shift, scale, h]

theorem shift_zero (w j : Nat) : shift w j zero = zero := by
  funext n t; simp [shift, zero]

theorem shift_twice (w j v k : Nat) (f : Series) :
    shift w j (shift v k f) = shift (w+v) (j+k) f := by
  funext n t
  by_cases h : w+v ≤ n ∧ j+k ≤ t
  · have h1 : w ≤ n ∧ j ≤ t := by omega
    have h2 : v ≤ n-w ∧ k ≤ t-j := by omega
    simp only [shift, if_pos h, if_pos h1, if_pos h2, Nat.sub_sub]
  · by_cases h1 : w ≤ n ∧ j ≤ t
    · have h2 : ¬ (v ≤ n-w ∧ k ≤ t-j) := by omega
      simp [shift,h,h1,h2]
    · simp [shift,h,h1]

structure Term where
  width : Nat
  joints : Nat
  factor : Int
  deriving DecidableEq, Repr

abbrev Poly := List Term

/-- Evaluate a finite linear combination of functions of the two exponents. -/
def lin : Poly → (Nat → Nat → Int) → Int
  | [], _ => 0
  | a::p, f => a.factor * f a.width a.joints + lin p f

private def insertTerm (a : Term) : Poly → Poly
  | [] => [a]
  | b::p =>
    if a.width = b.width ∧ a.joints = b.joints then
      ⟨b.width,b.joints,a.factor+b.factor⟩ :: p
    else if a.width < b.width ∨ (a.width = b.width ∧ a.joints < b.joints) then
      a::b::p
    else b :: insertTerm a p

private def collect : Poly → Poly
  | [] => []
  | a::p => insertTerm a (collect p)

def norm (p : Poly) := (collect p).filter fun a => a.factor != 0

private theorem lin_insert (a : Term) (p : Poly) (f : Nat → Nat → Int) :
    lin (insertTerm a p) f = a.factor * f a.width a.joints + lin p f := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    unfold insertTerm
    split
    next h => simp only [lin, h.1, h.2, Int.add_mul]; omega
    next => split <;> simp only [lin, ih] <;> omega

private theorem lin_filter (p : Poly) (f : Nat → Nat → Int) :
    lin (p.filter fun a => a.factor != 0) f = lin p f := by
  induction p with
  | nil => rfl
  | cons a p ih => by_cases h : a.factor = 0 <;> simp [h, lin, ih]

theorem lin_norm (p : Poly) (f : Nat → Nat → Int) : lin (norm p) f = lin p f := by
  rw [norm, lin_filter]
  induction p with
  | nil => rfl
  | cons a p ih => rw [collect, lin_insert, ih, lin]

def add (p q : Poly) := norm (p ++ q)
def neg (p : Poly) := p.map fun a => {a with factor := -a.factor}
def sub (p q : Poly) := add p (neg q)
def term (w j : Nat) (a : Int := 1) : Poly := [⟨w,j,a⟩]
def move (w j : Nat) (p : Poly) := p.map fun a => {a with width := w+a.width, joints := j+a.joints}
def mul (p q : Poly) := norm (p.flatMap fun a => q.map fun b =>
  ⟨a.width+b.width, a.joints+b.joints, a.factor*b.factor⟩)
def pow (p : Poly) : Nat → Poly
  | 0 => term 0 0
  | n+1 => mul p (pow p n)

def act (p : Poly) (f : Series) : Series := fun n t => lin p (fun w j => shift w j f n t)
def value (p : Poly) : Series := act p unit

theorem lin_append (p q : Poly) (f : Nat → Nat → Int) :
    lin (p++q) f = lin p f + lin q f := by
  induction p with
  | nil => simp [lin]
  | cons a p ih => simp only [List.cons_append, lin, ih]; omega

theorem act_nil (f : Series) : act [] f = zero := rfl
theorem act_cons (a : Term) (p : Poly) (f : Series) :
    act (a::p) f = addS (scale a.factor (shift a.width a.joints f)) (act p f) := rfl

theorem act_poly_add (p q : Poly) (f : Series) : act (add p q) f = addS (act p f) (act q f) := by
  funext n t; simp [act,add,addS,lin_norm,lin_append]

theorem act_series_add (p : Poly) (f g : Series) : act p (addS f g) = addS (act p f) (act p g) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [act_cons,shift_add,ih,act_cons,act_cons]
    funext n t; simp only [addS,scale,Int.mul_add]; omega

theorem act_scale (p : Poly) (v : Int) (f : Series) : act p (scale v f) = scale v (act p f) := by
  induction p with
  | nil => funext n t; simp [act,lin,scale]
  | cons a p ih =>
    rw [act_cons,shift_scale,ih,act_cons]
    funext n t; simp only [addS,scale,Int.mul_add,Int.mul_left_comm]

theorem act_shift (p : Poly) (w j : Nat) (f : Series) : act p (shift w j f) = shift w j (act p f) := by
  induction p with
  | nil => exact (shift_zero w j).symm
  | cons a p ih =>
    rw [act_cons,act_cons,shift_add,shift_scale,shift_twice,shift_twice,ih,
        Nat.add_comm w a.width, Nat.add_comm j a.joints]

theorem act_move (w j : Nat) (p : Poly) (f : Series) : act (move w j p) f = shift w j (act p f) := by
  induction p with
  | nil => exact (shift_zero w j).symm
  | cons a p ih =>
    simp only [move, List.map_cons, act_cons] at *
    rw [ih,shift_add,shift_scale,shift_twice]

theorem act_zero (p : Poly) : act p zero = zero := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [act_cons,shift_zero,ih]
    funext n t; simp [addS,scale,zero]

private theorem lin_pair (a : Term) (q : Poly) (f : Series) (n t : Nat) :
    lin (q.map fun b => (⟨a.width+b.width,a.joints+b.joints,a.factor*b.factor⟩ : Term))
      (fun w j => shift w j f n t) =
      a.factor * shift a.width a.joints (act q f) n t := by
  induction q with
  | nil => simp [act_nil,shift_zero,zero,lin]
  | cons b q ih =>
    simp only [List.map_cons,lin,ih,act_cons,shift_add,shift_scale,shift_twice,addS,scale]
    simp [Int.mul_add,Int.mul_assoc]

/-- Multiplication of the stored polynomials is ordinary bivariate Cauchy multiplication. -/
theorem act_mul (p q : Poly) (f : Series) : act (mul p q) f = act p (act q f) := by
  funext n t
  simp only [act,mul,lin_norm]
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.flatMap_cons,lin_append,lin,ih,lin_pair]

end StaggeredBars.Bi
