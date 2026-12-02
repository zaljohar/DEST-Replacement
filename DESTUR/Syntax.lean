module

public import Lean

@[expose] public section
namespace Fin
def destCons (x : α) (e : Fin n → α) (i : Fin (n+1)) : α := if h : i.val = 0 then x else e ⟨i.val-1, by omega⟩
@[simp] theorem destCons_zero (x : α) (e : Fin n → α) : destCons x e 0 = x := rfl
@[simp] theorem destCons_one (x : α) (e : Fin (n+1) → α) : destCons x e 1 = e 0 := rfl
end Fin

/-! Finite first-order syntax with parameters. A parameter is a constant naming
an element of the carrier; formulas contain only finitely many occurrences.
`subst` is a finite simultaneous term substitution, not a comprehension rule. -/
namespace DESTUR
universe u
abbrev Rel (D : Type u) := D → D → Prop
abbrev Cls (D : Type u) := D → Prop
abbrev Env (D : Type u) (n : Nat) := Fin n → D
abbrev Term (D : Type u) (n : Nat) := Fin n ⊕ D

def Term.val {D : Type u} {n : Nat} (e : Env D n) : Term D n → D
  | .inl i => e i
  | .inr a => a

def Term.ok {D : Type u} {n : Nat} (U : Cls D) : Term D n → Prop
  | .inl _ => True
  | .inr a => U a

inductive Form (D : Type u) : Nat → Type u where
  | eq {n} : Term D n → Term D n → Form D n
  | m1 {n} : Term D n → Term D n → Form D n
  | m2 {n} : Term D n → Term D n → Form D n
  | neg {n} : Form D n → Form D n
  | conj {n} : Form D n → Form D n → Form D n
  | disj {n} : Form D n → Form D n → Form D n
  | imp {n} : Form D n → Form D n → Form D n
  | all {n} : Form D (n+1) → Form D n
  | ex {n} : Form D (n+1) → Form D n
  | subst {n m} : Form D m → (Fin m → Term D n) → Form D n

namespace Form
variable {D : Type u}

def eval (r s : Rel D) : {n : Nat} → Form D n → Env D n → Prop
  | _, .eq a b, e => a.val e = b.val e
  | _, .m1 a b, e => r (a.val e) (b.val e)
  | _, .m2 a b, e => s (a.val e) (b.val e)
  | _, .neg p, e => ¬ eval r s p e
  | _, .conj p q, e => eval r s p e ∧ eval r s q e
  | _, .disj p q, e => eval r s p e ∨ eval r s q e
  | _, .imp p q, e => eval r s p e → eval r s q e
  | _, .all p, e => ∀ x, eval r s p (Fin.destCons x e)
  | _, .ex p, e => ∃ x, eval r s p (Fin.destCons x e)
  | _, .subst p σ, e => eval r s p (fun i => (σ i).val e)

def pure (U : Cls D) : {n : Nat} → Form D n → Prop
  | _, .eq a b => a.ok U ∧ b.ok U
  | _, .m1 a b => a.ok U ∧ b.ok U
  | _, .m2 _ _ => False
  | _, .neg p => pure U p
  | _, .conj p q => pure U p ∧ pure U q
  | _, .disj p q => pure U p ∧ pure U q
  | _, .imp p q => pure U p ∧ pure U q
  | _, .all p => pure U p
  | _, .ex p => pure U p
  | _, .subst p σ => pure U p ∧ ∀ i, (σ i).ok U

/-- The second relation is irrelevant to pure formulas. -/
theorem eval_irrelevant (r s t : Rel D) (U : Cls D) {n : Nat}
    (p : Form D n) (h : p.pure U) (e : Env D n) :
    p.eval r s e ↔ p.eval r t e := by
  induction p with
  | eq a b => rfl
  | m1 a b => rfl
  | m2 a b => exact False.elim h
  | neg p ih => exact not_congr (ih h e)
  | conj p q ihp ihq => exact and_congr (ihp h.1 e) (ihq h.2 e)
  | disj p q ihp ihq => exact or_congr (ihp h.1 e) (ihq h.2 e)
  | imp p q ihp ihq => exact imp_congr (ihp h.1 e) (ihq h.2 e)
  | all p ih => exact forall_congr' (fun x => ih h (Fin.destCons x e))
  | ex p ih => exact exists_congr (fun x => ih h (Fin.destCons x e))
  | subst p σ ih => exact ih h.1 _

/-- Unary and binary environments. -/
def one (x : D) : Env D 1 := fun _ => x
def two (x y : D) : Env D 2 := Fin.destCons x (one y)

def unary (r s : Rel D) (p : Form D 1) (x : D) := p.eval r s (one x)
def binary (r s : Rel D) (p : Form D 2) (x y : D) := p.eval r s (two x y)

/-- Class definability in the first membership language. -/
def Def1 (r : Rel D) (U : Cls D) (C : Cls D) : Prop :=
  ∃ p : Form D 1, p.pure U ∧ ∀ x, C x ↔ p.unary r r x

def DefFull (r s : Rel D) (C : Cls D) : Prop :=
  ∃ p : Form D 1, ∀ x, C x ↔ p.unary r s x

def DefBinary (r s : Rel D) (R : Rel D) : Prop :=
  ∃ p : Form D 2, ∀ x y, R x y ↔ p.binary r s x y

/-- Formula abbreviation: instantiate a unary formula at a term. -/
def at1 {n : Nat} (p : Form D 1) (t : Term D n) : Form D n :=
  .subst p (fun _ => t)
/-- Formula abbreviation: instantiate a binary formula at two terms. -/
def at2 {n : Nat} (p : Form D 2) (t s : Term D n) : Form D n :=
  .subst p (Fin.destCons t (fun _ => s))

@[simp] theorem eval_at1 (r s : Rel D) {n : Nat} (p : Form D 1)
    (t : Term D n) (e : Env D n) :
    (p.at1 t).eval r s e = p.unary r s (t.val e) := rfl

@[simp] theorem eval_at2 (r s : Rel D) {n : Nat} (p : Form D 2)
    (t v : Term D n) (e : Env D n) :
    (p.at2 t v).eval r s e ↔ p.binary r s (t.val e) (v.val e) := by
  change p.eval r s (fun i => ((Fin.destCons t (fun _ => v)) i).val e) ↔
    p.eval r s (two (t.val e) (v.val e))
  have h : (fun i : Fin 2 => ((Fin.destCons t (fun _ => v)) i).val e) =
      two (t.val e) (v.val e) := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with hi | hi <;> subst i <;> rfl
  rw [h]

end Form
end DESTUR
