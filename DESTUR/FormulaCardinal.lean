module

public import DESTUR.Base
public import Mathlib.Data.W.Cardinal

open Cardinal

namespace DESTUR.Form
universe u
variable {D : Type u} {U : Cls D}

private abbrev Label (A : Type u) := Nat × List (Nat ⊕ A) × Nat
private abbrev Tree (A : Type u) := WType (fun t : Label A => ULift.{u} (Fin t.2.2))

private def label {A : Type u} : Tree A → Label A
  | .mk t _ => t

private def atom {A : Type u} (tag : Nat) (xs : List (Nat ⊕ A)) : Tree A :=
  .mk (tag, xs, 0) (fun i => Fin.elim0 i.down)

private def unaryNode {A : Type u} (tag : Nat) (xs : List (Nat ⊕ A)) (a : Tree A) : Tree A :=
  .mk (tag, xs, 1) (fun _ => a)

private def binaryNode {A : Type u} (tag : Nat) (a b : Tree A) : Tree A :=
  .mk (tag, [], 2) (fun i => Fin.cases a (fun _ => b) i.down)

private def termCode {n : Nat} (t : Term D n) (ht : t.ok U) : Nat ⊕ Subtype U :=
  match t with
  | .inl i => .inl i.val
  | .inr a => .inr ⟨a, ht⟩

private theorem termCodeEq {n : Nat} {a b : Term D n} {ha : a.ok U} {hb : b.ok U}
    (h : termCode a ha = termCode b hb) : a = b := by
  cases a <;> cases b <;> simp_all [termCode, Fin.ext_iff, Subtype.ext_iff]

private def code {n : Nat} (p : Form D n) (hp : p.pure U) : Tree (Subtype U) :=
  match p with
  | .eq a b => atom 0 [termCode a hp.1, termCode b hp.2]
  | .m1 a b => atom 1 [termCode a hp.1, termCode b hp.2]
  | .m2 _ _ => False.elim hp
  | .neg p => unaryNode 2 [] (code p hp)
  | .conj p q => binaryNode 3 (code p hp.1) (code q hp.2)
  | .disj p q => binaryNode 4 (code p hp.1) (code q hp.2)
  | .imp p q => binaryNode 5 (code p hp.1) (code q hp.2)
  | .all p => unaryNode 6 [] (code p hp)
  | .ex p => unaryNode 7 [] (code p hp)
  | .subst p σ => unaryNode 8 (List.ofFn fun i => termCode (σ i) (hp.2 i)) (code p hp.1)

private theorem unaryNodeEq {A : Type u} {tag : Nat} {xs ys : List (Nat ⊕ A)}
    {a b : Tree A} (h : unaryNode tag xs a = unaryNode tag ys b) :
    xs = ys ∧ a = b := by
  have hxs : xs = ys := congrArg (fun t => (label t).2.1) h
  subst ys
  have hc := WType.mk.inj h
  exact ⟨rfl, congrFun (eq_of_heq hc.2) (ULift.up 0)⟩

private theorem binaryNodeEq {A : Type u} {tag : Nat} {a b c d : Tree A}
    (h : binaryNode tag a b = binaryNode tag c d) : a = c ∧ b = d := by
  have hc := eq_of_heq (WType.mk.inj h).2
  exact ⟨congrFun hc (ULift.up 0), congrFun hc (ULift.up 1)⟩

private theorem codeRootTag {n : Nat} (p : Form D n) (hp : p.pure U) :
    (label (code p hp)).1 =
      match p with
      | .eq .. => 0 | .m1 .. => 1 | .m2 .. => 9 | .neg .. => 2
      | .conj .. => 3 | .disj .. => 4 | .imp .. => 5 | .all .. => 6
      | .ex .. => 7 | .subst .. => 8 := by
  cases p <;> first | rfl | exact False.elim hp

private theorem codeEq {n : Nat} (p : Form D n) {hp : p.pure U}
    (q : Form D n) {hq : q.pure U} (h : code p hp = code q hq) : p = q := by
  have tagEq {m : Nat} {a b : Form D m} {ha : a.pure U} {hb : b.pure U}
      (h : code a ha = code b hb) :=
    congrArg (fun t => (label t).1) h
  induction p with
  | m2 _ _ => exact False.elim hp
  | eq a b | m1 a b =>
    have htag := tagEq h
    rw [codeRootTag, codeRootTag] at htag
    cases q <;> simp at htag
    have ht := congrArg (fun t => (label t).2.1) h
    simp only [code, atom, label, List.cons.injEq, and_true] at ht
    rw [termCodeEq ht.1, termCodeEq ht.2]
  | neg p ih | all p ih | ex p ih =>
    have htag := tagEq h
    rw [codeRootTag, codeRootTag] at htag
    cases q <;> simp at htag
    exact congrArg _ (ih _ (unaryNodeEq h).2)
  | conj a b iha ihb | disj a b iha ihb | imp a b iha ihb =>
    have htag := tagEq h
    rw [codeRootTag, codeRootTag] at htag
    cases q <;> simp at htag
    obtain ⟨hl, hr⟩ := binaryNodeEq h
    rw [iha _ hl, ihb _ hr]
  | subst p σ ih =>
    have htag := tagEq h
    rw [codeRootTag, codeRootTag] at htag
    cases q <;> simp at htag
    rename_i m m' q τ
    obtain ⟨hargs, hchild⟩ := unaryNodeEq h
    have hm : m = m' := by simpa only [List.length_ofFn] using congrArg List.length hargs
    subst m'
    have hσ : σ = τ := by
      funext i
      apply termCodeEq
      have hget := congrArg (fun l => l[i.val]?) hargs
      simpa [List.getElem?_ofFn, i.isLt] using hget
    rw [hσ, ih _ hchild]

public theorem mk_pure_le (U : Cls D) (n : Nat) :
    #{p : Form D n // p.pure U} ≤ max ℵ₀ #(Subtype U) := by
  have hc := Cardinal.mk_le_of_injective
    (f := fun p : {p : Form D n // p.pure U} => code p.val p.property)
    (fun p q h => Subtype.ext (codeEq p.val q.val h))
  refine hc.trans ((WType.cardinalMk_le_max_aleph0_of_finite (β := fun t : Label (Subtype U) => ULift.{u} (Fin t.2.2))).trans ?_)
  have hs : #(Nat ⊕ Subtype U) ≤ max ℵ₀ #(Subtype U) := by
    simp only [Cardinal.mk_sum, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    rw [Cardinal.add_eq_max le_rfl]
  have hList := (Cardinal.mk_list_le_max (Nat ⊕ Subtype U)).trans
    (max_le (le_max_left _ _) hs)
  rw [max_le_iff]
  refine ⟨?_, le_max_left _ _⟩
  simp only [Label, Cardinal.mk_prod, Cardinal.lift_uzero,
    Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hω : ℵ₀ ≤ max ℵ₀ #(Subtype U) := le_max_left _ _
  exact (mul_le_mul' hω (mul_le_mul' hList hω)).trans (by
    rw [Cardinal.mul_eq_max hω hω, max_self, Cardinal.mul_eq_max hω hω, max_self])

end DESTUR.Form
