module

public import DESTUR.ReferenceLogic
public import DESTUR.ConcreteMahlo

@[expose] public section

namespace DESTURAudit
open DESTURReference DESTUR
universe u

section Semantics
variable {X : Type u} (m1 m2 : X → X → Prop)

@[simp] theorem uniformF_correct {n : ℕ} (i : Fin n) (v : Fin n → X) :
    (uniformF i).eval m1 m2 v ↔ ∀ y, m1 y (v i) ↔ m2 y (v i) := by
  simp [uniformF, Formula.eval]

@[simp] theorem allUniform_correct {n : ℕ} (v : Fin n → X) :
    (allUniform n).eval m1 m2 v ↔ ∀ i : Fin n, ∀ y, m1 y (v i) ↔ m2 y (v i) := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; simp [allUniform]
  | succ n ih =>
    simp only [allUniform, eval_conj, uniformF_correct, eval_rename, ih]
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h.1
      · exact h.2 j
    · intro h; exact ⟨h 0, fun i => h i.succ⟩

@[simp] theorem extension_correct {n : ℕ} (p : Formula (n+1)) (x : X) (v : Fin n → X) :
    (extensionF p).eval m1 m2 (push x v) ↔
      ∀ y : X, m2 y x ↔ p.eval m1 m2 (push y v) := by
  simp only [extensionF, Formula.eval, eval_iffF, eval_atVar, push_zero, push_succ]

/-- S2: the literal capture-avoiding self test equals non-self-membership
    under the comprehension condition. This is a theorem, not a convention. -/
theorem self_test_correct {n : ℕ} (p : Formula (n+1)) (x : X) (v : Fin n → X)
    (h : ∀ y : X, m2 y x ↔ p.eval m1 m2 (push y v)) :
    (¬ p.eval m1 m2 (push x v)) ↔ ¬ m2 x x := not_congr (h x).symm

@[simp] theorem zero_correct {n : ℕ} (i : Fin n) (v : Fin n → X) :
    (zeroF i).eval m1 m2 v ↔ ∀ a, ¬ m1 a (v i) := by
  simp [zeroF, Formula.eval]
@[simp] theorem succ_correct {n : ℕ} (i j : Fin n) (v : Fin n → X) :
    (succF i j).eval m1 m2 v ↔ ∀ a, m1 a (v j) ↔ a = v i ∨ m1 a (v i) := by
  simp [succF, Formula.eval]
@[simp] theorem inductive_correct {n : ℕ} (i j : Fin n) (v : Fin n → X) :
    (inductiveF i j).eval m1 m2 v ↔ m1 (v i) (v j) ∧
      ∀ a, m1 a (v j) → ∃ b, m1 b (v j) ∧ (∀ c, m1 c b ↔ c = a ∨ m1 c a) := by
  simp only [inductiveF, eval_conj, Formula.eval, eval_ex, succ_correct, push_zero, push_succ]
/-- Explicit correspondence of the closed comprehension sentence with its
    intended universally closed scheme. -/
theorem comprehension_correct {n : ℕ} (p : Formula (n+1)) :
    (comprehension p).eval m1 m2 Fin.elim0 ↔
      ∀ v : Fin n → X, ∃ a : X, ∀ y : X, m2 y a ↔ p.eval m1 m2 (push y v) := by
  simp only [comprehension, eval_close, eval_ex, extension_correct]

theorem uniformity_correct {n : ℕ} (p : Formula (n+1)) :
    (uniformity p).eval m1 m2 Fin.elim0 ↔
      ∀ v : Fin n → X, (∀ i : Fin n, ∀ y, m1 y (v i) ↔ m2 y (v i)) →
      ∀ a : X, (∀ y, m2 y a ↔ p.eval m1 m2 (push y v)) →
      ¬ p.eval m1 m2 (push a v) → ∀ y, m1 y a ↔ m2 y a := by
  simp only [uniformity, eval_close, Formula.eval, allUniform_correct,
    extension_correct, eval_neg, uniformF_correct, push_zero]

theorem first_extensionality_correct :
    (extensionality false).eval m1 m2 Fin.elim0 ↔
      ∀ a b : X, (∀ y, m1 y a ↔ m1 y b) → a = b := by
  simp [extensionality, Formula.eval]; constructor <;> intro h a b he <;> exact h b a he

theorem second_extensionality_correct :
    (extensionality true).eval m1 m2 Fin.elim0 ↔
      ∀ a b : X, (∀ y, m2 y a ↔ m2 y b) → a = b := by
  simp [extensionality, Formula.eval]; constructor <;> intro h a b he <;> exact h b a he


end Semantics

variable {X : Type u} (r s : Rel X)

@[simp] theorem implementationPush {n} (x : X) (v : Fin n → X) :
    Fin.destCons x v = push x v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [push_succ]
    change (if h : j.val + 1 = 0 then x else v ⟨j.val + 1 - 1, _⟩) = v j
    simp

def compile : {n : Nat} → Formula n → Form X n
  | _, .bot => .ex (.neg (.eq (.inl 0) (.inl 0)))
  | _, .eq i j => .eq (.inl i) (.inl j)
  | _, .mem1 i j => .m1 (.inl i) (.inl j)
  | _, .mem2 i j => .m2 (.inl i) (.inl j)
  | _, .imp p q => .imp (compile p) (compile q)
  | _, .all p => .all (compile p)

theorem compile_correct {n} (p : Formula n) (v : Fin n → X) :
    (compile p).eval r s v ↔ p.eval r s v := by
  induction p with
  | bot => simp [compile, Form.eval, Formula.eval, Term.val]
  | eq _ _ | mem1 _ _ | mem2 _ _ => rfl
  | imp p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | all p ih =>
    simp only [compile, Form.eval, Formula.eval, implementationPush]
    exact forall_congr' (fun x => ih (push x v))

theorem compile_pure {n} (p : Formula n) (U : Cls X) (h : p.firstOnly) :
    (compile p).pure U := by
  induction p with
  | bot => exact ⟨trivial, trivial⟩
  | eq _ _ | mem1 _ _ => exact ⟨trivial, trivial⟩
  | mem2 _ _ => exact False.elim h
  | imp p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | all p ih => exact ih h

theorem first_language {n} (p : Formula n) (h : p.firstOnly) (v : Fin n → X) :
    p.eval r s v ↔ p.eval r r v :=
  (compile_correct r s p v).symm.trans
    ((Form.eval_irrelevant r s r (fun _ => True) _ (compile_pure p _ h) v).trans
      (compile_correct r r p v))

def bindOne {n} (p : Formula (n+1)) (v : Fin n → X) : Form X 1 :=
  .subst (compile p) (Fin.cases (.inl 0) (fun i => .inr (v i)))

def bindTwo {n} (p : Formula (n+2)) (v : Fin n → X) : Form X 2 :=
  .subst (compile p) (Fin.cases (.inl 0) (Fin.cases (.inl 1) (fun i => .inr (v i))))

theorem unary_coverage {n} (p : Formula (n+1)) (v : Fin n → X) (x : X) :
    (bindOne p v).unary r s x ↔ p.eval r s (push x v) := by
  unfold bindOne Form.unary
  rw [Form.eval]
  have e : (fun i => (Fin.cases (motive := fun _ => Term X 1) (.inl 0) (fun i => .inr (v i)) i).val (Form.one x)) =
      push x v := by
    funext i
    exact Fin.cases (by simp [Term.val, Form.one])
      (fun j => by simp [Term.val]) i
  rw [e]
  exact compile_correct r s p _

theorem binary_coverage {n} (p : Formula (n+2)) (v : Fin n → X) (x y : X) :
    (bindTwo p v).binary r s x y ↔ p.eval r s (push x (push y v)) := by
  unfold bindTwo Form.binary
  rw [Form.eval]
  have e : (fun i => (Fin.cases (motive := fun _ => Term X 2) (.inl 0) (Fin.cases (.inl 1) (fun i => .inr (v i))) i).val
      (Form.two x y)) = push x (push y v) := by
    funext i
    exact Fin.cases (by simp [Term.val, Form.two])
      (fun j => Fin.cases (by
        change (Fin.cases (motive := fun _ => Term X 2) (.inl 0)
          (Fin.cases (.inl 1) (fun i => .inr (v i))) ((0 : Fin (n+1)).succ)).val
            (Form.two x y) = push x (push y v) ((0 : Fin (n+1)).succ)
        simp only [Fin.cases_succ, Fin.cases_zero, Term.val, Form.two, implementationPush, push_succ, push_zero]
        rfl)
        (fun k => by simp [Term.val]) j) i
  rw [e]
  exact compile_correct r s p _

theorem bindOne_pure {n} (p : Formula (n+1)) (v : Fin n → X) (U : Cls X)
    (hp : p.firstOnly) (hv : ∀ i, U (v i)) : (bindOne p v).pure U := by
  refine ⟨compile_pure p U hp, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Term.ok]
  · simpa [Term.ok] using hv j


@[simp] theorem atPair_correct {n k} (p : Formula (n+2)) (x y : Fin k)
    (f : Fin n → Fin k) (v : Fin k → X) :
    (atPair p x y f).eval r s v ↔ p.eval r s (push (v x) (push (v y) (fun i => v (f i)))) := by
  change (atVar p x (Fin.cases y f)).eval r s v ↔ _
  rw [eval_atVar]
  have e : (fun j => v (Fin.cases y f j)) = push (v y) (fun i => v (f i)) := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  rw [e]

@[simp] theorem uniform_correct {n} (a : Fin n) (v : Fin n → X) :
    (uniformF a).eval r s v ↔ Uniform r s (v a) :=
  (uniformF_correct r s a v).trans ⟨eq_cls, fun h x => Iff.of_eq (congrFun h x)⟩

@[simp] theorem uniformSet_correct {n} (a : Fin n) (v : Fin n → X) :
    (uniformSetF a).eval r s v ↔ UniformSet r s (v a) := by
  simp only [uniformSetF, eval_conj, uniform_correct, Formula.eval, push_zero, push_succ, UniformSet]

@[simp] theorem nat_correct {n} (z x : Fin n) (v : Fin n → X) :
    (natF z x).eval r s v ↔ Nat1 r (v z) (v x) := by
  simp only [natF, Formula.eval, inductive_correct, push_zero, push_succ, Nat1, Ind, Succ]
  constructor <;> intro h a ha <;> apply h a <;> refine ⟨ha.1, fun y hy => ?_⟩
  · obtain ⟨b, hb, hs⟩ := ha.2 y hy
    exact ⟨b, hs, hb⟩
  · obtain ⟨b, hs, hb⟩ := ha.2 y hy
    exact ⟨b, hb, hs⟩

theorem naturalInduction_correct {n} (p : Formula (n+1)) :
    (naturalInduction p).eval r s Fin.elim0 ↔
      ∀ v : Fin n → X, ∀ z, Zero r z → p.eval r s (push z v) →
      (∀ x y, Nat1 r z x → Succ r x y →
        p.eval r s (push x v) → p.eval r s (push y v)) →
      ∀ x, Nat1 r z x → p.eval r s (push x v) := by
  simp only [naturalInduction, eval_close, Formula.eval, zero_correct, nat_correct,
    succ_correct, eval_atVar, push_zero, push_succ, DESTUR.Zero, Succ]
  constructor
  · intro h v z hz hp hs
    exact h v z hz hp (fun x hx y => hs x y hx)
  · intro h v z hz hp hs
    exact h v z hz hp (fun x y hx => hs x hx y)

theorem replacement_correct {n} (p : Formula (n+2)) :
    (replacement p).eval r s Fin.elim0 ↔ ∀ v : Fin n → X, ∀ a,
      UniformSet r s a →
      (∀ x, r x a → ∃ y, p.eval r s (push x (push y v)) ∧
        ∀ z, p.eval r s (push x (push z v)) → z = y) →
      (∀ x, r x a → ∀ y, p.eval r s (push x (push y v)) → Uniform r s y) →
      ∃ b, UniformSet r s b ∧ ∀ y, r y b ↔ ∃ x, r x a ∧ p.eval r s (push x (push y v)) := by
  simp only [replacement, eval_close, Formula.eval, uniformSet_correct, eval_ex, eval_conj,
    eval_iffF, atPair_correct, uniform_correct, push_zero, push_succ]

theorem satisfies_reference (M : Model r s) : Satisfies r s := by
  intro sentence ax
  cases ax with
  | ext1 => exact (first_extensionality_correct r s).mpr (fun _ _ h => M.ext1 (eq_cls h))
  | ext2 => exact (second_extensionality_correct r s).mpr (fun _ _ h => M.ext2 (eq_cls h))
  | comp p hp =>
    apply (comprehension_correct r s p).mpr
    intro v
    let C : Cls X := fun y => p.eval r s (push y v)
    have hd : Form.Def1 r (fun _ => True) C :=
      ⟨bindOne p v, bindOne_pure p v _ hp (fun _ => trivial),
       fun y => (first_language r s p hp _).trans (unary_coverage r r p v y).symm⟩
    obtain ⟨a, ha⟩ := M.comp C hd
    exact ⟨a, fun y => Iff.of_eq (congrFun ha y)⟩
  | unif p hp =>
    apply (uniformity_correct r s p).mpr
    intro v hv a ha hn
    let C : Cls X := fun y => p.eval r s (push y v)
    have hd : Form.Def1 r (Uniform r s) C :=
      ⟨bindOne p v, bindOne_pure p v _ hp (fun i => eq_cls (hv i)),
       fun y => (first_language r s p hp _).trans (unary_coverage r r p v y).symm⟩
    exact fun y => Iff.of_eq (congrFun (M.unif C hd a (eq_cls ha) hn) y)
  | natInd p =>
    apply (naturalInduction_correct r s p).mpr
    intro v z hz
    exact M.ind z hz _ ⟨bindOne p v, fun x => (unary_coverage r s p v x).symm⟩
  | ur p =>
    apply (replacement_correct r s p).mpr
    intro v a ha hfun hu
    exact M.replacement a ha _
      ⟨bindTwo p v, fun x y => (binary_coverage r s p v x y).symm⟩
      hfun (fun x y hx hy => hu x hx y hy)

open DESTUR.Construction.ConcreteMahlo in
theorem audited_model_from_mahlo {c : Cardinal.{u}} (hc : IsMahlo c) :
    ∃ s : Rel (Domain c), Nonempty (Domain c) ∧ Model (mem c) s ∧
      Satisfies (mem c) s ∧ ZFOn (mem c) s (WFH (mem c) s) := by
  obtain ⟨_, _, _, s, model, _, zf⟩ := model_from_mahlo hc
  obtain ⟨z, _, _⟩ := zf.empty
  exact ⟨s, ⟨z⟩, model, satisfies_reference _ _ model, zf⟩

open DESTUR.Construction.ConcreteMahlo in
theorem reference_consistent_from_mahlo {c : Cardinal.{u}} (hc : IsMahlo c) : Consistent := by
  obtain ⟨s, _, _, h, _⟩ := audited_model_from_mahlo hc
  exact consistent_of_model (mem c) s h

end DESTURAudit
