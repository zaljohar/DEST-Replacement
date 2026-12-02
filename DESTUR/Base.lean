module

public import DESTUR.Syntax

@[expose] public section

namespace DESTUR
open Form
universe u
variable {D : Type u}

def ext (r : Rel D) (a : D) : Cls D := fun x => r x a

def Extensional (r : Rel D) : Prop := Function.Injective (ext r)

def Uniform (r s : Rel D) (a : D) : Prop := ext r a = ext s a

def UniformSet (r s : Rel D) (a : D) : Prop :=
  Uniform r s a ∧ ∀ x, r x a → Uniform r s x

def Sub (r : Rel D) (a b : D) : Prop := ∀ x, r x a → r x b

def Trans (r : Rel D) (a : D) : Prop := ∀ x y, r x y → r y a → r x a

def Zero (r : Rel D) (z : D) : Prop := ∀ x, ¬ r x z

def Succ (r : Rel D) (a b : D) : Prop := ∀ x, r x b ↔ x = a ∨ r x a

def Ind (r : Rel D) (z a : D) : Prop :=
  r z a ∧ ∀ x, r x a → ∃ y, Succ r x y ∧ r y a

def Nat1 (r : Rel D) (z x : D) : Prop := ∀ a, Ind r z a → r x a

def Induction (r s : Rel D) : Prop :=
  ∀ z, Zero r z → ∀ P : Cls D, DefFull r s P →
    P z → (∀ x y, Nat1 r z x → Succ r x y → P x → P y) →
    ∀ x, Nat1 r z x → P x

def Comprehension (r s : Rel D) : Prop :=
  ∀ C : Cls D, Def1 r (fun _ => True) C → ∃ a, ext s a = C

def Uniformity (r s : Rel D) : Prop :=
  ∀ C : Cls D, Def1 r (Uniform r s) C →
    ∀ a, ext s a = C → ¬ C a → Uniform r s a

def UR (r s : Rel D) : Prop :=
  ∀ a, UniformSet r s a → ∀ R : Rel D, DefBinary r s R →
    (∀ x, r x a → ∃ y, R x y ∧ ∀ z, R x z → z = y) →
    (∀ x y, r x a → R x y → Uniform r s y) →
    ∃ b, UniformSet r s b ∧ ∀ y, r y b ↔ ∃ x, r x a ∧ R x y

structure Model (r s : Rel D) : Prop where
  ext1 : Extensional r
  ext2 : Extensional s
  comp : Comprehension r s
  unif : Uniformity r s
  ind : Induction r s
  replacement : UR r s

theorem eq_cls {C E : Cls D} (h : ∀ x, C x ↔ E x) : C = E := by
  funext x
  exact propext (h x)

theorem pure_mono {U V : Cls D} {n} (p : Form D n)
    (h : ∀ x, U x → V x) : p.pure U → p.pure V := by
  have ht : ∀ {m} (t : Term D m), t.ok U → t.ok V := by
    intro m t
    cases t with
    | inl i => exact fun _ => trivial
    | inr a => exact h a
  induction p with
  | eq a b => exact fun hp => ⟨ht a hp.1, ht b hp.2⟩
  | m1 a b => exact fun hp => ⟨ht a hp.1, ht b hp.2⟩
  | m2 a b => exact id
  | neg p ih => exact ih
  | conj p q ihp ihq => exact fun hp => ⟨ihp hp.1, ihq hp.2⟩
  | disj p q ihp ihq => exact fun hp => ⟨ihp hp.1, ihq hp.2⟩
  | imp p q ihp ihq => exact fun hp => ⟨ihp hp.1, ihq hp.2⟩
  | all p ih => exact ih
  | ex p ih => exact ih
  | subst p σ ih => exact fun hp => ⟨ih hp.1, fun i => ht (σ i) (hp.2 i)⟩

theorem def1_mono {r : Rel D} {U V C : Cls D}
    (h : ∀ x, U x → V x) (d : Def1 r U C) : Def1 r V C := by
  obtain ⟨p, hp, he⟩ := d
  exact ⟨p, pure_mono p h hp, he⟩

/-- Key DEST lemma: a class of uniform objects, defined in the first
language with uniform parameters, has a uniform first-extension representative.
The self-member case is handled explicitly, not ruled out by Foundation. -/
theorem uniform_collection {r s : Rel D} (M : Model r s) {C : Cls D}
    (d : Def1 r (Uniform r s) C) (hc : ∀ x, C x → Uniform r s x) :
    ∃ a, UniformSet r s a ∧ ext r a = C := by
  obtain ⟨a, ha⟩ := M.comp C (def1_mono (fun _ _ => trivial) d)
  have hu : Uniform r s a := by
    by_cases h : C a
    · exact hc a h
    · exact M.unif C d a ha h
  have h1 : ext r a = C := hu.trans ha
  refine ⟨a, ⟨hu, ?_⟩, h1⟩
  intro x hx
  apply hc x
  change ext r a x at hx
  rwa [h1] at hx

end DESTUR
