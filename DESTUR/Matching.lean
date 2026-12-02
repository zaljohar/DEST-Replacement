module

public import DESTUR.Base

@[expose] public section

namespace DESTUR
open Form
universe u v

/-! A relation-preserving Cantor–Schröder–Bernstein lemma. Ordinary CSB
would not suffice unless its resulting pairs preserve admissibility. -/
namespace Matching
variable {A : Type u} {B : Type v}

inductive Reach (f : A → B) (g : B → A) : A → Prop where
  | root (a : A) (h : ¬ ∃ b, g b = a) : Reach f g a
  | step (a : A) (h : Reach f g a) : Reach f g (g (f a))

theorem exists_preimage (f : A → B) (g : B → A) (a : A)
    (h : ¬ Reach f g a) : ∃ b, g b = a := by
  classical
  apply Classical.byContradiction
  intro hn
  exact h (.root a hn)

noncomputable def back (f : A → B) (g : B → A) (a : A)
    (h : ¬ Reach f g a) : B := Classical.choose (exists_preimage f g a h)

theorem back_eq (f : A → B) (g : B → A) (a : A)
    (h : ¬ Reach f g a) : g (back f g a h) = a :=
  Classical.choose_spec (exists_preimage f g a h)

noncomputable def combine (f : A → B) (g : B → A) (a : A) : B := by
  classical
  exact if h : Reach f g a then f a else back f g a h

theorem combine_reach (f : A → B) (g : B → A) {a : A} (h : Reach f g a) :
    combine f g a = f a := by
  classical
  simp [combine, h]

theorem combine_back (f : A → B) (g : B → A) {a : A} (h : ¬ Reach f g a) :
    g (combine f g a) = a := by
  classical
  simpa [combine, h] using back_eq f g a h

theorem combine_inj (f : A → B) (g : B → A) (hf : Function.Injective f) :
    Function.Injective (combine f g) := by
  classical
  intro a b he
  by_cases ha : Reach f g a <;> by_cases hb : Reach f g b
  · exact hf ((combine_reach f g ha).symm.trans (he.trans (combine_reach f g hb)))
  · have hh : g (f a) = b := by
      rw [← combine_reach f g ha, he, combine_back f g hb]
    exact False.elim (hb (hh ▸ Reach.step a ha))
  · have hh : g (f b) = a := by
      rw [← combine_reach f g hb, ← he, combine_back f g ha]
    exact False.elim (ha (hh ▸ Reach.step b hb))
  · exact (combine_back f g ha).symm.trans ((congrArg g he).trans (combine_back f g hb))

theorem reach_image (f : A → B) (g : B → A) (hg : Function.Injective g)
    (b : B) (h : Reach f g (g b)) : ∃ a, Reach f g a ∧ f a = b := by
  generalize he : g b = x at h
  cases h with
  | root a hn => exact False.elim (hn ⟨b, he⟩)
  | step a ha => exact ⟨a, ha, hg he.symm⟩

theorem combine_surj (f : A → B) (g : B → A) (hg : Function.Injective g) :
    Function.Surjective (combine f g) := by
  classical
  intro b
  by_cases h : Reach f g (g b)
  · obtain ⟨a, ha, hab⟩ := reach_image f g hg b h
    exact ⟨a, (combine_reach f g ha).trans hab⟩
  · exact ⟨g b, hg (combine_back f g h)⟩

theorem combine_good (f : A → B) (g : B → A) (G : A → B → Prop)
    (hf : ∀ a, G a (f a)) (hg : ∀ b, G (g b) b) (a : A) :
    G a (combine f g a) := by
  classical
  by_cases h : Reach f g a
  · rw [combine_reach f g h]
    exact hf a
  · have he := combine_back f g h
    have hGood := hg (combine f g a)
    rw [he] at hGood
    exact hGood

end Matching

namespace Construction
variable {D : Type u} (r : Rel D) (U : Cls D)

abbrev Outside := {a : D // ¬ U a}
abbrev Classes := {C : Cls D // Def1 r (fun _ => True) C ∧
  ¬ ∃ a, U a ∧ ext r a = C}

def Good (C : Classes r U) (a : Outside U) : Prop :=
  (Def1 r U C.val → C.val a.val) ∧ ext r a.val ≠ C.val

/-- Explicit rank-model interface. These assumptions concern only the FIRST
membership structure, not a postulated DEST model or a second extension map. -/
structure RankData where
  extensional : Extensional r
  closed : ∀ a x, U a → r x a → U x
  order : Classes r U → Classes r U → Prop
  wf : WellFounded order
  total : ∀ C E, C ≠ E → order C E ∨ order E C
  fresh : ∀ C (f : (E : Classes r U) → order E C → Outside U),
    ∃ a : Outside U, Good r U C a ∧ ∀ E h, a ≠ f E h
  complementNotExt : ∀ a b : D, ext r b ≠ (fun x => x ≠ a)
  complementNotCoreDef : ∀ a, ¬ U a → ¬ Def1 r U (fun x => x ≠ a)
  ranges : ∀ a, U a → ∀ f : {x : D // r x a} → {y : D // U y},
    ∃ b, U b ∧ ∀ y, r y b ↔ ∃ x, (f x).val = y
  standardInd : ∀ z, Zero r z → ∀ P : Cls D,
    P z → (∀ x y, Nat1 r z x → Succ r x y → P x → P y) →
    ∀ x, Nat1 r z x → P x

variable {r U}

noncomputable def step (H : RankData r U) (C : Classes r U)
    (f : (E : Classes r U) → H.order E C → Outside U) : Outside U :=
  Classical.choose (H.fresh C f)

noncomputable def forward (H : RankData r U) : Classes r U → Outside U :=
  H.wf.fix (C := fun _ => Outside U) (step H)

theorem forward_eq (H : RankData r U) (C : Classes r U) :
    forward H C = step H C (fun E _ => forward H E) := by
  unfold forward
  rw [WellFounded.fix_eq]

theorem forward_spec (H : RankData r U) (C : Classes r U) :
    Good r U C (forward H C) ∧ ∀ E, H.order E C → forward H C ≠ forward H E := by
  rw [forward_eq H C]
  exact Classical.choose_spec (H.fresh C (fun E _ => forward H E))

theorem forward_inj (H : RankData r U) : Function.Injective (forward H) := by
  intro C E he
  apply Classical.byContradiction
  intro hn
  rcases H.total C E hn with h | h
  · exact (forward_spec H E).2 C h he.symm
  · exact (forward_spec H C).2 E h he

theorem complement_def (a : D) : Def1 r (fun _ => True) (fun x => x ≠ a) := by
  refine ⟨.neg (.eq (.inl 0) (.inr a)), ?_, ?_⟩
  · exact ⟨trivial, trivial⟩
  · intro x
    rfl

/-- An explicit injection in the opposite direction. Non-core parameters
are allowed in comprehension; their complements cannot be core-definable. -/
def backward (H : RankData r U) (a : Outside U) : Classes r U :=
  ⟨fun x => x ≠ a.val, complement_def a.val, by
    rintro ⟨b, _, hb⟩
    exact H.complementNotExt a.val b hb⟩

theorem backward_inj (H : RankData r U) : Function.Injective (backward H) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun C : Classes r U => C.val a.val) h
  change (a.val ≠ a.val) = (a.val ≠ b.val) at he
  apply Classical.byContradiction
  intro hn
  exact (Eq.mp he.symm hn) rfl

theorem backward_good (H : RankData r U) (a : Outside U) :
    Good r U (backward H a) a :=
  ⟨fun h => False.elim (H.complementNotCoreDef a.val a.property h),
    H.complementNotExt a.val a.val⟩

noncomputable def assign (H : RankData r U) : Classes r U → Outside U :=
  Matching.combine (forward H) (backward H)

theorem assign_inj (H : RankData r U) : Function.Injective (assign H) :=
  Matching.combine_inj _ _ (forward_inj H)

theorem assign_surj (H : RankData r U) : Function.Surjective (assign H) :=
  Matching.combine_surj _ _ (backward_inj H)

theorem assign_good (H : RankData r U) (C : Classes r U) : Good r U C (assign H C) :=
  Matching.combine_good _ _ (Good r U) (fun E => (forward_spec H E).1) (backward_good H) C

noncomputable def inverse (H : RankData r U) (a : Outside U) : Classes r U :=
  Classical.choose (assign_surj H a)

theorem inverse_right (H : RankData r U) (a : Outside U) : assign H (inverse H a) = a :=
  Classical.choose_spec (assign_surj H a)

theorem inverse_left (H : RankData r U) (C : Classes r U) : inverse H (assign H C) = C :=
  assign_inj H (inverse_right H (assign H C))

noncomputable def secondExt (H : RankData r U) (a : D) : Cls D := by
  classical
  exact if ha : U a then ext r a else (inverse H ⟨a, ha⟩).val

noncomputable def second (H : RankData r U) : Rel D := fun x a => secondExt H a x

theorem second_core (H : RankData r U) {a : D} (ha : U a) :
    ext (second H) a = ext r a := by
  classical
  change secondExt H a = ext r a
  exact dite_eq_left ha

theorem second_out (H : RankData r U) (a : Outside U) :
    ext (second H) a.val = (inverse H a).val := by
  classical
  change secondExt H a.val = (inverse H a).val
  exact dite_eq_right a.property

theorem uniform_iff (H : RankData r U) (a : D) : Uniform r (second H) a ↔ U a := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hg := (assign_good H (inverse H ⟨a, hn⟩)).2
    rw [inverse_right] at hg
    exact hg (h.trans (second_out H ⟨a, hn⟩))
  · intro h
    exact (second_core H h).symm

theorem second_extensional (H : RankData r U) : Extensional (second H) := by
  classical
  intro a b he
  by_cases ha : U a <;> by_cases hb : U b
  · exact H.extensional ((second_core H ha).symm.trans (he.trans (second_core H hb)))
  · exact False.elim ((inverse H ⟨b,hb⟩).property.2
      ⟨a,ha,(second_core H ha).symm.trans (he.trans (second_out H ⟨b,hb⟩))⟩)
  · exact False.elim ((inverse H ⟨a,ha⟩).property.2
      ⟨b,hb,(second_core H hb).symm.trans (he.symm.trans (second_out H ⟨a,ha⟩))⟩)
  · have hc : inverse H ⟨a,ha⟩ = inverse H ⟨b,hb⟩ :=
      Subtype.ext ((second_out H ⟨a,ha⟩).symm.trans (he.trans (second_out H ⟨b,hb⟩)))
    exact congrArg Subtype.val ((inverse_right H ⟨a,ha⟩).symm.trans
      ((congrArg (assign H) hc).trans (inverse_right H ⟨b,hb⟩)))

theorem second_comprehension (H : RankData r U) : Comprehension r (second H) := by
  classical
  intro C hd
  by_cases hc : ∃ a, U a ∧ ext r a = C
  · obtain ⟨a, ha, he⟩ := hc
    exact ⟨a,(second_core H ha).trans he⟩
  · let E : Classes r U := ⟨C,hd,hc⟩
    refine ⟨(assign H E).val, ?_⟩
    rw [second_out H (assign H E), inverse_left]

theorem second_uniformity (H : RankData r U) : Uniformity r (second H) := by
  classical
  intro C hd a he hn
  apply (uniform_iff H a).2
  apply Classical.byContradiction
  intro ha
  have hd' := def1_mono (fun x hx => (uniform_iff H x).1 hx) hd
  have hc : (inverse H ⟨a,ha⟩).val = C := (second_out H ⟨a,ha⟩).symm.trans he
  have hg := (assign_good H (inverse H ⟨a,ha⟩)).1
  rw [inverse_right] at hg
  apply hn
  rw [← hc]
  apply hg
  rwa [hc]

theorem second_replacement (H : RankData r U) : UR r (second H) := by
  classical
  intro a ha R _ hfun hu
  have hau := (uniform_iff H a).1 ha.1
  let f : {x : D // r x a} → {y : D // U y} := fun x =>
    ⟨Classical.choose (hfun x.val x.property),
      (uniform_iff H _).1 (hu x.val _ x.property (Classical.choose_spec (hfun x.val x.property)).1)⟩
  obtain ⟨b,hb,hr⟩ := H.ranges a hau f
  refine ⟨b,⟨(uniform_iff H b).2 hb, fun x hx => (uniform_iff H x).2 (H.closed b x hb hx)⟩, ?_⟩
  intro y
  rw [hr]
  constructor
  · rintro ⟨x, hxy⟩
    refine ⟨x.val,x.property,?_⟩
    rw [← hxy]
    exact (Classical.choose_spec (hfun x.val x.property)).1
  · rintro ⟨x,hx,hxy⟩
    exact ⟨⟨x,hx⟩, ((Classical.choose_spec (hfun x hx)).2 y hxy).symm⟩

/-- Conditional upper endpoint: no second-extension assignment is assumed. -/
theorem construct_model (H : RankData r U) : Model r (second H) := by
  refine ⟨H.extensional, second_extensional H, second_comprehension H,
    second_uniformity H, ?_, second_replacement H⟩
  intro z hz P _ h0 hs
  exact H.standardInd z hz P h0 hs

end Construction
end DESTUR
