module

public import DESTUR

@[expose] public section

namespace DESTUR.Construction
open Form

universe u v
variable {D : Type u} {I : Type v} {r : Rel D} {U : Cls D}

/-- Rank facts sufficient for the model construction. The intended instance is
the rank hierarchy above two reflecting inaccessible ranks. -/
structure ReflectingRanks (r : Rel D) (U : Cls D) (I : Type v) where
  lt : I → I → Prop
  wf : WellFounded lt
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i
  rank : D → I
  memberRank : ∀ {x a}, r x a → lt (rank x) (rank a)
  extensional : Extensional r
  coreDownward : ∀ {a b}, U b → ¬ lt (rank b) (rank a) → U a
  rankOfBounded : ∀ {a i}, (∀ y, r y a → lt (rank y) i) → ¬ lt i (rank a)
  outsideAbove : ∀ i, ∃ a : Outside U, lt i (rank a.val)
  realizeBounded : ∀ C : Cls D, (∃ i, ∀ x, C x → lt (rank x) i) →
    ∃ a, ext r a = C
  reflectWitness : ∀ C : Cls D, Def1 r U C → (∃ a, C a) → ∃ a, U a ∧ C a
  classIndex : Classes r U → I
  indexInjective : Function.Injective classIndex
  predecessorBound : ∀ C
    (f : (E : Classes r U) → lt (classIndex E) (classIndex C) → Outside U),
    ∃ i, ∀ E h, lt (rank (f E h).val) i
  coreRangeBound : ∀ a, U a → ∀ f : {x : D // r x a} → {y : D // U y},
    ∃ b, U b ∧ ∀ x, lt (rank (f x).val) (rank b)
  natElement : Nat → D
  natZero : Zero r (natElement 0)
  natSucc : ∀ n, Succ r (natElement n) (natElement (n + 1))
  omega : D
  omegaMem : ∀ x, r x omega ↔ ∃ n, x = natElement n

namespace ReflectingRanks
variable (H : ReflectingRanks r U I)

theorem irrefl (i : I) : ¬ H.lt i i := H.wf.induction (C := fun j => ¬ H.lt j j) i (fun a ih h => ih a h h)

theorem coreInitial {a b : D} (hb : U b) (h : H.lt (H.rank a) (H.rank b)) : U a :=
  H.coreDownward hb (fun h' => H.irrefl _ (H.trans h h'))

theorem upperOfTwo (i j : I) :
    ∃ k, (∀ {l}, H.lt k l → H.lt i l) ∧ (∀ {l}, H.lt k l → H.lt j l) := by
  classical
  by_cases he : i = j
  · subst j
    exact ⟨i, fun h => h, fun h => h⟩
  · rcases H.total he with h | h
    · exact ⟨j, H.trans h, fun h => h⟩
    · exact ⟨i, fun h => h, H.trans h⟩

/-- Representability is itself a first-language predicate with the original
parameters. The substitution sends the free argument to the quantified member. -/
theorem representativeDef {C : Cls D} (hd : Def1 r U C) :
    Def1 r U (fun a => ext r a = C) := by
  obtain ⟨p, hp, he⟩ := hd
  let q : Form D 1 :=
    .all (F.iffF (.m1 (.inl 0) (.inl 1)) (p.at1 (.inl 0)))
  refine ⟨q, ⟨⟨⟨trivial, trivial⟩, hp, fun _ => trivial⟩,
    ⟨hp, fun _ => trivial⟩, trivial, trivial⟩, ?_⟩
  intro a
  change ext r a = C ↔ ∀ x, (F.iffF (.m1 (.inl 0) (.inl 1))
    (p.at1 (.inl 0))).eval r r (Fin.destCons x (one a))
  simp only [F.eval_iffF, eval_at1]
  change ext r a = C ↔ ∀ x, r x a ↔ p.unary r r x
  constructor
  · intro ha x
    exact (Iff.of_eq (congrFun ha x)).trans (he x)
  · intro ha
    exact eq_cls (fun x => (ha x).trans (he x).symm)

theorem coreClassAbove (C : Classes r U) (hd : Def1 r U C.val) (i : I) :
    ∃ a : Outside U, C.val a.val ∧ H.lt i (H.rank a.val) := by
  classical
  obtain ⟨b, hb⟩ := H.outsideAbove i
  obtain ⟨c, hc⟩ := H.outsideAbove (H.rank b.val)
  apply Classical.byContradiction
  intro hn
  have hbound : ∀ x, C.val x → H.lt (H.rank x) (H.rank c.val) := by
    intro x hx
    apply Classical.byContradiction
    intro h
    have hbx : H.lt (H.rank b.val) (H.rank x) := by
      by_cases he : H.rank x = H.rank c.val
      · exact he.symm ▸ hc
      · exact H.trans hc ((H.total he).resolve_left h)
    have hout : ¬ U x := fun hux => b.property (H.coreInitial hux hbx)
    exact hn ⟨⟨x, hout⟩, hx, H.trans hb hbx⟩
  have hrep := H.realizeBounded C.val ⟨H.rank c.val, hbound⟩
  exact C.property.2 (H.reflectWitness _ (representativeDef hd) hrep)


theorem classAbove (C : Classes r U) (i : I) :
    ∃ a : Outside U, (Def1 r U C.val → C.val a.val) ∧ H.lt i (H.rank a.val) := by
  classical
  by_cases hd : Def1 r U C.val
  · obtain ⟨a, ha, hia⟩ := H.coreClassAbove C hd i
    exact ⟨a, fun _ => ha, hia⟩
  · obtain ⟨a, hia⟩ := H.outsideAbove i
    exact ⟨a, fun h => False.elim (hd h), hia⟩

theorem fresh (C : Classes r U)
    (f : (E : Classes r U) → H.lt (H.classIndex E) (H.classIndex C) → Outside U) :
    ∃ a : Outside U, Good r U C a ∧ ∀ E h, a ≠ f E h := by
  classical
  obtain ⟨i, hi⟩ := H.predecessorBound C f
  have hf : ∀ a : Outside U, H.lt i (H.rank a.val) → ∀ E h, a ≠ f E h := by
    intro a ha E h he
    apply H.irrefl i
    exact H.trans (he ▸ ha) (hi E h)
  by_cases hr : ∃ b, ext r b = C.val
  · obtain ⟨b, hb⟩ := hr
    obtain ⟨j, hij, hbj⟩ := H.upperOfTwo i (H.rank b)
    obtain ⟨a, ha, hja⟩ := H.classAbove C j
    refine ⟨a, ⟨ha, ?_⟩, hf a (hij hja)⟩
    intro h
    have hab : a.val = b := H.extensional (h.trans hb.symm)
    exact H.irrefl (H.rank b) (hab ▸ hbj hja)
  · obtain ⟨a, ha, hia⟩ := H.classAbove C i
    exact ⟨a, ⟨ha, fun h => hr ⟨a.val, h⟩⟩, hf a hia⟩

include H
theorem complementNotExt (a b : D) : ext r b ≠ (fun x => x ≠ a) := by
  intro h
  obtain ⟨i, ha, hb⟩ := H.upperOfTwo (H.rank a) (H.rank b)
  obtain ⟨c, hc⟩ := H.outsideAbove i
  have hca : c.val ≠ a := fun he => H.irrefl (H.rank a) (he ▸ ha hc)
  have hcb : r c.val b := Eq.mpr (congrFun h c.val) hca
  exact H.irrefl (H.rank b) (H.trans (hb hc) (H.memberRank hcb))

theorem complementNotCoreDef (a : D) (ha : ¬ U a) :
    ¬ Def1 r U (fun x => x ≠ a) := by
  classical
  rintro ⟨p, hp, he⟩
  have hd : Def1 r U (fun x => x = a) := by
    refine ⟨.neg p, hp, fun x => ?_⟩
    change x = a ↔ ¬ p.unary r r x
    rw [← he x]
    exact ⟨fun h hn => hn h, Classical.byContradiction⟩
  obtain ⟨b, hb, hba⟩ := H.reflectWitness _ hd ⟨a, rfl⟩
  exact ha (hba ▸ hb)

theorem ranges (a : D) (ha : U a) (f : {x : D // r x a} → {y : D // U y}) :
    ∃ b, U b ∧ ∀ y, r y b ↔ ∃ x, (f x).val = y := by
  obtain ⟨c, hc, hbound⟩ := H.coreRangeBound a ha f
  let C : Cls D := fun y => ∃ x, (f x).val = y
  obtain ⟨b, hb⟩ := H.realizeBounded C ⟨H.rank c, by
    rintro y ⟨x, rfl⟩
    exact hbound x⟩
  have he : ∀ y, r y b ↔ C y := fun y => Iff.of_eq (congrFun hb y)
  exact ⟨b, H.coreDownward hc (H.rankOfBounded (fun y hy => by
    obtain ⟨x, rfl⟩ := (he y).mp hy
    exact hbound x)), he⟩

theorem standardInd (z : D) (hz : Zero r z) (P : Cls D) (h0 : P z)
    (hs : ∀ x y, Nat1 r z x → Succ r x y → P x → P y) :
    ∀ x, Nat1 r z x → P x := by
  have hz' : z = H.natElement 0 := H.extensional (eq_cls (fun x =>
    ⟨fun h => False.elim (hz x h), fun h => False.elim (H.natZero x h)⟩))
  subst z
  have hnat (n : Nat) : Nat1 r (H.natElement 0) (H.natElement n) := by
    intro a ha
    induction n with
    | zero => exact ha.1
    | succ n ih =>
      obtain ⟨y, hy, hya⟩ := ha.2 _ ih
      have he : y = H.natElement (n + 1) := H.extensional
        (eq_cls (fun x => (hy x).trans (H.natSucc n x).symm))
      exact he ▸ hya
  have homega : Ind r (H.natElement 0) H.omega := by
    refine ⟨(H.omegaMem _).2 ⟨0, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨n, rfl⟩ := (H.omegaMem x).1 hx
    exact ⟨_, H.natSucc n, (H.omegaMem _).2 ⟨n + 1, rfl⟩⟩
  intro x hx
  obtain ⟨n, rfl⟩ := (H.omegaMem x).1 (hx H.omega homega)
  clear hx
  induction n with
  | zero => exact h0
  | succ n ih => exact hs _ _ (hnat n) (H.natSucc n) ih

def toRankData : RankData r U where
  extensional := H.extensional
  closed := fun _ _ ha hx => H.coreInitial ha (H.memberRank hx)
  order := fun a b => H.lt (H.classIndex a) (H.classIndex b)
  wf := InvImage.wf _ H.wf
  total := fun _ _ h => H.total (fun he => h (H.indexInjective he))
  fresh := H.fresh
  complementNotExt := H.complementNotExt
  complementNotCoreDef := H.complementNotCoreDef
  ranges := H.ranges
  standardInd := H.standardInd

theorem endpoint_from_reflecting_ranks :
    ∃ s : Rel D, Model r s ∧ ZFOn r s (WFH r s) :=
  conditional_endpoint H.toRankData

end ReflectingRanks
end DESTUR.Construction

#print axioms DESTUR.Construction.ReflectingRanks.endpoint_from_reflecting_ranks
