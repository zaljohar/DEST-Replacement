module

public import DESTUR.RankBridge

@[expose] public section

namespace DESTUR.Construction
open Form

universe u v
variable {D : Type u} {I : Type v}

/-- Closed unbounded predicates on the ordinals below the ambient cutoff.
Closure is tested at nonzero limit points below that cutoff. -/
def RankClub (lt : I → I → Prop) (C : I → Prop) : Prop :=
  (∀ i, ∃ j, lt i j ∧ C j) ∧
  (∀ k, (∃ i, lt i k) → (∀ i, lt i k → ∃ j, lt i j ∧ lt j k ∧ C j) → C k)

/-- Properties of the rank hierarchy below an ambient Mahlo cutoff.
The club argument below uses stationarity directly. -/
structure MahloHierarchy (r : Rel D) (I : Type v) where
  lt : I → I → Prop
  wf : WellFounded lt
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i
  above : ∀ i, ∃ j, lt i j
  omegaLimit : ∀ f : Nat → I, (∀ n, lt (f n) (f (n + 1))) →
    ∃ k, (∀ n, lt (f n) k) ∧ ∀ i, lt i k → ∃ n, lt i (f n)
  inaccessible : I → Prop
  stationary : ∀ C, RankClub lt C → ∃ k, inaccessible k ∧ C k
  inaccessibleNonzero : ∀ {k}, inaccessible k → ∃ i, lt i k
  inaccessibleLimit : ∀ {k i}, inaccessible k → lt i k → ∃ j, lt i j ∧ lt j k
  rank : D → I
  rankRealized : ∀ i, ∃ x, rank x = i
  memberRank : ∀ {x a}, r x a → lt (rank x) (rank a)
  extensional : Extensional r
  rankOfBounded : ∀ {a i}, (∀ y, r y a → lt (rank y) i) → ¬ lt i (rank a)
  realizeBounded : ∀ C : Cls D, (∃ i, ∀ x, C x → lt (rank x) i) →
    ∃ a, ext r a = C
  witnessBound : ∀ i, ∃ j, ∀ p : Form D 1,
    p.pure (fun x => lt (rank x) i) → (∃ x, p.unary r r x) →
    ∃ x, lt (rank x) j ∧ p.unary r r x
  classIndex : {C : Cls D // Def1 r (fun _ => True) C} → I
  indexInjective : Function.Injective classIndex
  initialRankBound : ∀ i (f : {j : I // lt j i} → I), ∃ j, ∀ x, lt (f x) j
  inaccessibleRangeBound : ∀ {k a}, inaccessible k → lt (rank a) k →
    ∀ f : {x : D // r x a} → {y : D // lt (rank y) k},
      ∃ j, lt j k ∧ ∀ x, lt (rank (f x).val) j
  natElement : Nat → D
  natZero : Zero r (natElement 0)
  natSucc : ∀ n, Succ r (natElement n) (natElement (n + 1))
  omega : D
  omegaMem : ∀ x, r x omega ↔ ∃ n, x = natElement n

namespace MahloHierarchy
variable {r : Rel D} (H : MahloHierarchy r I)

abbrev below (k : I) : Cls D := fun x => H.lt (H.rank x) k

theorem irrefl (i : I) : ¬ H.lt i i :=
  H.wf.induction (C := fun j => ¬ H.lt j j) i (fun a ih h => ih a h h)

theorem directedBelow (k : I) (i j : {i : I // H.lt i k}) :
    ∃ m : {i : I // H.lt i k},
      (∀ x, H.below i.val x → H.below m.val x) ∧
      (∀ x, H.below j.val x → H.below m.val x) := by
  classical
  by_cases e : i.val = j.val
  · exact ⟨j, fun x hx => e ▸ hx, fun _ h => h⟩
  · rcases H.total e with h | h
    · exact ⟨j, fun _ hx => H.trans hx h, fun _ hx => hx⟩
    · exact ⟨i, fun _ hx => hx, fun _ hx => H.trans hx h⟩

/-- Any self-map on the ambient rank order has a club of closure points. -/
theorem closureClub (b : I → I) :
    RankClub H.lt (fun k => ∀ i, H.lt i k → H.lt (b i) k) := by
  -- Bound the whole initial segment, since the map need not be monotone.
  classical
  have advance (i : I) : ∃ j, H.lt i j ∧ ∀ x, H.lt x i → H.lt (b x) j := by
    obtain ⟨k, hk⟩ := H.initialRankBound i (fun x => b x.val)
    have common : ∃ j, H.lt i j ∧ H.lt k j := by
      by_cases e : i = k
      · obtain ⟨j, hj⟩ := H.above i
        exact ⟨j, hj, e ▸ hj⟩
      · rcases H.total e with h | h
        · obtain ⟨j, hj⟩ := H.above k
          exact ⟨j, H.trans h hj, hj⟩
        · obtain ⟨j, hj⟩ := H.above i
          exact ⟨j, hj, H.trans h hj⟩
    obtain ⟨j, hij, hkj⟩ := common
    exact ⟨j, hij, fun x hx => H.trans (hk ⟨x, hx⟩) hkj⟩
  let step (i : I) := Classical.choose (advance i)
  have stepSpec (i : I) := Classical.choose_spec (advance i)
  constructor
  · intro i
    let f : Nat → I := Nat.rec i (fun _ x => step x)
    obtain ⟨k, hk, hcof⟩ := H.omegaLimit f (fun n => (stepSpec (f n)).1)
    refine ⟨k, hk 0, ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := hcof x hx
    exact H.trans ((stepSpec (f n)).2 x hn) (hk (n + 1))
  · intro k _ hlim i hi
    obtain ⟨j, hij, hjk, hj⟩ := hlim i hi
    exact H.trans (hj i hij) hjk

/-- A formula whose finitely many parameters are below an inaccessible cutoff
already has all of its parameters below one earlier stage. -/
theorem pureEarlier {k : I} (hk : H.inaccessible k) {n : Nat} (p : Form D n)
    (hp : p.pure (H.below k)) :
    ∃ i : {i : I // H.lt i k}, p.pure (H.below i.val) := by
  let J := {i : I // H.lt i k}
  have nonempty : Nonempty J := by
    obtain ⟨i, hi⟩ := H.inaccessibleNonzero hk
    exact ⟨⟨i, hi⟩⟩
  have terms {m} (t : Term D m) (ht : t.ok (H.below k)) :
      ∃ i : J, t.ok (H.below i.val) := by
    cases t with
    | inl j => obtain ⟨i⟩ := nonempty; exact ⟨i, trivial⟩
    | inr x =>
      obtain ⟨i, hxi, hik⟩ := H.inaccessibleLimit hk ht
      exact ⟨⟨i, hik⟩, hxi⟩
  have termMono {m} (t : Term D m) (i j : J)
      (h : ∀ x, H.below i.val x → H.below j.val x) :
      t.ok (H.below i.val) → t.ok (H.below j.val) := by
    cases t with
    | inl _ => exact id
    | inr x => exact h x
  have both (P Q : J → Prop) (hm : ∀ i j, (∀ x, H.below i.val x → H.below j.val x) →
      (P i → P j) ∧ (Q i → Q j)) (hP : ∃ i, P i) (hQ : ∃ j, Q j) :
      ∃ i, P i ∧ Q i := by
    obtain ⟨i, hi⟩ := hP
    obtain ⟨j, hj⟩ := hQ
    obtain ⟨m, him, hjm⟩ := H.directedBelow k i j
    exact ⟨m, (hm i m him).1 hi, (hm j m hjm).2 hj⟩
  have finiteTerms {m n} (σ : Fin m → Term D n)
      (hσ : ∀ i, (σ i).ok (H.below k)) : ∃ j : J, ∀ i, (σ i).ok (H.below j.val) := by
    induction m with
    | zero =>
      obtain ⟨j⟩ := nonempty
      exact ⟨j, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨j, h0, hs⟩ := both
        (fun j => (σ 0).ok (H.below j.val))
        (fun j => ∀ i : Fin m, (σ i.succ).ok (H.below j.val))
        (fun i j h => ⟨termMono _ i j h, fun hs t => termMono _ i j h (hs t)⟩)
        (terms _ (hσ 0)) (ih _ (fun i => hσ i.succ))
      exact ⟨j, fun i => Fin.cases h0 hs i⟩
  induction p with
  | eq a b | m1 a b =>
    exact both _ _ (fun i j h => ⟨termMono a i j h, termMono b i j h⟩)
      (terms a hp.1) (terms b hp.2)
  | m2 _ _ => exact False.elim hp
  | neg _ ih | all _ ih | ex _ ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq =>
    exact both _ _ (fun _ _ h => ⟨pure_mono p h, pure_mono q h⟩) (ihp hp.1) (ihq hp.2)
  | subst p σ ih =>
    exact both _ _ (fun i j h => ⟨pure_mono p h, fun hs t => termMono _ i j h (hs t)⟩)
      (ih hp.1) (finiteTerms σ hp.2)

theorem reflectingCutoff :
    ∃ k, H.inaccessible k ∧
      ∀ C : Cls D, Def1 r (H.below k) C → (∃ a, C a) → ∃ a, H.below k a ∧ C a := by
  classical
  let b (i : I) := Classical.choose (H.witnessBound i)
  obtain ⟨k, hk, hclosed⟩ := H.stationary _ (H.closureClub b)
  refine ⟨k, hk, ?_⟩
  intro C hd hex
  obtain ⟨p, hp, he⟩ := hd
  obtain ⟨i, hi⟩ := H.pureEarlier hk p hp
  have hsat : ∃ x, p.unary r r x := hex.imp (fun x hx => (he x).mp hx)
  have hw := Classical.choose_spec (H.witnessBound i.val) p hi hsat
  obtain ⟨x, hx, hp⟩ := hw
  exact ⟨x, H.trans hx (hclosed i.val i.property), (he x).mpr hp⟩


def cutoffClassIndex (k : I) (C : Classes r (H.below k)) : I :=
  H.classIndex ⟨C.val, C.property.1⟩

theorem cutoffClassIndexInjective (k : I) :
    Function.Injective (cutoffClassIndex H k) := by
  intro C E he
  exact Subtype.ext (congrArg (fun X : {C : Cls D // Def1 r (fun _ => True) C} => X.val)
    (H.indexInjective he))

theorem cutoffPredecessorBound (k : I) (C : Classes r (H.below k))
    (f : (E : Classes r (H.below k)) →
      H.lt (cutoffClassIndex H k E) (cutoffClassIndex H k C) → Outside (H.below k)) :
    ∃ i, ∀ E h, H.lt (H.rank (f E h).val) i := by
  classical
  let index := cutoffClassIndex H k
  have transfer {E : Classes r (H.below k)} {j : I} (h : index E = j)
      (hj : H.lt j (index C)) : H.lt (index E) (index C) := by
    change H.lt (index E) (index C)
    rw [h]
    exact hj
  let g (j : {i : I // H.lt i (index C)}) : I :=
    if he : ∃ E, index E = j.val then
      H.rank (f (Classical.choose he) (transfer (Classical.choose_spec he) j.property)).val
    else j.val
  obtain ⟨i, hi⟩ := H.initialRankBound (index C) g
  refine ⟨i, fun E he => ?_⟩
  have hex : ∃ F, index F = index E := ⟨E, rfl⟩
  have hg := hi ⟨index E, he⟩
  change H.lt (if h : ∃ F, index F = index E then
    H.rank (f (Classical.choose h) (transfer (Classical.choose_spec h) he)).val
    else index E) i at hg
  rw [dite_eq_left hex] at hg
  have heq : Classical.choose hex = E := cutoffClassIndexInjective H k (Classical.choose_spec hex)
  have agree (F : Classes r (H.below k)) (hf : H.lt (index F) (index C))
      (h : F = E) : f F hf = f E he := by
    subst F
    rfl
  rw [agree _ _ heq] at hg
  exact hg

def toReflectingRanks {k : I} (hk : H.inaccessible k)
    (hreflect : ∀ C : Cls D, Def1 r (H.below k) C →
      (∃ a, C a) → ∃ a, H.below k a ∧ C a) :
    ReflectingRanks r (H.below k) I where
  lt := H.lt
  wf := H.wf
  trans := H.trans
  total := H.total
  rank := H.rank
  memberRank := H.memberRank
  extensional := H.extensional
  coreDownward := by
    intro a b hb h
    by_cases he : H.rank a = H.rank b
    · exact show H.lt (H.rank a) k by rw [he]; exact hb
    · exact H.trans ((H.total he).resolve_right h) hb
  rankOfBounded := H.rankOfBounded
  outsideAbove := by
    intro i
    have h : ∃ j, H.lt i j ∧ ¬ H.lt j k := by
      classical
      by_cases hi : H.lt i k
      · exact ⟨k, hi, H.irrefl _⟩
      · obtain ⟨j, hij⟩ := H.above i
        exact ⟨j, hij, fun hjk => hi (H.trans hij hjk)⟩
    obtain ⟨j, hij, hjk⟩ := h
    obtain ⟨a, ha⟩ := H.rankRealized j
    have haOut : ¬ H.below k a := by
      change ¬ H.lt (H.rank a) k
      rwa [ha]
    exact ⟨⟨a, haOut⟩, ha.symm ▸ hij⟩
  realizeBounded := H.realizeBounded
  reflectWitness := hreflect
  classIndex := cutoffClassIndex H k
  indexInjective := cutoffClassIndexInjective H k
  predecessorBound := cutoffPredecessorBound H k
  coreRangeBound := by
    intro a ha f
    obtain ⟨j, hjk, hj⟩ := H.inaccessibleRangeBound hk ha f
    obtain ⟨b, hb⟩ := H.rankRealized j
    have hbCore : H.below k b := by
      change H.lt (H.rank b) k
      rwa [hb]
    exact ⟨b, hbCore, fun x => hb.symm ▸ hj x⟩
  natElement := H.natElement
  natZero := H.natZero
  natSucc := H.natSucc
  omega := H.omega
  omegaMem := H.omegaMem

/-- Stationarity selects the reflecting inaccessible cutoff and the
resulting rank data supplies the DEST + UR model. -/
theorem endpoint_from_mahlo_hierarchy :
    ∃ k, H.inaccessible k ∧ ∃ s : Rel D,
      Model r s ∧ (∀ a, Uniform r s a ↔ H.below k a) ∧ ZFOn r s (WFH r s) := by
  obtain ⟨k, hk, hr⟩ := H.reflectingCutoff
  let R := (H.toReflectingRanks hk hr).toRankData
  let M := construct_model R
  exact ⟨k, hk, second R, M, uniform_iff R, wfh_ZF M⟩

end MahloHierarchy
end DESTUR.Construction

#print axioms DESTUR.Construction.MahloHierarchy.endpoint_from_mahlo_hierarchy
