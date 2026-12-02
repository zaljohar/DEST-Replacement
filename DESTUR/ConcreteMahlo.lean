module

public import DESTUR.FormulaCardinal
public import DESTUR.MahloBridge
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

open Cardinal Ordinal Order
open scoped ZFSet

noncomputable section

namespace DESTUR.Construction.ConcreteMahlo
open Form

universe u

abbrev Domain (c : Cardinal.{u}) := ↥(V_ c.ord)
abbrev Index (c : Cardinal.{u}) := Set.Iio c.ord
abbrev mem (c : Cardinal.{u}) : Rel (Domain c) := fun a b => a.val ∈ b.val

/-- A strongly inaccessible cardinal with stationary strongly inaccessible
cardinals below it. The stationarity test uses the order on its initial ordinal. -/
structure IsMahlo (c : Cardinal.{u}) : Prop where
  inaccessible : c.IsInaccessible
  stationary : ∀ C : Index c → Prop, RankClub (· < ·) C →
    ∃ i, i.val = i.val.card.ord ∧ i.val.card.IsInaccessible ∧ C i

variable {c : Cardinal.{u}}

def rank (x : Domain c) : Index c :=
  ⟨x.val.rank, ZFSet.mem_vonNeumann.mp x.property⟩

theorem belowStageCard {c : Cardinal.{u}} (hc : c.IsInaccessible) {i : Ordinal.{u}}
    (hi : i < c.ord) : (V_ i).card < c := by
  rw [ZFSet.card_vonNeumann, ← hc.preBeth_ord]
  exact preBeth_lt_preBeth.mpr hi

theorem initialLimit (hc : c.IsInaccessible) {i : Ordinal.{u}} (hi : i < c.ord) :
    i + 1 < c.ord :=
  (Cardinal.isSuccLimit_ord hc.aleph0_lt.le).add_one_lt hi

theorem omegaBelow (hc : c.IsInaccessible) : Ordinal.omega0 < c.ord :=
  Cardinal.omega0_lt_ord.mpr hc.aleph0_lt

theorem rankBounds {d : Cardinal.{u}} (hd : d.IsInaccessible) {α : Type (u + 1)}
    (hs : #α < Cardinal.lift.{u + 1} d) (f : α → Ordinal.{u})
    (hf : ∀ x, f x < d.ord) :
    ∃ j < d.ord, ∀ x, f x < j := by
  have hsmall : Small.{u} α := by
    have h : #α ≤ #(Set.Iio d.ord) := by
      rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
      exact hs.le
    exact small_of_injective ((Cardinal.le_def _ _).mp h).some.injective
  refine ⟨⨆ x, f x + 1, ?_, fun x => (show f x < f x + 1 by rw [← Order.succ_eq_add_one]; exact lt_succ _).trans_le (Ordinal.le_iSup _ x)⟩
  apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ hf
  rw [← Ordinal.lift_cof, hd.isRegular.cof_ord]
  simpa only [← Cardinal.lift_umax.{u + 1, u}, Cardinal.lift_id] using hs

theorem memberRank {x a : Domain c} (h : mem c x a) : rank x < rank a :=
  ZFSet.rank_lt_of_mem h

theorem extensional : Extensional (mem c) := by
  intro a b h
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    have hxa : x ∈ V_ c.ord := (ZFSet.isTransitive_vonNeumann _).mem_trans hx a.property
    exact Eq.mp (congrFun h ⟨x, hxa⟩) hx
  · intro hx
    have hxb : x ∈ V_ c.ord := (ZFSet.isTransitive_vonNeumann _).mem_trans hx b.property
    exact Eq.mpr (congrFun h ⟨x, hxb⟩) hx

theorem realizeBounded (C : Cls (Domain c))
    (h : ∃ i : Index c, ∀ x, C x → rank x < i) :
    ∃ a, ext (mem c) a = C := by
  classical
  obtain ⟨i, hi⟩ := h
  let b := (V_ i.val).sep (fun x => ∃ a : Domain c, a.val = x ∧ C a)
  have hsub : b ⊆ V_ i.val := fun x hx => (ZFSet.mem_sep.mp hx).1
  refine ⟨⟨b, ZFSet.mem_vonNeumann.mpr
    ((ZFSet.subset_vonNeumann.mp hsub).trans_lt i.property)⟩, eq_cls ?_⟩
  intro x
  change x.val ∈ b ↔ C x
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, a, ha, hC⟩
    exact (Subtype.ext ha : a = x) ▸ hC
  · intro hx
    exact ⟨ZFSet.mem_vonNeumann.mpr (hi x hx), x, rfl, hx⟩

theorem rankOfBounded {a : Domain c} {i : Index c}
    (h : ∀ y, mem c y a → rank y < i) : ¬ i < rank a := by
  apply not_lt.mpr
  apply ZFSet.rank_le_iff.mpr
  intro y hy
  exact h ⟨y, (ZFSet.isTransitive_vonNeumann _).mem_trans hy a.property⟩ hy

theorem initialRankBound (hc : c.IsInaccessible) (i : Index c)
    (f : {j : Index c // j < i} → Index c) :
    ∃ j, ∀ x, f x < j := by
  have hc₁ : #{j : Index c // j < i} < Cardinal.lift.{u + 1} c := by
    have hi := Cardinal.mk_le_of_injective (f := fun j : {j : Index c // j < i} =>
      (⟨j.val.val, j.property⟩ : Set.Iio i.val)) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iio i.val => x.val) h)))
    exact hi.trans_lt (by rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt]; exact Cardinal.lt_ord.mp i.property)
  obtain ⟨j, hj, hf⟩ := rankBounds hc hc₁ (fun x => (f x).val) (fun x => (f x).property)
  exact ⟨⟨j, hj⟩, hf⟩

theorem inaccessibleRangeBound {k : Index c} {a : Domain c}
    (hk : k.val = k.val.card.ord) (hi : k.val.card.IsInaccessible) (ha : rank a < k)
    (f : {x : Domain c // mem c x a} → {y : Domain c // rank y < k}) :
    ∃ j : Index c, j < k ∧ ∀ x, rank (f x).val < j := by
  have hs : #{x : Domain c // mem c x a} < Cardinal.lift.{u + 1} k.val.card := by
    have hle := Cardinal.mk_le_of_injective (f := fun x : {x : Domain c // mem c x a} =>
      (⟨x.val.val, x.property⟩ : ↥a.val)) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : ↥a.val => x.val) h)))
    refine hle.trans_lt ?_
    rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_lt]
    refine (ZFSet.card_mono (ZFSet.subset_vonNeumann_self a.val)).trans_lt (belowStageCard hi ?_)
    exact hk ▸ ha
  obtain ⟨j, hj, hfj⟩ := rankBounds hi hs (fun x => (rank (f x).val).val)
    (fun x => hk ▸ (f x).property)
  have hj' : j < k.val := hk.symm ▸ hj
  exact ⟨⟨j, hj'.trans k.property⟩, hj', hfj⟩

theorem omegaLimit (hc : c.IsInaccessible) (f : Nat → Index c)
    (hf : ∀ n, f n < f (n + 1)) :
    ∃ k, (∀ n, f n < k) ∧ ∀ i, i < k → ∃ n, i < f n := by
  let o := ⨆ n, (f n).val
  have ho : o < c.ord := by
    apply Ordinal.lift_iSup_lt_of_lt_cof _ (fun n => (f n).property)
    simpa [← Ordinal.lift_cof, hc.isRegular.cof_ord] using hc.aleph0_lt
  refine ⟨⟨o, ho⟩, fun n => (hf n).trans_le (Ordinal.le_iSup (fun n => (f n).val) (n + 1)), ?_⟩
  intro i hi
  apply Classical.byContradiction
  intro h
  exact (not_lt_of_ge (Ordinal.iSup_le (fun n => le_of_not_gt (fun hn => h ⟨n, hn⟩)))) hi

def natElement (hc : c.IsInaccessible) (n : Nat) : Domain c :=
  ⟨(n : Ordinal).toZFSet, ZFSet.mem_vonNeumann.mpr (by
    rw [Ordinal.rank_toZFSet]
    exact (Ordinal.natCast_lt_omega0 n).trans (omegaBelow hc))⟩

def omegaElement (hc : c.IsInaccessible) : Domain c :=
  ⟨Ordinal.omega0.toZFSet, ZFSet.mem_vonNeumann.mpr (by
    rw [Ordinal.rank_toZFSet]
    exact omegaBelow hc)⟩


theorem witnessBound (hc : c.IsInaccessible) (i : Index c) :
    ∃ j : Index c, ∀ p : Form (Domain c) 1,
      p.pure (fun x => rank x < i) → (∃ x, p.unary (mem c) (mem c) x) →
      ∃ x, rank x < j ∧ p.unary (mem c) (mem c) x := by
  classical
  let U : Cls (Domain c) := fun x => rank x < i
  let P := {p : Form (Domain c) 1 // p.pure U ∧ ∃ x, p.unary (mem c) (mem c) x}
  have hU : #(Subtype U) < Cardinal.lift.{u + 1} c := by
    have he := Cardinal.mk_le_of_injective
      (f := fun x : Subtype U => (⟨x.val.val, ZFSet.mem_vonNeumann.mpr x.property⟩ : ↥(V_ i.val)))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : ↥(V_ i.val) => x.val) h)))
    exact he.trans_lt (by rw [ZFSet.cardinalMk_coe_sort, Cardinal.lift_lt]; exact belowStageCard hc i.property)
  have hP : #P < Cardinal.lift.{u + 1} c := by
    have he := Cardinal.mk_le_of_injective
      (f := fun p : P => (⟨p.val, p.property.1⟩ : {p : Form (Domain c) 1 // p.pure U}))
      (fun _ _ h => Subtype.ext (congrArg (fun q : {p : Form (Domain c) 1 // p.pure U} => q.val) h))
    refine he.trans_lt ((mk_pure_le U 1).trans_lt (max_lt ?_ hU))
    simpa only [Cardinal.lift_aleph0, Cardinal.lift_lt] using
      (show Cardinal.lift.{u + 1} ℵ₀ < Cardinal.lift.{u + 1} c from Cardinal.lift_lt.mpr hc.aleph0_lt)
  let a (p : P) : Domain c := Classical.choose p.property.2
  obtain ⟨j, hj, hjp⟩ := rankBounds hc hP (fun p => (rank (a p)).val)
    (fun p => (rank (a p)).property)
  refine ⟨⟨j, hj⟩, ?_⟩
  intro p hp hex
  let q : P := ⟨p, hp, hex⟩
  exact ⟨a q, hjp q, Classical.choose_spec hex⟩

theorem classEmbedding (hc : c.IsInaccessible) :
    Nonempty ({C : Cls (Domain c) // Def1 (mem c) (fun _ => True) C} ↪ Index c) := by
  classical
  let A := {C : Cls (Domain c) // Def1 (mem c) (fun _ => True) C}
  let U : Cls (Domain c) := fun _ => True
  let P := {p : Form (Domain c) 1 // p.pure U}
  let f (C : A) : P := ⟨Classical.choose C.property, (Classical.choose_spec C.property).1⟩
  have hf : Function.Injective f := by
    intro C E he
    have hp : (f C).val = (f E).val := congrArg Subtype.val he
    apply Subtype.ext
    apply eq_cls
    intro x
    exact ((Classical.choose_spec C.property).2 x).trans
      ((congrArg (fun p : Form (Domain c) 1 => p.unary (mem c) (mem c) x) hp).to_iff.trans
        ((Classical.choose_spec E.property).2 x).symm)
  apply (Cardinal.le_def _ _).mp
  refine (Cardinal.mk_le_of_injective hf).trans ((mk_pure_le U 1).trans ?_)
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  apply max_le
  · simpa only [Cardinal.lift_aleph0, Cardinal.lift_le] using
      (Cardinal.lift_le.mpr hc.aleph0_lt.le : Cardinal.lift.{u + 1} ℵ₀ ≤ Cardinal.lift.{u + 1} c)
  · have h := Cardinal.mk_le_of_injective
      (f := fun x : Subtype U => x.val) (fun _ _ h => Subtype.ext h)
    exact h.trans (by rw [ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann, hc.preBeth_ord])

def hierarchy (hc : IsMahlo c) : MahloHierarchy (mem c) (Index c) where
  lt := (· < ·)
  wf := wellFounded_lt
  trans := lt_trans
  total := lt_or_gt_of_ne
  above := fun i => ⟨⟨i.val + 1, initialLimit hc.inaccessible i.property⟩, by
    change i.val < i.val + 1
    rw [← Order.succ_eq_add_one]
    exact lt_succ _⟩
  omegaLimit := omegaLimit hc.inaccessible
  inaccessible := fun i => i.val = i.val.card.ord ∧ i.val.card.IsInaccessible
  stationary := fun C h => by
    obtain ⟨k, he, hi, hC⟩ := hc.stationary C h
    exact ⟨k, ⟨he, hi⟩, hC⟩
  inaccessibleNonzero := by
    intro k hk
    have h : Ordinal.omega0 < k.val := hk.1.symm ▸ omegaBelow hk.2
    exact ⟨⟨_, h.trans k.property⟩, h⟩
  inaccessibleLimit := by
    intro k i hk hi
    have h : i.val + 1 < k.val := hk.1.symm ▸
      initialLimit hk.2 (show i.val < k.val.card.ord from hk.1 ▸ hi)
    exact ⟨⟨_, h.trans k.property⟩, by
      change i.val < i.val + 1
      rw [← Order.succ_eq_add_one]
      exact lt_succ _, h⟩
  rank := rank
  rankRealized := fun i => ⟨⟨i.val.toZFSet,
    ZFSet.mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact i.property)⟩,
    Subtype.ext (Ordinal.rank_toZFSet _)⟩
  memberRank := fun hx => memberRank hx
  extensional := extensional
  rankOfBounded := rankOfBounded
  realizeBounded := realizeBounded
  witnessBound := witnessBound hc.inaccessible
  classIndex := (classEmbedding hc.inaccessible).some
  indexInjective := (classEmbedding hc.inaccessible).some.injective
  initialRankBound := initialRankBound hc.inaccessible
  inaccessibleRangeBound := fun hk => inaccessibleRangeBound hk.1 hk.2
  natElement := natElement hc.inaccessible
  natZero := by
    intro x hx
    have h : x.val ∈ (0 : Ordinal).toZFSet := hx
    rw [Ordinal.toZFSet_zero] at h
    simp at h
  natSucc := by
    intro n x
    change x.val ∈ ((↑(n + 1) : Ordinal).toZFSet) ↔
      x = natElement hc.inaccessible n ∨ x.val ∈ (n : Ordinal).toZFSet
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff]
    exact or_congr ⟨fun h => Subtype.ext h, fun h => congrArg (fun y : Domain c => y.val) h⟩ Iff.rfl
  omega := omegaElement hc.inaccessible
  omegaMem := by
    intro x
    change x.val ∈ Ordinal.omega0.toZFSet ↔ ∃ n, x = natElement hc.inaccessible n
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨a, ha, he⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
      exact ⟨n, Subtype.ext he.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

theorem model_from_mahlo (hc : IsMahlo c) :
    ∃ k : Index c, k.val = k.val.card.ord ∧ k.val.card.IsInaccessible ∧
    ∃ s : Rel (Domain c), Model (mem c) s ∧
      (∀ a, Uniform (mem c) s a ↔ a.val ∈ V_ k.val) ∧
      ZFOn (mem c) s (WFH (mem c) s) := by
  obtain ⟨k, ⟨he, hi⟩, s, hmodel, hu, hzf⟩ := (hierarchy hc).endpoint_from_mahlo_hierarchy
  exact ⟨k, he, hi, s, hmodel, fun a => (hu a).trans ZFSet.mem_vonNeumann.symm, hzf⟩

end DESTUR.Construction.ConcreteMahlo

#print axioms DESTUR.Construction.ConcreteMahlo.model_from_mahlo
