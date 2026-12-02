module

public import DESTUR.Base

@[expose] public section

namespace DESTUR
open Form
universe u
variable {D : Type u} {r s : Rel D}

namespace F
abbrev v {n : Nat} (i : Fin n) : Term D n := .inl i
abbrev k {n : Nat} (a : D) : Term D n := .inr a

def iffF {n : Nat} (p q : Form D n) : Form D n := .conj (.imp p q) (.imp q p)

def unif : Form D 1 := .all (iffF (.m1 (F.v 0) (F.v 1)) (.m2 (F.v 0) (F.v 1)))
def uset : Form D 1 := .conj unif (.all (.imp (.m1 (F.v 0) (F.v 1)) (unif.at1 (F.v 0))))
def sub : Form D 2 := .all (.imp (.m1 (F.v 0) (F.v 1)) (.m1 (F.v 0) (F.v 2)))
def trans : Form D 1 := .all (.all (.imp (.conj (.m1 (F.v 0) (F.v 1)) (.m1 (F.v 1) (F.v 2))) (.m1 (F.v 0) (F.v 2))))
def succ : Form D 2 := .all (iffF (.m1 (F.v 0) (F.v 2)) (.disj (.eq (F.v 0) (F.v 1)) (.m1 (F.v 0) (F.v 1))))
def ind : Form D 2 := .conj (.m1 (F.v 0) (F.v 1))
  (.all (.imp (.m1 (F.v 0) (F.v 2)) (.ex (.conj (succ.at2 (F.v 1) (F.v 0)) (.m1 (F.v 0) (F.v 3))))))
def nat (z : D) : Form D 1 := .all (.imp (ind.at2 (k z) (F.v 0)) (.m1 (F.v 1) (F.v 0)))

end F

/-- Internally well-founded: every nonempty first-subset has a minimal member.
No external well-foundedness or Foundation assumption on the full domain. -/
def WF (r : Rel D) (t : D) : Prop :=
  ∀ c, Sub r c t → (∃ x, r x c) → ∃ y, r y c ∧ ∀ x, r x y → ¬ r x c

def Container (r s : Rel D) (x t : D) : Prop :=
  UniformSet r s t ∧ Trans r t ∧ r x t

def MinContainer (r s : Rel D) (x t : D) : Prop :=
  Container r s x t ∧ ∀ v, Container r s x v → Sub r t v

def WFH (r s : Rel D) (x : D) : Prop :=
  ∃ t, Container r s x t ∧ WF r t

namespace F

def wf : Form D 1 := .all (.imp
  (.conj (sub.at2 (F.v 0) (F.v 1)) (.ex (.m1 (F.v 0) (F.v 1))))
  (.ex (.conj (.m1 (F.v 0) (F.v 1))
    (.all (.imp (.m1 (F.v 0) (F.v 1)) (.neg (.m1 (F.v 0) (F.v 2))))))))
def container : Form D 2 := .conj (uset.at1 (F.v 1))
  (.conj (trans.at1 (F.v 1)) (.m1 (F.v 0) (F.v 1)))
def minContainer : Form D 2 := .conj container
  (.all (.imp (container.at2 (F.v 1) (F.v 0)) (sub.at2 (F.v 2) (F.v 0))))
def wfh : Form D 1 := .ex (.conj (container.at2 (F.v 1) (F.v 0)) (wf.at1 (F.v 0)))

-- Explicit evaluation lemmas keep the syntactic schemes separate from the
-- subsequent semantic set-theoretic arguments.
@[simp] theorem eval_iffF {n} (p q : Form D n) (e : Env D n) :
    (iffF p q).eval r s e ↔ (p.eval r s e ↔ q.eval r s e) := by
  change ((p.eval r s e → q.eval r s e) ∧ (q.eval r s e → p.eval r s e)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

@[simp] theorem unif_sem (x : D) : unif.unary r s x ↔ Uniform r s x := by
  change (∀ y, (iffF (.m1 (F.v 0) (F.v 1)) (.m2 (F.v 0) (F.v 1))).eval r s (Fin.destCons y (one x))) ↔ _
  simp only [eval_iffF, Form.eval, Term.val]
  change (∀ y, r y x ↔ s y x) ↔ _
  constructor
  · exact eq_cls
  · intro h y
    exact Iff.of_eq (congrFun h y)

@[simp] theorem uset_sem (x : D) : uset.unary r s x ↔ UniformSet r s x := by
  change (unif.unary r s x ∧ (∀ y, r y x → (unif.at1 (F.v 0)).eval r s (Fin.destCons y (one x)))) ↔ _
  simp [UniformSet, Term.val]

@[simp] theorem sub_sem (x y : D) : sub.binary r s x y ↔ Sub r x y := by
  rfl

@[simp] theorem trans_sem (t : D) : trans.unary r s t ↔ Trans r t := by
  change (∀ y x, (r x y ∧ r y t) → r x t) ↔ _
  constructor
  · intro h x y hxy hyt; exact h y x ⟨hxy,hyt⟩
  · intro h y x hh; exact h x y hh.1 hh.2

@[simp] theorem succ_sem (x y : D) : succ.binary r s x y ↔ Succ r x y := by
  change (∀ z, (iffF (.m1 (F.v 0) (F.v 2)) (.disj (.eq (F.v 0) (F.v 1)) (.m1 (F.v 0) (F.v 1)))).eval r s (Fin.destCons z (two x y))) ↔ _
  simp only [eval_iffF, Form.eval, Term.val]; rfl

@[simp] theorem ind_sem (z t : D) : ind.binary r s z t ↔ Ind r z t := by
  change (r z t ∧ ∀ x, r x t → ∃ y, (succ.at2 (F.v 1) (F.v 0)).eval r s (Fin.destCons y (Fin.destCons x (two z t))) ∧ r y t) ↔ _
  simp [Ind, Term.val]

@[simp] theorem nat_sem (z x : D) : (nat z).unary r s x ↔ Nat1 r z x := by
  change (∀ t, (ind.at2 (k z) (F.v 0)).eval r s (Fin.destCons t (one x)) → r x t) ↔ _
  simp [Nat1, Term.val]

@[simp] theorem wf_sem (t : D) : wf.unary r s t ↔ WF r t := by
  change (∀ c, ((sub.at2 (F.v 0) (F.v 1)).eval r s (Fin.destCons c (one t)) ∧ (∃ x, r x c)) → ∃ y, r y c ∧ ∀ x, r x y → ¬ r x c) ↔ _
  simp only [eval_at2, Term.val, sub_sem]
  change (∀ c, (Sub r c t ∧ (∃ x, r x c)) → ∃ y, r y c ∧ ∀ x, r x y → ¬ r x c) ↔ _
  constructor
  · intro h c hc hn; exact h c ⟨hc,hn⟩
  · intro h c hc; exact h c hc.1 hc.2

@[simp] theorem container_sem (x t : D) : container.binary r s x t ↔ Container r s x t := by
  change ((uset.at1 (F.v 1)).eval r s (two x t) ∧ (trans.at1 (F.v 1)).eval r s (two x t) ∧ r x t) ↔ _
  simp [Container, Term.val, two, one]

@[simp] theorem minContainer_sem (x t : D) : minContainer.binary r s x t ↔ MinContainer r s x t := by
  change (container.binary r s x t ∧ ∀ z, (container.at2 (F.v 1) (F.v 0)).eval r s (Fin.destCons z (two x t)) → (sub.at2 (F.v 2) (F.v 0)).eval r s (Fin.destCons z (two x t))) ↔ _
  simp only [container_sem, eval_at2, sub_sem, Term.val]; rfl

@[simp] theorem wfh_sem (x : D) : wfh.unary r s x ↔ WFH r s x := by
  change (∃ t, (container.at2 (F.v 1) (F.v 0)).eval r s (Fin.destCons t (one x)) ∧ (wf.at1 (F.v 0)).eval r s (Fin.destCons t (one x))) ↔ _
  simp only [eval_at2, eval_at1, Term.val, container_sem, wf_sem]; rfl

end F
open F

variable (M : Model r s)
include M

theorem empty_uniform : ∃ z, UniformSet r s z ∧ Zero r z := by
  have hd : Def1 r (Uniform r s) (fun _ => False) := by
    refine ⟨.neg (.eq (F.v 0) (F.v 0)), ?_, ?_⟩
    · exact ⟨trivial,trivial⟩
    · intro x; simp [Form.unary, Form.eval, Term.val]
  obtain ⟨z,hz,he⟩ := uniform_collection M hd (fun _ h => False.elim h)
  refine ⟨z,hz,?_⟩
  intro x hx
  change ext r z x at hx
  rw [he] at hx
  exact hx

/-- Full-language separation, directly from UR. If the target is nonempty,
map rejected members to a single retained member. The empty case is separate. -/
theorem separation {a : D} (ha : UniformSet r s a) (P : Cls D)
    (hp : DefFull r s P) : ∃ b, UniformSet r s b ∧ ∀ y, r y b ↔ r y a ∧ P y := by
  classical
  by_cases hn : ∃ d, r d a ∧ P d
  · obtain ⟨d,hd,hdp⟩ := hn
    obtain ⟨p,hp⟩ := hp
    let R : Rel D := fun x y => (P x ∧ y=x) ∨ (¬ P x ∧ y=d)
    have hR : DefBinary r s R := by
      refine ⟨.disj (.conj (p.at1 (F.v 0)) (.eq (F.v 1) (F.v 0)))
        (.conj (.neg (p.at1 (F.v 0))) (.eq (F.v 1) (k d))), ?_⟩
      intro x y
      change (P x ∧ y=x) ∨ (¬ P x ∧ y=d) ↔ _
      change (P x ∧ y=x) ∨ (¬ P x ∧ y=d) ↔
        ((p.at1 (F.v 0)).eval r s (two x y) ∧ y=x) ∨
        (¬ (p.at1 (F.v 0)).eval r s (two x y) ∧ y=d)
      simp only [eval_at1, Term.val]
      change (P x ∧ y=x) ∨ (¬ P x ∧ y=d) ↔
        (p.unary r s x ∧ y=x) ∨ (¬ p.unary r s x ∧ y=d)
      rw [← hp x]
    obtain ⟨b,hb,he⟩ := M.replacement a ha R hR (by
      intro x hx
      by_cases h : P x
      · exact ⟨x, Or.inl ⟨h,rfl⟩, fun y hy => by rcases hy with h1|h2; exact h1.2; exact False.elim (h2.1 h)⟩
      · exact ⟨d, Or.inr ⟨h,rfl⟩, fun y hy => by rcases hy with h1|h2; exact False.elim (h h1.1); exact h2.2⟩) (by
        intro x y hx hy
        rcases hy with h|h
        · exact h.2.symm ▸ ha.2 x hx
        · exact h.2.symm ▸ ha.2 d hd)
    refine ⟨b,hb,?_⟩
    intro y
    rw [he]
    constructor
    · rintro ⟨x,hx,hxy⟩
      rcases hxy with h|h
      · exact h.2.symm ▸ ⟨hx,h.1⟩
      · exact h.2.symm ▸ ⟨hd,hdp⟩
    · intro hy
      exact ⟨y,hy.1,Or.inl ⟨hy.2,rfl⟩⟩
  · obtain ⟨z,hz,he⟩ := empty_uniform M
    refine ⟨z,hz,?_⟩
    intro y
    exact ⟨fun h => False.elim (he y h), fun h => False.elim (hn ⟨y,h⟩)⟩

omit M in
theorem member_def (a : D) : DefFull r s (fun x => r x a) :=
  ⟨.m1 (F.v 0) (k a), fun _ => Iff.rfl⟩

theorem subset_uniform {a c : D} (ha : UniformSet r s a) (hc : Sub r c a) : UniformSet r s c := by
  obtain ⟨b,hb,he⟩ := separation M ha (fun x => r x c) (member_def c)
  have hh : b = c := M.ext1 (eq_cls (fun x => (he x).trans ⟨And.right,fun h => ⟨hc x h,h⟩⟩))
  exact hh ▸ hb

theorem pair_uniform {a b : D} (ha : Uniform r s a) (hb : Uniform r s b) :
    ∃ c, UniformSet r s c ∧ ∀ x, r x c ↔ x=a ∨ x=b := by
  have hd : Def1 r (Uniform r s) (fun x => x=a ∨ x=b) :=
    ⟨.disj (.eq (F.v 0) (k a)) (.eq (F.v 0) (k b)), ⟨⟨trivial,ha⟩,⟨trivial,hb⟩⟩, fun _ => Iff.rfl⟩
  obtain ⟨c,hc,he⟩ := uniform_collection M hd (by intro x hx; rcases hx with h|h; exact h.symm ▸ ha; exact h.symm ▸ hb)
  exact ⟨c,hc,fun x => Iff.of_eq (congrFun he x)⟩

theorem union_uniform {a : D} (ha : UniformSet r s a)
    (hs : ∀ x, r x a → UniformSet r s x) :
    ∃ b, UniformSet r s b ∧ ∀ x, r x b ↔ ∃ y, r y a ∧ r x y := by
  have hd : Def1 r (Uniform r s) (fun x => ∃ y, r y a ∧ r x y) :=
    ⟨.ex (.conj (.m1 (F.v 0) (k a)) (.m1 (F.v 1) (F.v 0))), ⟨⟨trivial,ha.1⟩,⟨trivial,trivial⟩⟩, fun _ => Iff.rfl⟩
  obtain ⟨b,hb,he⟩ := uniform_collection M hd (by rintro x ⟨y,hy,hxy⟩; exact (hs y hy).2 x hxy)
  exact ⟨b,hb,fun x => Iff.of_eq (congrFun he x)⟩

theorem power_uniform {a : D} (ha : UniformSet r s a) :
    ∃ b, UniformSet r s b ∧ ∀ x, r x b ↔ Sub r x a := by
  have hd : Def1 r (Uniform r s) (fun x => Sub r x a) :=
    ⟨.all (.imp (.m1 (F.v 0) (F.v 1)) (.m1 (F.v 0) (k a))), ⟨⟨trivial,trivial⟩,⟨trivial,ha.1⟩⟩, fun _ => Iff.rfl⟩
  obtain ⟨b,hb,he⟩ := uniform_collection M hd (fun _ h => (subset_uniform M ha h).1)
  exact ⟨b,hb,fun x => Iff.of_eq (congrFun he x)⟩

theorem add_uniform {t b : D} (ht : UniformSet r s t) (hb : Uniform r s b) :
    ∃ a, UniformSet r s a ∧ ∀ x, r x a ↔ r x t ∨ x=b := by
  have hd : Def1 r (Uniform r s) (fun x => r x t ∨ x=b) :=
    ⟨.disj (.m1 (F.v 0) (k t)) (.eq (F.v 0) (k b)), ⟨⟨trivial,ht.1⟩,⟨trivial,hb⟩⟩, fun _ => Iff.rfl⟩
  obtain ⟨a,ha,he⟩ := uniform_collection M hd (by intro x h; rcases h with h|h; exact ht.2 x h; exact h.symm ▸ hb)
  exact ⟨a,ha,fun x => Iff.of_eq (congrFun he x)⟩

omit M in
theorem wfh_uset {x : D} (hx : WFH r s x) : UniformSet r s x := by
  obtain ⟨t,ht,_⟩ := hx
  exact ⟨ht.1.2 x ht.2.2,fun y hy => ht.1.2 y (ht.2.1 y x hy ht.2.2)⟩

omit M in
theorem wfh_mem {x y : D} (hx : WFH r s x) (hy : r y x) : WFH r s y := by
  obtain ⟨t,ht,hw⟩ := hx
  exact ⟨t,⟨ht.1,ht.2.1,ht.2.1 y x hy ht.2.2⟩,hw⟩

omit M in
theorem wf_down {a b : D} (h : Sub r a b) (hw : WF r b) : WF r a :=
  fun c hc hn => hw c (fun x hx => h x (hc x hx)) hn

theorem min_exists {x : D} (hx : WFH r s x) : ∃ t, MinContainer r s x t ∧ WF r t := by
  obtain ⟨v,hv,hw⟩ := hx
  let P : Cls D := fun y => ∀ q, Container r s x q → r y q
  have hd : DefFull r s P := by
    refine ⟨.all (.imp (container.at2 (k x) (F.v 0)) (.m1 (F.v 1) (F.v 0))), ?_⟩
    intro y
    change (∀ q, Container r s x q → r y q) ↔ (∀ q, (container.at2 (k x) (F.v 0)).eval r s (Fin.destCons q (one y)) → r y q)
    simp [Term.val]
  obtain ⟨t,ht,he⟩ := separation M hv.1 P hd
  have hsub : Sub r t v := fun y hy => ((he y).1 hy).1
  have hcon : Container r s x t := by
    refine ⟨ht,?_,(he x).2 ⟨hv.2.2, fun q hq => hq.2.2⟩⟩
    intro a b hab hbt
    have h := (he b).1 hbt
    exact (he a).2 ⟨hv.2.1 a b hab h.1,fun q hq => hq.2.1 a b hab (h.2 q hq)⟩
  exact ⟨t,⟨hcon,fun q hq y hy => ((he y).1 hy).2 q hq⟩,wf_down hsub hw⟩

theorem min_unique (x t v : D) (ht : MinContainer r s x t) (hv : MinContainer r s x v) : t=v :=
  M.ext1 (eq_cls (fun y => ⟨ht.2 v hv.1 y,hv.2 t ht.1 y⟩))

/-- If c is a nonempty subset of a transitive internally well-founded set,
then restricting c to that set yields a minimal member in c. Here c need
not itself be uniform; the separation domain is the uniform set t. -/
theorem minimal_from_intersection {t c y : D} (ht : UniformSet r s t)
    (htr : Trans r t) (hw : WF r t) (hy : r y t) (hc : r y c) :
    ∃ z, r z c ∧ ∀ x, r x z → ¬ r x c := by
  obtain ⟨d,_,he⟩ := separation M ht (fun x => r x c) (member_def c)
  obtain ⟨z,hz,hm⟩ := hw d (fun x hx => ((he x).1 hx).1) ⟨y,(he y).2 ⟨hy,hc⟩⟩
  refine ⟨z,((he z).1 hz).2,?_⟩
  intro x hx hxc
  exact hm x hx ((he x).2 ⟨htr x z hx ((he z).1 hz).1,hxc⟩)

/-- The main closure theorem, using only the exact first-order UR scheme. -/
theorem wfh_collection {b : D} (hb : UniformSet r s b) (hall : ∀ x, r x b → WFH r s x) : WFH r s b := by
  have hd : DefBinary r s (MinContainer r s) := ⟨minContainer,fun x t => (minContainer_sem x t).symm⟩
  obtain ⟨a,ha,he⟩ := M.replacement b hb (MinContainer r s) hd (by
    intro x hx
    obtain ⟨t,ht,_⟩ := min_exists M (hall x hx)
    exact ⟨t,ht,fun v hv => min_unique M x v t hv ht⟩) (fun _ _ _ ht => ht.1.1.1)
  have hcontainers : ∀ v, r v a → UniformSet r s v ∧ Trans r v ∧ WF r v := by
    intro v hv
    obtain ⟨x,hx,hm⟩ := (he v).1 hv
    obtain ⟨t,ht,hw⟩ := min_exists M (hall x hx)
    have hvt := min_unique M x v t hm ht
    exact ⟨hm.1.1,hm.1.2.1,hvt.symm ▸ hw⟩
  obtain ⟨t,ht,hu⟩ := union_uniform M ha (fun v hv => (hcontainers v hv).1)
  have hbt : Sub r b t := by
    intro x hx
    obtain ⟨v,hv,_⟩ := min_exists M (hall x hx)
    exact (hu x).2 ⟨v,(he v).2 ⟨x,hx,hv⟩,hv.1.2.2⟩
  have htr : Trans r t := by
    intro x y hxy hyt
    obtain ⟨v,hv,hyv⟩ := (hu y).1 hyt
    exact (hu x).2 ⟨v,hv,(hcontainers v hv).2.1 x y hxy hyv⟩
  have hw : WF r t := by
    intro c hc hn
    obtain ⟨y,hy⟩ := hn
    obtain ⟨v,hv,hyv⟩ := (hu y).1 (hc y hy)
    have hh := hcontainers v hv
    exact minimal_from_intersection M hh.1 hh.2.1 hh.2.2 hyv hy
  obtain ⟨q,hq,hqmem⟩ := add_uniform M ht hb.1
  refine ⟨q,⟨hq,?_,(hqmem b).2 (Or.inr rfl)⟩,?_⟩
  · intro x y hxy hy
    rcases (hqmem y).1 hy with hyt|hyb
    · exact (hqmem x).2 (Or.inl (htr x y hxy hyt))
    · exact (hqmem x).2 (Or.inl (hbt x (hyb ▸ hxy)))
  · intro c hc hn
    classical
    by_cases h : ∃ y, r y t ∧ r y c
    · obtain ⟨y,hy,hyc⟩ := h
      exact minimal_from_intersection M ht htr hw hy hyc
    · obtain ⟨y,hy⟩ := hn
      have allb : ∀ x, r x c → x=b := by
        intro x hx
        rcases (hqmem x).1 (hc x hx) with hxt|hxb
        · exact False.elim (h ⟨x,hxt,hx⟩)
        · exact hxb
      have hbc : r b c := allb y hy ▸ hy
      refine ⟨b,hbc,?_⟩
      intro x hxb hxc
      exact h ⟨x,hbt x hxb,hxc⟩

theorem successor_wfh {x y : D} (hx : WFH r s x) (hy : Succ r x y) : WFH r s y := by
  have hxu := wfh_uset hx
  obtain ⟨b,hb,he⟩ := add_uniform M hxu hxu.1
  have hby : b=y := M.ext1 (eq_cls (fun z => (he z).trans ((or_comm).trans (hy z).symm)))
  apply wfh_collection M (hby ▸ hb)
  intro z hz
  rcases (hy z).1 hz with h|h
  · exact h.symm ▸ hx
  · exact wfh_mem hx h

theorem infinity_wfh : ∃ z w, WFH r s z ∧ WFH r s w ∧ Zero r z ∧ Ind r z w := by
  obtain ⟨z,hz,hzero⟩ := empty_uniform M
  have hzw : WFH r s z := wfh_collection M hz (fun x hx => False.elim (hzero x hx))
  have hN : ∀ x, Nat1 r z x → WFH r s x := M.ind z hzero (WFH r s)
    ⟨wfh,fun x => (wfh_sem x).symm⟩ hzw (fun _ _ _ hsucc hx => successor_wfh M hx hsucc)
  have hdef : Def1 r (Uniform r s) (Nat1 r z) := by
    refine ⟨F.nat z,?_,fun x => (nat_sem z x).symm⟩
    -- All variables are bound; the sole parameter is the uniform zero.
    simp [F.nat, F.ind, F.succ, F.iffF, Form.pure, Term.ok, Form.at2, Fin.forall_fin_succ, hz.1]
  obtain ⟨w,hw,he⟩ := uniform_collection M hdef (fun x hx => (wfh_uset (hN x hx)).1)
  have hmem : ∀ x, r x w ↔ Nat1 r z x := fun x => Iff.of_eq (congrFun he x)
  have hww : WFH r s w := wfh_collection M hw (fun x hx => hN x ((hmem x).1 hx))
  refine ⟨z,w,hzw,hww,hzero,?_,?_⟩
  · exact (hmem z).2 (fun t ht => ht.1)
  · intro x hx
    have hxu := wfh_uset (hN x ((hmem x).1 hx))
    obtain ⟨y,_,hy⟩ := add_uniform M hxu hxu.1
    have hs : Succ r x y := fun a => (hy a).trans or_comm
    refine ⟨y,hs,(hmem y).2 ?_⟩
    intro t ht
    obtain ⟨v,hv,hvt⟩ := ht.2 x ((hmem x).1 hx t ht)
    have h : v=y := M.ext1 (eq_cls (fun a => (hv a).trans (hs a).symm))
    exact h ▸ hvt

/-- Explicit semantic ZF axiom package on the definable class H. Separation
and Replacement are stated even for ambient full-language formulas, restricted
to H where appropriate, which includes relativizations of all ZF formulas. -/
structure ZFOn (r s : Rel D) (H : Cls D) : Prop where
  extensional : ∀ a b, H a → H b → (∀ x, H x → (r x a ↔ r x b)) → a=b
  empty : ∃ z, H z ∧ Zero r z
  pair : ∀ a b, H a → H b → ∃ c, H c ∧ ∀ x, r x c ↔ x=a ∨ x=b
  union : ∀ a, H a → ∃ b, H b ∧ ∀ x, r x b ↔ ∃ y, r y a ∧ r x y
  power : ∀ a, H a → ∃ b, H b ∧ ∀ x, r x b ↔ H x ∧ Sub r x a
  infinity : ∃ z w, H z ∧ H w ∧ Zero r z ∧ Ind r z w
  foundation : ∀ a, H a → (∃ x, r x a) → ∃ y, r y a ∧ ∀ x, r x y → ¬ r x a
  separation : ∀ a, H a → ∀ P : Cls D, DefFull r s P →
    ∃ b, H b ∧ ∀ x, r x b ↔ r x a ∧ P x
  replacement : ∀ a, H a → ∀ R : Rel D, DefBinary r s R →
    (∀ x, r x a → ∃ y, H y ∧ R x y ∧ ∀ z, H z → R x z → z=y) →
    ∃ b, H b ∧ ∀ y, r y b ↔ H y ∧ ∃ x, r x a ∧ R x y

theorem wfh_ZF : ZFOn r s (WFH r s) := by
  refine ⟨?_,?_,?_,?_,?_,infinity_wfh M,?_,?_,?_⟩
  · intro a b ha hb he
    apply M.ext1
    apply eq_cls
    intro x
    exact ⟨fun h => (he x (wfh_mem ha h)).1 h,fun h => (he x (wfh_mem hb h)).2 h⟩
  · obtain ⟨z,hz,he⟩ := empty_uniform M
    exact ⟨z,wfh_collection M hz (fun x hx => False.elim (he x hx)),he⟩
  · intro a b ha hb
    obtain ⟨c,hc,he⟩ := pair_uniform M (wfh_uset ha).1 (wfh_uset hb).1
    refine ⟨c,wfh_collection M hc ?_,he⟩
    intro x hx
    rcases (he x).1 hx with h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  · intro a ha
    obtain ⟨b,hb,he⟩ := union_uniform M (wfh_uset ha) (fun x hx => wfh_uset (wfh_mem ha hx))
    refine ⟨b,wfh_collection M hb ?_,he⟩
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (he x).1 hx
    exact wfh_mem (wfh_mem ha hy) hxy
  · intro a ha
    obtain ⟨b,hb,he⟩ := power_uniform M (wfh_uset ha)
    have hsub : ∀ x, Sub r x a → WFH r s x := fun x hx =>
      wfh_collection M (subset_uniform M (wfh_uset ha) hx) (fun y hy => wfh_mem ha (hx y hy))
    exact ⟨b,wfh_collection M hb (fun x hx => hsub x ((he x).1 hx)),
      fun x => (he x).trans ⟨fun h => ⟨hsub x h,h⟩,And.right⟩⟩
  · intro a ha hn
    obtain ⟨t,ht,hw⟩ := ha
    exact hw a (fun x hx => ht.2.1 x a hx ht.2.2) hn
  · intro a ha P hp
    obtain ⟨b,hb,he⟩ := separation M (wfh_uset ha) P hp
    exact ⟨b,wfh_collection M hb (fun x hx => wfh_mem ha ((he x).1 hx).1),he⟩
  · intro a ha R hd hf
    obtain ⟨p,hp⟩ := hd
    let Q : Rel D := fun x y => WFH r s y ∧ R x y
    have hQ : DefBinary r s Q := by
      refine ⟨.conj (wfh.at1 (F.v 1)) p,?_⟩
      intro x y
      change WFH r s y ∧ R x y ↔ (wfh.at1 (F.v 1)).eval r s (two x y) ∧ p.binary r s x y
      simp [hp,Term.val,two,one]
    obtain ⟨b,hb,he⟩ := M.replacement a (wfh_uset ha) Q hQ (by
      intro x hx
      obtain ⟨y,hy,hr,hu⟩ := hf x hx
      exact ⟨y,⟨hy,hr⟩,fun z hz => hu z hz.1 hz.2⟩) (fun _ _ _ h => (wfh_uset h.1).1)
    have hwh : ∀ x, r x b → WFH r s x := by
      intro x hx
      obtain ⟨y,_,hy⟩ := (he x).1 hx
      exact hy.1
    refine ⟨b,wfh_collection M hb hwh,?_⟩
    intro y
    rw [he]
    constructor
    · rintro ⟨x,hx,hy,hr⟩; exact ⟨hy,x,hx,hr⟩
    · rintro ⟨hy,x,hx,hr⟩; exact ⟨x,hx,hy,hr⟩

end DESTUR
