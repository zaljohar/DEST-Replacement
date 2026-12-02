module

public import DESTUR.Lower
public import DESTUR.Matching

@[expose] public section

namespace DESTUR
universe u
variable {D : Type u} {r : Rel D} {U : Cls D}

/-- Both main semantic conclusions from explicit rank-structure hypotheses. -/
theorem conditional_endpoint (H : Construction.RankData r U) :
    ∃ s : Rel D, Model r s ∧ ZFOn r s (WFH r s) := by
  let s := Construction.second H
  have M : Model r s := Construction.construct_model H
  exact ⟨s,M,wfh_ZF M⟩

end DESTUR

#print axioms DESTUR.uniform_collection
#print axioms DESTUR.separation
#print axioms DESTUR.subset_uniform
#print axioms DESTUR.wfh_collection
#print axioms DESTUR.wfh_ZF
#print axioms DESTUR.Construction.construct_model
#print axioms DESTUR.conditional_endpoint
