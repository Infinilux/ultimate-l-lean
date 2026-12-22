import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse

/-! # Internal rigidity of the root of a real-coded collapse

The two decoding tables and the set of possible disagreements belong
to the comparison model. Foundation can therefore be applied *inside*
that model, including if it is externally ill-founded or ω-nonstandard. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax
universe u
variable {M : Structure.{u}}

/-- The two actual graph decodings of the same real have equal roots,
with no external wellfoundedness or standard-ω premise. -/
theorem steel_native_root_rigidity (Z : M.Models ZF)
    {ω z f g b D T F x D' T' G y : M.Domain}
    (h : Kc_iso_d ω z f g b D T F x) (k : Kc_iso_d ω z f g b D' T' G y) : x = y := by
  classical
  have same i : M.mem i D ↔ M.mem i D' :=
    ⟨fun hi => (k.2.1 i (h.1 i hi)).mpr ((h.2.1 i (h.1 i hi)).mp hi),
      fun hi => (h.2.1 i (k.1 i hi)).mpr ((k.2.1 i (k.1 i hi)).mp hi)⟩
  obtainₛ B, read := ⟪a ∈ T | ∃ i ∈ D, ∃ c ∈ T', Rd_entry_d(i,a,F) ∧ Rd_entry_d(i,c,G) ∧ a ≠ c⟫
  have bad {i a c : M.Domain} (ia : Rd_entry_d i a F) (ic : Rd_entry_d i c G) (ne : a ≠ c) :
      M.mem a B :=
    (read a).mpr ⟨(h.fn_l.bound_l ia).2,i,(h.fn_l.bound_l ia).1,c,(k.fn_l.bound_l ic).2,ia,ic,ne⟩
  apply Classical.byContradiction
  intro ne
  obtain_dep ⟨a,ha,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x,bad h.root_l k.root_l ne⟩
  obtain_dep ⟨_,i,_,c,_,ia,ic,ac⟩ := (read a).mp ha
  have agree {j u v : M.Domain} (ua : M.mem u a) (ju : Rd_entry_d j u F) (jv : Rd_entry_d j v G) :
      u = v := by
    apply Classical.byContradiction
    intro uv
    exact min u (bad ju jv uv) ua
  apply ac
  apply Z.1.eq_of_same_members a c
  intro u
  constructor
  · intro ua
    obtain_dep ⟨j,_,ju,e⟩ := h.child_l ia ua
    obtain_dep ⟨v,_,jv⟩ := k.fn_l.2.1 j ((same j).mp (h.fn_l.bound_l ju).1)
    exact (agree ua ju jv).symm ▸ (k.edge_l jv ic).mp e
  · intro uc
    obtain_dep ⟨j,_,ju,e⟩ := k.child_l ic uc
    obtain_dep ⟨v,_,jv⟩ := h.fn_l.2.1 j ((same j).mpr (k.fn_l.bound_l ju).1)
    have va := (h.edge_l jv ia).mp e
    exact agree va jv ju ▸ va

#print axioms steel_native_root_rigidity
end UltimateL.Intro.WeakCollapse
