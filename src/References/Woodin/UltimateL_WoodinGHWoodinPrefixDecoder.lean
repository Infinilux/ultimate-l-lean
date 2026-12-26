import UltimateL_WoodinGHWoodinWideRecovery

/-! The real is defined inside every marked extension by the *same*
bounded first-order formula in the checked word space, checked
cylinder table, and literal first-stage generic set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhPrefixDecode / ghPrefixDecode_m (S C G x) in M :=
  ⟪∀ t, t∈x ↔ ∃ s∈S, t∈s ∧ ∃ q∈G, rd_entry0_sat_l(s,q,C)⟫

include Z in
theorem gh_prefix_decode_unique {S C G x y : M.Domain}
    (a : GhPrefixDecode S C G x) (b : GhPrefixDecode S C G y) : x=y :=
  Z.1.eq_of_same_members _ _ (fun t => (a t).trans (b t).symm)

include Z in
theorem gh_prefix_decode_exists (S C G : M.Domain) : ∃ x, GhPrefixDecode S C G x := by
  obtainₛ X,g := ⟪s ∈ S | ∃ q ∈ G, rd_entry0_sat_l(s,q,C)⟫
  obtainₛ x,un := ⟪⋃X⟫
  refine ⟨x,fun t => (un t).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,sX,ts⟩
    exact ⟨s,((g s).mp sX).1,ts,((g s).mp sX).2⟩
  · rintro ⟨s,ss,ts,qq⟩
    exact ⟨s,(g s).mpr ⟨ss,qq⟩,ts⟩

include Z in
theorem gh_prefix_decode_image {N : Structure.{0}} (V : N.Models ZF) (e : FullMap N M)
    {S C G x : N.Domain} (d : GhPrefixDecode S C G x) :
    GhPrefixDecode (e.map S) (e.map C) (e.map G) (e.map x) := by
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  intro t
  constructor
  · intro tx
    obtain ⟨a,ah,rfl⟩ := (e.full x t).mp tx
    obtain ⟨s,ss,ts,q,qg,sq⟩ := (d a).mp ah
    exact ⟨e.map s,e.mem.mpr ss,e.mem.mpr ts,e.map q,e.mem.mpr qg,(ent s q C).mp sq⟩
  · rintro ⟨s,ss,ts,q,qg,sq⟩
    obtain ⟨v,vs,rfl⟩ := (e.full S s).mp ss
    obtain ⟨a,as',rfl⟩ := (e.full v t).mp ts
    obtain ⟨b,bg,rfl⟩ := (e.full G q).mp qg
    exact e.mem.mpr ((d a).mpr ⟨v,vs,as',b,bg,(ent v b C).mpr sq⟩)

theorem gh_prefix_decode_points {w S B C G x : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w S) (cf : Fn0_d S B C) (fx : Fn0_d w w x)
    (hit : ∀ s q, Rd_entry_d s q C → (M.mem q G ↔ M.MemberSubset s x)) : GhPrefixDecode S C G x := by
  have xf := fn0_function_l K fx
  intro r
  constructor
  · intro rx
    obtain ⟨a,b,kp⟩ := xf.1.1 r rx
    have ab : Rd_entry_d a b x := ⟨r,kp,rx⟩
    obtain ⟨n,succ,nw⟩ := hw.1.2 a (xf.input_mem_of_pairMember ab)
    obtain ⟨s,fn,cut,_⟩ := ds_prefix_l J Z hw xf nw
    obtain ⟨t,pr,ts⟩ := (cut.2 a b).mpr ⟨succ.predecessor_mem,ab⟩
    have ss := (space s).mpr ⟨n,nw,fn⟩
    obtain ⟨q,_,sq⟩ := cf.2.1 s ss
    exact ⟨s,ss,J.unique pr kp ▸ ts,q,(hit s q sq).mpr ((ds_restrict_iff_l J fn xf.1).mp cut),sq⟩
  · rintro ⟨s,_,rs,q,qg,sq⟩
    exact (hit s q sq).mp qg r rs

#print axioms gh_prefix_decode_exists
#print axioms gh_prefix_decode_image
#print axioms gh_prefix_decode_points
end UltimateL.Intro.RankMarker
