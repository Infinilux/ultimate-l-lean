import UltimateL_WoodinSTShortTree

/-! A branch through a real/ordinal tree can be checked with
bounded quantifiers.  Only witnesses for the actual finite nodes
are needed; no ambient sequence space is postulated in the hull. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTNode / ghSTNode_m (w p Q n y u r) in M using Z.1 :=
  ⟪fn0_sat_l(n,Q,r) ∧ ∀ i ∈ n, ∃ a ∈ w, ∃ b ∈ p, ∃ c ∈ Q,
    rd_entry0_sat_l(i,a,y) ∧ rd_entry0_sat_l(i,b,u) ∧ rd_entry0_sat_l(i,c,r) ∧ kpair0_sat_l(c,a,b)⟫

theorem gh_st_node_delta {d} (w p Q n y u r : Term d) : (ghSTNode_m w p Q n y u r).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))))))))

set_predicate GhSTBranch / ghSTBranch_m (w p Q T y u) in M using Z, Z.1 :=
  ⟪fn0_sat_l(w,w,y) ∧ fn0_sat_l(w,p,u) ∧
    ∀ n ∈ w, ∃ r ∈ T, GhSTNode(w,p,Q,n,y,u,r)⟫

theorem gh_st_branch_delta {d} (w p Q T y u : Term d) : (ghSTBranch_m w p Q T y u).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (gh_st_node_delta ..))))

variable {w p Q T y u n s v r : M.Domain} (hw : M.IsOmega w)

include Z in
theorem gh_st_node_zip (yf : Fn0_d w w y) (uf : Fn0_d w p u)
    (sf : Fn0_d n w s) (sy : M.MemberSubset s y) (vf : Fn0_d n p v) (vu : M.MemberSubset v u)
    (node : GhSTNode (M:=M) w p Q n y u r) : Td_zip_d (M:=M) s v r := by
  have line i (h : M.mem i n) : ∃ a b c, Rd_entry_d i a s ∧ Rd_entry_d i b v ∧
      Rd_entry_d i c r ∧ KPair_d M c a b := by
    obtain ⟨a,_,ia⟩ := sf.2.1 _ h
    obtain ⟨b,_,ib⟩ := vf.2.1 _ h
    obtain ⟨a',_,b',_,c,_,ia',ib',ic,pair⟩ := node.2 _ h
    have ya : Rd_entry_d i a y := by obtain ⟨t,tag,ts⟩ := ia;exact ⟨t,tag,sy t ts⟩
    have ub : Rd_entry_d i b u := by obtain ⟨t,tag,tv⟩ := ib;exact ⟨t,tag,vu t tv⟩
    obtain rfl := (fn0_function_l K yf).1.2 _ _ _ ia' ya
    obtain rfl := (fn0_function_l K uf).1.2 _ _ _ ib' ub
    exact ⟨_,_,c,ia,ib,ic,pair⟩
  intro i c
  constructor
  · intro ic
    obtain ⟨a,b,d,ia,ib,id,pair⟩ := line i (node.1.bound_l ic).1
    obtain rfl := (fn0_function_l K node.1).1.2 _ _ _ ic id
    exact ⟨a,b,ia,ib,pair⟩
  rintro ⟨a,b,ia,ib,pair⟩
  obtain ⟨a',b',d,ia',ib',id,tag⟩ := line i (sf.bound_l ia).1
  obtain rfl := (fn0_function_l K sf).1.2 _ _ _ ia ia'
  obtain rfl := (fn0_function_l K vf).1.2 _ _ _ ib ib'
  exact kpair_unique_l M Z.1 tag pair ▸ id

include Z hw in
set_option maxHeartbeats 1200000 in
theorem gh_st_branch :
    GhSTBranch (M:=M) w p Q T y u ↔ GhPlayBranch (M:=M) w p Q T y u := by
  constructor
  · rintro ⟨yf,uf,all⟩
    refine ⟨yf,uf,?_⟩
    intro n nw s v sf sy vf vu
    obtain ⟨r,rt,node⟩ := all n nw
    exact ⟨r,rt,node.1,gh_st_node_zip Z yf uf sf sy vf vu node⟩
  rintro ⟨yf,uf,all⟩
  refine ⟨yf,uf,?_⟩
  intro n nw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
  obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K uf) nw
  have sy := (ds_restrict_iff_l J sf (fn0_function_l K yf).1).mp sc
  have vu := (ds_restrict_iff_l J vf (fn0_function_l K uf).1).mp vc
  obtain ⟨r,rt,rf,zip⟩ := all n nw s v (fn0_of_function_l K sf) sy (fn0_of_function_l K vf) vu
  refine ⟨r,rt,rf,?_⟩
  intro i h
  obtain ⟨c,cq,ic⟩ := rf.2.1 _ h
  obtain ⟨a,b,ia,ib,tag⟩ := (zip i c).mp ic
  refine ⟨a,sf.output_mem_of_pairMember ia,b,vf.output_mem_of_pairMember ib,c,cq,?_,?_,ic,tag⟩
  · obtain ⟨j,ij,js⟩ := ia;exact ⟨j,ij,sy j js⟩
  obtain ⟨j,ij,jv⟩ := ib;exact ⟨j,ij,vu j jv⟩

#print axioms gh_st_branch_delta
#print axioms gh_st_branch
end UltimateL.Intro.RankMarker
