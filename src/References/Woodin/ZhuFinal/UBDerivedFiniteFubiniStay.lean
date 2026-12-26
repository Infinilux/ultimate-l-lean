import UBDerivedPureBranchFusion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpIterStays / vp_iter_stays_m (B V) in M using Z.1 :=
  ⟪∀t∈B,rd_entry0_sat_l(t,B,V)⟫
include Z in
theorem vp_finite_iter_stays {w F P X U E G D B:M.Domain}(hw:M.IsOmega w)
    (pow:M.IsPowerSetOf P F)(gf:M.IsSetFunctionFromTo J G w D)
    (law:∀n V,Rd_entry_d n V G→VpIterTable (M:=M) F P X U E G n V)
    (ult:Maximal_d (ℳ:=M) X U)
    (next:∀t q,M.mem t F→M.mem q X→∃s,ChoiceNext E t q s)
    (bF:M.MemberSubset B F)
    (stable:∀t,M.mem t B→∃A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→M.mem s B):
    ∀n V,Rd_entry_d n V G→VpIterStays (M:=M) B V:=by
  obtainₛ Bad,br:=⟪n∈w | ∃V,rd_entry0_sat_l(n,V,G)∧¬VpIterStays(B,V)⟫
  have empty:∀n,¬M.mem n Bad:=by
    intro n nb
    obtain ⟨n,nb,min⟩:=KP.mem_minimal_exists_d K ⟨n,nb⟩
    obtain ⟨nw,V,nv,ng⟩:=(br n).mp nb
    apply ng
    intro t tb
    have read:=vp_iter_table_read Z (law n V nv)
    rcases omega_cases_l K hw nw with zero|⟨m,mw,succ⟩
    · exact (read t B).mpr ⟨bF t tb,(pow B).mpr bF,.inl ⟨zero,tb⟩⟩
    · obtain ⟨H,hD,mh⟩:=gf.2.2 m mw
      have ih:VpIterStays (M:=M) B H:=Classical.byContradiction fun bad=>
        min m ((br m).mpr ⟨mw,H,mh,bad⟩) succ.predecessor_mem
      obtain ⟨A,au,st⟩:=stable t tb
      obtain ⟨A',ar⟩:=vp_iter_fiber_exists Z X E H t B
      have a'u:=ult.1.2.2.1 A A' au (fun q qa=>by
        have qx:=ult.1.1 A au q qa
        obtain ⟨s,qs⟩:=next t q (bF t tb) qx
        exact (ar q).mpr ⟨qx,s,qs,ih s (st q s qa qs)⟩) (fun q h=>((ar q).mp h).1)
      exact (read t B).mpr ⟨bF t tb,(pow B).mpr bF,.inr ⟨m,H,succ,mh,A',a'u,ar⟩⟩
  intro n V nv
  exact Classical.byContradiction fun bad=>empty n ((br n).mpr ⟨gf.input_mem_of_pairMember nv,V,nv,bad⟩)

include Z in
theorem vp_mathias_iter_tree_support {w F P X U E G D t C:M.Domain}
    (hw:M.IsOmega w)(space:Fseq_space_d J w X F)
    (pow:M.IsPowerSetOf P F)(gf:M.IsSetFunctionFromTo J G w D)
    (law:∀n V,Rd_entry_d n V G→VpIterTable (M:=M) F P X U E G n V)
    (ult:Maximal_d (ℳ:=M) X U)
    (edge:∀s q v,ChoiceNext E s q v↔M.mem s F∧M.mem q X∧M.mem v F∧Fseq_end_d J w v s q)
    (ct:MathiasTree Z w F X U t C):
    ∃B,M.MemberSubset B F∧M.mem t B∧
      (∀s,M.mem s B↔M.mem s C∧M.MemberSubset t s)∧
      ∀n V,Rd_entry_d n V G→Rd_entry_d t B V:=by
  obtainₛ B,br:=⟪s∈C | t⊆s⟫
  have bF:M.MemberSubset B F:=fun s sb=>(ct.2.2.1 s ((br s).mp sb).1).1
  have tb:=(br t).mpr ⟨ct.2.1,fun _ h=>h⟩
  have st:=vp_finite_iter_stays Z hw pow gf law ult (fun s q sf qx=>by
    obtain ⟨n,nw,sf0⟩:=(space s).mp sf
    obtain ⟨m,v,mw,vf,last⟩:=ZF.fseq_end_exists_l J Z hw nw sf0 qx
    exact ⟨v,(edge s q v).mpr ⟨sf,qx,(space v).mpr ⟨m,mw,vf⟩,last⟩⟩) bF (by
    intro s sb
    obtain ⟨sc,ts⟩:=(br s).mp sb
    obtain ⟨A,au,sons⟩:=ct.2.2.2.2 s sc ts
    refine ⟨A,au,fun q v qa next=>?_⟩
    obtain ⟨_,v',vc,vf,ve⟩:=(sons q).mp qa
    obtain rfl:=fseq_end_rebuild_l J Z.1 ((edge s q v).mp next).2.2.2 ve
    exact (br v).mpr ⟨vc,fun a aa=>ve.subset_l J a (ts a aa)⟩)
  exact ⟨B,bF,tb,br,fun n V nv=>st n V nv t tb⟩

#print axioms vp_finite_iter_stays
#print axioms vp_mathias_iter_tree_support
end UltimateL.HODSeat.RelativeDegree.Vopenka
