import AvgTreeBase
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000
include Z in
theorem avg_tree_closed {w B Y F X U Kt k FB T:M.Domain}
    (fs:Fseq_space_d J w Y F)(bs:Fseq_space_d J w B FB)
    (source:∀ d t,Rd_entry_d d t Kt→Tree_d F t)
    (law:∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p):
    Tree_d FB T:=by
  refine ⟨fun p pt=>((law p).mp pt).1,?_⟩
  intro p pt p' p'B sub
  obtain ⟨_,n,nw,pf,H,hf,rank,A,au,good⟩:=(law p).mp pt
  obtain ⟨m,mw,p'f⟩:=(bs p').mp p'B
  have pfn:=fn0_function_l K pf
  have hfn:=fn0_function_l K hf
  have mn:M.MemberSubset m n:=by
    intro i im
    obtain ⟨v,_,iv⟩:=p'f.2.2 i im
    exact pfn.input_mem_of_pairMember (show Rd_entry_d i v p from ⟨_,iv.choose_spec.1,sub _ iv.choose_spec.2⟩)
  have pr: M.IsRestrictionOf J p' p m:=(ds_restrict_iff_l J p'f pfn.1).mpr sub
  obtainₛ H',hr:=⟪H ↾ m⟫ using J
  have H'f:=hr.isSetFunctionFromTo hfn mn
  refine (law p').mpr ⟨p'B,m,mw,fn0_of_function_l K p'f,H',fn0_of_function_l K H'f,
    avg_rank_restrict Z pr hr rank,A,au,?_⟩
  intro d da
  obtain ⟨t,dt,q,qF,qt,qf,edge⟩:=good d da
  obtainₛ q',qr:=⟪q ↾ m⟫ using J
  have q'f:=qr.isSetFunctionFromTo (fn0_function_l K qf) mn
  have q'F: M.mem q' F:=(fs q').mpr ⟨m,mw,q'f⟩
  exact ⟨t,dt,q',q'F,(source d t dt).2 q qt q' q'F
    ((ds_restrict_iff_l J q'f (fn0_function_l K qf).1).mp qr),
    fn0_of_function_l K q'f,avg_local_restrict Z pr hr qr edge⟩

#print axioms avg_tree_closed
end UltimateL.RouteCol.AvgTree
