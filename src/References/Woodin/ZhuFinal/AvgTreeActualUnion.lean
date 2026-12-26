import AvgTreeOrdinalUnion

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

theorem avg_fields_indexed_read {w D Λ Y F UG KG G C i δ B FB T:M.Domain}
    (gr:∀i p,Rd_entry_d i p G↔M.mem i C∧AvgIndexedPack Z w D Λ Y F UG KG i p)
    (a:AvgFields G i δ B FB T):
    ∃U Kt,Rd_entry_d i U UG∧Rd_entry_d i Kt KG∧AvgTreeSpec Z w D Λ U Y F Kt δ B FB T:=by
  obtain ⟨p,h,j,ip,hp,jp,pp⟩:=a
  obtain ⟨_,U,Kt,iu,ik,ξ,V,FV,S,k,l,sp,kp,lp,qp⟩:=(gr i p).mp ip
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp qp
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M jp lp
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M hp kp
  exact ⟨U,Kt,iu,ik,sp⟩

/-- Actual finite-iterate family, collecting all take-one-finite-iterate
    branches without any global selection of leaves or sections. The
    ordinal alphabet may exceed Θ; no smallness assertion is used. -/
theorem avg_actual_indexed_union {w D Λ Y F I C UY KY UG KG:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)(ord:M.IsOrdinal Λ)(ne:∃z,M.mem z Λ)
    (yp:M.IsCartesianProduct J Y w Λ)(fs:Fseq_space_d J w Y F)
    (prod:M.IsCartesianProduct J C I w)
    (uf:M.IsSetFunctionFromTo J UG C UY)(kf:M.IsSetFunctionFromTo J KG C KY)
    (valid:∀i U Kt,Rd_entry_d i U UG→Rd_entry_d i Kt KG→
       Maximal_d (ℳ:=M) D U∧FilterZF.Cc_d w D U∧M.IsSetFunction J Kt∧
       (∀d t,Rd_entry_d d t Kt→Tree_d F t)):
    ∃Ω Q FW V H,M.IsOrdinal Ω∧M.IsCartesianProduct J Q w Ω∧Fseq_space_d J w Q FW∧
      M.IsSetFunctionFromTo J H I V∧
      (∀s T,Rd_entry_d s T H→Tree_d FW T∧
        ∀x,M.IsSetFunctionFromTo J x w w→
          (Tp_projection_d J w w Q FW T x↔
            ∃n i U Kt A,M.mem n w∧KPair_d M i s n∧
              Rd_entry_d i U UG∧Rd_entry_d i Kt KG∧M.mem A U∧
              ∀d,M.mem d A→∃t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x)):=by
  obtain ⟨P,G,gf,gr⟩:=avg_indexed_family Z hw dc ord ne yp fs uf kf valid
  have full i (ic:M.mem i C):∃δ B FB T,AvgFields G i δ B FB T:=by
    obtain ⟨p,_,ip⟩:=gf.2.2 i ic
    obtain ⟨_,U,Kt,iu,ik,δ,B,FB,T,h,j,sp,hp,jp,pp⟩:=(gr i p).mp ip
    exact ⟨δ,B,FB,T,p,h,j,ip,hp,jp,pp⟩
  have row i δ B FB T (a:AvgFields G i δ B FB T):
      M.IsOrdinal δ∧M.IsCartesianProduct J B w δ∧Fseq_space_d J w B FB∧Tree_d FB T∧
      ∃U Kt,Rd_entry_d i U UG∧Rd_entry_d i Kt KG∧
       ∀x,M.IsSetFunctionFromTo J x w w→
         (Tp_projection_d J w w B FB T x↔
           ∃A,M.mem A U∧∀d,M.mem d A→∃t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x):=by
    obtain ⟨U,Kt,iu,ik,sp⟩:=avg_fields_indexed_read Z gr a
    obtain ⟨ultra,cc,kt,trs⟩:=valid i U Kt iu ik
    obtain ⟨ξ,V,GV,S,sp',oξ,vp,vs,st,read⟩:=avg_actual_tree Z hw dc ord ne ultra cc yp fs kt trs
    obtain ⟨rfl,rfl,rfl,rfl⟩:=avg_tree_spec_unique Z sp sp'
    exact ⟨oξ,vp,vs,st,U,Kt,iu,ik,read⟩
  obtain ⟨Ω,Q,FW,V,H,oΩ,qp,ws,hf,hread⟩:=avg_ordinal_union_family Z hw gf prod full
    (fun i δ B FB T a=>let h:=row i δ B FB T a;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
  refine ⟨Ω,Q,FW,V,H,oΩ,qp,ws,hf,?_⟩
  intro s T st
  obtain ⟨tt,pr⟩:=hread s T st
  refine ⟨tt,fun x xf=>(pr x).trans ⟨?_,?_⟩⟩
  · rintro ⟨n,i,δ,B,FB,Vt,nw,is,a,tx⟩
    obtain ⟨_,_,_,_,U,Kt,iu,ik,read⟩:=row i δ B FB Vt a
    obtain ⟨A,au,all⟩:=(read x xf).mp tx
    exact ⟨n,i,U,Kt,A,nw,is,iu,ik,au,all⟩
  · rintro ⟨n,i,U,Kt,A,nw,is,iu,ik,au,all⟩
    obtain ⟨δ,B,FB,Vt,a⟩:=full i (uf.input_mem_of_pairMember iu)
    obtain ⟨_,_,_,_,U',Kt',iu',ik',read⟩:=row i δ B FB Vt a
    obtain rfl:=uf.1.2 i U' U iu' iu
    obtain rfl:=kf.1.2 i Kt' Kt ik' ik
    exact ⟨n,i,δ,B,FB,Vt,nw,is,a,(read x xf).mpr ⟨A,au,all⟩⟩

#print axioms avg_fields_indexed_read
#print axioms avg_actual_indexed_union
end UltimateL.RouteCol.AvgTree
