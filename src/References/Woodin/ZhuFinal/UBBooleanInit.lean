import UBBooleanLiveProof
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
open YesMetaZFC.Model.Forcing.Internal
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Pmax
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem actual_boolean_diagram {w Y h τ F T H R dleft : M.Domain}
    (hw : M.IsOmega w) (bij : M.IsSetBijectionFromTo I h τ F)
    (oτ : M.IsOrdinal τ) (oH : M.IsOrdinal H)
    (space : Fseq_space_d I w Y F) (reals : Fseq_space_d I w w R)
    (tree : Tree_d F T) (left : Tp_left_d I Y w dleft) :
    ∃ κ k U a b c d E N L, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧
      BoolDiagram Z w Y h τ F T k H U a b c d dleft E N L := by
  obtain ⟨a,ae,aw⟩ := hw.1.1
  obtain ⟨b,bs,bw⟩ := hw.1.2 a aw
  obtain ⟨c,cs,cw⟩ := hw.1.2 b bw
  obtain ⟨d,ds,dw⟩ := hw.1.2 c cw
  obtain ⟨κ,U,oκ,uκ,states⟩ := bool_state_carrier Z bij oτ (hw.isOrdinal K) oH tree.1
  obtain ⟨E,wf,edges⟩ := bool_edge_relation Z (κ:=κ) bij bs.predecessor_mem cs.predecessor_mem ds.predecessor_mem states
  obtain ⟨N,L,lf,neg,labels,total⟩ := bool_literals Z bij left space reals tree.1 states
  have labelRead p v : Rd_entry_d p v L ↔ M.mem p U ∧ BoolLiteral Z h a dleft p v := by
    refine (labels p v).trans (and_congr_right fun pu=>⟨And.right,fun lit=>⟨?_,lit⟩⟩)
    obtain ⟨α,s,pa,rc⟩ := lit
    obtain ⟨j,jw,β,βH,t,tt,pt⟩ := (states p).mp pu
    obtain ⟨rfl,rfl,rfl⟩ := bool_address_inj Z bij pa pt
    obtain ⟨n,nw,sfn⟩ := (space s).mp (tree.1 s tt)
    exact (reals v).mpr ⟨n,nw,rc.function_l I Z left.1 sfn⟩
  exact ⟨κ,w,U,a,b,c,d,E,N,L,oκ,uκ,
    ⟨bij,oτ,hw.isOrdinal K,oH,tree.1,aw,bw,cw,dw,bs.predecessor_mem,cs.predecessor_mem,ds.predecessor_mem,
      states,wf,edges,lf,neg,labelRead,fun p α s pu pa=>total p a α s pu pa rfl⟩⟩

include Z in
/-- Every real projection of an arbitrary actual ordinal tree has
one wellfounded infinitary Boolean diagram. The source tree can
have branches; only the new ordinal-stage graph is wellfounded. -/
theorem suslin_boolean_diagram_of_dictionary {w A Y F T R h τ : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (real : Baire_d I w A)
    (prod : M.IsCartesianProduct I Y w R)
    (space : Fseq_space_d I w Y F)
    (tree : Tree_d F T) (bij : M.IsSetBijectionFromTo I h τ F)
    (oτ : M.IsOrdinal τ) :
    ∃ κ U E N L p, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧ M.mem p U ∧ Wf_rel_d U E ∧
      ∀ x, M.mem x A → ∀ V, Bsem_d I U E N L x V →
        (M.mem p V ↔ Tp_projection_d I w w Y F T x) := by
  classical
  obtain ⟨dleft,left⟩ := tp_left_l I Z prod
  obtain ⟨Re,reals⟩ := ZF.fseq_space_exists_l I Z hw w
  by_cases ne : ∃ s, M.mem s T
  · obtain ⟨r,re,rw⟩ := hw.1.1
    have root : M.mem r T := by
      obtain ⟨s,st⟩ := ne
      exact tree.2 s st r ((space r).mpr ⟨r,rw,ds_empty_fun_l I re⟩) (fun z zr=>(re z zr).elim)
    obtainₛ B,cut := ⟪x ∈ A | ¬ Tp_projection_d(w,w,Y,F,T,x)⟫
    obtain ⟨Θ,oΘ,uniform⟩ := suslin_uniform_section_rank Z hw dc real left space reals tree cut
    obtain ⟨H,oH,succ⟩ := KP.ordinal_successor_l K oΘ
    obtain ⟨κ,k,U,a,b,c,d,E,N,L,oκ,uκ,D⟩ := actual_boolean_diagram Z hw bij oτ oH space reals tree left
    obtain ⟨p,pu,pa⟩ := diagram_address Z D D.cK succ.predecessor_mem root
    refine ⟨κ,U,E,N,L,p,oκ,uκ,pu,D.well,fun x xr V sem=>?_⟩
    refine (bool_true_at Z bij pa).symm.trans ⟨?_,?_⟩
    · intro live
      apply Classical.byContradiction
      intro no
      obtain ⟨ξ,S,G,ξΘ,sc,rk⟩ := uniform x ((cut x).mpr ⟨xr,no⟩)
      have cr := (bool_diagram_semantics Z D sem Θ succ.predecessor_mem r root).2.2.2.mp live |>.1
      have rs := (sc r).mpr ⟨root,cr⟩
      obtain ⟨j,jξ,rj⟩ := rk.function.2.1 r rs
      have jΘ := oΘ.transitive ξ ξΘ j jξ
      exact boolean_live_rank Z D sem sc rk Θ succ.predecessor_mem r root j rj jΘ live
    · rintro ⟨q,qf,br,xq⟩
      exact boolean_live_branch Z D sem hw space left qf br xq Θ succ.predecessor_mem r root (fun z zr=>(re z zr).elim)
  · obtain ⟨r,empty,rw⟩ := hw.1.1
    obtain ⟨κ,oκ,rs⟩ := KP.ordinal_successor_l K ((hw.isOrdinal K).mem rw)
    have wf : Wf_rel_d κ r := by
      intro B sub neB
      obtain ⟨z,zB⟩ := neB
      exact ⟨z,zB,fun y _ ⟨p,_,pr⟩=>empty p pr⟩
    refine ⟨κ,κ,r,r,r,r,oκ,fun _ h=>h,rs.predecessor_mem,wf,fun x xr V sem=>?_⟩
    constructor
    · intro rv
      have h := (bsem_node_l I sem rs.predecessor_mem).mp rv
      rcases h with ⟨s,⟨p,_,pr⟩,_⟩|⟨n,_⟩|⟨_,q,qu,⟨p,_,pr⟩,_⟩
      · exact (empty p pr).elim
      · exact (empty r n).elim
      · exact (empty p pr).elim
    · rintro ⟨q,qf,br,xq⟩
      obtain ⟨z,ze,zw⟩ := hw.1.1
      exact (ne ⟨z,br z ((space z).mpr ⟨z,zw,ds_empty_fun_l I ze⟩) (fun p zp=>(ze p zp).elim)⟩).elim

#print axioms suslin_boolean_diagram_of_dictionary
end UltimateL.HODSeat.UBScaleSource
