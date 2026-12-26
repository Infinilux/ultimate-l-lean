import UBBooleanGateSemantics
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem boolean_live_branch {w Y h τ F T k H U a b c d dleft E N L x V q : M.Domain}
    (D : BoolDiagram Z w Y h τ F T k H U a b c d dleft E N L)
    (sem : Bsem_d I U E N L x V)
    (hw : M.IsOmega w) (space : Fseq_space_d I w Y F)
    (left : Tp_left_d I Y w dleft)
    (qf : M.IsSetFunctionFromTo I q w Y) (br : Branch_d F T q)
    (xq : M.IsLeftFunctionProjection I x q w w) :
    ∀ α, M.mem α H → ∀ s, M.mem s T → M.MemberSubset s q → BoolTrue Z h c α s V := by
  have live α hα s hs := (bool_diagram_semantics Z D sem α hα s hs).2.2.2
  have xrec := (left.projection_l I Z qf).mpr xq
  obtainₛ B,read := ⟪α ∈ H | ∃ s ∈ T, s ⊆ q ∧ ¬ BoolTrue(h,c,α,s,V)⟫
  classical
  intro α αH s st sq
  apply Classical.byContradiction
  intro ns
  obtain ⟨γ,γB,min⟩ := KP.mem_minimal_exists_d K ⟨α,(read α).mpr ⟨αH,s,st,sq,ns⟩⟩
  obtain ⟨γH,t,tt,tq,nt⟩ := (read γ).mp γB
  obtain ⟨n,nw,tf⟩ := (space t).mp (D.sourceSub t tt)
  obtain ⟨y,yf,yr⟩ := ZF.fseq_compose_l I Z left.1 tf
  have comp : SuslinCompatible Z dleft t x := ⟨y,yr,yr.mono_l I xrec tq⟩
  apply nt
  refine (live γ γH t tt).mpr ⟨comp,fun β bl =>?_⟩
  obtain ⟨m,succ,mw⟩ := hw.1.2 n nw
  obtain ⟨r,rf,rr,_⟩ := ds_prefix_l I Z hw qf mw
  have rs := (ds_restrict_iff_l I rf qf.1).mp rr
  have rt := br r ((space r).mpr ⟨m,mw,rf⟩) rs
  have tr : M.MemberSubset t r := by
    have tqres := (ds_restrict_iff_l I tf qf.1).mpr tq
    exact ds_prefix_mono_l I tf rf.1 tqres rr (fun k kn => (succ k).mpr (.inl kn))
  have step : Tb_step_d w Y t r :=
    ⟨n,nw,m,mw,fn0_of_function_l K tf,fn0_of_function_l K rf,succ,tr⟩
  refine ⟨r,rt,step,Classical.byContradiction fun bad=>?_⟩
  exact min β ((read β).mpr ⟨D.stageBound.transitive γ γH β bl,r,rt,rs,bad⟩) bl

include Z in
theorem boolean_live_rank {w Y h τ F T k H U a b c d dleft E N L x V S ξ G : M.Domain}
    (D : BoolDiagram Z w Y h τ F T k H U a b c d dleft E N L)
    (sem : Bsem_d I U E N L x V)
    (sc : SuslinSection Z dleft T x S) (rank : Cg_rank_d w Y S ξ G) :
    ∀ α, M.mem α H → ∀ s, M.mem s T →
      ∀ r, Rd_entry_d s r G → M.mem r α → ¬ BoolTrue Z h c α s V := by
  have live α hα s hs := (bool_diagram_semantics Z D sem α hα s hs).2.2.2
  obtainₛ B,read := ⟪r ∈ ξ | ∃ α ∈ H, ∃ s ∈ T, rd_entry0_sat_l(s,r,G) ∧ r ∈ α ∧ BoolTrue(h,c,α,s,V)⟫
  classical
  intro α αH s st r sr rα sv
  have rb := (read r).mpr ⟨(rank.function.bound_l sr).2,α,αH,s,st,sr,rα,sv⟩
  obtain ⟨m,mb,min⟩ := KP.mem_minimal_exists_d K ⟨r,rb⟩
  obtain ⟨mξ,δ,δH,t,tt,tm,mδ,tv⟩ := (read m).mp mb
  obtain ⟨_,step⟩ := (live δ δH t tt).mp tv
  obtain ⟨u,ut,tu,uv⟩ := step m mδ
  have mH := D.stageBound.transitive δ δH m mδ
  obtain ⟨comp,_⟩ := (live m mH u ut).mp uv
  have us := (sc u).mpr ⟨ut,comp⟩
  obtain ⟨j,jξ,uj⟩ := rank.function.2.1 u us
  have jm := rank.decrease t u m j tm uj tu
  exact min j ((read j).mpr ⟨jξ,m,mH,u,ut,uj,jm,uv⟩) jm

#print axioms boolean_live_branch
#print axioms boolean_live_rank
end UltimateL.HODSeat.UBScaleSource
