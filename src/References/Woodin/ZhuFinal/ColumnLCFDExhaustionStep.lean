import ColumnLCFDGoodness
import YesMetaZFC.SetTheory.Ord.Recursion

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

-- Q is the actual table of all queries, indexed by the literal
-- history, then by the ordinal candidate code, then by the real test.
set_predicate LCQuery / lcQuery_m (Q H c r) in M :=
  ⟪∃V,rd_entry0_sat_l(H,V,Q)∧rd_entry0_sat_l(c,r,V)⟫

set_predicate LCSeen / lcSeen_m (H r) in M :=
  ⟪∃i V,rd_entry0_sat_l(i,V,H)∧r∈V⟫

set_predicate LCFresh / lcFresh_m (Q R H c) in M :=
  ⟪∃r∈R,LCQuery(Q,H,c,r)∧¬LCSeen(H,r)⟫

set_predicate LCStep / lcStep_m (Q R C H U) in M :=
  ⟪(∃c∈C,LCFresh(Q,R,H,c)∧(∀b∈c,¬LCFresh(Q,R,H,b))∧
      (∀r,r∈U↔r∈R∧LCQuery(Q,H,c,r)))∨
    ((∀c∈C,¬LCFresh(Q,R,H,c))∧∀r,¬r∈U)⟫

include Z in
theorem exhaustion_step_exists {Q R C : M.Domain} (oc:M.IsOrdinal C) (H:M.Domain) :
    ∃U,LCStep (M:=M) Q R C H U ∧ ∀V,LCStep (M:=M) Q R C H V→V=U := by
  by_cases h : ∃c,M.mem c C∧LCFresh (M:=M) Q R H c
  · obtainₛ A,ar := ⟪c∈C | LCFresh(Q,R,H,c)⟫
    have ne : ∃c,M.mem c A := by
      obtain ⟨c,cC,hc⟩:=h
      exact ⟨c,(ar c).mpr ⟨cC,hc⟩⟩
    obtain ⟨c,ca,min⟩:=oc.wellOrder.least A (fun b ba=>((ar b).mp ba).1) ne
    have cc := (ar c).mp ca
    have least b (bc:M.mem b c) : ¬LCFresh (M:=M) Q R H b := by
      intro fb
      rcases min b ((ar b).mpr ⟨oc.transitive c cc.1 b bc,fb⟩) with eq|cb
      · exact KP.mem_irrefl_d K c ((Z.1.eq_of_same_members _ _ eq).symm ▸ bc)
      · exact KP.mem_irrefl_d K c ((oc.mem cc.1).transitive b bc c cb)
    obtainₛ U,ur := ⟪r∈R | LCQuery(Q,H,c,r)⟫
    refine ⟨U,.inl ⟨c,cc.1,cc.2,least,ur⟩,?_⟩
    intro V vv
    rcases vv with ⟨b,bC,fb,bmin,vr⟩|⟨no,_⟩
    · rcases oc.wellOrder.linear.compare b bC c cc.1 with eq|bc|cb
      · obtain rfl:=Z.1.eq_of_same_members _ _ eq
        exact Z.1.eq_of_same_members _ _ fun r=>(vr r).trans (ur r).symm
      · exact (least b bc fb).elim
      · exact (bmin c cb cc.2).elim
    · exact (no c cc.1 cc.2).elim
  · obtain ⟨U,empty⟩:=KP.exists_empty K
    refine ⟨U,.inr ⟨fun c cc fc=>h ⟨c,cc,fc⟩,empty⟩,?_⟩
    intro V vv
    rcases vv with ⟨c,cc,fc,_,_⟩|⟨_,no⟩
    · exact (h ⟨c,cc,fc⟩).elim
    · exact Z.1.eq_of_same_members V U fun u=>⟨fun uv=>(no u uv).elim,fun uu=>(empty u uu).elim⟩

noncomputable def lc_step_schema : BinarySchema 3 :=
  ⟨closedₛ lcStep_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩

include Z in
theorem lc_step_read (Q R C H U:M.Domain):
    lc_step_schema.denote (⟨fun i=>[Q,R,C].get i,fun _=>Q⟩:Env M 3) H U ↔
    LCStep (M:=M) Q R C H U := by
  simp only [lc_step_schema,schema_eval,lcStep_sat_l Z.1]
  rfl

include Z in
theorem exhaustion_sequence {Q R C θ : M.Domain} (oC:M.IsOrdinal C) (oθ:M.IsOrdinal θ) :
    ∃F,M.IsRecursiveSequence I (LCStep (M:=M) Q R C) F θ := by
  let ρ:Env M 3:=⟨fun i=>[Q,R,C].get i,fun _=>Q⟩
  have total:M.IsClassFunctionOnTransfiniteSequences I (lc_step_schema.denote ρ) := by
    intro H _
    obtain ⟨U,s,uniq⟩:=exhaustion_step_exists Z (Q:=Q) (R:=R) oC H
    exact ⟨U,(lc_step_read Z ..).mpr s,fun V v=>uniq V ((lc_step_read Z ..).mp v)⟩
  obtain ⟨F,ff,rec⟩:=ZF.recursiveSequence_exists Z I ρ lc_step_schema total oθ
  exact ⟨F,ff,fun a at' U au=>by
    obtain ⟨H,hr,h⟩:=rec a at' U au
    exact ⟨H,hr,(lc_step_read Z ..).mp h⟩⟩

#print axioms exhaustion_step_exists
#print axioms exhaustion_sequence
end UltimateL.RouteCol.LCFD
