import AvgTreeSyncBranch

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate AvgSyncTree / avgSyncTree_m (F l r T S U) in M using J,Z.1 :=
  ⟪∀p,p∈U↔p∈F∧(∃q∈T,fseq_recode_sat_l(l,p,q))∧
      ∃q∈S,fseq_recode_sat_l(r,p,q)⟫

theorem avg_sync_tree_unique {F l r T S U V:M.Domain}
    (a:AvgSyncTree Z F l r T S U)(b:AvgSyncTree Z F l r T S V):U=V:=
  Z.1.eq_of_same_members U V (fun p=>(a p).trans (b p).symm)

/-- Canonical actual intersection tree on synchronized letters. Every
    branch corresponds to two full branches with the SAME projected real. -/
theorem avg_sync_tree_exists {w Ω P Y Q F W l r T S:M.Domain}
    (hw:M.IsOmega w)
    (pp:M.IsCartesianProduct J P Ω Ω)(yp:M.IsCartesianProduct J Y w P)
    (qp:M.IsCartesianProduct J Q w Ω)
    (fs:Fseq_space_d J w Y F)(ws:Fseq_space_d J w Q W)
    (lf:M.IsSetFunctionFromTo J l Y Q)(rf:M.IsSetFunctionFromTo J r Y Q)
    (lr:∀v p,Rd_entry_d v p l↔M.mem v Y∧AvgSyncL v p)
    (rr:∀v p,Rd_entry_d v p r↔M.mem v Y∧AvgSyncR v p)
    (tt:Tree_d W T)(st:Tree_d W S):
    ∃U,AvgSyncTree Z F l r T S U∧Tree_d F U∧
      ∀x,Tp_projection_d J w w Y F U x↔
        Tp_projection_d J w w Q W T x∧Tp_projection_d J w w Q W S x:=by
  obtain ⟨L,pl⟩:=tr_pull_exists_l J Z l F T
  obtain ⟨R,pr⟩:=tr_pull_exists_l J Z r F S
  obtain ⟨U,ui⟩:=tree_inter_exists_l Z L R
  have law:AvgSyncTree Z F l r T S U:=by
    intro p
    exact (ui p).trans ⟨fun ⟨lp,rp⟩=>⟨((pl p).mp lp).1,((pl p).mp lp).2,((pr p).mp rp).2⟩,
      fun ⟨pf,lt,rt⟩=>⟨(pl p).mpr ⟨pf,lt⟩,(pr p).mpr ⟨pf,rt⟩⟩⟩
  refine ⟨U,law,tree_inter_l (pl.tree_l J Z lf fs ws tt) (pr.tree_l J Z rf fs ws st) ui,?_⟩
  intro x
  constructor
  · rintro ⟨b,bf,br,bx⟩
    obtain ⟨q,qf,recL⟩:=ZF.fseq_compose_l J Z lf bf
    obtain ⟨v,vf,recR⟩:=ZF.fseq_compose_l J Z rf bf
    have bl:Branch_d F L b:=fun p pf pb=>((ui p).mp (br p pf pb)).1
    have br':Branch_d F R b:=fun p pf pb=>((ui p).mp (br p pf pb)).2
    exact ⟨⟨q,qf,(pl.branch_l J Z hw lf fs ws bf recL).mp bl,
      (avg_sync_left_iff Z lf bf recL (fun _ _ h=>avg_sync_left_keep lr h)).mp bx⟩,
      ⟨v,vf,(pr.branch_l J Z hw rf fs ws bf recR).mp br',
      (avg_sync_left_iff Z rf bf recR (fun _ _ h=>avg_sync_right_keep rr h)).mp bx⟩⟩
  · rintro ⟨⟨b,bf,bt,bx⟩,⟨c,cf,ct,cx⟩⟩
    obtain ⟨v,vf,recL,recR⟩:=avg_sync_branch_join Z pp yp qp lf rf lr rr bf cf bx cx
    have vl:=(pl.branch_l J Z hw lf fs ws vf recL).mpr bt
    have vr:=(pr.branch_l J Z hw rf fs ws vf recR).mpr ct
    exact ⟨v,vf,fun p pf pv=>(ui p).mpr ⟨vl p pf pv,vr p pf pv⟩,
      (avg_sync_left_iff Z lf vf recL (fun _ _ h=>avg_sync_left_keep lr h)).mpr bx⟩

#print axioms avg_sync_tree_unique
#print axioms avg_sync_tree_exists
end UltimateL.RouteCol.AvgTree
