import UBEffectiveCodedPoset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M V:Structure.{0}} (Z:M.Models ZF) (W:V.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 3500000

include Z W in
/-- Literal old-real-coded forcing is common along full maps preserving all fixed parameters, even with extra ambient reals. -/
theorem eff_coded_common (e:FullMap V M) {w R H F N idx o:V.Domain}
    {Q O:M.Domain} (typed:∀r,V.mem r R→V.IsSetFunctionFromTo I r w w)
    (np:Npair_d I w N)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z (e.map w) (e.map R) (e.map H) (e.map F) (e.map N) T∧EffOldTreeCode (e.map w) (e.map R) (e.map F) (e.map idx) (e.map o) T)
    (orr:∀T U,Rd_entry_d T U O↔M.mem T Q∧M.mem U Q∧EffAnalyticIncl Z (e.map R) (e.map F) (e.map N) T U)
    (orel:M.IsSetRelation J O):
    ∃Q0 O0:V.Domain,e.map Q0=Q∧e.map O0=O∧Cond_order_d V Q0 O0 Q0∧
      (∀T,V.mem T Q0↔EffAnalyticOnly W w R H F N T∧EffOldTreeCode w R F idx o T)∧
      (∀T U,Rd_entry_d T U O0↔V.mem T Q0∧V.mem U Q0∧EffAnalyticIncl W R F N T U):=by
  obtain ⟨Q0,O0,q0,o0,order,rel⟩:=eff_coded_poset_exists W (w:=w) (R:=R) (H:=H) (F:=F) (N:=N) (idx:=idx) (o:=o)
  have eqQ:e.map Q0=Q:=by
    apply Z.1.eq_of_same_members
    intro T
    constructor
    · intro tq
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q0 T).mp tq
      exact (qr _).mpr ⟨(eff_analytic_only_typed_image Z W e typed np).mp ((q0 T0).mp tq0).1,(eff_old_tree_code_image Z W e).mp ((q0 T0).mp tq0).2⟩
    · intro tq
      obtain ⟨T0,et⟩:=eff_old_coded_tree_capture Z W e ((qr T).mp tq).1.1.1 ((qr T).mp tq).2
      subst T
      exact e.mem.mpr ((q0 T0).mpr ⟨(eff_analytic_only_typed_image Z W e typed np).mpr ((qr _).mp tq).1,(eff_old_tree_code_image Z W e).mpr ((qr _).mp tq).2⟩)
  have imrel:M.IsSetRelation J (e.map O0):=relation_image_l K0 K e.map e.full rel
  have eqO:e.map O0=O:=by
    apply imrel.eq_of_pairMember_iff Z.1 orel
    intro T U
    constructor
    · intro tu
      obtain ⟨T0,U0,t0,rfl,rfl⟩:=(image_entries_l e.map e.full rel T U).mp tu
      obtain ⟨tq,uq,sub⟩:=(o0 T0 U0).mp t0
      exact (orr _ _).mpr ⟨eqQ ▸ e.mem.mpr tq,eqQ ▸ e.mem.mpr uq,(eff_analytic_incl_typed_image Z W e typed np).mp sub⟩
    · intro tu
      obtain ⟨tq,uq,sub⟩:=(orr T U).mp tu
      obtain ⟨T0,tq0,rfl⟩:=(e.full Q0 T).mp (eqQ.symm ▸ tq)
      obtain ⟨U0,uq0,rfl⟩:=(e.full Q0 U).mp (eqQ.symm ▸ uq)
      exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 T0 U0 O0).mp
        ((o0 T0 U0).mpr ⟨tq0,uq0,(eff_analytic_incl_typed_image Z W e typed np).mpr sub⟩)
  exact ⟨Q0,O0,eqQ,eqO,order,q0,o0⟩

#print axioms eff_coded_common
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
