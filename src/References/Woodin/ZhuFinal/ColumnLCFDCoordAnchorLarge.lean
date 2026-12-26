import ColumnLCFDCoordAnchorCore
import ColumnLCFDScalarBridge

namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 6000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem coord_anchor_large {c n a f F i α fc B V:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ)
    (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n E.base.T.κ a)
    (ia:Rd_entry_d i α a) (asub:(hb_model_l Z q).MemberSubset a F)
    (fr:(hb_model_l Z q).mem f E.base.B) (rank:LCTupleRank C E.base.D c f F)
    (fcr:(hb_model_l Z q).mem fc E.base.B) (scalar:LCProxyCodeRank C E.base.D c fc α)
    (read:LCCoordAnchor C E.base.D E.base.T.H E.base.T.len f a i B)
    (pay:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len B V)
    (det:Det_d I0 E.base.v E.base.B E.base.Tfin V):
    StrongStageLarge Z E.base c B:=by
  have ak:=(na.bound_l ia).2
  have iw:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i (na.bound_l ia).1
  have iF:Rd_entry_d i α F:=by obtain ⟨p,pa,pm⟩:=ia;exact ⟨p,pa,asub p pm⟩
  obtain ⟨tag,tagSpec⟩:=eta_tag_exists W E.base.real E.base.zw fcr
  obtain ⟨G,grank,gconst⟩:=scalar_tuple Z E.base fcr tagSpec scalar
  obtain ⟨A0,al,ar⟩:=scalar_anchor_large Z E ct fcr ak scalar
  obtain ⟨B0,bl,br⟩:=strong_tuple_compare_large Z E ct fr tagSpec.1 rank grank
  have hZF:(hb_model_l Z q).Models ZF:=W
  have hKP:=ZF.modelsKP hZF
  obtainₛ Bc,bcr:=⟪j∈E.base.T.len | j∉B⟫
  rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) (fun j h=>((read j).mp h).1) bcr pay det with yes|bad
  · exact yes
  · obtain ⟨j,jj,ja,jb,jc⟩:=source_claim_three Z E.base ct A0 B0 Bc al bl bad
    obtain ⟨s⟩:=E.base.T.stage j jj
    obtain ⟨G',grank',gconst'⟩:=scalar_tuple Z E.base fcr tagSpec (ar j ja s)
    obtain ⟨F',G'',rank',grank'',cmp⟩:=br j jb s
    obtain rfl:=strong_tuple_unique Z E grank' grank''
    obtain ⟨γ,γc,iF'⟩:=(strong_tuple_type Z E rank').2.2 i iw
    have eq:γ=α:=(cmp i iw E.base.z E.base.zw α α γ α iF (gconst E.base.z E.base.zw) iF' (gconst' E.base.z E.base.zw)).1.mp rfl
    exact (((bcr j).mp jc).2 ((coord_anchor_read C E.base.T jj s read).mpr ⟨F',α,rank',ia,eq ▸ iF'⟩)).elim

end
#print axioms coord_anchor_large
end UltimateL.RouteCol.LCFD
