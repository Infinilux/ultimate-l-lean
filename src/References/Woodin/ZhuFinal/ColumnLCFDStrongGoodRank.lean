import ColumnLCFDStrongAbove
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 750000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)

theorem strong_source_ordinal_od {p':M.Domain} {c:(hb_model_l Z q).Domain}
    (oc:(hb_model_l Z q).IsOrdinal c):Ob_d p' c.val := by
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  exact ob_ordinal_l Z p' ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp oc)

variable (src:LocalStrongSource Z q p S w d T0)
/-- One genuine additional strategic move chooses a valid real
generator of the given ordinal rank; the original one stopped source
is not rebuilt as the parameter gets stronger. -/
theorem strong_source_good_rank {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {c i:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (ic:(hb_model_l Z q).mem i c)
    (n:Nat) (good:Good (n+1) S w d T0 p'):
    ∃fc Sel:(hb_model_l Z q).Domain,∃pC:M.Domain,
      (hb_model_l Z q).mem fc src.B∧LCSelectorCode W src.v src.B src.Tfin src.Qf src.Jf fc Sel∧
      (hb_model_l Z q).IsSetFunctionFromTo I0 Sel src.B src.B∧LCProxyCodeRank C src.D c fc i∧
      KPair_d M pC p' fc.val∧Good n S w d T0 pC:=by
  have oc:=src.hart.1.mem ct
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') oc
  have liftOD {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  obtain ⟨N,G,U,pc,prog,no,go,uo⟩:=local_proxy_coding_od Z real ord xr deg pair so do' src.af src.adom ct
    ⟨liftOD src.vo,liftOD src.bo,co,liftOD src.ao,liftOD src.po,liftOD src.aO,liftOD src.bO,liftOD src.tO,liftOD src.uO⟩
  obtain ⟨nf,ns⟩:=src.rows c N pc.1 ⟨i,ic⟩
  obtain ⟨fc,Sel,pC,fr,sc,sf,hit,pp,gnew⟩:=
    local_good_rank_code Z n real ord xr deg pair so do' src.vw src.dd src.real src.finite src.qfProd src.jfInj
      src.top src.ze src.zw oc ic nf ns ⟨no,liftOD src.to',liftOD src.qfO,liftOD src.jfO⟩ (src.tt.symm ▸ good)
  have rank:LCProxyCodeRank C src.D c fc i:=
    (proxy_code_rank_read C src.real.1 src.af src.pad src.packet src.md ct pc.1 sc).mpr ⟨ic,hit⟩
  exact ⟨fc,Sel,pC,fr,sc,sf,rank,pp,src.tt ▸ gnew⟩

end
#print axioms strong_source_good_rank
end UltimateL.RouteCol.LCFD
