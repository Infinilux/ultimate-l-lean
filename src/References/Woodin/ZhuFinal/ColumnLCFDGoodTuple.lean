import ColumnLCFDTupleTarget
import ColumnLCFDStrongNormality
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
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
variable (src:LocalStrongSource Z q p S w d T0)

/-- Genuine countable version of 5.22. One strategic move, irrespective
of the length of the sequence. In particular no countable sequence of
independently chosen good generators is treated as good. -/
theorem strong_source_good_tuple {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {c F:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ)
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 F src.v c) (fo:Ob_d p' F.val)
    (n:Nat) (good:Good (n+1) S w d T0 p'):
    ∃fc:(hb_model_l Z q).Domain,∃pC:M.Domain,
      (hb_model_l Z q).mem fc src.B∧LCTupleRank C src.D c fc F∧
      KPair_d M pC p' fc.val∧Good n S w d T0 pC:=by
  have lift {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.hart.1.mem ct)
  obtain ⟨N,G,U,pc,prog,no,go,uo⟩:=local_proxy_coding_od Z real ord xr deg pair so do' src.af src.adom ct
    ⟨lift src.vo,lift src.bo,co,lift src.ao,lift src.po,lift src.aO,lift src.bO,lift src.tO,lift src.uO⟩
  obtain ⟨α,ac,za⟩:=ff.2.2 src.z src.zw
  obtain ⟨nf,ns⟩:=src.rows c N pc.1 ⟨α,ac⟩
  obtain ⟨X,xx,ne⟩:=tuple_target_exists C src.real src.prod src.inj ff ns
  let ψ:UnarySchema 6:=⟨closedₛ lcTupleTarget_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ:Env L 6:=⟨fun i=>[src.v,src.B,src.Ar,src.J,N,F].get i,fun _=>src.v⟩
  have Xo:Ob_d p' X.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ
      (Fin.cases (lift src.vo) (Fin.cases (lift src.bo) (Fin.cases (lift src.aro) (Fin.cases (lift src.jo)
        (Fin.cases no (Fin.cases fo (fun i=>i.elim0))))))) X
    intro X'
    have sat:ψ.denote ρ X'↔LCTupleTarget (M:=L) src.v src.B src.Ar src.J N F X':=by
      simp only [ψ,schema_eval,lcTupleTarget_sat_l W.1];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun z=>(h z).trans (xx z).symm,fun eq=>eq.symm ▸ xx⟩
  obtain ⟨A,Pre,Sel,p0,_,winner,_,pp,next,sf,hit,sel,selOD⟩:=
    hod_selector_step Z n real ord xr deg pair so do' src.v src.B src.Tfin X src.vw src.dd src.real src.finite (lift src.to') Xo
      (fun r rx=>((xx r).mp rx).1) ne (src.tt.symm ▸ good)
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have wF:VpStrategicWinner Z true S (e.map src.v) (e.map src.B) (e.map src.Tfin) (e.map A) (e.map Pre):=by
    change VpStrategicWinner Z true S src.v.val src.B.val src.Tfin.val A.val Pre.val
    rw [src.vw,src.dd];exact winner
  have cont:=vp_prestrategy_full_down Z W e src.real wF.1
  obtain ⟨raw,prec⟩:=precode_canonical_exists W src.real src.finite src.qfProd src.jfInj src.ze src.zw cont
  have prev:Ob_d p0 p':=(ordered_pair_ob Z pp).1
  have preO:Ob_d p0 Pre.val:=(ordered_pair_ob Z pp).2
  have old0:Ob_d p0 p:=ob_trans_l Z prev old
  have lift0 {a:M.Domain} (h:Ob_d p a):Ob_d p0 a:=ob_trans_l Z old0 h
  have so0:=ob_trans_l Z prev so
  have do0:=ob_trans_l Z prev do'
  let τ:UnarySchema 7:=⟨closedₛ lcPrecodeCanonical_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7)⟩
  let η:Env L 7:=⟨fun i=>[src.v,src.B,src.Tfin,src.Qf,src.Jf,src.z,Pre].get i,fun _=>src.v⟩
  have rawO:Ob_d p0 raw.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so0 do0 τ η
      (Fin.cases (lift0 src.vo) (Fin.cases (lift0 src.bo) (Fin.cases (lift0 src.to') (Fin.cases (lift0 src.qfO)
        (Fin.cases (lift0 src.jfO) (Fin.cases (lift0 src.zo) (Fin.cases preO (fun i=>i.elim0)))))))) raw
    intro r
    have sat:τ.denote η r↔LCPrecodeCanonical W src.v src.B src.Tfin src.Qf src.Jf src.z r Pre:=by
      simp only [τ,schema_eval,lcPrecodeCanonical_sat_l W];rfl
    exact sat.trans ⟨fun h=>precode_canonical_unique W src.real h prec,fun eq=>eq.symm ▸ prec⟩
  obtain ⟨fc,tag,fcO⟩:=local_eta_tag_od Z real ord xr deg pair so0 do0 src.real src.ow prec.1.1
    (lift0 src.vo) (lift0 src.bo) (lift0 src.oo) rawO
  obtain ⟨fcr,k,kr,kc,split⟩:=tag
  have sc:LCSelectorCode W src.v src.B src.Tfin src.Qf src.Jf raw Sel:=⟨Pre,prec.1,sel⟩
  have tuple:LCTupleRank C src.D c fc F:=(tuple_rank_read C src.real.1 src.af src.pad src.packet src.arith src.md ct
    fcr kr prec.1.1 split pc.1 sc).mpr ⟨ff,.inr ⟨kc src.z src.zw,?_⟩⟩
  · obtain ⟨pC,pairC,gc⟩:=selector_retains_good Z pp next fcO
    exact ⟨fc,pC,fcr,tuple,pairC,src.tt ▸ gc⟩
  · intro i iw α ia y yt r yr z zr col
    have top:∀b,M.mem b d→RelLe S b y.val:=((src.top y.val).mp (e.mem.mpr yt)).2
    exact ((xx r).mp (hit y r yr top)).2 i iw α ia z zr col
end
#print axioms strong_source_good_tuple
end UltimateL.RouteCol.LCFD
