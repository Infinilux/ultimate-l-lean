import ColumnLCFDPrecodeExists
import ColumnLCFDProxySelectedRows
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Actual one-move good uniform-program selector. Top-degree
rows alone are guaranteed to select safe codes; a separate finite
reader above collects exactly those rows. -/
theorem local_good_program_selector {S w R x d q p:M.Domain} (n:Nat)
    (real:Baire_d I w R) (ord:∀b,M.mem b S→M.IsOrdinal b)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B Top T Qf Jf z eta0 Gnorm U target e0:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (space:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (prod:(hb_model_l Z q).IsCartesianProduct (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Qf T T)
    (inj:(hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Jf Qf v)
    (top:VpTopDegree S d Top.val)
    (zo:∀b,¬(hb_model_l Z q).mem b z) (zv:(hb_model_l Z q).mem z v)
    (er:(hb_model_l Z q).mem e0 B)
    (safe:GhSafe (M:=hb_model_l Z q) B U target e0)
    (hits:∀i,(hb_model_l Z q).mem i eta0→GhMeets (M:=hb_model_l Z q) B Gnorm U e0 i)
    (od:Ob_d p eta0.val∧Ob_d p Gnorm.val∧Ob_d p U.val∧Ob_d p target.val∧Ob_d p T.val∧Ob_d p Qf.val∧Ob_d p Jf.val)
    (good:Good (n+1) S w d T.val p):
    ∃X code G:(hb_model_l Z q).Domain,∃pC:M.Domain,
      LCProgramGoodTarget (M:=hb_model_l Z q) B eta0 Gnorm U target X∧
      (hb_model_l Z q).mem code B∧LCSelectorCode (hb_model_zf_l Z q) v B T Qf Jf code G∧
      (hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) G B B∧
      (∀y,(hb_model_l Z q).mem y Top→∀r,Rd_entry_d y r G→(hb_model_l Z q).mem r X)∧
      KPair_d M pC p code.val∧Good n S w d T.val pC:=by
  let H:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap H M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨etao,gno,uo,targO,to',qo,jo⟩:=od
  have bo:Ob_d p B.val:=dd.symm ▸ do'
  have vo:Ob_d p v.val:=vw.symm ▸ ob_ordinal_l Z p (real.1.isOrdinal K)
  have zM:M.IsOrdinal z.val:=(image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp ((br.1.isOrdinal (ZF.modelsKP W)).mem zv)
  have zod:Ob_d p z.val:=ob_ordinal_l Z p zM
  obtainₛ X,xx:=⟪r∈B | GhSafe(B,U,target,r)∧∀i∈eta0,GhMeets(B,Gnorm,U,r,i)⟫
  have fiber:LCProgramGoodTarget (M:=H) B eta0 Gnorm U target X:=xx
  let φ:UnarySchema 5:=⟨closedₛ lcProgramGoodTarget_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ:Env H 5:=⟨fun i=>[B,eta0,Gnorm,U,target].get i,fun _=>v⟩
  have Xo:Ob_d p X.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ
      (Fin.cases bo (Fin.cases etao (Fin.cases gno (Fin.cases uo (Fin.cases targO (fun i=>i.elim0)))))) X
    intro X'
    have sat:φ.denote ρ X'↔LCProgramGoodTarget (M:=H) B eta0 Gnorm U target X':=by
      simp only [φ,schema_eval,lcProgramGoodTarget_sat_l W.1];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (fiber r).symm,fun eq=>eq.symm ▸ fiber⟩
  have ne:∃r,H.mem r X:=⟨e0,(fiber e0).mpr ⟨er,safe,hits⟩⟩
  obtain ⟨A,F,G,p',_,winner,_,pp,next,gf,hit,sc,go⟩:=
    hod_selector_step Z n real ord xr deg pair so do' v B T X vw dd br space to' Xo
      (fun r rx=>((fiber r).mp rx).1) ne good
  have wF:VpStrategicWinner Z true S (e.map v) (e.map B) (e.map T) (e.map A) (e.map F):=by
    change VpStrategicWinner Z true S v.val B.val T.val A.val F.val; rw [vw,dd]; exact winner
  have cont:=vp_prestrategy_full_down Z W e br wF.1
  obtain ⟨code,pc⟩:=precode_canonical_exists W br space prod inj zo zv cont
  have old:Ob_d p' p:=(ordered_pair_ob Z pp).1
  have fo:Ob_d p' F.val:=(ordered_pair_ob Z pp).2
  let ψ:UnarySchema 7:=⟨closedₛ lcPrecodeCanonical_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 7)⟩
  let η:Env H 7:=⟨fun i=>[v,B,T,Qf,Jf,z,F].get i,fun _=>v⟩
  have co:Ob_d p' code.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair (ob_trans_l Z old so) (ob_trans_l Z old do') ψ η
      (Fin.cases (ob_trans_l Z old vo) (Fin.cases (ob_trans_l Z old bo)
       (Fin.cases (ob_trans_l Z old to') (Fin.cases (ob_trans_l Z old qo)
       (Fin.cases (ob_trans_l Z old jo) (Fin.cases (ob_trans_l Z old zod)
       (Fin.cases fo (fun i=>i.elim0)))))))) code
    intro c
    have sat:ψ.denote η c↔LCPrecodeCanonical W v B T Qf Jf z c F:=by
      simp only [ψ,schema_eval,lcPrecodeCanonical_sat_l W];rfl
    exact sat.trans ⟨fun h=>precode_canonical_unique W br h pc,fun eq=>eq.symm ▸ pc⟩
  obtain ⟨pC,pairC,g⟩:=selector_retains_good Z pp next co
  refine ⟨X,code,G,pC,fiber,pc.1.1,⟨F,pc.1,sc⟩,gf,?_,pairC,g⟩
  intro y yb r yr
  have btop:∀b,M.mem b d→RelLe S b y.val:=((top y.val).mp (e.mem.mpr yb)).2
  exact hit y r yr btop

#print axioms local_good_program_selector

end UltimateL.RouteCol.LCFD

