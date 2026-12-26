import ColumnLCFDTailRankODCore
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- OD of the literal ordinal-normalized tail tables produced by
tail_lex_transport. This preserves one-good determinacy without
having to make the selected winning strategy OD. -/
theorem local_tail_normalized_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {B X RawB RawP RawQ τ F B' P' Q':(hb_model_l Z q).Domain}
    (xo:Ob_d p X.val) (bo:Ob_d p RawB.val) (po:Ob_d p RawP.val) (qo:Ob_d p RawQ.val)
    (fi:(hb_model_l Z q).IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F X τ)
    (fs:(hb_model_l Z q).IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F X τ)
    (data:TailData (hb_model_zfc_l Z q) B τ B' P' Q')
    (rank:∀p q0 i j,Rd_entry_d p i F→Rd_entry_d q0 j F→
      (LCTailLex (M:=hb_model_l Z q) p q0↔(hb_model_l Z q).mem i j))
    (bRead:∀p i,Rd_entry_d p i F→((hb_model_l Z q).mem i B'↔(hb_model_l Z q).mem p RawB))
    (pRead:∀p i V,Rd_entry_d p i F→(Rd_entry_d i V P'↔Rd_entry_d p V RawP))
    (qRead:∀p i V,Rd_entry_d p i F→(Rd_entry_d i V Q'↔Rd_entry_d p V RawQ)):
    Ob_d p τ.val∧Ob_d p F.val∧Ob_d p B'.val∧Ob_d p P'.val∧Ob_d p Q'.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let J:=kp_pair_l (ZF.modelsKP W)
  let e:FullMap L M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have τo:Ob_d p τ.val:=ob_ordinal_l Z p
    ((image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp data.ord)
  have spec:LCTailRankSpec C X τ F:=⟨fi.1,fs,fun a b i ai bi=>fi.2 a b i ai bi ▸ fun _=>Iff.rfl,rank⟩
  let φ:UnarySchema 2:=⟨closedₛ lcTailRankSpec_m (.bound 1) (.bound 2) .newest⟩
  let ρ:Env L 2:=⟨fun i=>[X,τ].get i,fun _=>X⟩
  have fo:Ob_d p F.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ
      (Fin.cases xo (Fin.cases τo (fun i=>i.elim0))) F
    intro G
    have sat:φ.denote ρ G↔LCTailRankSpec C X τ G:=by
      simp only [φ,schema_eval,lcTailRankSpec_sat_l C C];rfl
    exact sat.trans ⟨fun h=>tail_rank_spec_unique C data.ord h spec,fun eq=>eq.symm ▸ spec⟩
  have Bspec:LCTailNormalizedSet (M:=L) τ F RawB B':=by
    intro i
    refine ⟨?_,?_⟩
    · intro ib
      have it:=data.bad i ib
      obtain ⟨p,px,pi⟩:=fs i it
      exact ⟨it,p,(bRead p i pi).mp ib,pi⟩
    · rintro ⟨_,p,pb,pi⟩
      exact (bRead p i pi).mpr pb
  let φB:UnarySchema 3:=⟨closedₛ lcTailNormalizedSet_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρB:Env L 3:=⟨fun i=>[τ,F,RawB].get i,fun _=>X⟩
  have bO:Ob_d p B'.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φB ρB
      (Fin.cases τo (Fin.cases fo (Fin.cases bo (fun i=>i.elim0)))) B'
    intro V
    have sat:φB.denote ρB V↔LCTailNormalizedSet (M:=L) τ F RawB V:=by
      simp only [φB,schema_eval,lcTailNormalizedSet_sat_l W.1];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (Bspec r).symm,fun eq=>eq.symm ▸ Bspec⟩
  have normalize (Raw New:L.Domain)
      (rawO:Ob_d p Raw.val)
      (fn:L.IsSetFunction J New) (dom:L.IsDomainOf J τ New)
      (read:∀p i V,Rd_entry_d p i F→(Rd_entry_d i V New↔Rd_entry_d p V Raw)):Ob_d p New.val:=by
    have spec':LCTailNormalizedGraph (M:=L) F Raw New:=by
      refine ⟨fn.1,fun i V=>⟨?_,?_⟩⟩
      · intro iv
        have it: L.mem i τ:=(dom i).mpr ⟨V,iv⟩
        obtain ⟨p,_,pi⟩:=fs i it
        exact ⟨p,pi,(read p i V pi).mp iv⟩
      · rintro ⟨p,pi,pv⟩
        exact (read p i V pi).mpr pv
    let φV:UnarySchema 2:=⟨closedₛ lcTailNormalizedGraph_m (.bound 1) (.bound 2) .newest⟩
    let ρV:Env L 2:=⟨fun i=>[F,Raw].get i,fun _=>X⟩
    apply vp_hod_unique_od Z real ord xr deg pair so do' φV ρV
      (Fin.cases fo (Fin.cases rawO (fun i=>i.elim0))) New
    intro V
    have sat:φV.denote ρV V↔LCTailNormalizedGraph (M:=L) F Raw V:=by
      simp only [φV,schema_eval,lcTailNormalizedGraph_sat_l W.1];rfl
    exact sat.trans ⟨fun h=>vp_graph_eq_of_read W h.1 spec'.1 (fun x y=>(h.2 x y).trans (spec'.2 x y).symm),
      fun eq=>eq.symm ▸ spec'⟩
  exact ⟨τo,fo,bO,normalize RawP P' po data.pf data.pd pRead,normalize RawQ Q' qo data.qf data.qd qRead⟩

/-- The tail-game payoff is OD from the exact normalized data, hence
actual determinacy follows from the one remaining strategic move. -/
theorem local_tail_determinacy {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) (good:Good 1 S w d T0 p)
    (space:Fseq_space_d I w w T0)
    {v B T τ Past Rows Bad Resp a b t u:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T.val=T0)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (od:∀i:Fin 11,Ob_d p ([v,B,τ,Past,Rows,Bad,Resp,a,b,t,u].get i).val):
    ∃V:(hb_model_l Z q).Domain,LCTailPayoff (hb_model_zfc_l Z q) v B τ Past Rows Bad Resp a b t u V∧
      Det_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B T V:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨V,pay⟩:=tail_payoff_exists C v B τ Past Rows Bad Resp a b t u
  let ψ:UnarySchema 11:=⟨closedₛ lcTailPayoff_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest⟩
  let ρ:Env L 11:=⟨fun i=>[v,B,τ,Past,Rows,Bad,Resp,a,b,t,u].get i,fun _=>v⟩
  have vo:Ob_d p V.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ ρ od V
    intro V'
    have sat:ψ.denote ρ V'↔LCTailPayoff C v B τ Past Rows Bad Resp a b t u V':=by
      simp only [ψ,schema_eval,lcTailPayoff_sat_l C];rfl
    exact sat.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (pay r).symm,fun eq=>eq.symm ▸ pay⟩
  exact ⟨V,pay,vp_hod_od_game Z real ord xr deg pair good space v B T V vw dd tt br
    (fun r rv=>((pay r).mp rv).1) vo⟩

#print axioms local_tail_normalized_od
#print axioms local_tail_determinacy
end UltimateL.RouteCol.LCFD
