import ColumnLCFDGXFilterLogic
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_gx_determinacy {S w R x d q p T:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T)
    {v B Ar J Q H c len T' A:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T'.val=T)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (od:∀i:Fin 9,Ob_d p ([v,B,Ar,J,Q,H,c,len,A].get i).val):
    let _N:=hb_model_l Z q
    let W:=hb_model_zf_l Z q
    ∃V,LCGXPayoff W v B Ar J Q H c len A V∧Det_d (kp_pair_l (ZF.modelsKP W)) v B T' V:=by
  intro N W
  obtain ⟨V,pay⟩:=gx_payoff_exists W v B Ar J Q H c len A
  let φ:UnarySchema 9:=⟨closedₛ lcGXPayoff_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρ:Env N 9:=⟨fun i=>[v,B,Ar,J,Q,H,c,len,A].get i,fun _=>v⟩
  have vo:Ob_d p V.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ od V
    intro U
    have read:φ.denote ρ U↔LCGXPayoff W v B Ar J Q H c len A U:=by
      simp only [φ,ρ,schema_eval,lcGXPayoff_sat_l W];rfl
    exact read.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (pay r).symm,fun eq=>eq.symm ▸ pay⟩
  exact ⟨V,pay,vp_hod_od_game Z real ord xr deg pair no space v B T' V vw dd tt br
    (fun r rv=>((pay r).mp rv).1) vo⟩

variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)
set_predicate LCGXMeasureSet / lcGXMeasureSet_m (w R Ar J0 Q H c len T z o P U) in L using C,W,J,W.1 :=
  ⟪∀A,A∈U↔A∈P∧LCGXLarge(w,R,Ar,J0,Q,H,c,len,T,z,o,A)⟫

theorem gx_measure_set_exists (w R Ar J0 Q H c len T z o P:L.Domain):
    ∃U,LCGXMeasureSet C w R Ar J0 Q H c len T z o P U:=by
  obtainₛ U,ur:=⟪A∈P | LCGXLarge(w,R,Ar,J0,Q,H,c,len,T,z,o,A)⟫
  exact ⟨U,ur⟩

theorem local_gx_measure_set_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B Ar J Q H c len T' z o P:(hb_model_l Z q).Domain}
    (od:∀i:Fin 12,Ob_d p ([v,B,Ar,J,Q,H,c,len,T',z,o,P].get i).val):
    ∃U,LCGXMeasureSet (hb_model_zfc_l Z q) v B Ar J Q H c len T' z o P U∧Ob_d p U.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  obtain ⟨U,ur⟩:=gx_measure_set_exists (hb_model_zfc_l Z q) v B Ar J Q H c len T' z o P
  let φ:UnarySchema 12:=⟨closedₛ lcGXMeasureSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest⟩
  let ρ:Env N 12:=⟨fun i=>[v,B,Ar,J,Q,H,c,len,T',z,o,P].get i,fun _=>v⟩
  refine ⟨U,ur,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ od U
  intro V
  have read:φ.denote ρ V↔LCGXMeasureSet (hb_model_zfc_l Z q) v B Ar J Q H c len T' z o P V:=by
    simp only [φ,ρ,schema_eval,lcGXMeasureSet_sat_l (hb_model_zfc_l Z q)];rfl
  exact read.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (ur r).symm,fun eq=>eq.symm ▸ ur⟩

#print axioms local_gx_determinacy
#print axioms local_gx_measure_set_od
end UltimateL.RouteCol.LCFD
