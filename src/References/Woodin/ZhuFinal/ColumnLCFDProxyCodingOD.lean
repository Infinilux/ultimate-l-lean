import ColumnLCFDStrongTarget
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_proxy_coding_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B θ A c P a b t u:(hb_model_l Z q).Domain}
    (af:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) A)
    (ad:(hb_model_l Z q).IsDomainOf (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ A)
    (ct:(hb_model_l Z q).mem c θ)
    (od:Ob_d p v.val∧Ob_d p B.val∧Ob_d p c.val∧Ob_d p A.val∧Ob_d p P.val∧Ob_d p a.val∧
      Ob_d p b.val∧Ob_d p t.val∧Ob_d p u.val):
    ∃N G U:(hb_model_l Z q).Domain,
      LCProxyCoding (hb_model_zfc_l Z q) v B A c P a b t u N G U∧
      GhPrograms (hb_model_zf_l Z q) v B c G P a b t u U∧
      Ob_d p N.val∧Ob_d p G.val∧Ob_d p U.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨vo,bo,co,ao,po,aa,bb,to',uo⟩:=od
  obtain ⟨N,G,U,pc,prog⟩:=proxy_coding_exists C (w:=v) (R:=B) (P:=P) (a:=a) (b:=b) (t:=t) (u:=u) ad ct
  let ψN:UnarySchema 2:=⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let envN:Env L 2:=⟨fun i=>[c,A].get i,fun _=>v⟩
  have no:Ob_d p N.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψN envN (Fin.cases co (Fin.cases ao (fun i=>i.elim0))) N
    intro N'
    have sat:ψN.denote envN N'↔Rd_entry_d c N' A:=by
      simp only [ψN,schema_eval,rd_entry0_sat_l W.1];rfl
    exact sat.trans ⟨fun h=>af.2 c N' N h pc.1,fun eq=>eq.symm ▸ pc.1⟩
  let ψG:UnarySchema 4:=⟨closedₛ vpPairNorm_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let envG:Env L 4:=⟨fun i=>[v,B,c,N].get i,fun _=>v⟩
  have go:Ob_d p G.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψG envG
      (Fin.cases vo (Fin.cases bo (Fin.cases co (Fin.cases no (fun i=>i.elim0))))) G
    intro G'
    have sat:ψG.denote envG G'↔VpPairNorm W v B c N G':=by
      simp only [ψG,schema_eval,vpPairNorm_sat_l W];rfl
    exact sat.trans ⟨fun h=>vp_graph_eq_of_read W h.1 pc.2.1.1
      (fun r i=>(h.2 r i).trans (pc.2.1.2 r i).symm),fun eq=>eq.symm ▸ pc.2.1⟩
  let ψU:UnarySchema 9:=⟨closedₛ vpProgramChart_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let envU:Env L 9:=⟨fun i=>[v,B,c,G,P,a,b,t,u].get i,fun _=>v⟩
  have uh:Ob_d p U.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψU envU
      (Fin.cases vo (Fin.cases bo (Fin.cases co (Fin.cases go (Fin.cases po
        (Fin.cases aa (Fin.cases bb (Fin.cases to' (Fin.cases uo (fun i=>i.elim0)))))))))) U
    intro U'
    have sat:ψU.denote envU U'↔VpProgramChart W v B c G P a b t u U':=by
      simp only [ψU,schema_eval,vpProgramChart_sat_l W];rfl
    exact sat.trans ⟨fun h=>vp_program_chart_unique W h pc.2.2,fun eq=>eq.symm ▸ pc.2.2⟩
  exact ⟨N,G,U,pc,prog,no,go,uh⟩

#print axioms local_proxy_coding_od
end UltimateL.RouteCol.LCFD
