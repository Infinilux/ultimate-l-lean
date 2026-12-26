import ColumnLCFDActualLocalMeasurable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_scoped_coding_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B θ P0 Hist len κ A P a b t u:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (ctx:CoherentContext (hb_model_zfc_l Z q) θ B P0 Hist len κ A)
    (od:Ob_d p v.val∧Ob_d p B.val∧Ob_d p κ.val∧Ob_d p A.val∧Ob_d p Hist.val∧Ob_d p P.val∧
      Ob_d p a.val∧Ob_d p b.val∧Ob_d p t.val∧Ob_d p u.val):
    let H:=hb_model_l Z q
    let W:=hb_model_zf_l Z q
    let C:=hb_model_zfc_l Z q
    let J:=kp_pair_l (ZF.modelsKP W)
    ∃F G U,LCScopedCoding C v B A Hist κ P a b t u F G U∧
      H.IsSetFunction J F∧(∀i,H.mem i κ→∃x,H.mem x B∧Rd_entry_d x i F)∧
      GhPrograms W v B κ G P a b t u U∧Ob_d p F.val∧Ob_d p G.val∧Ob_d p U.val:=by
  intro H W C J
  obtain ⟨vo,bo,ko,ao,ho,po,aa,bb,to',uo⟩:=od
  obtain ⟨F,G,U,sc,ff,fs,prog⟩:=scoped_coding_exists C (P:=P) (a:=a) (b:=b) (t:=t) (u:=u) ctx br
  let φF:UnarySchema 4:=⟨closedₛ lcCoherentGraph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρF:Env H 4:=⟨fun i=>[v,B,A,Hist].get i,fun _=>v⟩
  have fo:Ob_d p F.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φF ρF
      (Fin.cases vo (Fin.cases bo (Fin.cases ao (Fin.cases ho (fun i=>i.elim0))))) F
    intro F'
    have read:φF.denote ρF F'↔LCCoherentGraph C v B A Hist F':=by
      simp only [φF,ρF,schema_eval,lcCoherentGraph_sat_l C];rfl
    exact read.trans ⟨fun h=>vp_graph_eq_of_read W h.1 sc.2.1.1 (fun r i=>(h.2 r i).trans (sc.2.1.2 r i).symm),
      fun eq=>eq.symm ▸ sc.2.1⟩
  let φG:UnarySchema 4:=⟨closedₛ vpPairNorm_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρG:Env H 4:=⟨fun i=>[v,B,κ,F].get i,fun _=>v⟩
  have go:Ob_d p G.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φG ρG
      (Fin.cases vo (Fin.cases bo (Fin.cases ko (Fin.cases fo (fun i=>i.elim0))))) G
    intro G'
    have read:φG.denote ρG G'↔VpPairNorm W v B κ F G':=by
      simp only [φG,ρG,schema_eval,vpPairNorm_sat_l W];rfl
    exact read.trans ⟨fun h=>vp_graph_eq_of_read W h.1 sc.2.2.1.1 (fun r i=>(h.2 r i).trans (sc.2.2.1.2 r i).symm),
      fun eq=>eq.symm ▸ sc.2.2.1⟩
  let φU:UnarySchema 9:=⟨closedₛ vpProgramChart_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρU:Env H 9:=⟨fun i=>[v,B,κ,G,P,a,b,t,u].get i,fun _=>v⟩
  have Uo:Ob_d p U.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φU ρU
      (Fin.cases vo (Fin.cases bo (Fin.cases ko (Fin.cases go (Fin.cases po (Fin.cases aa (Fin.cases bb (Fin.cases to' (Fin.cases uo (fun i=>i.elim0)))))))))) U
    intro U'
    have read:φU.denote ρU U'↔VpProgramChart W v B κ G P a b t u U':=by
      simp only [φU,ρU,schema_eval,vpProgramChart_sat_l W];rfl
    exact read.trans ⟨fun h=>vp_program_chart_unique W h sc.2.2.2,fun eq=>eq.symm ▸ sc.2.2.2⟩
  exact ⟨F,G,U,sc,ff,fs,prog,fo,go,Uo⟩

#print axioms local_scoped_coding_od
end UltimateL.RouteCol.LCFD
