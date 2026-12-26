import ColumnLCFDStrongS2Large
import ColumnLCFDTailGridTables
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate LCGridDomain / lcGridDomain_m (D H h Good eη e X) in L using C,W,J,W.1 :=
  ⟪∀p,p∈X↔∃Past Q,LCGridRow(D,H,h,Good,eη,e,p,Past,Q)⟫
set_predicate LCGridBoundarySet / lcGridBoundarySet_m (h X B) in L :=
  ⟪∀p,p∈B↔p∈X∧LCGridBoundary(h,p)⟫
set_predicate LCGridPastGraph / lcGridPastGraph_m (D H h Good eη e P) in L using C,W,J,W.1 :=
  ⟪LCRelShape(P)∧∀p Pa,rd_entry0_sat_l(p,Pa,P)↔∃Q,LCGridRow(D,H,h,Good,eη,e,p,Pa,Q)⟫
set_predicate LCGridRowsGraph / lcGridRowsGraph_m (D H h Good eη e Q) in L using C,W,J,W.1 :=
  ⟪LCRelShape(Q)∧∀p V,rd_entry0_sat_l(p,V,Q)↔∃Pa,LCGridRow(D,H,h,Good,eη,e,p,Pa,V)⟫

/-- The raw lex-grid tables are all unique actual definitions from
the same one-good tuple. -/
theorem local_tail_grid_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D H h Good eη e X B P Q Power:(hb_model_l Z q).Domain}
    (od:∀i:Fin 6,Ob_d p ([D,H,h,Good,eη,e].get i).val)
    (pf:(hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) P X Power)
    (qf:(hb_model_l Z q).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) Q X Power)
    (grid:GridTables (hb_model_zfc_l Z q) D H h Good eη e X B P Q):
    Ob_d p X.val∧Ob_d p B.val∧Ob_d p P.val∧Ob_d p Q.val:=by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  let ρ:Env L 6:=⟨fun i=>[D,H,h,Good,eη,e].get i,fun _=>D⟩
  let φX:UnarySchema 6:=⟨closedₛ lcGridDomain_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  have xo:Ob_d p X.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φX ρ od X
    intro X'
    have sat:φX.denote ρ X'↔LCGridDomain C D H h Good eη e X':=by
      simp only [φX,schema_eval,lcGridDomain_sat_l C];rfl
    exact sat.trans ⟨fun hh=>W.1.eq_of_same_members _ _ fun r=>(hh r).trans (grid.xr r).symm,fun eq=>eq.symm ▸ grid.xr⟩
  let φB:UnarySchema 2:=⟨closedₛ lcGridBoundarySet_m (.bound 1) (.bound 2) .newest⟩
  let ρB:Env L 2:=⟨fun i=>[h,X].get i,fun _=>D⟩
  have bo:Ob_d p B.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φB ρB
      (Fin.cases (od 2) (Fin.cases xo (fun i=>i.elim0))) B
    intro B'
    have sat:φB.denote ρB B'↔LCGridBoundarySet (L:=L) h X B':=by
      simp only [φB,schema_eval,lcGridBoundarySet_sat_l W.1];rfl
    exact sat.trans ⟨fun hh=>W.1.eq_of_same_members _ _ fun r=>(hh r).trans (grid.br r).symm,fun eq=>eq.symm ▸ grid.br⟩
  have pRead:LCGridPastGraph C D H h Good eη e P:=by
    refine ⟨pf.1.1,fun p A=>⟨?_,?_⟩⟩
    · intro pa
      obtain ⟨V,_,pv⟩:=qf.2.2 p (pf.input_mem_of_pairMember pa)
      exact ⟨V,(grid.read p A V).mpr ⟨pa,pv⟩⟩
    · rintro ⟨V,row⟩
      exact ((grid.read p A V).mp row).1
  have qRead:LCGridRowsGraph C D H h Good eη e Q:=by
    refine ⟨qf.1.1,fun p V=>⟨?_,?_⟩⟩
    · intro pv
      obtain ⟨A,_,pa⟩:=pf.2.2 p (qf.input_mem_of_pairMember pv)
      exact ⟨A,(grid.read p A V).mpr ⟨pa,pv⟩⟩
    · rintro ⟨A,row⟩
      exact ((grid.read p A V).mp row).2
  let φP:UnarySchema 6:=⟨closedₛ lcGridPastGraph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  have pO:Ob_d p P.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φP ρ od P
    intro P'
    have sat:φP.denote ρ P'↔LCGridPastGraph C D H h Good eη e P':=by
      simp only [φP,schema_eval,lcGridPastGraph_sat_l C];rfl
    exact sat.trans ⟨fun hh=>vp_graph_eq_of_read W hh.1 pRead.1 (fun x y=>(hh.2 x y).trans (pRead.2 x y).symm),
      fun eq=>eq.symm ▸ pRead⟩
  let φQ:UnarySchema 6:=⟨closedₛ lcGridRowsGraph_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  have qO:Ob_d p Q.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' φQ ρ od Q
    intro Q'
    have sat:φQ.denote ρ Q'↔LCGridRowsGraph C D H h Good eη e Q':=by
      simp only [φQ,schema_eval,lcGridRowsGraph_sat_l C];rfl
    exact sat.trans ⟨fun hh=>vp_graph_eq_of_read W hh.1 qRead.1 (fun x y=>(hh.2 x y).trans (qRead.2 x y).symm),
      fun eq=>eq.symm ▸ qRead⟩
  exact ⟨xo,bo,pO,qO⟩

#print axioms local_tail_grid_od
end UltimateL.RouteCol.LCFD
