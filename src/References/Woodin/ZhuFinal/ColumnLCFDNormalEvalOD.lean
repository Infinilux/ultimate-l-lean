import ColumnLCFDNormalEval
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 5000000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem normal_eval_od {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {n code D f:(hb_model_l Z q).Domain}
    (nw:(hb_model_l Z q).mem n E.base.v)
    (ff:(hb_model_l Z q).IsSetFunctionFromTo I0 f D E.base.T.κ)
    (zκ:(hb_model_l Z q).mem E.base.z E.base.T.κ)
    (co:Ob_d p' code.val) (fo:Ob_d p' f.val):
    ∃g,(hb_model_l Z q).IsSetFunctionFromTo I0 g E.base.T.κ E.base.T.κ∧
      LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g∧Ob_d p' g.val:=by
  obtain ⟨g,gf,gr⟩:=normal_eval_function Z E ff zκ
  have lift {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  have no:=strong_source_ordinal_od Z (q:=q) (p':=p') ((E.base.real.1.isOrdinal (ZF.modelsKP W)).mem nw)
  let ρ:Env L 9:=⟨fun i=>[E.base.D,E.base.T.H,E.base.T.len,E.base.Clock,n,E.base.T.κ,code,f,E.base.z].get i,fun _=>E.base.D⟩
  have od9:∀i:Fin 9,Ob_d p' ([E.base.D,E.base.T.H,E.base.T.len,E.base.Clock,n,E.base.T.κ,code,f,E.base.z].get i).val:=by
    intro i
    have cases:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8:=by omega
    rcases cases with h|h|h|h|h|h|h|h|h <;> subst i
    · exact lift E.base.dO
    · exact lift E.base.ho
    · exact lift E.base.lenO
    · exact lift E.base.clockO
    · exact no
    · exact lift E.base.κO
    · exact co
    · exact fo
    · exact lift E.base.zo
  /- For uniqueness we must require an actual function (the entry
     formula alone would allow malformed extra elements). -/
  -- Use the exact function itself plus its entry chart.
  let ψ0:UnarySchema 9:=⟨closedₛ (.conj (lcClockEvalFunction_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest)
    (fn0_m (.bound 6) (.bound 6) .newest))⟩
  refine ⟨g,gf,gr,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ0 ρ od9 g
  intro g'
  have sat:ψ0.denote ρ g'↔LCClockEvalFunction C E.base.D E.base.T.H E.base.T.len E.base.Clock n E.base.T.κ code f E.base.z g'∧
      Fn0_d E.base.T.κ E.base.T.κ g':=by
    simp only [ψ0,schema_eval,Formula.satisfies_conj_iff,lcClockEvalFunction_sat_l C,fn0_sat_l W.1];rfl
  refine sat.trans ⟨?_,fun eq=>eq.symm ▸ ⟨gr,fn0_of_function_l (ZF.modelsKP W) gf⟩⟩
  rintro ⟨gr',gf'⟩
  exact gf'.ext_l W.1 (fn0_of_function_l (ZF.modelsKP W) gf) (fun a ak=>by
    obtain ⟨v,vk,av⟩:=gf'.2.1 a ak
    exact ⟨v,av,(gr a v).mpr ((gr' a v).mp av)⟩)
end
#print axioms normal_eval_od
end UltimateL.RouteCol.LCFD
