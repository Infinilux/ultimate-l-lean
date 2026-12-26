import ColumnLCFDActualStrongProgram
import ColumnLCFDStrongNormalityQueries
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Exactly the finite test list needed for the previous clock
measure and the actual strong-normality proof. One stopped history
serves every member. No rebuilding H when a parameter changes. -/
noncomputable def strong_tests:List Lr_formula:=[
  ⟨4,gx_true_formula,gx_true_closed⟩,
  ⟨4,parameter_deck_formula clock_named_formula clock_named_closed,
    parameter_deck_closed clock_named_formula clock_named_closed⟩,
  ⟨4,parameter_deck_formula counted_child_formula counted_child_closed,
    parameter_deck_closed counted_child_formula counted_child_closed⟩,
  ⟨4,parameter_deck_formula ranked_child_formula ranked_child_closed,
    parameter_deck_closed ranked_child_formula ranked_child_closed⟩,
  ⟨4,parameter_deck_formula gx_cover_formula gx_cover_closed,
    parameter_deck_closed gx_cover_formula gx_cover_closed⟩,
  ⟨4,proxy_long_formula,proxy_long_closed⟩,
  ⟨4,proxy_rank_exists_formula,proxy_rank_exists_closed⟩,
  ⟨4,proxy_rank_less_formula,proxy_rank_less_closed⟩,
  ⟨4,selected_child_formula,selected_child_closed⟩,
  ⟨4,selected_coverage_formula,selected_coverage_closed⟩,
  ⟨4,joint_test_formula claimA_schema,joint_test_closed claimA_schema⟩,
  ⟨4,joint_test_formula claimC_missing_schema,joint_test_closed claimC_missing_schema⟩,
  ⟨4,joint_test_formula claimC_read_schema,joint_test_closed claimC_read_schema⟩]


include Z in
theorem strong_deck_normal_old {R θ Pack D D0 ext X:M.Domain}
    (pad:KPair_d M D D0 ext)
    (φ:Formula 1 4) (cl:φ.FreeClosed)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) (parameter_deck_formula φ cl))):
    ∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        Formula.satisfies (⟨fun i=>[r,H,c,D0].get i,fun _=>D0⟩:Env M 4) φ):=by
  intro r rr
  obtain ⟨s,sr,rd⟩:=deck r rr
  exact ⟨s,sr,fun H c hx ct=>(rd H c hx ct).trans (parameter_deck_read Z pad φ cl)⟩

theorem strong_deck_instruction_old {R θ w Pack D D0 ext X:M.Domain}
    (pad:KPair_d M D D0 ext)
    (φ:Formula 1 4) (cl:φ.FreeClosed)
    (deck:∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        ∀v,M.mem v R→∀u,M.mem u R→GhSplit Z w u r v→
          Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env M 4) (parameter_deck_formula φ cl)→
          mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) v)):
    ∀r,M.mem r R→∃s,M.mem s R∧∀H c,M.mem H X→M.mem c θ→
      (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) s↔
        ∀v,M.mem v R→∀u,M.mem u R→GhSplit Z w u r v→
          Formula.satisfies (⟨fun i=>[u,H,c,D0].get i,fun _=>D0⟩:Env M 4) φ→
          mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env M 3) v):=by
  intro r rr
  obtain ⟨s,sr,rd⟩:=deck r rr
  refine ⟨s,sr,fun H c hx ct=>(rd H c hx ct).trans ⟨?_,?_⟩⟩
  · intro all v vr u ur sp sat
    exact all v vr u ur sp ((parameter_deck_read Z pad φ cl).mpr sat)
  · intro all v vr u ur sp sat
    exact all v vr u ur sp ((parameter_deck_read Z pad φ cl).mp sat)

/-- Actual shared stopped-run source (no new hypothesis beyond the
old finite reflection construction with literal OD extended D). -/
theorem local_strong_deck {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D θ B v Ar J:(hb_model_l Z q).Domain}
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (hart:(hb_model_l Z q).IsHartogsNumber (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ B)
    (reg:(hb_model_l Z q).IsRegularCardinal (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) θ)
    (lim:∀a,(hb_model_l Z q).mem a θ→∃b,(hb_model_l Z q).mem b θ∧(hb_model_l Z q).mem a b)
    (od:Ob_d p D.val∧Ob_d p θ.val∧Ob_d p B.val∧Ob_d p v.val∧Ob_d p Ar.val∧Ob_d p J.val):
    ∃(Pack:(hb_model_l Z q).Domain) (T:FixedReflection (hb_model_zfc_l Z q) mixed_schema Pack θ B v Ar J),
      Ob_d p Pack.val∧Ob_d p T.H.val∧Ob_d p T.Q.val∧Ob_d p T.F.val∧
      (∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈strong_tests→∀y,(hb_model_l Z q).mem y B→
        ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
          (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) r↔
            Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env (hb_model_l Z q) 4) φ))∧
      (∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈strong_tests→∀y,(hb_model_l Z q).mem y B→
        ∃r,(hb_model_l Z q).mem r B∧∀H c,(hb_model_l Z q).mem H T.X→(hb_model_l Z q).mem c θ→
          (mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) r↔
            ∀s,(hb_model_l Z q).mem s B→∀u,(hb_model_l Z q).mem u B→GhSplit (hb_model_zf_l Z q) v u y s→
              Formula.satisfies (⟨fun i=>[u,H,c,D].get i,fun _=>D⟩:Env (hb_model_l Z q) 4) φ→
              mixed_schema.denote (⟨fun i=>[H,c,Pack].get i,fun _=>Pack⟩:Env (hb_model_l Z q) 3) s)):=
  local_mixed_reflection_od Z real ord xr deg pair so do' strong_tests br hart reg lim od

#print axioms strong_deck_normal_old
#print axioms strong_deck_instruction_old
#print axioms local_strong_deck

end UltimateL.RouteCol.LCFD
