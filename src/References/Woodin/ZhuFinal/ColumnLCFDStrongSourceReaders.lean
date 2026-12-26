import ColumnLCFDEtaTag
import ColumnLCFDStrongGoodRank
import ColumnLCFDClaimC
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

theorem source_claim_whole {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ):
    LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o src.T.len:=
  gx_reflection_large C src.T src.real src.prod src.inj ct src.finite src.trueReal (src.trueQuery c ct)
    (fun _ h=>h) (fun _ ii _ _ _ _ _=>ii)

theorem source_claim_three {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ):
    GXThreeLaw C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o:=by
  intro A B E a b e
  exact gx_three_intersect C src.T src.real src.prod src.inj src.packet src.arith src.zw src.ow src.ne ct
    src.trueReal (src.trueQuery c ct) src.finite src.num
    (strong_deck_instruction_old W src.pad counted_child_formula counted_child_closed
      (src.instrs (parameter_deck_formula counted_child_formula counted_child_closed) (parameter_deck_closed counted_child_formula counted_child_closed) (by simp [strong_tests]))) a b e

theorem source_claim_determinacy {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c A:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ) (ao:Ob_d p' A.val):
    ∃V,LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len A V∧Det_d I0 src.v src.B src.Tfin V:=by
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.hart.1.mem ct)
  have lift {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  exact local_gx_determinacy Z real ord xr deg pair so do' good space src.vw src.dd src.tt src.real
    (Fin.cases (lift src.vo) (Fin.cases (lift src.bo) (Fin.cases (lift src.aro) (Fin.cases (lift src.jo)
      (Fin.cases (lift src.qo) (Fin.cases (lift src.ho) (Fin.cases co (Fin.cases (lift src.lenO)
      (Fin.cases ao (fun i=>i.elim0))))))))))

/-- Actual same-source joint reflection callback of the three fixed
strong-normality formula tests. Any successful code can be used;
its real parameter is unrestricted in the decoded query. -/
theorem source_claim_joint_reflect {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c h Good E2:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ)
    (hf:(hb_model_l Z q).IsSetFunctionFromTo I0 h src.T.κ src.T.κ)
    (gs:(hb_model_l Z q).MemberSubset Good src.T.κ) (es:(hb_model_l Z q).MemberSubset E2 src.T.κ)
    (ho:Ob_d p' h.val) (go:Ob_d p' Good.val) (eo:Ob_d p' E2.val)
    (ψ:UnarySchema 8)
    (mem:(⟨4,joint_test_formula ψ,joint_test_closed ψ⟩:Lr_formula)∈strong_tests):
    ClaimCReflect C src.T src.D src.extra c h Good E2 src.Tfin src.z src.o ψ:=by
  have lift {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  obtain ⟨B0,B1,B2,e0,e1,e2,e0r,e1r,e2r,test0,test1,test2,safe0,safe1,safe2,hit0,hit1,hit2⟩:=
    local_joint_good_codes Z real ord xr deg pair so do' good space src.vw src.dd src.tt src.real src.finite
      ⟨lift src.κO,lift src.fcO,lift src.gcO,lift src.ucO,lift src.aO,ho,go,eo⟩
      (src.hart.1.mem src.T.kθ) hf gs es src.ff src.onto src.sc.2.2.1 src.resp src.tags src.prog
  intro v vr truth
  obtain ⟨E,_,large,read⟩:=gx_actual_joint_reflection C src.T src.real src.prod src.inj src.ctx src.pad
    src.packet ψ (src.normals _ _ mem) src.sc src.ff hf gs es e0r e1r e2r vr ct
      test0 test1 test2 safe0 safe1 safe2 hit0 hit1 hit2 src.finite truth
  refine ⟨E,large,?_⟩
  intro i ie s
  obtain ⟨h',Good',E2',_,hr,gr,er,sat⟩:=read i ie s
  exact ⟨h',Good',E2',hr,gr,sat⟩

end
#print axioms source_claim_whole
#print axioms source_claim_three
#print axioms source_claim_determinacy
#print axioms source_claim_joint_reflect
end UltimateL.RouteCol.LCFD
