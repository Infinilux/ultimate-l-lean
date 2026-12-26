import ColumnLCFDProgramMonotone
import ColumnLCFDLocalProgram
import ColumnVpHODCover
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem prefix_cover_safe {w R η θ F G P a b t u U V A e:M.Domain}
    (below:M.MemberSubset η θ)
    (sub:∀x i,Rd_entry_d x i F→Rd_entry_d x i G)
    (old:VpProgramChart Z w R η F P a b t u U)
    (new:VpProgramChart Z w R θ G P a b t u V)
    (safe:GhSafe (M:=M) R V A e)
    (hits:∀i,M.mem i η→GhMeets (M:=M) R F U e i):
    GhSafe (M:=M) R U A e∧
      ∀i,M.mem i η→∃x,M.mem x R∧Rd_entry_d x i F∧Rd_entry_d e x U∧M.mem x A:=by
  have safe' : GhSafe (M:=M) R U A e:=fun x xr ex=>safe x xr (program_read_mono Z below sub old new e x ex)
  refine ⟨safe',fun i ii=>?_⟩
  obtain ⟨x,xr,ex,xi⟩:=hits i ii
  exact ⟨x,xr,xi,ex,safe' x xr ex⟩

/-- The local coding game works on the coherent **partial** norm of
the stopped history, so no fake default-zero rows are introduced.
This uses one strategic round for the actual parameter p. -/
theorem local_partial_cover {S w R x d q p T:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T)
    {v B T' θ F P a b t u U A:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T'.val=T)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T')
    (θo:Ob_d p θ.val) (fo:Ob_d p F.val) (uo:Ob_d p U.val) (ao:Ob_d p A.val)
    (oθ:(hb_model_l Z q).IsOrdinal θ)
    (ff:∀x i j,Rd_entry_d x i F→Rd_entry_d x j F→i=j)
    (onto:∀i,(hb_model_l Z q).mem i θ→∃x,(hb_model_l Z q).mem x B∧Rd_entry_d x i F)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B θ F P a b t u U)
    (hit:∀i,(hb_model_l Z q).mem i θ→∃y,(hb_model_l Z q).mem y B∧(hb_model_l Z q).mem y A∧Rd_entry_d y i F):
    GhCoverGoal (M:=hb_model_l Z q) B θ F U A:=by
  have ops:=gh_program_ops (hb_model_zf_l Z q) br tags resp prog oθ ff onto
  exact vp_hod_cover_od Z real ord xr deg pair so do' no space v B T' θ F U A vw dd tt br finite θo fo uo ao oθ ops hit

#print axioms prefix_cover_safe
#print axioms local_partial_cover
end UltimateL.RouteCol.LCFD
