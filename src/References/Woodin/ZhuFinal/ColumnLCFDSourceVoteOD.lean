import ColumnLCFDSourceGXIntersection
import ColumnLCFDVoteFamilyOD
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

theorem source_vote_set_unique {n f Y V V':(hb_model_l Z q).Domain}
    (a:LCVoteSet C src.D src.T.H src.T.len n src.T.κ f Y V)
    (b:LCVoteSet C src.D src.T.H src.T.len n src.T.κ f Y V'):V=V':=
  W.1.eq_of_same_members V V' (fun i=>(a i).trans (b i).symm)

theorem source_vote_set_od {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {n f Y V:(hb_model_l Z q).Domain}
    (nw:(hb_model_l Z q).mem n src.v) (fo:Ob_d p' f.val) (Yo:Ob_d p' Y.val)
    (vs:LCVoteSet C src.D src.T.H src.T.len n src.T.κ f Y V):Ob_d p' V.val:=by
  have lift {v:M.Domain} (h:Ob_d p v):Ob_d p' v:=ob_trans_l Z old h
  have no:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.real.1.isOrdinal (ZF.modelsKP W) |>.mem nw)
  let ψ:UnarySchema 7:=⟨closedₛ lcVoteSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let η:Env L 7:=⟨fun i=>[src.D,src.T.H,src.T.len,n,src.T.κ,f,Y].get i,fun _=>src.D⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η
    (Fin.cases (lift src.dO) (Fin.cases (lift src.ho) (Fin.cases (lift src.lenO) (Fin.cases no
      (Fin.cases (lift src.κO) (Fin.cases fo (Fin.cases Yo (fun i=>i.elim0)))))))) V
  intro V'
  have sat:ψ.denote η V'↔LCVoteSet C src.D src.T.H src.T.len n src.T.κ f Y V':=by
    simp only [ψ,schema_eval,lcVoteSet_sat_l C];rfl
  exact sat.trans ⟨fun h=>source_vote_set_unique Z src h vs,fun eq=>eq ▸ vs⟩

theorem source_tuple_unique {c f F F':(hb_model_l Z q).Domain}
    (a:LCTupleRank C src.D c f F) (b:LCTupleRank C src.D c f F'):F=F':=
  tuple_rank_unique C src.real src.af src.rows src.pad src.packet src.arith src.md src.prod src.inj src.finite src.topSub src.topNonempty src.ne a b

/-- Fixed nth-prefix tuple values are unique. Membership of the
actual vote earns no arbitrary choice of a different tuple. -/
theorem source_vote_present {n f Y V i F:(hb_model_l Z q).Domain}
    (ii:(hb_model_l Z q).mem i src.T.len)
    (s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ i)
    (r:LCTupleRank C src.D s.c f F)
    (v:LCVoteSet C src.D src.T.H src.T.len n src.T.κ f Y V):
    (hb_model_l Z q).mem i V↔∃b,(hb_model_l Z q).mem b Y∧Fn0_d n src.T.κ b∧(hb_model_l Z q).MemberSubset b F:=by
  refine (vote_set_stage_read C src.T ii s v).trans ⟨?_,fun ⟨b,hb,bf,bs⟩=>⟨F,r,b,hb,bf,bs⟩⟩
  rintro ⟨F',r',b,by',bf,bs⟩
  exact ⟨b,by',bf,source_tuple_unique Z src r' r ▸ bs⟩

end
#print axioms source_vote_set_od
#print axioms source_vote_present
end UltimateL.RouteCol.LCFD
