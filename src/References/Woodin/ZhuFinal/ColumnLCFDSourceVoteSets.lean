import ColumnLCFDSourceVoteOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
section
variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCVoteSets / lcVoteSets_m (D H len n κ f γ Y V) in L using C,Z,I,Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(V)∧∀j U,rd_entry0_sat_l(j,U,V)↔
     j∈γ∧∃A,rd_entry0_sat_l(j,A,Y)∧LCVoteSet(D,H,len,n,κ,f,A,U)⟫
theorem vote_sets_exists {D H len n κ f γ Y:L.Domain}
    (yf:L.IsSetFunction I Y) (yd:L.IsDomainOf I γ Y):
    ∃V,LCVoteSets C D H len n κ f γ Y V∧L.IsSetFunction I V∧L.IsDomainOf I γ V:=by
  obtain ⟨PP,pow⟩:=ZF.exists_powerSet Z len
  obtainₛ (point) V,vf,vr:=⟪j∈γ ↦ U∈PP | ∃A,rd_entry0_sat_l(j,A,Y)∧LCVoteSet(D,H,len,n,κ,f,A,U)⟫ using I
  case value =>
    intro j jγ
    obtain ⟨A,ja⟩:=(yd j).mp jγ
    obtain ⟨U,ur⟩:=vote_set_exists C D H len n κ f A
    refine ⟨U,(pow U).mpr (fun i iu=>((ur i).mp iu).1),⟨A,ja,ur⟩,?_⟩
    rintro U' ⟨A',ja',ur'⟩
    obtain rfl:=yf.2 j A A' ja ja'
    exact Z.1.eq_of_same_members U U' (fun i=>(ur i).trans (ur' i).symm)
  exact ⟨V,⟨vf.1.1,vr⟩,vf.1,vf.2.1⟩
include C in
theorem vote_sets_unique {D H len n κ f γ Y V V':L.Domain}
    (a:LCVoteSets C D H len n κ f γ Y V) (b:LCVoteSets C D H len n κ f γ Y V'):V=V':=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 a.1 b.1 (fun j U=>(a.2 j U).trans (b.2 j U).symm)
end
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
theorem source_vote_sets_od {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {n f γ Y V:(hb_model_l Z q).Domain}
    (nw:(hb_model_l Z q).mem n src.v) (fo:Ob_d p' f.val)
    (γo:(hb_model_l Z q).IsOrdinal γ) (Yo:Ob_d p' Y.val)
    (vs:LCVoteSets C src.D src.T.H src.T.len n src.T.κ f γ Y V):Ob_d p' V.val:=by
  have lift {v:M.Domain} (h:Ob_d p v):Ob_d p' v:=ob_trans_l Z old h
  have no:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.real.1.isOrdinal (ZF.modelsKP W) |>.mem nw)
  have go:=strong_source_ordinal_od Z (q:=q) (p':=p') γo
  let ψ:UnarySchema 8:=⟨closedₛ lcVoteSets_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let η:Env L 8:=⟨fun i=>[src.D,src.T.H,src.T.len,n,src.T.κ,f,γ,Y].get i,fun _=>src.D⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η
    (Fin.cases (lift src.dO) (Fin.cases (lift src.ho) (Fin.cases (lift src.lenO) (Fin.cases no
      (Fin.cases (lift src.κO) (Fin.cases fo (Fin.cases go (Fin.cases Yo (fun i=>i.elim0))))))))) V
  intro V'
  have sat:ψ.denote η V'↔LCVoteSets C src.D src.T.H src.T.len n src.T.κ f γ Y V':=by
    simp only [ψ,schema_eval,lcVoteSets_sat_l C];rfl
  exact sat.trans ⟨fun h=>vote_sets_unique C h vs,fun eq=>eq ▸ vs⟩
end
#print axioms vote_sets_exists
#print axioms source_vote_sets_od
end UltimateL.RouteCol.LCFD
