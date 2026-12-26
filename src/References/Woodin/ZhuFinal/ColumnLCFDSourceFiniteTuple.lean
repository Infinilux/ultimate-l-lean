import ColumnLCFDGoodTuple
import ColumnLCFDActualVoteFamily
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
section
variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCFullTuple / lcFullTuple_m (w c n a z F) in L using C,Z,I,Z.1 :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,w,c)∧∀i β,rd_entry0_sat_l(i,β,F)↔
     i∈w∧((i∈n∧rd_entry0_sat_l(i,β,a))∨(i∉n∧β=z))⟫
theorem full_tuple_exists {w c n a z:L.Domain}
    (hw:L.IsOmega w) (nw:L.mem n w) (af:Fn0_d n c a) (zc:L.mem z c):
    ∃F,LCFullTuple C w c n a z F∧L.MemberSubset a F:=by
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ β∈c | (i∈n∧rd_entry0_sat_l(i,β,a))∨(i∉n∧β=z)⟫ using I
  case value =>
    intro i iw
    by_cases in':L.mem i n
    · obtain ⟨β,bc,ib⟩:=af.2.1 i in'
      exact ⟨β,bc,.inl ⟨in',ib⟩,fun β' h=>h.elim (fun ⟨_,ib'⟩=>af.2.2 i in' β bc β' (af.bound_l ib').2 ib ib') (fun ⟨ni,_⟩=>(ni in').elim)⟩
    · exact ⟨z,zc,.inr ⟨in',rfl⟩,fun β' h=>h.elim (fun h=>(in' h.1).elim) (fun h=>h.2.symm)⟩
  refine ⟨F,⟨ff,?_⟩,?_⟩
  · intro i β
    exact (fr i β).trans ⟨fun ⟨iw,h⟩=>⟨iw,h.imp id (fun ⟨ni,eq⟩=>⟨ni,eq ▸ fun _=>Iff.rfl⟩)⟩,fun ⟨iw,h⟩=>⟨iw,h.imp id (fun ⟨ni,eq⟩=>⟨ni,Z.1.eq_of_same_members _ _ eq⟩)⟩⟩
  ·
    intro p pa
    obtain ⟨i,in',β,_,pp⟩:=af.1 p pa
    obtain ⟨r,rp,rf⟩:=(fr i β).mpr ⟨(hw.isOrdinal K).transitive n nw i in',.inl ⟨in',⟨p,pp,pa⟩⟩⟩
    exact kpair_unique_l L Z.1 rp pp ▸ rf
include C in
theorem full_tuple_unique {w c n a z F F':L.Domain}
    (l:LCFullTuple C w c n a z F) (r:LCFullTuple C w c n a z F'):F=F':=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 l.1.1.1 r.1.1.1 (fun i β=>(l.2 i β).trans (r.2 i β).symm)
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
set_option maxHeartbeats 4000000 in
theorem source_good_finite_tuple {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    {c n a:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (zc:(hb_model_l Z q).mem src.z c)
    (nw:(hb_model_l Z q).mem n src.v) (na:Fn0_d n c a) (ao:Ob_d p' a.val)
    (k:Nat) (good:Good (k+1) S w d T0 p'):
    ∃F f:(hb_model_l Z q).Domain,∃pC:M.Domain,
      (hb_model_l Z q).mem f src.B∧LCTupleRank C src.D c f F∧
      (hb_model_l Z q).MemberSubset a F∧KPair_d M pC p' f.val∧Good k S w d T0 pC:=by
  have lift {v:M.Domain} (h:Ob_d p v):Ob_d p' v:=ob_trans_l Z old h
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.hart.1.mem ct)
  have no:=strong_source_ordinal_od Z (q:=q) (p':=p') ((src.real.1.isOrdinal (ZF.modelsKP W)).mem nw)
  obtain ⟨F,fr,asub⟩:=full_tuple_exists C src.real.1 nw na zc
  let ψ:UnarySchema 5:=⟨closedₛ lcFullTuple_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let η:Env L 5:=⟨fun i=>[src.v,c,n,a,src.z].get i,fun _=>src.v⟩
  have Fo:Ob_d p' F.val:=by
    apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η
      (Fin.cases (lift src.vo) (Fin.cases co (Fin.cases no (Fin.cases ao (Fin.cases (lift src.zo) (fun i=>i.elim0)))))) F
    intro F'
    have sat:ψ.denote η F'↔LCFullTuple C src.v c n a src.z F':=by
      simp only [ψ,schema_eval,lcFullTuple_sat_l C];rfl
    exact sat.trans ⟨fun h=>full_tuple_unique C h fr,fun eq=>eq ▸ fr⟩
  obtain ⟨f,pC,fr',rank,pc,gc⟩:=strong_source_good_tuple Z src real ord xr deg pair so do' old ct fr.1 Fo k good
  exact ⟨F,f,pC,fr',rank,asub,pc,gc⟩
end
#print axioms source_good_finite_tuple
end UltimateL.RouteCol.LCFD

