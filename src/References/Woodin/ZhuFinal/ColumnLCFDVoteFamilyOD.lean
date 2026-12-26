import ColumnLCFDVoteFamily
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- Erase the arbitrary real tuple name by the actual existential vote
formula. The whole function, not just its individual rows, is OD from
the original parameter and the old support and power-set tables. -/
theorem local_vote_family_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {D v B Ar J Q H c len T z o κ A P:(hb_model_l Z q).Domain}
    (ss:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v c A)
    (od:∀i:Fin 15,Ob_d p ([D,v,B,Ar,J,Q,H,c,len,T,z,o,κ,A,P].get i).val):
    ∃ F:(hb_model_l Z q).Domain,
      LCVoteFamily (hb_model_zfc_l Z q) D v B Ar J Q H c len T z o κ A P F∧
      (hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F∧
      (hb_model_l Z q).IsDomainOf (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) A F∧
      Ob_d p F.val := by
  let L:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨F,fam,ff,fd⟩:=vote_family_exists C (D:=D) (w:=v) (R:=B) (Ar:=Ar) (J:=J) (Q:=Q)
    (H:=H) (c:=c) (len:=len) (T:=T) (z:=z) (o:=o) (κ:=κ) (S:=A) (P:=P) ss
  let ψ:UnarySchema 15:=⟨closedₛ lcVoteFamily_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
    (.bound 13) (.bound 14) (.bound 15) .newest⟩
  let η:Env L 15:=⟨fun i=>[D,v,B,Ar,J,Q,H,c,len,T,z,o,κ,A,P].get i,fun _=>D⟩
  refine ⟨F,fam,ff,fd,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' ψ η od F
  intro F'
  have sat:ψ.denote η F'↔LCVoteFamily C D v B Ar J Q H c len T z o κ A P F':=by
    simp only [ψ,schema_eval,lcVoteFamily_sat_l C];rfl
  exact sat.trans ⟨fun h=>vote_family_unique C h fam,fun eq=>eq.symm ▸ fam⟩

#print axioms local_vote_family_od
end UltimateL.RouteCol.LCFD
