import UltimateL_WoodinGHWoodinNamePointSyntax

/-! Recover the *literal* intersection of the exterior Boolean-code
equivalence class relation with any given set in a full inner model.
In particular one may take any rank stage, not just a square of codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 4200000

set_predicate GhWideSameRead / ghWideSameRead_m (w R S a b) in M using Z,K,Z.1,J :=
  ⟪GhWideCode(w,S,a) ∧ GhWideCode(w,S,b) ∧ ∀ y ∈ R, GhWideCodeRead(w,S,a,y) ↔ GhWideCodeRead(w,S,b,y)⟫

set_predicate GhWideEquivPair / ghWideEquivPair_m (w R S t) in M using Z,K,Z.1,J :=
  ⟪∃ a b, kpair0_sat_l(t,a,b) ∧ GhWideSameRead(w,R,S,a,b)⟫

theorem gh_woodin_weak_cut_of_relations (e : FullMap N M) {w R S : M.Domain}
    (sq : ∀ L : N.Domain, ∃ Q : N.Domain, Structure.IsSetRelation I Q ∧
      ∀ a b : M.Domain, Rd_entry_d a b (e.map Q) ↔ M.mem a (e.map L) ∧ M.mem b (e.map L) ∧ GhWideSameRead Z w R S a b)
    (A : N.Domain) :
    ∃ P : N.Domain, ∀ t : M.Domain, M.mem t (e.map P) ↔ M.mem t (e.map A) ∧ GhWideEquivPair Z w R S t := by
  obtain ⟨U,u⟩ := KP.exists_union (ZF.modelsKP V) A
  obtain ⟨L,l⟩ := KP.exists_union (ZF.modelsKP V) U
  obtain ⟨Q,rel,law⟩ := sq L
  obtainₛ P,sep := ⟪t ∈ A | t ∈ Q⟫ using I
  refine ⟨P,fun t => ⟨?_,?_⟩⟩
  · intro tP
    obtain ⟨h,hP,rfl⟩ := (e.full P t).mp tP
    obtain ⟨hA,hQ⟩ := (sep h).mp hP
    obtain ⟨a,b,ab⟩ := rel h hQ
    have ab' := image_kpair_l e.map e.full ab
    have edge : Rd_entry_d (e.map a) (e.map b) (e.map Q) := ⟨e.map h,ab',e.mem.mpr hQ⟩
    exact ⟨e.mem.mpr hA,e.map a,e.map b,ab',((law _ _).mp edge).2.2⟩
  · rintro ⟨tA,a,b,ab,same⟩
    obtain ⟨h,hA,rfl⟩ := (e.full A t).mp tA
    obtain ⟨i,j,ij,rfl,rfl⟩ := @image_kpair_pull_l N M (ZF.modelsKP V) Z.1 e.map e.inj e.full _ _ _ ab
    obtain ⟨s,v,ss,vv,hp⟩ := ij
    have iL := (l i).mpr ⟨s,(u s).mpr ⟨h,hA,(hp s).mpr (Or.inl rfl)⟩,(ss i).mpr rfl⟩
    have jL := (l j).mpr ⟨v,(u v).mpr ⟨h,hA,(hp v).mpr (Or.inr rfl)⟩,(vv j).mpr (Or.inr rfl)⟩
    obtain ⟨t',p',tQ⟩ := (law (e.map i) (e.map j)).mpr ⟨e.mem.mpr iL,e.mem.mpr jL,same⟩
    obtain rfl : t'=e.map h := J.unique p' ab
    exact e.mem.mpr ((sep h).mpr ⟨hA,e.mem.mp tQ⟩)

#print axioms gh_woodin_weak_cut_of_relations
end UltimateL.Intro.RankMarker
