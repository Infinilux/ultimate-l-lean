import UBPointedConverse
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpTreeOnly / vpTreeOnly_m (R S F T) in M using Z.1,K :=
  ⟪VpPerfectTree(R,F,T) ∧ ∀ y ∈ R,branch_sat_l(F,T,y) → RelLe(S,T,y)⟫
set_predicate VpBody / vpBody_m (R F T B) in M :=
  ⟪∀ x,x ∈ B ↔ x ∈ R ∧ branch_sat_l(F,T,x)⟫

include Z in
theorem vp_body_exists (R F T : M.Domain) : ∃ B,VpBody (M:=M) R F T B := by
  obtainₛ B,br := ⟪x ∈ R | branch_sat_l(F,T,x)⟫
  exact ⟨B,br⟩

/-- The branch-set map is a genuine order embedding: because every
node of a perfect tree has a full branch, body inclusion reflects the
literal tree inclusion order. -/
theorem vp_body_containment {R F T U B C : M.Domain}
    (t : VpPerfectTree (M:=M) R F T) (u : VpPerfectTree (M:=M) R F U)
    (body : VpBody (M:=M) R F T B) (body' : VpBody (M:=M) R F U C) :
    M.MemberSubset T U ↔ M.MemberSubset B C := by
  -- Keep the existing public parameter for compatibility.
  have _ := u
  constructor
  · intro tu x xb
    obtain ⟨xr,br⟩ := (body x).mp xb
    exact (body' x).mpr ⟨xr,fun s sf sx=>tu s (br s sf sx)⟩
  · intro bc s st
    obtain ⟨x,xr,_,_,br,_,sx,_,_⟩ := t.2.2 s st
    exact ((body' x).mp (bc x ((body x).mpr ⟨xr,br⟩))).2 s (t.1.1 s st) sx

/-- Actual set-sized dense embedding between both original forcing
posets: no arbitrary selection of a tree per positive set is assumed. -/
theorem vp_pointed_dense_embedding {w R S F P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q) (space : Fseq_space_d J w w F)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p) :
    ∃ Q L k,
      (∀ T,M.mem T Q ↔ VpTreeOnly (M:=M) R S F T) ∧
      (∀ T U,Rd_entry_d T U L ↔ M.mem T Q ∧ M.mem U Q ∧ M.MemberSubset T U) ∧
      M.IsSetInjectionFromTo J k Q P ∧
      (∀ T p,Rd_entry_d T p k → VpBody (M:=M) R F T p) ∧
      (∀ T U p q,Rd_entry_d T p k → Rd_entry_d U q k →
        (M.MemberSubset T U ↔ M.MemberSubset p q)) ∧
      ∀ p,M.mem p P → ∃ T q,M.mem T Q ∧ Rd_entry_d T q k ∧ M.MemberSubset q p := by
  obtainₛ Q,qr := ⟪T ∈ 𝒫(F) | VpTreeOnly(R,S,F,T)⟫
  have qlaw T : M.mem T Q ↔ VpTreeOnly (M:=M) R S F T :=
    (qr T).trans ⟨And.right,fun h=>⟨h.1.1.1,h⟩⟩
  obtainₛ L,_rel,lr := ⟪T,U ∈ Q | T ⊆ U⟫ using J
  obtainₛ (point) k,kf,kr := ⟪T ∈ Q ↦ p ∈ P | VpBody(R,F,T,p)⟫ using J
  case value =>
    intro T TQ
    obtain ⟨p,pb⟩ := vp_body_exists Z R F T
    have bodypos : VpPointedPerfect (M:=M) R S F p T := by
      obtain ⟨perf,point⟩ := (qlaw T).mp TQ
      exact ⟨perf,fun x xr br=>⟨(pb x).mpr ⟨xr,br⟩,point x xr br⟩⟩
    have pP := (pc p).mpr ⟨fun x xp=>((pb x).mp xp).1,vp_pointed_tree_positive Z real dc space bodypos⟩
    exact ⟨p,pP,pb,fun q qb=>Z.1.eq_of_same_members _ _ fun x=>(pb x).trans (qb x).symm⟩
  have refl T U p q (Tp : Rd_entry_d T p k) (Uq : Rd_entry_d U q k) :
      M.MemberSubset T U ↔ M.MemberSubset p q :=
    vp_body_containment ((qlaw T).mp (kf.input_mem_of_pairMember Tp)).1
      ((qlaw U).mp (kf.input_mem_of_pairMember Uq)).1 ((kr T p).mp Tp).2 ((kr U q).mp Uq).2
  refine ⟨Q,L,k,qlaw,lr,⟨kf,?_⟩,fun T p Tp=>((kr T p).mp Tp).2,refl,?_⟩
  · intro T U p Tp Up
    exact Z.1.eq_of_same_members _ _ fun s=>⟨(refl T U p p Tp Up).mpr (fun _ h=>h) s,
      (refl U T p p Up Tp).mpr (fun _ h=>h) s⟩
  · intro p pp
    obtain ⟨T,pt⟩ := vp_actual_pointed_perfect_tree Z real ad sord space ((pc p).mp pp).2
    have TQ := (qlaw T).mpr ⟨pt.1,fun y yr br=>(pt.2 y yr br).2⟩
    obtain ⟨q,qq,Tq⟩ := kf.2.2 T TQ
    exact ⟨T,q,TQ,Tq,fun x xq=>by
      obtain ⟨xr,br⟩ := (((kr T q).mp Tq).2 x).mp xq
      exact (pt.2 x xr br).1⟩

#print axioms vp_pointed_dense_embedding
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
