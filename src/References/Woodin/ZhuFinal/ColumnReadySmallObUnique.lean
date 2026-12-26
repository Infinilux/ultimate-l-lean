import ColumnReadySmallObSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
set_option maxHeartbeats 300000
attribute [local irreducible] vp_ob_base_m vp_ob_body_m
include Z in
theorem vp_ob_in_unique {B q p a b : M.Domain}
    (oa : VpObIn B q p a) (ob : VpObIn B q p b) : a=b := by
  obtain ⟨bt,qb,pb,ab,h⟩ := vp_ob_in_iff.mp oa
  obtain ⟨_,_,_,bb,g⟩ := vp_ob_in_iff.mp ob
  let ne : Nonempty {x : M.Domain // M.mem x B} := ⟨⟨q,qb⟩⟩
  let L := rt_model_l B ne
  let A : L.Domain := ⟨a,ab⟩
  let C : L.Domain := ⟨b,bb⟩
  let Q : L.Domain := ⟨q,qb⟩
  let P : L.Domain := ⟨p,pb⟩
  let ρ : Env L 3 := ⟨fun i=>[Q,P,A].get i,fun _=>Q⟩
  let η : Env L 3 := ⟨fun i=>[Q,P,C].get i,fun _=>Q⟩
  have eA : ∀x : L.Domain, Formula.satisfies (ρ.push x) vp_ob_body_m↔x=A := by
    have hh : Formula.satisfies ρ vp_ob_test_m := h
    simp only [vp_ob_test_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 bt ne)] at hh
    exact hh.2
  have eC : ∀x : L.Domain, Formula.satisfies (η.push x) vp_ob_body_m↔x=C := by
    have gg : Formula.satisfies η vp_ob_test_m := g
    simp only [vp_ob_test_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff,Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 bt ne)] at gg
    exact gg.2
  have t := (eA A).mpr rfl
  have tc : Formula.satisfies (η.push A) vp_ob_body_m := by
    unfold vp_ob_body_m at t ⊢
    exact (Formula.bind_congr_l vp_ob_base_m vp_ob_base_closed (ρ.push A) (η.push A)
      (fun i=>[.bound 1,.bound 2,.newest].get i) (fun i=>[.bound 1,.bound 2,.newest].get i)
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))).mp t
  exact congrArg Subtype.val ((eC A).mp tc)

#print axioms vp_ob_in_unique
end UltimateL.RouteCol

