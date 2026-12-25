import UltimateL_WoodinKWUnionGeneric

/-! In the auxiliary extension the union is an actual set; realization
of the ordinary Lévy names puts both backgrounds into one common model.
No assumption on whether the auxiliary extension adds reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

include Z
theorem gh_kw_common {v δ K₁ P S : N.Domain} {B O : M.Domain} {H : M.Domain → Prop}
    (frame : GhKWPrefixOrder C e Ω v B O)
    (high : Levy W v δ K₁ P S)
    (gen : Generic_d M B O B H) (gg : Generic_d N P S P (GhKWUnion e H)) :
    let V := extension_l M Z B O B H
    let G := GhKWUnion e H
    V.Models ZF ∧
    ∃ (u : FullMap M V) (k : FullMap (extension_l N W P S P G) V),
      (∀ a,Gval_d M B O B H a (u.map a)) ∧
      (∀ a y,Gval_d N P S P G a y → k.map y=u.map (e.map a)) ∧
      ∃ (F : V.Domain) (F₀ : (extension_l N W P S P G).Domain),
        k.map F₀ = F ∧ ∀ y,V.mem y F ↔ ∃ q,G q ∧ u.map (e.map q)=y := by
  intro V G
  have zv := preserves_zf_l frame.order Z gen
  obtain ⟨p,pg⟩ := gen.inhabited
  obtain ⟨i,ic,fi,ii⟩ := check_map_l frame.order Z gen pg
  let u : FullMap M V := ⟨i,ii,fi⟩
  have own a := (gval_check_map_l frame.order Z gen pg i ic a (i a)).mpr rfl
  obtain ⟨J₀,read,_⟩ := gen.value_set_l Z frame.order i own
  obtain ⟨F,un⟩ := KP.exists_union (ZF.modelsKP zv) J₀
  have union y : V.mem y F ↔ ∃ q,G q ∧ u.map (e.map q)=y := by
    apply (un y).trans
    constructor
    · rintro ⟨X,xj,yx⟩
      obtain ⟨A,ha,rfl⟩ := (read X).mp xj
      obtain ⟨z,za,rfl⟩ := (fi A y).mp yx
      obtain ⟨_,_,_,_,_,_,seen⟩ := (frame.filters A).mp (gen.proper _ ha).1
      obtain ⟨q,_,rfl⟩ := (seen z).mp za
      exact ⟨q,⟨A,ha,za⟩,rfl⟩
    · rintro ⟨q,⟨A,ha,qa⟩,rfl⟩
      exact ⟨i A,(read _).mpr ⟨A,ha,rfl⟩,(fi A _).mpr ⟨e.map q,qa,rfl⟩⟩
  let m := e.composed u
  have sub : V.MemberSubset F (m.map P) := by
    intro y hy
    obtain ⟨q,gq,rfl⟩ := (union y).mp hy
    exact m.mem.mpr (gg.proper _ gq).1
  have eq : G = fun q => V.mem (m.map q) F := by
    funext q
    apply propext
    exact Iff.trans ⟨fun gq => ⟨q,gq,rfl⟩,by rintro ⟨p,gp,h⟩; exact m.inj h ▸ gp⟩ (union _).symm
  change Generic_d N P S P G at gg
  rw [eq] at gg
  obtain ⟨k,F₀,he,fix,_⟩ := gh_larson_fibre_extension_grounded zv W m (Levy.poset W high) sub gg
  rw [eq] at union ⊢
  exact ⟨zv,u,k,own,fix,F,F₀,he,union⟩

#print axioms gh_kw_common
end UltimateL.Intro.RankMarker
