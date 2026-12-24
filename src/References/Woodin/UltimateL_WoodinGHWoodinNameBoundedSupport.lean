import UltimateL_WoodinGHWoodinNamePointSyntax

/-! A single ground support supplies names for every member of any
actual object of the name quotient. Their values are computed inside
that very quotient using the image of the ground support. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {H M : Structure.{0}} (Z : M.Models ZF) (V : H.Models ZF)
set_option maxHeartbeats 3000000

include Z in
theorem gh_woodin_named_members_on_support (e : FullMap H M) {B O z D τ : H.Domain} {F : M.Domain}
    (ord : Cond_order_d H B O z) (gen : Generic_d H B O z (fun p => M.mem (e.map p) F))
    (supp : Supp_d H B D) (td : H.mem τ D) :
    let G := fun p : H.Domain => M.mem (e.map p) F
    let E := extension_l H V B O z G
    ∀ (j : FullMap H E) (k : FullMap E M) (Y A : E.Domain),
    (∀ a, k.map (j.map a)=e.map a) → k.map Y=F →
    (∀ s a, Qval_d H B O z G s a → GhLarsonFibreValue e B s F (k.map a)) →
    Qval_d H B O z G τ A → ∀ a, E.mem a A →
      ∃ s, E.mem s (j.map D) ∧ Nv_value_d Y (j.map D) s a := by
  let G := fun p : H.Domain => M.mem (e.map p) F
  let E := extension_l H V B O z G
  let W := preserves_zf_l ord V gen
  dsimp only
  intro j k Y A ag kY values ta a aA
  obtain ⟨s,b,edge,_,sa⟩ := (qval_mem_l ord V gen ta).mp aA
  have sd := (supp_entry_l H supp td edge).1
  obtain ⟨R,X,P,er,ev⟩ := nv_eval_exists_l W Y (j.map D)
  obtain ⟨c,_,out⟩ := ev.function.2.1 (j.map s) (j.mem.mpr sd)
  have vc : Nv_value_d Y (j.map D) (j.map s) c := ⟨j.mem.mpr sd,R,X,P,er,ev,out⟩
  have pr := gh_name_value_image Z W k vc
  simp only [kY,ag] at pr
  have fv : GhLarsonFibreValue e B s F (k.map c) := ⟨D,sd,supp,pr⟩
  obtain ⟨_,_,one⟩ := gh_larson_fibre_values_exist Z V e F (show Name_d H B s from ⟨D,sd,supp⟩)
  have eq := k.inj ((one _ fv).trans (one _ (values s a sa)).symm)
  exact ⟨j.map s,j.mem.mpr sd,eq ▸ vc⟩

#print axioms gh_woodin_named_members_on_support
end UltimateL.Intro.RankMarker
