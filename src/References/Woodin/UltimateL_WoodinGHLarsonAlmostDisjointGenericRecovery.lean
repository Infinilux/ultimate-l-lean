import UltimateL_WoodinGHLarsonAlmostDisjointDense
import UltimateL_WoodinGHLarsonAlmostDisjointRecover

/-! The same actual generic real both codes the designated set and
recovers the very filter used to add it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_ad_generic_code_recovery
    {w κ B V Y T P R : M.Domain} {G : M.Domain → Prop}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y T)
    (rows : Co_ad_rows_d w T) (g : Generic_d M P R P G) :
    ∃ e : M.Domain → (extension_l M Z P R P G).Domain,
      (∀ x, Gval_d M P R P G x (e x)) ∧ Function.Injective e ∧
      (∀ x y, (extension_l M Z P R P G).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) ∧
      ∃ a, Co_code_real_d (e w) (e B) (e T) a ∧ ∀ p, M.mem p P →
        (G p ↔ GhLarsonADRecovered (e V) (e Y) (e T) a (e p)) := by
  let E := extension_l M Z P R P G
  let W := preserves_zf_l O.order Z g
  let K' := ZF.modelsKP W
  obtain ⟨b,bg⟩ := g.inhabited
  obtain ⟨e,ev,ef,ei⟩ := check_map_l O.order Z g bg
  have val x := (gval_check_map_l O.order Z g bg e ev x (e x)).mpr rfl
  obtain ⟨H,memH,sets⟩ := Generic_d.value_set_l Z O.order g e val
  have hg := sets P
  have fg : Poset_filter_d E (e P) (e R) (e P) H := ⟨hg.proper,hg.inhabited,hg.upward,hg.directed⟩
  have hw' := image_omega_kp_l e ei ef Z K' hw
  have fn' : Fn0_d (e κ) (e Y) (e T) := fn0_of_function_l K'
    (image_function_l (hEN:=W.1) (hPN:=KP.exists_pair K') e ei ef (fn0_function_l K fn))
  have me {x y} : E.mem (e x) (e y) ↔ M.mem x y := image_member_l e ei ef
  have re x y F : Rd_entry_d x y F ↔ Rd_entry_d (e x) (e y) (e F) :=
    image_entry_iff_l e ei ef (KP.exists_pair K) W.1 x y F
  obtain ⟨a,code,read⟩ := gh_larson_ad_code_of_task_hits W
    (gh_larson_ad_read_data_image Z W e ei ef (gh_larson_ad_read_data Z O hw)) hw' fn' fg (by
      intro i ik n nw
      obtain ⟨i₀,ik₀,eqi⟩ := (ef κ i).mp ik
      obtain ⟨n₀,nw₀,eqn⟩ := (ef w n).mp nw
      subst i; subst n
      obtain ⟨D,task,dense⟩ := gh_larson_ad_task_dense Z O hw wk pow fn rows ik₀ nw₀
      obtain ⟨p,pg,pD⟩ := g.meets b bg D (fun q qp => dense.2 q qp.1 qp.2.1)
      obtain ⟨s,sV,F,FV,pt,h⟩ := (task.2 p (task.1 p pD)).mp pD
      refine ⟨e p,(memH (e p)).mpr ⟨p,pg,rfl⟩,e s,me.mpr sV,e F,me.mpr FV,image_kpair_l e ef pt,?_⟩
      rcases h with ⟨no,ii⟩ | ⟨ii,y,yY,iy,m,ms,nm,my⟩
      · exact .inl ⟨fun h => no (me.mp h),me.mpr ii⟩
      · exact .inr ⟨me.mpr ii,e y,me.mpr yY,(re i₀ y T).mp iy,e m,me.mpr ms,me.mpr nm,me.mpr my⟩)
  exact ⟨e,val,ei,ef,a,code,gh_larson_ad_image_real_recovers Z W e ei ef O hw wk pow g memH read⟩

#print axioms gh_larson_ad_generic_code_recovery
end UltimateL.Intro.RankMarker
