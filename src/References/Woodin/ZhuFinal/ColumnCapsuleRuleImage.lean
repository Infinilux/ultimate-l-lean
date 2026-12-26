import ColumnCapsuleRankRule
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M N : Structure.{0}} (e : M.Domain→N.Domain)
theorem vp_numeric_domain_image {U D₀ A k dt one : M.Domain} :
    (vpNumericDomainRule U D₀ A k dt one).image_m e =
      vpNumericDomainRule (e U) (e D₀) (e A) (e k) (e dt) (e one) := by
  have eq : e ∘ (fun i : Fin 5 => [D₀,A,k,dt,one].get i) =
      fun i=>[e D₀,e A,e k,e dt,e one].get i := funext fun i=>nr_list_arg_image_l e [D₀,A,k,dt,one] i
  simp only [Af_rule.image_m,vpNumericDomainRule,eq]
  rfl
theorem vp_numeric_edge_image {U w D₀ R₀ A k rt one : M.Domain} :
    (vpNumericEdgeRule U w D₀ R₀ A k rt one).image_m e =
      vpNumericEdgeRule (e U) (e w) (e D₀) (e R₀) (e A) (e k) (e rt) (e one) := by
  have eq : e ∘ (fun i : Fin 7 => [w,D₀,R₀,A,k,rt,one].get i) =
      fun i=>[e w,e D₀,e R₀,e A,e k,e rt,e one].get i := funext fun i=>nr_list_arg_image_l e [w,D₀,R₀,A,k,rt,one] i
  simp only [Af_rule.image_m,vpNumericEdgeRule,eq]
  rfl
theorem vp_numeric_root_image {U A k t row one : M.Domain} :
    (vpNumericRootRule U A k t row one).image_m e =
      vpNumericRootRule (e U) (e A) (e k) (e t) (e row) (e one) := by
  have eq : e ∘ (fun i : Fin 5 => [A,k,t,row,one].get i) =
      fun i=>[e A,e k,e t,e row,e one].get i := funext fun i=>nr_list_arg_image_l e [A,k,t,row,one] i
  simp only [Af_rule.image_m,vpNumericRootRule,eq]
  rfl
theorem vp_numeric_rank_image {U w κ A k rt one : M.Domain} :
    (vpNumericRankRule U w κ A k rt one).image_m e =
      vpNumericRankRule (e U) (e w) (e κ) (e A) (e k) (e rt) (e one) := by
  have eq : e ∘ (fun i : Fin 6 => [w,κ,A,k,rt,one].get i) =
      fun i=>[e w,e κ,e A,e k,e rt,e one].get i := funext fun i=>nr_list_arg_image_l e [w,κ,A,k,rt,one] i
  simp only [Af_rule.image_m,vpNumericRankRule,eq]
  rfl
end UltimateL.RouteCol

