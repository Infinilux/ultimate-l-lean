import UltimateL_WoodinGHSlidingStock
import YesMetaZFC.SetTheory.KP.OrdinalLimit

/-! The name cover used for finite-fragment hulls requires neither a
well-ordering of the reals nor a Ready level. Only the true ambient
Jensen hierarchy and an actual real enumeration of its base are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

include Z in
theorem gh_norm_enclosing_limit {w S : M.Domain} (hw : M.IsOmega w)
    (objects : List M.Domain) (gen : ∀ x, La_d S x) :
    ∃ β X, M.IsLimitOrdinal β ∧ Ja_d S β X ∧ ∀ x ∈ objects, M.mem x X := by
  obtain ⟨D, cover⟩ := kp_finite_cover_l K objects
  obtain ⟨α,C,lev,cs⟩ := la_bound_l S P₀ (X := D) (fun x _ => gen x)
  obtain ⟨β,lim,lt⟩ := kp_ordinal_limit_above_l K (fun {n} => @ZF.separates_l M Z n) hw lev.1
  obtain ⟨X,jx⟩ := ja_value_exists_l S P₀ β
  exact ⟨β,X,lim,⟨lim.1,jx⟩,fun x hx =>
    ja_mono_l S P₀ (lim.1.transitive α lt) lev.2 jx x (cs x (cover x hx).2)⟩

include Z in
theorem gh_norm_ambient_generator_chart {S γ C : M.Domain}
    (lev : Ja_d S γ C) (pos : ∃ i, M.mem i γ) :
    ∃ D G, Rd_closure_d D C ∧
      (∀ y, M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Rd_entry_d i y G) ∧
      (∀ i y, Rd_entry_d i y G ↔ M.mem i γ ∧ Relative.Ja_value_d S i y) := by
  obtainₛ (point) G, gf, rows := ⟪i ∈ γ ↦ y ∈ C | Relative.ja_value_sat_l(S,i,y)⟫ using J
  case value =>
    intro i ig
    obtain ⟨Y,jy⟩ := ja_value_exists_l S P₀ i
    exact ⟨Y,ja_mem_l S P₀ ig jy lev.2,jy,fun _ jz => ja_value_unique_l S P₀ jy jz⟩
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z J gf.1 gf.2.1
  obtainₛ D,dr := ⟪S ∪ V⟫
  have read y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Rd_entry_d i y G :=
    (dr y).trans (or_congr Iff.rfl ((vr y).trans (exists_congr fun i =>
      ⟨fun h => ⟨gf.input_mem_of_pairMember h,h⟩,And.right⟩)))
  have flat y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Relative.Ja_value_d S i y :=
    (read y).trans (or_congr Iff.rfl (exists_congr fun i =>
      ⟨fun ⟨_,h⟩ => (rows i y).mp h,fun h => ⟨h.1,(rows i y).mpr h⟩⟩))
  exact ⟨D,G,ja_flat_rudimentary Z lev pos flat,read,rows⟩

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_norm_ambient_native_chart {w f g R S C γ FS : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (gen : ∀ x, La_d S x) (trS : M.TransitiveSet S)
    (pos : ∃ v, M.mem v γ) (lev : Ja_d S γ C)
    (fn : M.IsSetFunctionFromTo J FS R S)
    (onto : M.IsSetSurjectiveOnto J FS R S) :
    ∃ β X P L Chart PR, M.IsLimitOrdinal β ∧ Ja_d S β X ∧
      M.mem C X ∧ M.mem R X ∧
      M.mem P X ∧ M.mem L X ∧ M.mem Chart X ∧ M.mem PR X ∧
      M.IsCartesianProduct J PR P R ∧ M.IsSetCodedWellOrder J L P ∧
      (∀ y, M.mem y C → ∃ p r, M.mem p P ∧ M.mem r R ∧ GhBoundedNameVal (M:=M) PR Chart p r y) ∧
      ∀ p r y y', GhBoundedNameVal (M:=M) PR Chart p r y →
        GhBoundedNameVal (M:=M) PR Chart p r y' → y = y' := by
  obtain ⟨D,G,cl,gens,levelRead⟩ := gh_norm_ambient_generator_chart Z lev pos
  obtain ⟨β,X,lim,up,keep⟩ := gh_norm_enclosing_limit Z real.1 [C,R,γ,FS,G] gen
  have cX := keep C (by simp)
  have rX := keep R (by simp)
  have γX := keep γ (by simp)
  have fsX := keep FS (by simp)
  have gX := keep G (by simp)
  obtain ⟨P,A,Chart,pX,words,_,space,chX,read⟩ :=
    gh_local_name_chart Z lim trS up real idx rX cX γX fsX gX
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  obtain ⟨L,lX,well,_⟩ := gh_local_name_order Z lim trS up real.1 wX γX lev.1 pX words
  obtain ⟨PR,prX,prod⟩ := gh_club_product Z rud pX rX
  have value p r y : GhBoundedNameVal (M:=M) PR Chart p r y ↔ GhLocalNameVal Chart p r y := by
    constructor
    · rintro ⟨a,_,pa,ay⟩
      exact ⟨a,pa,ay⟩
    · rintro ⟨a,pa,ay⟩
      obtain ⟨pp,rr,_⟩ := (read _ _ _).mp ⟨a,pa,ay⟩
      exact ⟨a,(prod a).mpr ⟨p,pp,r,rr,pa⟩,pa,ay⟩
  have single i a b (ha : Rd_entry_d i a G) (hb : Rd_entry_d i b G) : a = b :=
    ja_value_unique_l S P₀ ((levelRead i a).mp ha).2 ((levelRead i b).mp hb).2
  refine ⟨β,X,P,L,Chart,PR,lim,up,cX,rX,pX,lX,chX,prX,prod,well,?_,?_⟩
  · intro y yc
    obtain ⟨p,pp,r,rr,h⟩ := gh_ln_cover Z real idx space words pos cl gens onto yc
    exact ⟨p,r,pp,rr,(value _ _ _).mpr ((read _ _ _).mpr ⟨pp,rr,h⟩)⟩
  · intro p r y y' a b
    exact gh_ln_read_unique Z real idx fn.1.2 single ((read p r y).mp ((value p r y).mp a)).2.2
      ((read p r y').mp ((value p r y').mp b)).2.2

#print axioms gh_norm_enclosing_limit
#print axioms gh_norm_ambient_native_chart
end UltimateL.Intro.RankMarker
