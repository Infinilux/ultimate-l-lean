import UBDerivedMixedSubsetBounded
import UBDerivedLevyBoundedQuotients
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2500000
include ZW ZE in
theorem vp_canonical_subset_support (j : FullMap W E) {D : W.Domain} {P L : W.Domain} {H x : E.Domain}
    (subx:E.MemberSubset x (j.map D))
    (O : Cond_order_d W P L P) (hs : E.MemberSubset H (j.map P))
    (gen : Generic_d W P L P (fun q=>E.mem (j.map q) H))
    (r : FullMap (extension_l W ZW P L P (fun q=>E.mem (j.map q) H)) E)
    (ground : ∀ a y,Gval_d W P L P (fun q=>E.mem (j.map q) H) a y→r.map y=j.map a)
    (xin : ∃ y,r.map y=x) :
    ∃ V τ : W.Domain,W.mem τ V∧Supp_d W P V∧Nv_value_d (M:=E) H (j.map V) (j.map τ) x := by
  let B := extension_l W ZW P L P (fun q=>E.mem (j.map q) H)
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k₀,checks,kfull,ki⟩ := check_map_l O ZW gen bg
  let k : FullMap W B := ⟨k₀,ki,kfull⟩
  have rg a := ground a (k.map a) ((gval_check_map_l O ZW gen bg k.map checks a (k.map a)).mpr rfl)
  obtain ⟨s,law⟩ := actual_generic_full_map ZW ZE j O hs gen
  have sg a : s.map (k.map a)=j.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor ZE ZW j O hs gen bg s law ck (checks a t ck)
  obtain ⟨y,ey⟩ := xin
  have sub : E.MemberSubset (r.map y) (j.map D) := fun a ax=>subx a (ey ▸ ax)
  have eq := (vp_ground_subset_unique ZE j k r s rg sg sub).symm.trans ey
  obtain ⟨τ,V,R,X,F,_,τV,supp,edges,ev,val⟩ := law y
  exact ⟨V,τ,τV,supp,j.mem.mpr τV,R,X,F,edges,ev,eq ▸ val⟩

include ZW ZE in
theorem vp_named_subset_image_iff (j:FullMap W E) {D P L:W.Domain} {H x:E.Domain}
    (subx:E.MemberSubset x (j.map D))
    (O:Cond_order_d W P L P) (hs:E.MemberSubset H (j.map P))
    (gen:Generic_d W P L P (fun q=>E.mem (j.map q) H))
    (r:FullMap (extension_l W ZW P L P (fun q=>E.mem (j.map q) H)) E)
    (ground:∀ a y,Gval_d W P L P (fun q=>E.mem (j.map q) H) a y→r.map y=j.map a) :
    (∃ V τ:W.Domain,W.mem τ V∧Supp_d W P V∧Nv_value_d (M:=E) H (j.map V) (j.map τ) x)↔
      ∃ y,r.map y=x := by
  refine ⟨?_,vp_canonical_subset_support ZW ZE j subx O hs gen r ground⟩
  rintro ⟨V,τ,τV,supp,val⟩
  let B := extension_l W ZW P L P (fun q=>E.mem (j.map q) H)
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k₀,checks,kfull,ki⟩ := check_map_l O ZW gen bg
  let k : FullMap W B := ⟨k₀,ki,kfull⟩
  have rg a := ground a (k.map a) ((gval_check_map_l O ZW gen bg k.map checks a (k.map a)).mpr rfl)
  obtain ⟨s,law⟩ := actual_generic_full_map ZW ZE j O hs gen
  have sg a : s.map (k.map a)=j.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor ZE ZW j O hs gen bg s law ck (checks a t ck)
  obtain ⟨y,τy⟩ := name_value_l (R:=L) (z:=P) (U:=fun q=>E.mem (j.map q) H) (show Name_d W P τ from ⟨V,τV,supp⟩)
  have sy := (vp_nv_actual_qvalue_iff ZW ZE j O hs gen s law τV supp τy x).mp val
  have sub : E.MemberSubset (s.map y) (j.map D) := fun a ax=>subx a (sy ▸ ax)
  exact ⟨y,(vp_ground_subset_unique ZE j k s r sg rg sub).symm.trans sy.symm⟩


#print axioms vp_canonical_subset_support
#print axioms vp_named_subset_image_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka
