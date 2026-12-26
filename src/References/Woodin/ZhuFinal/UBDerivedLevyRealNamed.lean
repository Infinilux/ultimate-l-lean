import UBDerivedLevyStageCofinal
import UBDerivedDensePushBoth
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W X : Structure.{0}} (ZW : W.Models ZF) (ZX : X.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KX" => ZF.modelsKP ZX
local_alias "I" => kp_pair_l KX
set_option maxHeartbeats 6000000

include ZW ZX in
theorem vp_named_real_image_iff (j:FullMap W X) {ω P L:W.Domain} {H x:X.Domain}
    (hw:W.IsOmega ω) (xf:Fn0_d (j.map ω) (j.map ω) x)
    (O:Cond_order_d W P L P) (hs:X.MemberSubset H (j.map P))
    (gen:Generic_d W P L P (fun q=>X.mem (j.map q) H))
    (r:FullMap (extension_l W ZW P L P (fun q=>X.mem (j.map q) H)) X)
    (ground:∀ a y,Gval_d W P L P (fun q=>X.mem (j.map q) H) a y→r.map y=j.map a) :
    (∃ V τ:W.Domain,W.mem τ V∧Supp_d W P V∧Nv_value_d (M:=X) H (j.map V) (j.map τ) x)↔
      ∃ y,r.map y=x := by
  refine ⟨?_,vp_canonical_real_support ZW ZX j hw xf O hs gen r ground⟩
  rintro ⟨V,τ,τV,supp,val⟩
  let B := extension_l W ZW P L P (fun q=>X.mem (j.map q) H)
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k₀,checks,kfull,ki⟩ := check_map_l O ZW gen bg
  let k : FullMap W B := ⟨k₀,ki,kfull⟩
  have rg a := ground a (k.map a) ((gval_check_map_l O ZW gen bg k.map checks a (k.map a)).mpr rfl)
  obtain ⟨s,law⟩ := actual_generic_full_map ZW ZX j O hs gen
  have sg a : s.map (k.map a)=j.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor ZX ZW j O hs gen bg s law ck (checks a t ck)
  obtain ⟨y,τy⟩ := name_value_l (R:=L) (z:=P) (U:=fun q=>X.mem (j.map q) H) (show Name_d W P τ from ⟨V,τV,supp⟩)
  have sy := (vp_nv_actual_qvalue_iff ZW ZX j O hs gen s law τV supp τy x).mp val
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct ZW J ω ω
  have prod' := image_product_l (hEN:=ZX.1) (hPN:=KP.exists_pair KX) j.map j.inj j.full prod
  have sub:X.MemberSubset (s.map y) (j.map D) := by
    intro a ax
    have fn := fn0_function_l KX xf
    obtain ⟨i,j₀,pair⟩ := fn.1.1 a (sy.symm ▸ ax)
    exact (prod' a).mpr ⟨i,fn.input_mem_of_pairMember ⟨a,pair,sy.symm ▸ ax⟩,j₀,
      fn.output_mem_of_pairMember ⟨a,pair,sy.symm ▸ ax⟩,pair⟩
  exact ⟨y,(vp_ground_subset_unique ZX j k s r sg rg sub).symm.trans sy.symm⟩

#print axioms vp_named_real_image_iff
end UltimateL.HODSeat.RelativeDegree.Vopenka
