import UBDerivedAuxDense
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
include ZE in
/-- Any two full realizations agreeing on original ground values
agree on a subset of a ground set. This suffices for literal reals;
no external well-foundedness or whole-class uniqueness is assumed. -/
theorem vp_ground_subset_unique {B : Structure.{0}} (j : FullMap W E) (k : FullMap W B)
    (r s : FullMap B E) (rg : ∀ a,r.map (k.map a)=j.map a) (sg : ∀ a,s.map (k.map a)=j.map a)
    {x : B.Domain} {Y : W.Domain} (sub : E.MemberSubset (r.map x) (j.map Y)) : r.map x=s.map x := by
  have xb : B.MemberSubset x (k.map Y) := fun b bx=>r.mem.mp ((rg Y).symm ▸ sub _ (r.mem.mpr bx))
  apply ZE.1.eq_of_same_members
  intro a
  constructor
  · intro ax
    obtain ⟨b,bx,rfl⟩ := (r.full x a).mp ax
    obtain ⟨c,cy,rfl⟩ := (k.full Y b).mp (xb b bx)
    exact (rg c).symm ▸ (sg c ▸ s.mem.mpr bx)
  · intro ax
    obtain ⟨b,bx,rfl⟩ := (s.full x a).mp ax
    obtain ⟨c,cy,rfl⟩ := (k.full Y b).mp (xb b bx)
    exact (sg c).symm ▸ (rg c ▸ r.mem.mpr bx)

include ZW ZE in
theorem vp_canonical_real_support (j : FullMap W E) {ω : W.Domain} {P L : W.Domain} {H x : E.Domain}
    (hw : W.IsOmega ω) (xf : Fn0_d (j.map ω) (j.map ω) x)
    (O : Cond_order_d W P L P) (hs : E.MemberSubset H (j.map P))
    (gen : Generic_d W P L P (fun q=>E.mem (j.map q) H))
    (r : FullMap (extension_l W ZW P L P (fun q=>E.mem (j.map q) H)) E)
    (ground : ∀ a y,Gval_d W P L P (fun q=>E.mem (j.map q) H) a y→r.map y=j.map a)
    (xin : ∃ y,r.map y=x) :
    ∃ V τ : W.Domain,W.mem τ V∧Supp_d W P V∧Nv_value_d (M:=E) H (j.map V) (j.map τ) x := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  let B := extension_l W ZW P L P (fun q=>E.mem (j.map q) H)
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨k₀,checks,kfull,ki⟩ := check_map_l O ZW gen bg
  let k : FullMap W B := ⟨k₀,ki,kfull⟩
  have rg a := ground a (k.map a) ((gval_check_map_l O ZW gen bg k.map checks a (k.map a)).mpr rfl)
  obtain ⟨s,law⟩ := actual_generic_full_map ZW ZE j O hs gen
  have sg a : s.map (k.map a)=j.map a := by
    obtain ⟨t,ck,_,_⟩ := zf_check_l W ZW (gen.proper b bg).1 a
    exact checked_name_matches_ground_anchor ZE ZW j O hs gen bg s law ck (checks a t ck)
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct ZW J ω ω
  have prod' := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full prod
  obtain ⟨y,ey⟩ := xin
  have sub : E.MemberSubset (r.map y) (j.map Y) := by
    intro a ax
    have fn := fn0_function_l KE xf
    obtain ⟨i,k,pair⟩ := fn.1.1 a (ey ▸ ax)
    exact (prod' a).mpr ⟨i,fn.input_mem_of_pairMember ⟨a,pair,ey ▸ ax⟩,k,fn.output_mem_of_pairMember ⟨a,pair,ey ▸ ax⟩,pair⟩
  have eq := (vp_ground_subset_unique ZE j k r s rg sg sub).symm.trans ey
  obtain ⟨τ,V,R,X,F,_,τV,supp,edges,ev,val⟩ := law y
  exact ⟨V,τ,τV,supp,j.mem.mpr τV,R,X,F,edges,ev,eq ▸ val⟩

#print axioms vp_ground_subset_unique
#print axioms vp_canonical_real_support
end UltimateL.HODSeat.RelativeDegree.Vopenka
