import UBDerivedSmallCollapseGeneric
import ColumnRealHCZF
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

include Z in
theorem vp_hc_unordered_pair_zf {w x y p : M.Domain} (hw : M.IsOmega w)
    (hx : HCActual (M:=M) w x) (hy : HCActual (M:=M) w y) (pair : Pair_d M p x y) : HCActual (M:=M) w p := by
  obtain ⟨T,f,tr,xt,ff,fi⟩ := hx
  obtain ⟨U,g,ur,yu,gf,gi⟩ := hy
  have fI : M.IsSetInjectionFromTo J f T w := ⟨fn0_function_l K ff,fun a b i ai bi=>fi a
    ((fn0_function_l K ff).input_mem_of_pairMember ai) b ((fn0_function_l K ff).input_mem_of_pairMember bi)
    i ((fn0_function_l K ff).output_mem_of_pairMember ai) ai bi⟩
  have gI : M.IsSetInjectionFromTo J g U w := ⟨fn0_function_l K gf,fun a b i ai bi=>gi a
    ((fn0_function_l K gf).input_mem_of_pairMember ai) b ((fn0_function_l K gf).input_mem_of_pairMember bi)
    i ((fn0_function_l K gf).output_mem_of_pairMember ai) ai bi⟩
  obtain ⟨V,vr⟩ := KP.exists_unionOfTwo K T U
  have trV : M.TransitiveSet V := fun a av b ba=>(vr b).mpr (((vr a).mp av).elim (fun h=>.inl (tr a h b ba)) (fun h=>.inr (ur a h b ba)))
  have inf : M.IsInfiniteCardinal J w w := ⟨ZF.omega_cardinal_l J Z hw,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩
  have vc := ZF.infinite_union_two_l J Z hw inf ⟨f,fI⟩ ⟨g,gI⟩ vr
  obtain ⟨B,br⟩ := KP.exists_insert K V p
  have trB : M.TransitiveSet B := by
    intro a av b ba
    refine (br b).mpr (.inl ?_)
    rcases (br a).mp av with h|rfl
    · exact trV a h b ba
    · exact ((pair b).mp ba).elim (fun r=>r.symm ▸ (vr x).mpr (.inl xt)) (fun r=>r.symm ▸ (vr y).mpr (.inr yu))
  obtain ⟨l,li⟩ := ZF.infinite_insert_l J Z hw inf vc br
  exact ⟨B,l,trB,(br p).mpr (.inr rfl),fn0_of_function_l K li.1,fun a _ b _ i _ ai bi=>li.2 a b i ai bi⟩

include Z in
theorem vp_hc_pair_zf {w x y p : M.Domain} (hw : M.IsOmega w)
    (hx : HCActual (M:=M) w x) (hy : HCActual (M:=M) w y) (pair : KPair_d M p x y) : HCActual (M:=M) w p := by
  obtain ⟨s,t,ss,st,pt⟩ := pair
  have hs := vp_hc_unordered_pair_zf Z hw hx hx (fun z=>(ss z).trans ⟨Or.inl,fun h=>h.elim id id⟩)
  exact vp_hc_unordered_pair_zf Z hw hs (vp_hc_unordered_pair_zf Z hw hx hy st) pt

include Z in
/-- Arbitrary actual subsets of an HC set are HC, even outside the
original inner model. This is a literal transitive-cover proof. -/
theorem vp_hc_subset {w x y : M.Domain} (hw : M.IsOmega w)
    (hx : HCActual (M:=M) w x) (sub : M.MemberSubset y x) : HCActual (M:=M) w y := by
  obtain ⟨T,f,tr,xt,ff,fi⟩ := hx
  have fI : M.IsSetInjectionFromTo J f T w := ⟨fn0_function_l K ff,fun a b i ai bi=>fi a
    ((fn0_function_l K ff).input_mem_of_pairMember ai) b ((fn0_function_l K ff).input_mem_of_pairMember bi)
    i ((fn0_function_l K ff).output_mem_of_pairMember ai) ai bi⟩
  obtain ⟨B,br⟩ := KP.exists_insert K T y
  have trB : M.TransitiveSet B := by
    intro a av b ba
    refine (br b).mpr (.inl ?_)
    rcases (br a).mp av with h|rfl
    · exact tr a h b ba
    · exact tr x xt b (sub b ba)
  have inf : M.IsInfiniteCardinal J w w := ⟨ZF.omega_cardinal_l J Z hw,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩
  obtain ⟨l,li⟩ := ZF.infinite_insert_l J Z hw inf ⟨f,fI⟩ br
  exact ⟨B,l,trB,(br y).mpr (.inr rfl),fn0_of_function_l K li.1,fun a _ b _ i _ ai bi=>li.2 a b i ai bi⟩

#print axioms vp_hc_pair_zf
#print axioms vp_hc_subset
end UltimateL.HODSeat.RelativeDegree.Vopenka
