import ColumnSubsetsCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (C : N.Models ZFC) (Z : M.Models ZF) (e : FullMap N M)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => pairs C
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include C in
theorem generic_of_relative_countable_poset {w R : M.Domain} {P T p : N.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (O : Cond_order_d N P T P) (hp : N.mem p P)
    {f : M.Domain} (fn : M.IsSetFunctionFromTo J f w (e.map P))
    (onto : M.IsSetSurjectiveOnto J f w (e.map P)) :
    ∃ H,M.MemberSubset H (e.map P) ∧ M.mem (e.map p) H ∧
      Generic_d N P T P (fun q=>M.mem (e.map q) H) := by
  obtain ⟨D,family⟩ := dense_family_l W P T P
  have nonempty : N.mem P D := (family P).mpr
    ⟨fun q hq=>⟨hq,fun eq=>KP.mem_irrefl_d (ZF.modelsKP W) P (eq ▸ hq)⟩,
      fun q hq ne=>⟨q,below_refl_l O hq ne,hq⟩⟩
  obtain ⟨κ,card,f₀,bij⟩ := ZFC.cardinal_rep_l I C D
  have of' := image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) (ZF.modelsKP Z) |>.mp card.1
  have fn' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full bij.1.1
  have onto' : M.IsSetSurjectiveOnto J (e.map f₀) (e.map κ) (e.map D) := by
    intro y yd
    obtain ⟨x,xd,rfl⟩ := (e.full D y).mp yd
    obtain ⟨a,ak,ax⟩ := bij.2 x xd
    exact ⟨e.map a,e.mem.mpr ak,(image_entry_iff_l e.map e.inj e.full
      (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mp ax⟩
  have sub A (aD : M.mem A (e.map D)) : M.MemberSubset A (e.map P) := by
    obtain ⟨X,xd,rfl⟩ := (e.full D A).mp aD
    exact (image_subset_iff_l e.map e.inj e.full).mpr (fun q qx=>(((family X).mp xd).1 q qx).1)
  obtain ⟨g,gf,go⟩ := ordinal_enumerated_subsets_countable Z real ad dc fn onto of' fn' onto' sub
    ⟨e.map P,e.mem.mpr nonempty⟩
  exact relative_countable_dense_generic W Z e real.1 dc O hp family
    (fn0_function_l (ZF.modelsKP Z) gf) go
#print axioms generic_of_relative_countable_poset
end UltimateL.RouteCol
