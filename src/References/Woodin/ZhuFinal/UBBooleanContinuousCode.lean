import UBBooleanImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Response / response_m (R h s i a) in M :=
  ⟪∀ u ∈ R, ∀ v ∈ R, rd_entry0_sat_l(u,v,h) → s ⊆ u → rd_entry0_sat_l(i,a,v)⟫

set_predicate ReadResponse / readResponse_m (C x i a) in M :=
  ⟪∃ s j, kpair0_sat_l(j,i,a) ∧ rd_entry0_sat_l(s,j,C) ∧ s ⊆ x⟫

include Z in
theorem continuous_response_code {w R h Q P : M.Domain} (real : Baire_d I w R)
    (words : Fseq_space_d I w w Q) (pair : M.IsCartesianProduct I P w w)
    (map : Map (M:=M) w R h) :
    ∃ C, (∀ p, M.mem p C → ∃ s j, M.mem s Q ∧ M.mem j P ∧ KPair_d M p s j) ∧
      ∀ x y, M.mem x R → M.mem y R → Rd_entry_d x y h →
        ∀ i a, Rd_entry_d i a y ↔ ReadResponse C x i a := by
  obtainₛ X,xp := ⟪Q × P⟫ using I
  obtainₛ C,cr := ⟪p ∈ X | ∃ s ∈ Q, ∃ j ∈ P, kpair0_sat_l(p,s,j) ∧
    ∃ i ∈ w, ∃ a ∈ w, kpair0_sat_l(j,i,a) ∧ Response(R,h,s,i,a)⟫
  refine ⟨C,?_,?_⟩
  · intro p pc
    obtain ⟨_,s,sq,j,jp,pair,_⟩ := (cr p).mp pc
    exact ⟨s,j,sq,jp,pair⟩
  · intro x y xr yr xy i a
    have fx := (real.2 x).mp xr
    have fy := (real.2 y).mp yr
    constructor
    · intro ia
      have iw := fy.input_mem_of_pairMember ia
      have aw := fy.output_mem_of_pairMember ia
      obtain ⟨n,nw,decide⟩ := map.2 x xr y yr xy i iw
      obtain ⟨s,sf,rs,_⟩ := ds_prefix_l I Z real.1 fx nw
      have sx := (ds_restrict_iff_l I sf fx.1).mp rs
      have sq := (words s).mpr ⟨n,nw,sf⟩
      have resp : Response R h s i a := fun u ur v vr uv su=>
        decide u ur v vr uv (fun k kn=>match_prefix (Z:=Z) sf fx sx su kn) a ia
      obtain ⟨j,jia⟩ := I.total i a
      have jp := (pair j).mpr ⟨i,iw,a,aw,jia⟩
      obtain ⟨p,psj⟩ := I.total s j
      exact ⟨s,j,jia,⟨p,psj,(cr p).mpr ⟨(xp p).mpr ⟨s,sq,j,jp,psj⟩,s,sq,j,jp,psj,i,iw,a,aw,jia,resp⟩⟩,sx⟩
    · rintro ⟨s,j,jia,⟨p,psj,pc⟩,sx⟩
      obtain ⟨_,s',sq,j',jp,p',i',iw,a',aw,j',resp⟩ := (cr p).mp pc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M psj p'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M jia ‹KPair_d M _ _ _›
      exact resp x xr y yr xy sx

#print axioms continuous_response_code
end UltimateL.HODSeat.UBScaleSource
