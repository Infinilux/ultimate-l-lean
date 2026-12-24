import UBScaleSplitTable
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate BundleValue / bundleValue_m (G x g) in M using Z, Z.1, I :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,g) ↔ ∃ q, kpair0_sat_l(q,i,x) ∧ rd_entry0_sat_l(q,a,G)⟫

include Z in
theorem norm_bundle {w B D G η : M.Domain} (prod : M.IsCartesianProduct I D w B)
    (gf : M.IsSetFunctionFromTo I G D η) :
    ∃ S V, M.IsFunctionSpace I S w η ∧ M.IsSetFunctionFromTo I V B S ∧
      ∀ x g, Rd_entry_d x g V → BundleValue G x g := by
  obtain ⟨S,space⟩ := ZF.exists_functionSpace Z I w η
  have total x (xB : M.mem x B) : ∃ g, M.mem g S ∧ BundleValue G x g := by
    obtainₛ (point) g,ff,rr := ⟪i ∈ w ↦ a ∈ η |
      ∃ q, kpair0_sat_l(q,i,x) ∧ rd_entry0_sat_l(q,a,G)⟫ using I
    case value =>
      intro i iw
      obtain ⟨q,qp⟩ := I.total i x
      have qD := (prod q).mpr ⟨i,iw,x,xB,qp⟩
      obtain ⟨a,aη,qa⟩ := gf.2.2 q qD
      refine ⟨a,aη,⟨q,qp,qa⟩,?_⟩
      rintro b ⟨r,rp,rb⟩
      obtain rfl := kpair_unique_l M Z.1 rp qp
      exact gf.1.2 _ a b qa rb
    exact ⟨g,(space g).mpr ff,fun i a => ⟨fun ia => ((rr i a).mp ia).2,
      fun ⟨q,qp,qa⟩ => (rr i a).mpr ⟨by
        obtain ⟨j,jw,y,_,p⟩ := (prod q).mp (gf.input_mem_of_pairMember qa)
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp p
        exact jw, q,qp,qa⟩⟩⟩
  have bundleUnique x g h (p : BundleValue G x g) (q : BundleValue G x h)
      (gs : M.mem g S) (hs : M.mem h S) : g=h :=
    (fn0_of_function_l K ((space g).mp gs)).ext_l Z.1
      (fn0_of_function_l K ((space h).mp hs)) (fun i iw => by
        obtain ⟨a,_,ia⟩ := ((space g).mp gs).2.2 i iw
        exact ⟨a,ia,(q i a).mpr ((p i a).mp ia)⟩)
  obtainₛ (point) V,vf,vr := ⟪x ∈ B ↦ g ∈ S | g ∈ S ∧ BundleValue(G,x,g)⟫ using I
  case unique =>
    intro x _ g h p q
    exact bundleUnique x g h p.2 q.2 p.1 q.1
  exact ⟨S,V,space,vf,fun x g xg => ((vr x g).mp xg).2.2⟩
#print axioms norm_bundle
end UltimateL.HODSeat.UBScaleSource
