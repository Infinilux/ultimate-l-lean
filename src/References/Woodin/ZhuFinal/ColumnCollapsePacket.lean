import ColumnCollapseProduct
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include AC in
theorem ordinal_countable_hc {w γ : M.Domain}
    (hw : M.IsOmega w) (oγ : M.IsOrdinal γ)
    (ct : M.CardinalLessOrEqual J γ w) : HCActual (M:=M) w γ := by
  obtain ⟨D,dr⟩ := KP.exists_insert K γ γ
  obtain ⟨h,hi⟩ := ZF.countable_insert_l J Z hw ct dr
  have tr : M.TransitiveSet D := by
    intro x xd y yx
    exact (dr y).mpr (.inl (((dr x).mp xd).elim (fun xg=>oγ.transitive x xg y yx) (fun eq=>eq ▸ yx)))
  exact ⟨D,h,tr,(dr γ).mpr (.inr rfl),fn0_of_function_l K hi.1,fun a _ b _ i _ ai bi=>hi.2 a b i ai bi⟩

include AC in
theorem hc_surj_pair_code {w γ x g : M.Domain} (hw : M.IsOmega w)
    (oγ : M.IsOrdinal γ) (xf : Fn0_d w w x)
    (gf : M.IsSetFunctionFromTo J g w γ) (go : M.IsSetSurjectiveOnto J g w γ) :
    ∃ p b o f k D T F,KPair_d M p x g ∧ (∀ a,¬ M.mem a o) ∧ Kc_index_d J w f k ∧
      Bc_binary_d w b ∧ Kc_iso_d w o f k b D T F p := by
  have xhc := actual_real_hc_zf Z hw xf
  have gct := ZFC.surjection_bound_l J AC gf go
  have γhc := ordinal_countable_hc AC hw oγ gct
  have ghc := hc_actual_function AC hw (ZF.exists_inclusionInjection Z J (fun _ h=>h)) gf
    (fun n nw=>hc_nat AC hw nw) (fun i a ia=>hc_member γhc (gf.output_mem_of_pairMember ia))
  obtain ⟨p,pp⟩ := J.total x g
  obtain ⟨C,h,cover⟩ := hc_actual_pair AC hw xhc ghc pp
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨f,k,idx⟩ := kc_index_exists_l Z hw
  obtain ⟨b,D,F,bb,code⟩ := kc_object_encode_l Z hw ow idx cover
  exact ⟨p,b,o,f,k,D,C,F,pp,oe,idx,bb,code⟩
#print axioms hc_surj_pair_code
end UltimateL.RouteCol
