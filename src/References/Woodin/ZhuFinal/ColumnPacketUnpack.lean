import ColumnCollapsePacket
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {W M : Structure.{0}} (T : W.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include T Z in
theorem relative_packet_unpack (e : FullMap W M)
    {w o f g b D Y F p x h : W.Domain}
    (hw : W.IsOmega w) (oe : ∀ a,¬ W.mem a o)
    (idx : Kc_index_d I w f g) (bf : Fn0_d w w b)
    (cert : Kc_iso_d w o f g b D Y F p) (pair : KPair_d W p x h)
    {S U : M.Domain} (seed : Seed (M:=M) S (e.map b) U) :
    La_d U (e.map x) ∧ La_d U (e.map h) := by
  let V := relativeModel Z U
  let VZ := la_model_zf_l U Z seed.transitive
  let q : FullMap V M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w' : V.Domain := ⟨e.map w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive
    ((image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw).isOrdinal (ZF.modelsKP Z))⟩
  let b' : V.Domain := ⟨e.map b,seed.contains_right Z⟩
  have hv : V.IsOmega w' := la_omega_l U Z seed.transitive (image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw)
  obtain ⟨o',oe',ow'⟩ := hv.1.1
  obtain ⟨p',eq⟩ := fixed_hc_code_capture T VZ Z e q hw hv oe oe' idx bf cert (c:=b') rfl
  have pp : KPair_d M (q.map p') (e.map x) (e.map h) := eq.symm ▸ image_kpair_l e.map e.full pair
  obtain ⟨x',h',p'p,xe,he⟩ := image_kpair_pull_l (ZF.modelsKP VZ) Z.1 q.map q.inj q.full pp
  exact ⟨xe ▸ x'.property,he ▸ h'.property⟩

#print axioms relative_packet_unpack
end UltimateL.RouteCol
