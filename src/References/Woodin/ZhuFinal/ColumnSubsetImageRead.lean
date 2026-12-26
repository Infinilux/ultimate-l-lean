import ColumnRelativeSubsetTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (V : W.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include V Z in
theorem preimage_subset (e : FullMap W M) {w g a : W.Domain} :
    ∃ d,M.MemberSubset (e.map d) (e.map w) ∧ ∀ i,M.mem i (e.map w) →
      (M.mem i (e.map d) ↔ ∃ z,Rd_entry_d i z (e.map g) ∧ M.mem z (e.map a)) := by
  obtainₛ d,dr := ⟪i ∈ w | ∃ z,rd_entry0_sat_l(i,z,g) ∧ z ∈ a⟫
  refine ⟨d,(image_subset_iff_l e.map e.inj e.full).mpr (fun i id=>((dr i).mp id).1),?_⟩
  intro i iw
  obtain ⟨n,nw,rfl⟩ := (e.full w i).mp iw
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  exact ⟨fun id=>by obtain ⟨_,z,nz,za⟩:=(dr n).mp (e.mem.mp id); exact ⟨e.map z,(ent ..).mp nz,e.mem.mpr za⟩,
    fun ⟨z,nz,za⟩=>by obtain ⟨z',za',rfl⟩:=(e.full a z).mp za; exact e.mem.mpr ((dr n).mpr ⟨nw,z',(ent ..).mpr nz,za'⟩)⟩

include V Z in
theorem subset_image_reconstruct (e : FullMap W M) {w γ g d : W.Domain} {a : M.Domain}
    (gf : W.IsSetFunctionFromTo I g w γ) (go : W.IsSetSurjectiveOnto I g w γ)
    (sub : M.MemberSubset a (e.map γ))
    (read : ∀ i,M.mem i (e.map w) → (M.mem i (e.map d) ↔
      ∃ z,Rd_entry_d i z (e.map g) ∧ M.mem z a)) :
    ∃ b,e.map b=a ∧ ∀ z,W.mem z b ↔ W.mem z γ ∧ ∃ i,W.mem i w ∧ W.mem i d ∧ Rd_entry_d i z g := by
  obtainₛ b,br := ⟪z ∈ γ | ∃ i ∈ w,i ∈ d ∧ rd_entry0_sat_l(i,z,g)⟫
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  have f := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full gf
  refine ⟨b,Z.1.eq_of_same_members _ _ (fun z=>⟨?_,?_⟩),br⟩
  · intro zb
    obtain ⟨z',z'b,rfl⟩ := (e.full b z).mp zb
    obtain ⟨_,i,iw,id,iz⟩ := (br z').mp z'b
    obtain ⟨t,it,ta⟩ := (read _ (e.mem.mpr iw)).mp (e.mem.mpr id)
    exact f.1.2 _ _ _ it ((ent ..).mp iz) ▸ ta
  · intro za
    obtain ⟨z',z'γ,rfl⟩ := (e.full γ z).mp (sub z za)
    obtain ⟨i,iw,iz⟩ := go z' z'γ
    have ip := (read _ (e.mem.mpr iw)).mpr ⟨e.map z',(ent ..).mp iz,za⟩
    exact e.mem.mpr ((br z').mpr ⟨z'γ,i,iw,e.mem.mp ip,iz⟩)

#print axioms preimage_subset
#print axioms subset_image_reconstruct
end UltimateL.RouteCol
