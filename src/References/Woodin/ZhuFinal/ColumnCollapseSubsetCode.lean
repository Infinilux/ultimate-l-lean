import ColumnPacketUnpack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (V : W.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include V Z in
theorem preimage_binary (e : FullMap W M) {w g a : W.Domain}
    (hw : W.IsOmega w) :
    ∃ b,Bc_binary_d w b ∧ ∀ i,M.mem i (e.map w) →
      (BinaryPositive (M:=M) (e.map b) i ↔ ∃ z,Rd_entry_d i z (e.map g) ∧ M.mem z (e.map a)) := by
  obtainₛ d,dr := ⟪i ∈ w | ∃ z,rd_entry0_sat_l(i,z,g) ∧ z ∈ a⟫
  obtain ⟨b,bb,br⟩ := binary_from_subset V hw (fun i id=>((dr i).mp id).1)
  have image := (binary_subset_image Z V e).mp br
  refine ⟨b,bb,?_⟩
  intro i iw
  obtain ⟨i0,iw0,rfl⟩ := (e.full w i).mp iw
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  constructor
  · intro pos
    obtain ⟨_,z,iz,za⟩ := (dr i0).mp (e.mem.mp ((image (e.map i0)).mpr ⟨iw,pos⟩))
    exact ⟨e.map z,(ent ..).mp iz,e.mem.mpr za⟩
  · rintro ⟨z,iz,za⟩
    obtain ⟨z0,za0,rfl⟩ := (e.full a z).mp za
    exact ((image (e.map i0)).mp (e.mem.mpr ((dr i0).mpr ⟨iw0,z0,(ent ..).mpr iz,za0⟩))).2

include V Z in
theorem binary_collapse_reconstruct (e : FullMap W M) {w γ g b : W.Domain} {a : M.Domain}
    (gf : W.IsSetFunctionFromTo I g w γ) (go : W.IsSetSurjectiveOnto I g w γ)
    (sub : M.MemberSubset a (e.map γ))
    (read : ∀ i,M.mem i (e.map w) → (BinaryPositive (M:=M) (e.map b) i ↔
      ∃ z,Rd_entry_d i z (e.map g) ∧ M.mem z a)) :
    ∃ d,e.map d=a := by
  obtainₛ d,dr := ⟪z ∈ γ | ∃ i ∈ w,rd_entry0_sat_l(i,z,g) ∧ BinaryPositive(b,i)⟫
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  have pos i : BinaryPositive (M:=W) b i ↔ BinaryPositive (M:=M) (e.map b) (e.map i) := by
    constructor
    · rintro ⟨y,ys,iy⟩
      exact ⟨e.map y,(image_successor_iff_l (ZF.modelsKP V) Z.1 e.map e.inj e.full).mp ys,(ent ..).mp iy⟩
    · rintro ⟨y,ys,iy⟩
      obtain ⟨i',y',iy',ii,rfl⟩ := image_entry_pull_l (ZF.modelsKP V) Z.1 e.map e.inj e.full iy
      have eq := e.inj ii
      subst i'
      exact ⟨y',(image_successor_iff_l (ZF.modelsKP V) Z.1 e.map e.inj e.full).mpr ys,iy'⟩
  have f := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full gf
  refine ⟨d,Z.1.eq_of_same_members _ _ (fun z=>⟨?_,?_⟩)⟩
  · intro zd
    obtain ⟨z',z'd,rfl⟩ := (e.full d z).mp zd
    obtain ⟨_,i,iw,iz,ip⟩ := (dr z').mp z'd
    obtain ⟨t,it,ta⟩ := (read _ (e.mem.mpr iw)).mp ((pos i).mp ip)
    exact f.1.2 _ _ _ it ((ent ..).mp iz) ▸ ta
  · intro za
    obtain ⟨z',z'γ,rfl⟩ := (e.full γ z).mp (sub z za)
    obtain ⟨i,iw,iz⟩ := go z' z'γ
    have ip := (pos i).mpr ((read _ (e.mem.mpr iw)).mpr ⟨e.map z',(ent ..).mp iz,za⟩)
    exact e.mem.mpr ((dr z').mpr ⟨z'γ,i,iw,iz,ip⟩)

#print axioms preimage_binary
#print axioms binary_collapse_reconstruct
end UltimateL.RouteCol
