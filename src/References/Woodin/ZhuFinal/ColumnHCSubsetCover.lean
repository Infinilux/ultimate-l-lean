import ColumnFixedCodeCert
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W Q M : Structure.{0}} (T : W.Models ZF) (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "L" => kp_pair_l (ZF.modelsKP V)

include T V Z in
theorem hc_via_subset_cover (e : FullMap W M) (j : FullMap Q M)
    {w : W.Domain} {v A o f g : Q.Domain} (hw : W.IsOmega w) (hv : Q.IsOmega v)
    (oe : ∀ x,¬ Q.mem x o) (idx : Kc_index_d L v f g)
    (cover : ∀ a,W.MemberSubset a w → M.mem (e.map a) (j.map A))
    {x : W.Domain} (hc : HCActual (M:=W) w x) :
    ∃ a b y,Q.mem a A ∧ Bc_binary_d v b ∧ BinarySubset (M:=Q) v b a ∧
      HCDecoded (M:=Q) v o f g b y ∧ j.map y=e.map x := by
  obtain ⟨o0,oe0,ow0⟩ := hw.1.1
  obtain ⟨f0,g0,idx0⟩ := kc_index_exists_l T hw
  obtain ⟨Y,h,cv⟩ := hc
  obtain ⟨b,D,F,bb,cert⟩ := kc_object_encode_l T hw ow0 idx0 cv
  obtain ⟨a,ar⟩ := binary_subset_exists T (w:=w) (b:=b)
  have sub : W.MemberSubset a w := fun n na=>((ar n).mp na).1
  obtain ⟨a',aA,ae⟩ := (j.full A _).mp (cover a sub)
  have wv := (image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw).eq_l Z.1
    (image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP Z) hv)
  have asub : Q.MemberSubset a' v := by
    intro n na
    have ni : M.mem (j.map n) (e.map a) := ae ▸ j.mem.mpr na
    obtain ⟨n',n'a,ne⟩ := (e.full a _).mp ni
    exact j.mem.mp (wv ▸ ne ▸ e.mem.mpr (sub n' n'a))
  obtain ⟨b',bb',br⟩ := binary_from_subset V hv asub
  have img := (binary_subset_image Z T e).mp ar
  have img' := (binary_subset_image Z V j).mp br
  have bb0 := (bc_binary_image_l e.map e.inj e.full T.1 Z.1).mp bb
  have bb1 := (bc_binary_image_l j.map j.inj j.full V.1 Z.1).mp bb'
  have eq : e.map b=j.map b' := by
    apply (fn0_function_l (ZF.modelsKP Z) bb0.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l (ZF.modelsKP Z) (wv.symm ▸ bb1.1)).1.1
    intro i n
    apply Bc_binary_d.row_iff_l (ZF.modelsKP Z) bb0 (wv.symm ▸ bb1)
    constructor
    · intro p
      have iw := bb0.1.bound_l p.choose_spec.2 |>.1
      have ia := (img i).mpr ⟨iw,p⟩
      exact ((img' i).mp (ae.symm ▸ ia)).2
    · intro p
      have iw := bb1.1.bound_l p.choose_spec.2 |>.1
      have ia := (img' i).mpr ⟨iw,p⟩
      exact ((img i).mp (ae ▸ ia)).2
  obtain ⟨y,yd,ye⟩ := fixed_hc_code_certificate T V Z e j hw hv oe0 oe idx idx0 bb.1 cert eq.symm
  exact ⟨a',b',y,aA,bb',br,yd,ye⟩

#print axioms hc_via_subset_cover
end UltimateL.RouteCol
