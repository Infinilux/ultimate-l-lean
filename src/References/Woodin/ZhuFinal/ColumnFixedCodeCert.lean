import ColumnBinarySubset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {W Q M : Structure.{0}} (T : W.Models ZF) (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "L" => kp_pair_l (ZF.modelsKP V)
include T V Z in
theorem fixed_hc_code_certificate (e : FullMap W M) (j : FullMap Q M)
    {w o f g b D Y F x : W.Domain} {v p c f' g' : Q.Domain}
    (hw : W.IsOmega w) (hv : Q.IsOmega v)
    (oe : ∀ a,¬ W.mem a o) (pe : ∀ a,¬ Q.mem a p)
    (idx' : Kc_index_d L v f' g') (idx : Kc_index_d I w f g) (bf : Fn0_d w w b)
    (cert : Kc_iso_d w o f g b D Y F x) (ce : j.map c=e.map b) :
    ∃ a,HCDecoded (M:=Q) v p f' g' c a ∧ j.map a=e.map x := by
  have ew := image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw
  have jw := image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP Z) hv
  have we : e.map w=j.map v := ew.eq_l Z.1 jw
  have oe' : e.map o=j.map p := by
    apply Z.1.eq_of_same_members
    intro a
    exact ⟨fun h=>by obtain ⟨u,uo,_⟩:=(e.full o a).mp h; exact (oe u uo).elim,
      fun h=>by obtain ⟨u,up,_⟩:=(j.full p a).mp h; exact (pe u up).elim⟩
  have ix := Kc_index_d.image_l T Z e.map e.inj e.full hw idx
  have jx := Kc_index_d.image_l V Z j.map j.inj j.full hv idx'
  obtain ⟨fe,ge⟩ := kc_index_unique Z (we ▸ ix) jx
  have carry := Kc_iso_d.image_l T Z e.map e.inj e.full cert
  rw [we,oe',fe,ge,←ce] at carry
  have cb : Fn0_d v v c := (rq_fn_image_l V Z j.map j.inj j.full v v c).mpr (we ▸ ce.symm ▸ (rq_fn_image_l T Z e.map e.inj e.full w w b).mp bf)
  obtain ⟨a,S,Y,G,code,eq⟩ := hc_pull_code_cert V Z j hv idx' cb carry
  exact ⟨a,⟨S,Y,G,code⟩,eq⟩


#print axioms fixed_hc_code_certificate
end UltimateL.RouteCol
