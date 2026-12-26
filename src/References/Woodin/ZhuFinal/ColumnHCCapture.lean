import ColumnGenericEnvelope
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W Q M : Structure.{0}} (T : W.Models ZF) (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "L" => kp_pair_l (ZF.modelsKP V)

include T V Z in
theorem hc_ground_reals_capture (e : FullMap W M) (j : FullMap Q M)
    {w : W.Domain} {v : Q.Domain} (hw : W.IsOmega w) (hv : Q.IsOmega v)
    (capture : ∀ b,Fn0_d w w b → ∃ c,j.map c=e.map b)
    {x : W.Domain} (hc : HCActual (M:=W) w x) :
    ∃ a,j.map a=e.map x := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l T hw
  obtain ⟨S,h,cover⟩ := hc
  obtain ⟨b,D,F,bb,code⟩ := kc_object_encode_l T hw ow idx cover
  obtain ⟨c,ce⟩ := capture b bb.1
  obtain ⟨p,pe,pw⟩ := hv.1.1
  obtain ⟨f',g',idx'⟩ := kc_index_exists_l V hv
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
  have carry := Kc_iso_d.image_l T Z e.map e.inj e.full code
  rw [we,oe',fe,ge,←ce] at carry
  have cb : Fn0_d v v c := (rq_fn_image_l V Z j.map j.inj j.full v v c).mpr (we ▸ ce.symm ▸ (rq_fn_image_l T Z e.map e.inj e.full w w b).mp bb.1)
  obtain ⟨a,_,eq⟩ := hc_pull_code V Z j hv idx' cb carry
  exact ⟨a,eq⟩

include T Z in
theorem la_full_image_contains (e : FullMap W M) {s : W.Domain}
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a)
    {x : M.Domain} (hx : La_d (e.map s) x) : ∃ q,e.map q=x := by
  obtain ⟨a,Y,⟨oa,ay⟩,xy⟩ := hx
  obtain ⟨i,rfl⟩ := ords a oa
  obtain ⟨U,iu⟩ := ja_value_exists_l s (ZF.models_kpi_l T) i
  have eq := ja_value_unique_l (e.map s) (ZF.models_kpi_l Z)
    (ja_value_image_l e.map e.inj e.full iu) ay
  obtain ⟨q,qu,qe⟩ := (e.full U x).mp (eq.symm ▸ xy)
  exact ⟨q,qe⟩

#print axioms hc_ground_reals_capture
#print axioms la_full_image_contains
end UltimateL.RouteCol
