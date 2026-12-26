import ColumnOrdinalRealZFC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {W Q M : Structure.{0}} (T : W.Models ZF) (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "L" => kp_pair_l (ZF.modelsKP V)

include T Z in
theorem hc_actual_image (e : FullMap W M) {w x : W.Domain} (hc : HCActual (M:=W) w x) :
    HCActual (M:=M) (e.map w) (e.map x) := by
  obtain ⟨S,h,c⟩ := hc
  let ρ : Env W 4 := ⟨fun k=>[w,S,h,x].get k,fun _=>w⟩
  have sat := (kc_cover_sat_l T.1 ρ (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mpr c
  have img := (delta0_image_l e.map e.inj e.full (kc_cover_delta_l ..) ρ).mp sat
  exact ⟨e.map S,e.map h,(kc_cover_sat_l Z.1 (image_env_l e.map ρ) (.bound (0:Fin 4)) (.bound 1) (.bound 2) (.bound 3)).mp img⟩

include T V Z in
theorem fixed_hc_code_capture (e : FullMap W M) (j : FullMap Q M)
    {w o f g b D Y F x : W.Domain} {v p c : Q.Domain}
    (hw : W.IsOmega w) (hv : Q.IsOmega v)
    (oe : ∀ a,¬ W.mem a o) (pe : ∀ a,¬ Q.mem a p)
    (idx : Kc_index_d I w f g) (bf : Fn0_d w w b)
    (cert : Kc_iso_d w o f g b D Y F x) (ce : j.map c=e.map b) :
    ∃ a,j.map a=e.map x := by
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
  have carry := Kc_iso_d.image_l T Z e.map e.inj e.full cert
  rw [we,oe',fe,ge,←ce] at carry
  have cb : Fn0_d v v c := (rq_fn_image_l V Z j.map j.inj j.full v v c).mpr (we ▸ ce.symm ▸ (rq_fn_image_l T Z e.map e.inj e.full w w b).mp bf)
  obtain ⟨a,_,_,_,_,eq⟩ := hc_pull_code_cert V Z j hv idx' cb carry
  exact ⟨a,eq⟩

include T Z in
theorem seed_full_contains (e : FullMap W M) (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a)
    {S y U x : M.Domain} {s b : W.Domain} (se : e.map s=S) (be : e.map b=y)
    (seed : Seed (M:=M) S y U) (inside : La_d U x) : ∃ a,e.map a=x := by
  obtain ⟨V,vs⟩ := seed_exists T s b
  let im : Im_d (M:=M) (N:=W) e.map := ⟨e.inj,e.full,ords⟩
  have vs' := vs.image Z T im
  have eq : e.map V=U := (se ▸ be ▸ vs').unique Z seed
  exact la_full_image_contains T Z e ords (eq.symm ▸ inside)

#print axioms hc_actual_image
#print axioms fixed_hc_code_capture
#print axioms seed_full_contains
end UltimateL.RouteCol
