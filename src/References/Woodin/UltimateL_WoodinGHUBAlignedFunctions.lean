import UltimateL_WoodinGHUBTowerTranspose

/-! Relate old and target representatives by an actual formula in
the common extension. Both projections of this relation are onto.
The use of an internal formula matters for ill-founded models. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBAligned / ghUBAligned_m (μ σ f h) in M :=
  ⟪∃ B ∈ μ, ∀ u ∈ B, ∃ z y, rd_entry0_sat_l(u,z,σ) ∧ rd_entry0_sat_l(u,y,f) ∧ rd_entry0_sat_l(z,y,h)⟫

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable {X μ κ : M.Domain} (ultra : FilterZF.Maximal_d (ℳ:=M) X μ)
    (complete : CompleteOn (M:=M) δ μ)
    (height : i (j κ)=e κ) {σ : D.Domain} (sf : Fn0_d (e X) (i (j X)) σ)
    (atσ : ∀ x, M.mem x X → Rd_entry_d (e x) (i (j x)) σ)

include ultra sf atσ in
theorem gh_ub_aligned_iff {f : M.Domain} {h : N.Domain} (ff : M.IsSetFunctionFromTo I f X κ)
    (hf : N.IsSetFunctionFromTo J h (j X) (j κ)) :
    GhUBAligned (M:=D) (e μ) σ (e f) (i h) ↔
    ∃ B, M.mem B μ ∧ ∀ u, M.mem u B → ∃ v r,
      Rd_entry_d u v f ∧ Rd_entry_d (j u) r h ∧ i r=e v := by
  constructor
  · rintro ⟨B,bm,law⟩
    obtain ⟨A,am,rfl⟩ := (a.e.full μ B).mp bm
    refine ⟨A,am,?_⟩
    intro u ua
    have ux := ultra.1.1 _ am u ua
    obtain ⟨z,y,uz,uy,zy⟩ := law _ (a.e.mem.mpr ua)
    obtain rfl := Measure.unique_edge sf (atσ u ux) uz
    obtain ⟨v,uv,rfl⟩ := Measure.read_edge a.e (fn0_of_function_l K ff) uy
    obtain ⟨p,hp,ph⟩ := zy
    obtain ⟨q,qh,rfl⟩ := (a.i.full h p).mp ph
    obtain ⟨x,r,qr⟩ := hf.1.1 q qh
    obtain ⟨eq,eq'⟩ := kpair_injective_l D (image_kpair_l i a.i.full qr) hp
    exact ⟨v,r,uv,a.i.inj eq ▸ ⟨q,qr,qh⟩,eq'⟩
  rintro ⟨B,bm,law⟩
  refine ⟨e B,a.e.mem.mpr bm,?_⟩
  intro x xb
  obtain ⟨u,ub,rfl⟩ := (a.e.full B x).mp xb
  obtain ⟨v,r,uv,ur,eq⟩ := law u ub
  exact ⟨_,_,atσ u (ultra.1.1 _ bm u ub),mapped_edge a.e uv,eq ▸ mapped_edge a.i ur⟩

include hw wd rank car ultra complete height atσ in
theorem gh_ub_align_old {f : M.Domain} (ff : M.IsSetFunctionFromTo I f X κ)
    (ne : ∃ z, M.mem z κ) :
    ∃ h, N.IsSetFunctionFromTo J h (j X) (j κ) ∧ GhUBAligned (M:=D) (e μ) σ (e f) (i h) := by
  have fn := (fe_fn_image_l Z.1 ZD.1 e a.e.inj a.e.full _ _ _).mp (fn0_of_function_l K ff)
  rw [← height] at fn
  obtain ⟨B,h,bm,hf,law⟩ := gh_ub_tower_transpose C order gen hw wd rank car a ultra complete ne fn
  refine ⟨h,hf,e B,a.e.mem.mpr bm,?_⟩
  intro x xb
  obtain ⟨u,ub,rfl⟩ := (a.e.full B x).mp xb
  obtain ⟨y,uy,ey⟩ := law u ub
  exact ⟨_,_,atσ u (ultra.1.1 _ bm u ub),ey,mapped_edge a.i uy⟩

include hw wd rank car ultra complete height atσ in
theorem gh_ub_align_target {h : N.Domain} (hf : N.IsSetFunctionFromTo J h (j X) (j κ))
    (ne : ∃ z, M.mem z κ) :
    ∃ f, M.IsSetFunctionFromTo I f X κ ∧ GhUBAligned (M:=D) (e μ) σ (e f) (i h) := by
  have zd := ZD
  let L := kp_pair_l (ZF.modelsKP zd)
  let X' := e X
  let Y' := e κ
  let h' := i h
  obtainₛ Y,un := ⟪X' ∪ Y'⟫
  obtainₛ R,_rel,rd := ⟪x, v ∈ Y | ∃ z, rd_entry0_sat_l(x,z,σ) ∧ rd_entry0_sat_l(z,v,h')⟫ using L
  have total x (hx : M.mem x X) : ∃ y, M.mem y κ ∧ Rd_entry_d (e x) (e y) R := by
    obtain ⟨t,tk,xt⟩ := hf.2.2 _ ((gh_ub_j_mem C order gen car a _ _).mpr hx)
    obtain ⟨y,yk,eq⟩ := (a.e.full κ (i t)).mp (height ▸ a.i.mem.mpr tk)
    exact ⟨y,yk,(rd _ _).mpr ⟨(un _).mpr (.inl (a.e.mem.mpr hx)),(un _).mpr (.inr (a.e.mem.mpr yk)),
      _,atσ x hx,eq.symm ▸ mapped_edge a.i xt⟩⟩
  have cp := gh_ub_tower_complete C hw wd rank car ultra complete
  obtain ⟨A,H,am,ff,law⟩ := gh_ub_ground_selection C (ct_order_l Z car order) gen a.e a.ground ultra cp R total
  obtain ⟨f,fn,keep⟩ := gh_ub_extend_function Z (X:=X) ff ne
  refine ⟨f,fn,e A,a.e.mem.mpr am,?_⟩
  intro x xa
  obtain ⟨u,ua,rfl⟩ := (a.e.full A x).mp xa
  obtain ⟨v,vk,uv⟩ := ff.2.2 u ua
  obtain ⟨_,_,z,uz,zv⟩ := (rd _ _).mp (law u v uv)
  exact ⟨z,e v,uz,mapped_edge a.e (keep _ (ultra.1.1 _ am u ua) v vk uv),zv⟩

#print axioms gh_ub_aligned_iff
#print axioms gh_ub_align_old
#print axioms gh_ub_align_target
end UltimateL.Intro.RankMarker
