import UltimateL_WoodinGHUBLabelRelation

/-! The ordinal part of Steel DMT 4.5(2). Both collapse maps identify
the same labels and the same bound, not just isomorphic external orders. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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

include hw wd rank car ultra complete height sf atσ in
set_option maxHeartbeats 3500000 in
theorem gh_ub_quotient_fixed {F α q : M.Domain}
    (ne : ∃ z, M.mem z κ) (quot : Rq_ordinal_quotient_d Z X κ μ F α q) :
    i (j α)=e α ∧
      ∀ f u h v, Rd_entry_d f u q → Rd_entry_d h v (j q) →
        GhUBAligned (M:=D) (e μ) σ (e f) (i h) → i v=e u := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have quot' := gh_ub_quotient_elementary Z ZN el quot
  let S := e α
  let T := i (j α)
  let q₀ := e q
  let q₁ := i (j q)
  let μ' := e μ
  have zd := ZD
  let L := kp_pair_l (ZF.modelsKP zd)
  obtainₛ Y,un := ⟪S ∪ T⟫
  obtainₛ R,_rel,rd := ⟪u, v ∈ Y | ∃ f h, rd_entry0_sat_l(f,u,q₀) ∧ rd_entry0_sat_l(h,v,q₁) ∧
    GhUBAligned(μ',σ,f,h)⟫ using L
  have put {f u h v} (fu : Rd_entry_d f u q) (hv : Rd_entry_d h v (j q))
      (aligned : GhUBAligned (M:=D) (e μ) σ (e f) (i h)) : Rd_entry_d (e u) (i v) R :=
    (rd _ _).mpr ⟨(un _).mpr (.inl (a.e.mem.mpr (quot.function.output_mem_of_pairMember fu))),
      (un _).mpr (.inr (a.i.mem.mpr (quot'.function.output_mem_of_pairMember hv))),
      _,_,mapped_edge a.e fu,mapped_edge a.i hv,aligned⟩
  have get {x y} (xy : Rd_entry_d x y R) :
      ∃ f u h v, Rd_entry_d f u q ∧ Rd_entry_d h v (j q) ∧
        GhUBAligned (M:=D) (e μ) σ (e f) (i h) ∧ e u=x ∧ i v=y := by
    obtain ⟨_,_,f',h',fx,hy,aligned⟩ := (rd _ _).mp xy
    obtain ⟨f,u,fu,rfl,ux⟩ := gh_ub_image_edge_read Z zd a.e quot.function fx
    obtain ⟨h,v,hv,rfl,vy⟩ := gh_ub_image_edge_read ZN zd a.i quot'.function hy
    exact ⟨f,u,h,v,fu,hv,aligned,ux,vy⟩
  have so : D.IsOrdinal S := image_ordinal_l e a.e.inj a.e.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zd)) quot.ordinal
  have to' : D.IsOrdinal T := image_ordinal_l i a.i.inj a.i.full ZN.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zd)) quot'.ordinal
  have total x (xs : D.mem x S) : ∃ y, D.mem y T ∧ Rd_entry_d x y R := by
    obtain ⟨u,ua,rfl⟩ := (a.e.full α _).mp xs
    obtain ⟨f,fF,fu⟩ := quot.onto _ ua
    obtain ⟨h,hf,aligned⟩ := gh_ub_align_old C order gen hw wd rank car a ultra complete height atσ
      ((quot.space f).mp fF) ne
    obtain ⟨v,va,hv⟩ := quot'.function.2.2 _ ((quot'.space h).mpr hf)
    exact ⟨i v,a.i.mem.mpr va,put fu hv aligned⟩
  have onto y (yt : D.mem y T) : ∃ x, D.mem x S ∧ Rd_entry_d x y R := by
    obtain ⟨v,va,rfl⟩ := (a.i.full (j α) _).mp yt
    obtain ⟨h,hF,hv⟩ := quot'.onto _ va
    obtain ⟨f,ff,aligned⟩ := gh_ub_align_target C order gen hw wd rank car a ultra complete height atσ
      ((quot'.space h).mp hF) ne
    obtain ⟨u,ua,fu⟩ := quot.function.2.2 _ ((quot.space f).mpr ff)
    exact ⟨e u,a.e.mem.mpr ua,put fu hv aligned⟩
  have strict x y x' y' (xy : Rd_entry_d x y R) (xy' : Rd_entry_d x' y' R) :
      D.mem x x' ↔ D.mem y y' := by
    obtain ⟨f,u,h,v,fu,hv,fh,rfl,rfl⟩ := get xy
    obtain ⟨g,u',k,v',gu,kv,gk,rfl,rfl⟩ := get xy'
    have lt := gh_ub_aligned_lt C order gen hw wd rank car a ultra complete sf atσ
      ((quot.space _).mp (quot.function.input_mem_of_pairMember fu))
      ((quot.space _).mp (quot.function.input_mem_of_pairMember gu))
      ((quot'.space _).mp (quot'.function.input_mem_of_pairMember hv))
      ((quot'.space _).mp (quot'.function.input_mem_of_pairMember kv)) fh gk
    exact a.e.mem.trans (((quot.read _ _ _ _ fu gu).2.trans lt).trans
      (((quot'.read _ _ _ _ hv kv).2).symm.trans a.i.mem.symm))
  obtain ⟨eq,point⟩ := gh_ub_ordinal_relation zd so to' total onto strict (by
    intro x y xy
    obtain ⟨f,u,h,v,fu,hv,_,rfl,rfl⟩ := get xy
    exact ⟨a.e.mem.mpr (quot.function.output_mem_of_pairMember fu),
      a.i.mem.mpr (quot'.function.output_mem_of_pairMember hv)⟩)
  exact ⟨eq.symm,fun _ _ _ _ fu hv rel => (point _ _ (put fu hv rel)).symm⟩

#print axioms gh_ub_quotient_fixed
end UltimateL.Intro.RankMarker
