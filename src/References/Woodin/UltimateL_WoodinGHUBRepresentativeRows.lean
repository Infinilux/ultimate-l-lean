import UltimateL_WoodinGHUBCommonDomain

/-! Read a whole family of representatives from a single bounded tower
chart. The graph giving the labels can belong to the extension; one
ground family on a measure-one set suffices. -/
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

include hw wd rank car in
set_option maxHeartbeats 2400000 in
theorem gh_ub_representative_rows {X μ κ : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) δ μ)
    {f : D.Domain} (fn : Fn0_d (e X) (i (j κ)) f) :
    ∃ W A H, M.mem A μ ∧ M.IsSetFunctionFromTo I H A W ∧
      ∀ x g, Rd_entry_d x g H → ∃ r : Ft_rep_m I G, r.graph=g ∧
        M.IsSetFunctionFromTo I g r.condition W ∧ Rd_entry_d (e x) (i (ft_class_l Z order gen r)) f := by
  obtain ⟨θ,W,jW,A,q,B,L,S,c,rW,img,tr,qu,iso,fw,bk,b,rep,_⟩ := a.copy (j κ)
  obtain ⟨r,rw,rb⟩ := bk b (rep.target_l Z order gen qu)
  have kjw : N.mem (j κ) jW := ((rb.equality_l Z order gen qu rep).mpr rfl) ▸ rw
  have z := ZD
  let J := kp_pair_l (ZF.modelsKP z)
  let X' := e X
  let W' := e W
  obtainₛ Y,un := ⟪X' ∪ W'⟫
  obtainₛ R,_rel,rd := ⟪x, g ∈ Y | ∃ t y, rd_entry0_sat_l(g,t,q) ∧ rd_entry0_sat_l(t,y,c) ∧
    rd_entry0_sat_l(x,y,f)⟫ using J
  have total (x) (hx : M.mem x X) : ∃ g, M.mem g W ∧ Rd_entry_d (e x) (e g) R := by
    obtain ⟨d,dk,xd⟩ := fn.2.1 _ (a.e.mem.mpr hx)
    obtain ⟨y,yk,rfl⟩ := (a.i.full (j κ) d).mp dk
    obtain ⟨d,py⟩ := fw y (tr _ kjw _ yk)
    have eq := (a.copy y).unique_l C order gen e ZD
      ⟨θ,W,jW,A,q,B,L,S,c,rW,img,tr,qu,iso,fw,bk,py⟩
    obtain ⟨t,⟨s,hs,_,st⟩,td⟩ := py
    refine ⟨s.graph,hs.1,(rd _ _).mpr ⟨(un _).mpr (.inl (a.e.mem.mpr hx)),
      (un _).mpr (.inr (a.e.mem.mpr hs.1)),t,d,st,td,eq ▸ xd⟩⟩
  have cp := gh_ub_tower_complete C hw wd rank car ultra complete
  obtain ⟨A₀,H,am,hf,hr⟩ := gh_ub_ground_selection C (ct_order_l Z car order) gen a.e a.ground ultra cp R total
  refine ⟨W,A₀,H,am,hf,?_⟩
  intro x g xg
  obtain ⟨_,_,t,y,gt,ty,xy⟩ := (rd _ _).mp (hr x g xg)
  obtain ⟨s,hs,eq⟩ := (qu.representatives _).mp (qu.function.bound_l gt).1
  obtain rfl : s.graph=g := a.e.inj eq
  have corr : Fe_corresponds_d Z order gen e W q (ft_class_l Z order gen s) t := ⟨s,hs,rfl,gt⟩
  have val := (a.copy (ft_class_l Z order gen s)).unique_l C order gen e ZD
    ⟨θ,W,jW,A,q,B,L,S,c,rW,img,tr,qu,iso,fw,bk,t,corr,ty⟩
  exact ⟨s,rfl,fn0_function_l K hs.2,val.symm ▸ xy⟩

#print axioms gh_ub_representative_rows
end UltimateL.Intro.RankMarker
