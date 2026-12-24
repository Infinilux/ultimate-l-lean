import UltimateL_WoodinGHUBRepresentativeRows

/-! Steel DMT 4.5(2): every extension function into the target's copy
of j(κ) agrees modulo μ with a single *target-internal* function after
precomposition by j. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem gh_ub_extend_function {A B X Y f : M.Domain}
    (ff : M.IsSetFunctionFromTo I f A B) (ne : ∃ z, M.mem z Y) :
    ∃ h, M.IsSetFunctionFromTo I h X Y ∧
      ∀ u, M.mem u X → ∀ v, M.mem v Y → Rd_entry_d u v f → Rd_entry_d u v h := by
  obtain ⟨z,zy⟩ := ne
  obtainₛ (point) h,hf,hr := ⟪u ∈ X ↦ v ∈ Y |
    (v ∈ Y ∧ rd_entry0_sat_l(u,v,f)) ∨
      ((¬ ∃ a ∈ Y, rd_entry0_sat_l(u,a,f)) ∧ v = z)⟫ using I
  case value =>
    intro u _
    by_cases yes : ∃ a, M.mem a Y ∧ Rd_entry_d u a f
    · obtain ⟨a,ay,ua⟩ := yes
      exact ⟨a,ay,.inl ⟨ay,ua⟩,fun v hv => ff.1.2 u a v ua
        (hv.resolve_right (fun n => n.1 ⟨a,ay,ua⟩)).2⟩
    exact ⟨z,zy,.inr ⟨yes,rfl⟩,fun v hv => (hv.resolve_left (fun h => yes ⟨v,h⟩)).2.symm⟩
  exact ⟨h,hf,fun u ux v vy uv => (hr u v).mpr ⟨ux,.inl ⟨vy,uv⟩⟩⟩

end UltimateL.Intro.RankMarker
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

include car in
theorem gh_ub_j_mem (x y : M.Domain) : N.mem (j x) (j y) ↔ M.mem x y := by
  have pts r (rg : G r) : ∃ t, M.mem t r := by
    obtain ⟨_,_,_,_,stat⟩ := ((car r).mp (gen.proper _ rg).1).1
    exact stat.2.2.1
  exact ft_image_member_l Z order gen pts (a.image x) (a.image y)

include hw wd rank car in
set_option maxHeartbeats 1800000 in
theorem gh_ub_tower_transpose {X μ κ : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) δ μ)
    (ne : ∃ z, M.mem z κ)
    {f : D.Domain} (fn : Fn0_d (e X) (i (j κ)) f) :
    ∃ B h, M.mem B μ ∧ N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) h (j X) (j κ) ∧
      ∀ x, M.mem x B → ∃ y, Rd_entry_d (j x) y h ∧ Rd_entry_d (e x) (i y) f := by
  obtain ⟨W,A,H,am,hf,rows⟩ := gh_ub_representative_rows C order gen hw wd rank car a ultra complete fn
  have cp := gh_ub_tower_complete C hw wd rank car ultra complete
  obtain ⟨d,dg⟩ := gen.inhabited
  obtain ⟨p,B,pg,bm,ba,dom⟩ := gh_ub_common_domain C (G:=G) ultra cp am hf ⟨d,(gen.proper _ dg).1,dg⟩ (by
    intro u g ug
    obtain ⟨r,_,ff,_⟩ := rows _ _ ug
    exact ⟨r.condition,(gen.proper _ r.generic).1,r.generic,ff.2.1⟩)
  obtainₛ L,cut := ⟪H ↾ B⟫ using I
  have lf := cut.isSetFunctionFromTo hf ba
  have same {u g} (ug : Rd_entry_d u g L) :
      ∃ r : Ft_rep_m I G, r.condition=p ∧ r.graph=g ∧ M.IsSetFunctionFromTo I g p W ∧
        Rd_entry_d (e u) (i (ft_class_l Z order gen r)) f := by
    obtain ⟨ub,uH⟩ := (cut.2 _ _).mp ug
    obtain ⟨r,rg,ff,read⟩ := rows _ _ uH
    have eq := ff.2.1.eq Z.1 (dom u ub g uH)
    exact ⟨r,eq,rg,eq ▸ ff,read⟩
  obtain ⟨h,hh,edge⟩ := steel_ct_uniform_transpose C order gen hw rank car a pg lf (by
    intro u g ug
    obtain ⟨_,_,_,ff,_⟩ := same ug
    exact ff)
  have mem := gh_ub_j_mem C order gen car a
  obtain ⟨z,zk⟩ := ne
  obtain ⟨h',hh',keep⟩ := gh_ub_extend_function ZN (X:=j X) hh ⟨j z,(mem _ κ).mpr zk⟩
  refine ⟨B,h',bm,hh',?_⟩
  intro x xb
  obtain ⟨g,_,xg⟩ := lf.2.2 x xb
  obtain ⟨r,rp,rg,_,read⟩ := same xg
  exact ⟨_,keep _ ((mem _ _).mpr (ultra.1.1 _ bm x xb)) _ (a.i.mem.mp (fn.bound_l read).2)
    (edge x g xg r rp rg),read⟩

#print axioms gh_ub_tower_transpose
end UltimateL.Intro.RankMarker
