import UltimateL_WoodinGHUBQuotientFixed

/-! The upper-label predicate of the canonical Martin–Solovay tree
is invariant under the stationary tower, for arbitrary matched ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem gh_ub_label_bound_read {W C₀ L μ c X A α q b : M.Domain}
    (fn : Fn0_d W C₀ L) (uc : Rd_entry_d μ c L) (code : Rd_quad_d c X A α q) :
    Rq_label_bound_d L μ b ↔ M.mem b α := by
  refine ⟨?_,fun h => ⟨c,X,A,α,q,uc,code,h⟩⟩
  rintro ⟨d,Y,B,γ,r,ud,code',ag⟩
  obtain rfl := (fn0_function_l K fn).1.2 μ c d uc ud
  exact (code'.unique_l code).2.2.1 ▸ ag

include Z in
theorem gh_ub_quad_elementary {N : Structure.{0}} (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {c X A α q : M.Domain}
    (code : Rd_quad_d c X A α q) : Rd_quad_d (j c) (j X) (j A) (j α) (j q) := by
  let ρ : Env M 5 := ⟨fun l => [c,X,A,α,q].get l,fun _ => c⟩
  exact (rd_quad_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((el _ (rd_quad_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).mp
      ((rd_quad_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr code))

theorem gh_ub_pool_complete {w X W η δ μ : M.Domain} (pool : Rq_complete_pool_d w X η W)
    (dη : M.mem δ η) (mw : M.mem μ W) : CompleteOn (M:=M) δ μ := by
  obtain ⟨_,_,_,_,_,cc⟩ := pool μ mw
  intro F ff
  obtain ⟨B,bm,read⟩ := cc δ dη F ff
  exact ⟨B,bm,fun l Y ly u ub => ((read u).mp ub).2 l (ff.bound_l ly).1 Y (ff.bound_l ly).2 ly⟩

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

variable {κ H W η C₀ L : M.Domain}
    (pool : Rq_complete_pool_d w H η W) (dη : M.mem δ η)
    (table : Rq_pool_quotients_d Z w H κ W C₀ L) (ne : ∃ z, M.mem z κ) (height : i (j κ)=e κ)

include hw wd rank car pool dη table ne height in
theorem gh_ub_label_bound (μ : M.Domain) (mw : M.mem μ W)
    (b : M.Domain) (b' : N.Domain) (matchB : i b'=e b) :
    Rq_label_bound_d L μ b ↔ Rq_label_bound_d (j L) (j μ) b' := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  obtain ⟨c,_,uc⟩ := table.function.2.1 μ mw
  obtain ⟨_,X,F,α,q,_,code,_,ultra,quot⟩ := table.row _ _ uc
  obtain ⟨σ,sf,atσ⟩ := Measure.restriction C order gen a hw wd rank car X
  have eq := (gh_ub_quotient_fixed C order gen hw wd rank car a ultra (gh_ub_pool_complete pool dη mw)
    height sf atσ ne quot).1
  have left := gh_ub_label_bound_read Z (b:=b) table.function uc code
  have right := gh_ub_label_bound_read ZN (b:=b') (Measure.lift_fn Z ZN j el table.function)
    (Measure.lift_edge Z ZN j el uc) (gh_ub_quad_elementary Z ZN el code)
  exact left.trans (Iff.trans (by rw [← a.i.mem,eq,matchB,a.e.mem]) right.symm)

#print axioms gh_ub_label_bound
end UltimateL.Intro.RankMarker
