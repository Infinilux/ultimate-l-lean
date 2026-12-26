import UltimateL_WoodinGHUBAlignedFunctions
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplement

/-! Comparison of the two ordinal quotient preorders on aligned functions.
Both directions use genuine internal measure-one sets. -/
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

include hw wd rank car ultra complete sf atσ in
set_option maxHeartbeats 1600000 in
theorem gh_ub_aligned_lt {f g : M.Domain} {h k : N.Domain}
    (ff : M.IsSetFunctionFromTo I f X κ) (gf : M.IsSetFunctionFromTo I g X κ)
    (hf : N.IsSetFunctionFromTo J h (j X) (j κ)) (kf : N.IsSetFunctionFromTo J k (j X) (j κ))
    (fh : GhUBAligned (M:=D) (e μ) σ (e f) (i h)) (gk : GhUBAligned (M:=D) (e μ) σ (e g) (i k)) :
    (∃ A, M.mem A μ ∧ ∀ x, M.mem x A → Rq_point_d κ f g x) ↔
      (∃ B, N.mem B (j μ) ∧ ∀ x, N.mem x B → Rq_point_d (j κ) h k x) := by
  obtain ⟨A,am,read⟩ := (gh_ub_aligned_iff C order gen hw rank car a ultra sf atσ ff hf).mp fh
  obtain ⟨B,bm,read'⟩ := (gh_ub_aligned_iff C order gen hw rank car a ultra sf atσ gf kf).mp gk
  obtain ⟨L,lm,la,lb⟩ := ultra.1.2.2.2 _ _ am bm
  have same x (xl : M.mem x L) : Rq_point_d κ f g x ↔ Rq_point_d (j κ) h k (j x) := by
    obtain ⟨u,v,xu,xv,eq⟩ := read x (la _ xl)
    obtain ⟨u',v',xu',xv',eq'⟩ := read' x (lb _ xl)
    constructor
    · rintro ⟨r,_,s,_,xr,xs,rs⟩
      obtain rfl := ff.1.2 _ _ _ xu xr
      obtain rfl := gf.1.2 _ _ _ xu' xs
      exact ⟨v,hf.output_mem_of_pairMember xv,v',kf.output_mem_of_pairMember xv',xv,xv',
        a.i.mem.mp (eq.symm ▸ eq'.symm ▸ a.e.mem.mpr rs)⟩
    rintro ⟨r,_,s,_,xr,xs,rs⟩
    obtain rfl := hf.1.2 _ _ _ xv xr
    obtain rfl := kf.1.2 _ _ _ xv' xs
    exact ⟨u,ff.output_mem_of_pairMember xu,u',gf.output_mem_of_pairMember xu',xu,xu',
      a.e.mem.mp (eq ▸ eq' ▸ a.i.mem.mpr rs)⟩
  have mem := gh_ub_j_mem C order gen car a
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have target := (push_good Z ZN j el ultra complete).1
  have core := fun {A : N.Domain} (am : N.mem A (j μ)) =>
    (steel_ct_high_complete_image_core C order gen hw wd rank car a ultra complete (target.1.1 _ am)).mp am
  constructor
  · rintro ⟨H,hm,below⟩
    have zn := ZN
    let Y := j X
    let θ := j κ
    obtainₛ S,sr := ⟪x ∈ Y | Rq_point_d(θ,h,k,x)⟫
    have sub : N.MemberSubset S Y := fun x xs => ((sr x).mp xs).1
    by_cases sm : N.mem S (j μ)
    · exact ⟨S,sm,fun x xs => ((sr x).mp xs).2⟩
    obtain ⟨Q,power⟩ := ZF.exists_powerSet zn Y
    obtain ⟨T,diff⟩ := KP.difference_exists_d (ZF.modelsKP zn) S Y
    have tm := (FilterZF.maximal_decides_d (ZF.modelsKP zn) power target sub diff).resolve_left sm
    obtain ⟨U,um,ut⟩ := core tm
    obtain ⟨A',am',al,ah⟩ := ultra.1.2.2.2 _ _ lm hm
    obtain ⟨B',bm',ba,bu⟩ := ultra.1.2.2.2 _ _ am' um
    obtain ⟨x,xb⟩ := ultra.2.1 _ bm'
    have not := ((diff _).mp (ut _ ((mem _ _).mpr (bu _ xb)))).2
    exact (not ((sr _).mpr ⟨(mem _ _).mpr (ultra.1.1 _ bm' _ xb),
      (same _ (al _ (ba _ xb))).mp (below _ (ah _ (ba _ xb)))⟩)).elim
  rintro ⟨S,sm,below⟩
  obtain ⟨H,hm,hs⟩ := core sm
  obtain ⟨A',am',al,ah⟩ := ultra.1.2.2.2 _ _ lm hm
  exact ⟨A',am',fun x xa => (same _ (al _ xa)).mpr (below _ (hs _ ((mem _ _).mpr (ah _ xa))))⟩

#print axioms gh_ub_aligned_lt
end UltimateL.Intro.RankMarker
