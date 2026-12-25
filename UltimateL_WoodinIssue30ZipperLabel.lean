import UltimateL_WoodinIssue30TreeBase
/-!
# Issue 30: the endpoint and all its predecessors across two different trees

A source chart on S is compared with the virtual reading on T.
Both are actual formulas of their own structures. The intervening
universe is only required to contain the finite letter lift, not
an elementary image of the source extension or its label sequence.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {K N : Structure.{0}} (C : K.Models ZFC) (ZN : N.Models ZF)
  (d : FullMap M N) (e : FullMap K N)
local_alias "ZK" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP ZK)

include ZN in
set_option maxHeartbeats 1200000 in
theorem issue30_zipper_label {w L S h ξ y : M.Domain} {v H T g η : K.Domain}
    {p Y : N.Domain}
    (left : Issue30TreeBase Z w L S) (right : Issue30TreeBase ZK v H T)
    (fh : Structure.IsSetFunctionFromTo I h w w)
    (fg : Structure.IsSetFunctionFromTo J g v v)
    (path : d.map h = e.map g) (place : d.map ξ = e.map η)
    (lift : Issue30LetterLift ZN (d.map w) (d.map S) (e.map T) p Y)
    (hit : Issue30AtRank Z w S h ξ y) :
    ∃ z, d.map y = e.map z ∧
      (∀ a, Issue30AtRank Z w S h ξ a ↔ a = y) ∧
      (∀ b, Issue30Virtual ZK v T g η b ↔ b = z) := by
  obtain ⟨hw,_,_,_,_⟩ := issue30_tree_base_image Z ZN d left
  obtain ⟨hv,_,typed,_⟩ := issue30_tree_base_image ZK ZN e right
  have we := hw.eq_l ZN.1 hv
  have dh := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    d.map d.inj d.full fh
  have high := issue30_rank_image Z ZN d fh.1 hit
  rw [← we] at typed
  have projected := issue30_lift_rank ZN hw dh typed lift high
  rw [we,path,place] at projected
  have oy : K.IsOrdinal η := by
    apply (KP.kp_ord_image_l (ZF.modelsKP ZK) (ZF.modelsKP ZN) e.map e.inj e.full).mpr
    rw [← place]
    obtain ⟨_,_,_,_,_,index,_⟩ := high
    exact index.1
  obtain ⟨vw,sp,t,c,f⟩ := right
  obtain ⟨z,ez,read⟩ := issue30_virtual_capture C ZN e vw sp t c f fg oy projected
  obtain ⟨m,space,_,_,safe⟩ := left
  exact ⟨z,ez.symm,fun a =>
    ⟨fun ha => issue30_rank_unique Z m space fh safe ha hit,fun eq => eq.symm ▸ hit⟩,read⟩

include ZN in
theorem issue30_zipper_segment {w L S h ξ y : M.Domain} {v H T g : K.Domain}
    {p Y : N.Domain}
    (left : Issue30TreeBase Z w L S) (right : Issue30TreeBase ZK v H T)
    (fh : Structure.IsSetFunctionFromTo I h w w)
    (fg : Structure.IsSetFunctionFromTo J g v v)
    (path : d.map h = e.map g)
    (lift : Issue30LetterLift ZN (d.map w) (d.map S) (e.map T) p Y)
    (hit : Issue30AtRank Z w S h ξ y) :
    ∀ α, M.mem α ξ ∨ α = ξ → ∀ η, d.map α = e.map η →
      ∃ a b, d.map a = e.map b ∧
        (∀ r, Issue30AtRank Z w S h α r ↔ r = a) ∧
        (∀ r, Issue30Virtual ZK v T g η r ↔ r = b) := by
  intro α le η place
  obtain ⟨a,ha⟩ := issue30_rank_segment Z hit α le
  exact ⟨a,issue30_zipper_label Z C ZN d e left right fh fg path place lift ha⟩

#print axioms issue30_zipper_label
#print axioms issue30_zipper_segment
end UltimateL.Intro.WeakCollapse
