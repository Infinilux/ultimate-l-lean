import UltimateL_WoodinIssue30View
/-!
# Issue 30: concrete common forcing extension through a prescribed condition

The two old structures have the same reals in the given ambient
structure. Their order sets and order relations are proved equal
there; no chosen equality of posets, independent generics or common
path are hypotheses. External countability is used here only to
choose the ambient generic through the prescribed condition.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}} (ZB : B.Models ZF) (ZN : N.Models ZF)
  (d : FullMap M N) (e : FullMap B N) (ψ : Rt_form_m 4)
  {w L P V : M.Domain} {v T A U : B.Domain}
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "J" => kp_pair_l (ZF.modelsKP ZB)

structure Issue30Overlap (Z : M.Models ZF) (ZB : B.Models ZF) (ZN : N.Models ZF)
    (d : FullMap M N) (e : FullMap B N) (ψ : Rt_form_m 4)
    (w L P V : M.Domain) (v T A U : B.Domain) (ord : Issue30Order σ P V)
    (other : Issue30Order σ A U) where
  G : N.Domain → Prop
  gen : Generic_d N (d.map P) (d.map V) (d.map P) G
  b : FullMap N (extension_l N ZN (d.map P) (d.map V) (d.map P) G)
  check : ∀ a, Gval_d N (d.map P) (d.map V) (d.map P) G a (b.map a)
  left : Issue30View Z d b w L P V ord G
  right : Issue30View ZB e b v T A U other G
  path : left.f.map left.h = right.f.map right.h

theorem issue30_common_views {R : M.Domain} {Q : B.Domain}
    (real : Baire_d I w R) (sp : Fseq_space_d I w w L)
    (actual : Baire_d J v Q) (fs : Fseq_space_d J v v T)
    (common : d.map R = e.map Q) (ord : Issue30Order σ P V) (other : Issue30Order σ A U)
    {G : N.Domain → Prop} (gen : Generic_d N (d.map P) (d.map V) (d.map P) G) :
    ∃ a : Issue30Overlap Z ZB ZN d e ψ w L P V v T A U ord other, a.G = G := by
  obtain ⟨eq,rel⟩ := issue30_pointed_orders Z ZN d real.1 sp ψ ZB e actual.1 fs real actual
    common ord other
  have O := image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full ord.1
  let D := extension_l N ZN (d.map P) (d.map V) (d.map P) G
  have ZD := preserves_zf_l O ZN gen
  obtain ⟨p,gp⟩ := gen.inhabited
  obtain ⟨u,ck,full,inj⟩ := check_map_l O ZN gen gp
  let b : FullMap N D := ⟨u,inj,full⟩
  have ug t := (gval_check_map_l O ZN gen gp u ck t (u t)).mpr rfl
  obtain ⟨i⟩ := issue30_make_view Z ZN d real.1 sp ord rfl rfl gen b ug
  obtain ⟨j⟩ := issue30_make_view ZB ZN e actual.1 fs other eq.symm rel.symm gen b ug
  have agree := issue30_view_agreement Z ZB ZN ZD real.1 sp actual.1 fs eq i j
  exact ⟨⟨G,gen,b,ug,i,j,agree⟩,rfl⟩

theorem issue30_common_above {R : M.Domain} {Q : B.Domain}
    (count : ∃ s : Nat → N.Domain, Function.Surjective s)
    (real : Baire_d I w R) (sp : Fseq_space_d I w w L)
    (actual : Baire_d J v Q) (fs : Fseq_space_d J v v T)
    (common : d.map R = e.map Q) (ord : Issue30Order σ P V) (other : Issue30Order σ A U)
    {p : N.Domain} (hp : N.mem p (d.map P)) :
    ∃ a : Issue30Overlap Z ZB ZN d e ψ w L P V v T A U ord other, a.G p := by
  obtain ⟨s,onto⟩ := count
  have O := image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full ord.1
  obtain ⟨G,gen,gp⟩ := internal_generic_l O s onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP ZN) _ (eq ▸ hp))
  obtain ⟨a,eq⟩ := issue30_common_views Z ZB ZN d e ψ real sp actual fs common ord other gen
  exact ⟨a,eq.symm ▸ gp⟩

#print axioms issue30_common_views
#print axioms issue30_common_above
end UltimateL.Intro.WeakCollapse
