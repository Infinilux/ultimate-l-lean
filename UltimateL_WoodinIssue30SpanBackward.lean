import UltimateL_WoodinIssue30RepeatPosition
/-!
# Issue 30: earlier virtual challengers return to the original ground

Take one actual virtual position for a checked set. Force that position
to repeat locally, then use fresh overlaps to separate the corresponding
set on the left. The newly defined set works in the initial overlap;
the proof never assumes that every old right-hand real set is old left.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} {Z : M.Models ZF}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}} {C : B.Models ZFC} {ZN : N.Models ZF}
  {d : FullMap M N} {e : FullMap B N} {ψ : Rt_form_m 4}
  {w L S R P V : M.Domain} {v T W Q A U : B.Domain}
  (s : Issue30Span Z C ZN d e ψ w L S R P V v T W Q A U)
local_alias "ZB" => ZFC.models_zf_l C
local_alias "τ" => issue30FiniteSchema ψ
local_alias "addr" => issue30AddressSchema τ
local_alias "σ" => issue30PointedSchema τ
local_alias "mark" => issue30MarkSchema
local_alias "virt" => issue30VirtualSchema
local_alias "view" => Issue30Overlap Z ZB ZN d e ψ w L P V v T A U s.ord s.other
local_alias "original" => issue30PositionSchema mark addr
local_alias "target" => issue30PositionSchema virt addr
variable {p x f g X ξ D : M.Domain} {r δ : B.Domain}
  (count : ∃ t : Nat → N.Domain, Function.Surjective t)
  (force : Issue30ForcesWin original P V p S R X x f g ξ D)

include s count force

set_option maxHeartbeats 1900000 in
theorem issue30_span_backward (a : view) (gp : a.G (d.map p))
    (pr : d.map p = e.map r) {α : M.Domain} {η F : B.Domain}
    (le : M.mem α ξ ∨ α = ξ) (eq : d.map α = e.map η)
    (sub : B.MemberSubset F Q)
    (pos : Issue30Position virt addr (a.right.k.map W) a.right.H (a.right.k.map Q)
      (a.right.k.map η) (a.right.k.map F)) :
    ∃ E, M.MemberSubset E R ∧ d.map E = e.map F := by
  have gr : a.G (e.map r) := pr ▸ gp
  obtain ⟨q,gq,qr,repeatHit⟩ := issue30_repeat_position ZB virt addr s.other.1
    a.right.gen (p:=r) gr a.right.k.map a.right.check a.right.read pos
  have high := (image_subset_iff_l e.map e.inj e.full).mpr sub
  rw [← s.common] at high
  have eqA := e.mem.mpr (a.right.gen.proper q gq).1
  rw [← (issue30_span_orders s).1] at eqA
  obtain ⟨t,ht,tq⟩ := (d.full _ _).mp eqA
  apply issue30_reseparate Z mark addr s.ord.1 ZN d (issue30_count_down d w count)
    (S:=S) (w:=w) (ξ:=α) ht high
  intro u hu ut
  obtain ⟨b,gu⟩ := issue30_common_above Z ZB ZN d e ψ count s.real s.left.2.1 s.actual
    s.right.2.1 s.common s.ord s.other (d.mem.mpr hu)
  have bq : b.G (e.map q) := tq ▸ (show b.G (d.map t) from b.left.gen.upward u t gu ht ut)
  have br : b.G (e.map r) := b.right.gen.upward q r bq (a.right.gen.proper r gr).1 qr
  have bp : b.G (d.map p) := pr.symm ▸ br
  have repeated := repeatHit _ b.right.gen bq b.right.k.map b.right.check b.right.H b.right.read
  refine ⟨_,b.left.gen,gu,b.left.k.map,b.left.H,b.left.check,b.left.read,?_⟩
  intro y yr
  have dy := d.mem.mpr yr
  rw [s.common] at dy
  obtain ⟨z,_,zy⟩ := (e.full _ _).mp dy
  have paired := issue30_paired_reverse (issue30_overlap_pair s b bp force α le η eq)
  have lm := preserves_zf_l s.ord.1 Z b.left.gen
  have rb := preserves_zf_l s.other.1 ZB b.right.gen
  have nm := preserves_zf_l
    (image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full s.ord.1) ZN b.gen
  apply (issue30_paired_obs rb lm nm paired repeated (b.left.k.mem.mpr yr)
    (issue30_span_square s b zy.symm).symm).trans
  rw [← zy]
  exact b.right.k.mem.trans e.mem.symm

#print axioms issue30_span_backward
end UltimateL.Intro.WeakCollapse
