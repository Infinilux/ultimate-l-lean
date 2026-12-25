import UltimateL_WoodinIssue30LiftImage
/-!
# Issue 30: paired readings simultaneously up to the left decision

An actual hit at the final position in the left extension gives
one and the same letter comparison for all earlier positions.
Nothing asserts that the right extension sees the source ordinal
as countable, or that its least position lies in an elementary image.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}} (C : B.Models ZFC) (ZN : N.Models ZF)
  (d : FullMap M N) (e : FullMap B N) (ψ : Rt_form_m 4)
local_alias "ZB" => ZFC.models_zf_l C
local_alias "τ" => issue30FiniteSchema ψ
local_alias "addr" => issue30AddressSchema τ

set_option maxHeartbeats 1400000 in
theorem issue30_pair_from_zipper {w L S h H ξ y R : M.Domain} {v T W g G Q : B.Domain}
    {J Y : N.Domain}
    (left : Issue30TreeBase Z w L S) (right : Issue30TreeBase ZB v T W)
    (lh : Issue30Path Z w L H h) (un : ∀ r, Issue30Path Z w L H r → h = r)
    (rg : Issue30Path ZB v T G g) (uq : ∀ r, Issue30Path ZB v T G r → g = r)
    (path : d.map h = e.map g) (common : d.map R = e.map Q)
    (lift : Issue30LetterLift ZN (d.map w) (d.map S) (e.map W) J Y)
    (hit : Issue30Label issue30MarkSchema S H ξ y) :
    ∀ α, M.mem α ξ ∨ α = ξ → ∀ η, d.map α = e.map η →
      Issue30Paired d e issue30MarkSchema issue30VirtualSchema addr w S H α R v W G η Q := by
  have mark := issue30_mark_denote Z left.1 left.2.1 lh un S
  have virtual := issue30_virtual_denote ZB right.1 right.2.1 rg uq W
  have zip := issue30_zipper_segment Z C ZN d e left right lh.1 rg.1 path lift ((mark ξ y).mp hit)
  obtain ⟨we,le⟩ := issue30_same_words Z ZN d left.1 left.2.1 ZB e right.1 right.2.1
  intro α bound η eq
  obtain ⟨a,b,ab,la,lb⟩ := zip α bound η eq
  refine ⟨left.1,right.1,we,common,⟨a,b,ab,fun t => (mark α t).trans (la t),
    fun t => (virtual η t).trans (lb t)⟩,?_⟩
  intro i j x z ij xz
  rw [issue30_address_denote Z τ left.1 left.2.1 lh un,
    issue30_address_denote ZB τ right.1 right.2.1 rg uq]
  apply (issue30_output_image Z ZN d left.1 left.2.1 ψ).trans
  rw [we,le,path,ij,xz]
  exact (issue30_output_image ZB ZN e right.1 right.2.1 ψ).symm


local_alias "σ" => issue30PointedSchema τ
local_alias "tb" => kp_pair_l (ZF.modelsKP ZB)

/-- Only ground data. In particular there is no agreement of
powersets of reals, generics or forced readings in this input. -/
structure Issue30Span (Z : M.Models ZF) (C : B.Models ZFC) (ZN : N.Models ZF)
    (d : FullMap M N) (e : FullMap B N) (ψ : Rt_form_m 4)
    (w L S R P V : M.Domain) (v T W Q A U : B.Domain) : Prop where
  left : Issue30TreeBase Z w L S
  right : Issue30TreeBase ZB v T W
  real : Baire_d I w R
  actual : Baire_d tb v Q
  common : d.map R = e.map Q
  ord : Issue30Order σ P V
  other : Issue30Order σ A U
  lift : ∃ J Y, Issue30LetterLift ZN (d.map w) (d.map S) (e.map W) J Y

variable {Z C ZN d e ψ}
  {w L S R P V : M.Domain} {v T W Q A U : B.Domain}
  (s : Issue30Span Z C ZN d e ψ w L S R P V v T W Q A U)
  (a : Issue30Overlap Z ZB ZN d e ψ w L P V v T A U s.ord s.other)

include a in
set_option maxHeartbeats 1400000 in
theorem issue30_overlap_pair {p x f g X ξ D : M.Domain}
    (gp : a.G (d.map p))
    (force : Issue30ForcesWin (issue30PositionSchema issue30MarkSchema addr)
      P V p S R X x f g ξ D) :
    ∀ α, M.mem α ξ ∨ α = ξ → ∀ η, d.map α = e.map η →
      Issue30Paired a.left.f a.right.f issue30MarkSchema issue30VirtualSchema addr
        (a.left.k.map w) (a.left.k.map S) a.left.H (a.left.k.map α) (a.left.k.map R)
        (a.right.k.map v) (a.right.k.map W) a.right.H (a.right.k.map η) (a.right.k.map Q) := by
  have lm := preserves_zf_l s.ord.1 Z a.left.gen
  have rb := preserves_zfc_l s.other.1 C a.right.gen
  have nm := preserves_zf_l
    (image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full s.ord.1) ZN a.gen
  have win := issue30_forced_win Z _ s.ord.1 a.left.gen gp a.left.k.map a.left.check a.left.read force
  obtain ⟨y,hit⟩ := ((issue30Position_win _ _ lm.1).mp win).2.1.2.1
  obtain ⟨J,Y,move⟩ := s.lift
  have high := issue30_lift_image ZN nm a.b move
  rw [← a.left.sq w,← a.left.sq S,← a.right.sq W] at high
  have comm : ∀ i j, d.map i = e.map j →
      a.left.f.map (a.left.k.map i) = a.right.f.map (a.right.k.map j) := by
    intro i j ij
    rw [a.left.sq,a.right.sq,ij]
  have zip := issue30_pair_from_zipper lm rb nm a.left.f a.right.f ψ
    (issue30_tree_base_image Z lm a.left.k s.left)
    (issue30_tree_base_image ZB (ZFC.models_zf_l rb) a.right.k s.right)
    a.left.path a.left.only a.right.path a.right.only a.path (comm _ _ s.common) high hit
  intro α le η eq
  exact zip _ (le.imp a.left.k.mem.mpr (congrArg _)) _ (comm _ _ eq)

#print axioms issue30_pair_from_zipper
#print axioms issue30_overlap_pair
end UltimateL.Intro.WeakCollapse
