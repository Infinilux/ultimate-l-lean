import UltimateL_WoodinIssue30SpanBackward
/-!
# Issue 30: exact transfer of the forced least successful position

The challenger is first pulled from the checked powerset on the
right, then re-separated on the left. Only its resulting individual
set is transported, never an identification of powersets. All
positions use the same p, original x,f,g, and the literal decode.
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

variable {x' f' g' Y F : B.Domain}
  (pr : d.map p = e.map r) (place : d.map ξ = e.map δ)
  (xx : d.map x = e.map x') (ff : d.map f = e.map f') (gg : d.map g = e.map g')

theorem issue30_fixed_image (k : FullMap M N) {t b c E H : M.Domain} :
    GhFixedGoal (M:=M) t b c E H ↔
      GhFixedGoal (M:=N) (k.map t) (k.map b) (k.map c) (k.map E) (k.map H) := by
  have eq : k.map ∘ (fun i : Fin 3 => [t,b,c].get i) =
      fun i => [k.map t,k.map b,k.map c].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  unfold GhFixedGoal
  rw [rt_truth_of_full_real_set k,eq]
  exact Iff.rfl

include s xx ff gg
theorem issue30_span_fixed (a : view) {E : M.Domain} {H : B.Domain}
    (eq : d.map E = e.map H) :
    GhFixedGoal (M:=_) (a.left.k.map x) (a.left.k.map f) (a.left.k.map g)
        (a.left.k.map E) (a.left.k.map R) ↔
      GhFixedGoal (M:=_) (a.right.k.map x') (a.right.k.map f') (a.right.k.map g')
        (a.right.k.map H) (a.right.k.map Q) := by
  apply (issue30_fixed_image a.left.f).trans
  rw [issue30_span_square s a xx,issue30_span_square s a ff,issue30_span_square s a gg,
    issue30_span_square s a eq,issue30_span_square s a s.common]
  exact (issue30_fixed_image a.right.f).symm

include count force pr place
set_option maxHeartbeats 2500000 in
theorem issue30_span_win (a : view) (gp : a.G (d.map p))
    (pow : M.IsPowerSetOf X R) (power : B.IsPowerSetOf Y Q)
    (fq : B.MemberSubset F Q) (df : d.map D = e.map F) :
    Issue30Win target (a.right.k.map W) a.right.H (a.right.k.map Q) (a.right.k.map Y)
      (a.right.k.map x') (a.right.k.map f') (a.right.k.map g') (a.right.k.map δ)
      (a.right.k.map F) := by
  have lm := preserves_zf_l s.ord.1 Z a.left.gen
  have rb := preserves_zf_l s.other.1 ZB a.right.gen
  have nm := preserves_zf_l
    (image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full s.ord.1) ZN a.gen
  have win := issue30_forced_win Z _ s.ord.1 a.left.gen gp a.left.k.map a.left.check a.left.read force
  obtain ⟨_,pos,ok,no⟩ := (issue30Position_win _ _ lm.1).mp win
  have paired := issue30_overlap_pair s a gp force
  apply (issue30Position_win _ _ rb.1).mpr
  refine ⟨a.right.k.mem.mpr ((power F).mpr fq),
    issue30_paired_position lm rb nm (paired ξ (.inr rfl) δ place) pos (issue30_span_square s a df),
    (issue30_span_fixed s xx ff gg a df).mp ok,?_⟩
  intro t earlier J old bad yes
  obtain ⟨η,lt,rfl⟩ := (a.right.k.full _ _).mp earlier
  obtain ⟨H,hy,rfl⟩ := (a.right.k.full _ _).mp old
  have small := e.mem.mpr lt
  rw [← place] at small
  obtain ⟨α,lt',eq⟩ := (d.full _ _).mp small
  obtain ⟨E,sub,eq'⟩ := issue30_span_backward s count force a gp pr (.inl lt') eq
    ((power H).mp hy) bad
  have reverse := issue30_paired_reverse (paired α (.inl lt') η eq)
  exact no _ (a.left.k.mem.mpr lt') _ (a.left.k.mem.mpr ((pow E).mpr sub))
    (issue30_paired_position rb lm nm reverse bad (issue30_span_square s a eq').symm)
    ((issue30_span_fixed s xx ff gg a eq').mpr yes)

set_option maxHeartbeats 1600000 in
theorem issue30_span_force (hr : B.mem r A) (pow : M.IsPowerSetOf X R)
    (power : B.IsPowerSetOf Y Q) (fq : B.MemberSubset F Q) (df : d.map D = e.map F) :
    Issue30ForcesWin target A U r W Q Y x' f' g' δ F := by
  apply issue30_force_win_from_hits ZB _ s.other.1 hr
  intro q hq qr
  obtain ⟨a,gq,gp⟩ := issue30_span_through s count hr pr hq qr
  exact ⟨_,a.right.gen,gq,a.right.k.map,a.right.H,a.right.check,a.right.read,
    issue30_span_win s count force pr place xx ff gg a gp pow power fq df⟩

#print axioms issue30_span_force
#print axioms issue30_fixed_image
#print axioms issue30_span_win
end UltimateL.Intro.WeakCollapse
