import UltimateL_WoodinIssue30OverlapPair
/-!
# Issue 30: the left winner is an actual set in the right ground

Each right condition has an overlap, hence no extra generic
coherence or equality of the old powersets of reals is assumed.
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


theorem issue30_count_down (k : FullMap M N) (a : M.Domain)
    (onto : ∃ t : Nat → N.Domain, Function.Surjective t) :
    ∃ u : Nat → M.Domain, Function.Surjective u := by
  classical
  obtain ⟨t,ht⟩ := onto
  let u (i : Nat) := if h : ∃ x, k.map x = t i then Classical.choose h else a
  refine ⟨u,?_⟩
  intro y
  obtain ⟨i,eq⟩ := ht (k.map y)
  have h : ∃ x, k.map x = t i := ⟨y,eq.symm⟩
  refine ⟨i,?_⟩
  unfold u
  rw [dite_eq_left h]
  exact k.inj ((Classical.choose_spec h).trans eq)

include s
theorem issue30_span_orders : d.map P = e.map A ∧ d.map V = e.map U :=
  issue30_pointed_orders Z ZN d s.left.1 s.left.2.1 ψ ZB e s.right.1 s.right.2.1
    s.real s.actual s.common s.ord s.other

theorem issue30_span_square (a : view) {i : M.Domain} {j : B.Domain}
    (eq : d.map i = e.map j) :
    a.left.f.map (a.left.k.map i) = a.right.f.map (a.right.k.map j) := by
  rw [a.left.sq,a.right.sq,eq]

include count
theorem issue30_span_through {q : B.Domain} (hr : B.mem r A) (pr : d.map p = e.map r)
    (hq : B.mem q A) (qr : Entry_d B q r U) :
    ∃ a : view, a.G (e.map q) ∧ a.G (d.map p) := by
  have hit := e.mem.mpr hq
  rw [← (issue30_span_orders s).1] at hit
  obtain ⟨a,gq⟩ := issue30_common_above Z ZB ZN d e ψ count s.real s.left.2.1 s.actual
    s.right.2.1 s.common s.ord s.other hit
  refine ⟨a,gq,?_⟩
  rw [pr]
  exact a.right.gen.upward q r gq hr qr

include force in
set_option maxHeartbeats 1600000 in
theorem issue30_span_forward (hr : B.mem r A) (pr : d.map p = e.map r)
    (place : d.map ξ = e.map δ) (sub : M.MemberSubset D R) :
    ∃ F, B.MemberSubset F Q ∧ e.map F = d.map D := by
  have high := (image_subset_iff_l d.map d.inj d.full).mpr sub
  rw [s.common] at high
  apply issue30_reseparate ZB virt addr s.other.1 ZN e (issue30_count_down e v count)
    (S:=W) (w:=v) (ξ:=δ) hr high
  intro q hq qr
  obtain ⟨a,gq,gp⟩ := issue30_span_through s count hr pr hq qr
  refine ⟨_,a.right.gen,gq,a.right.k.map,a.right.H,a.right.check,a.right.read,?_⟩
  intro z zq
  have ez := e.mem.mpr zq
  rw [← s.common] at ez
  obtain ⟨y,_,yz⟩ := (d.full _ _).mp ez
  have paired := issue30_overlap_pair s a gp force ξ (.inr rfl) δ place
  have lm := preserves_zf_l s.ord.1 Z a.left.gen
  have rb := preserves_zf_l s.other.1 ZB a.right.gen
  have nm := preserves_zf_l
    (image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full s.ord.1) ZN a.gen
  have win := issue30_forced_win Z _ s.ord.1 a.left.gen gp a.left.k.map a.left.check a.left.read force
  have pos := ((issue30Position_win _ _ lm.1).mp win).2.1
  apply (issue30_paired_obs lm rb nm paired pos (a.right.k.mem.mpr zq)
    (issue30_span_square s a yz)).trans
  rw [← yz]
  exact a.left.k.mem.trans d.mem.symm

#print axioms issue30_span_through
#print axioms issue30_span_forward
end UltimateL.Intro.WeakCollapse
