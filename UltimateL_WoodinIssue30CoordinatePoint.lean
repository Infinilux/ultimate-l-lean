import UltimateL_WoodinIssue30WholePrefix
import UltimateL_WoodinOrdinaryLevyHomogeneous
/-!
# Single-position conditions as order invariants of ordinary Levy forcing

A permutation of the abstract order need not preserve ordinal positions
pointwise. We recover their sizes from the order instead.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}


set_predicate Point / point_m (i x p) in M using Z.1 :=
  ⟪∀ d, d ∈ p ↔ kpair0_sat_l(d,i,x)⟫

include Z

theorem Point.entry (h : Point (M:=M) i x p) : Entry_d M i x p := by
  obtain ⟨d,u⟩ := I.total i x
  exact ⟨d,u,(h d).mpr u⟩

theorem Point.read (h : Point (M:=M) i x p) (e : Entry_d M j y p) : i = j ∧ x = y := by
  obtain ⟨d,r,hp⟩ := e
  exact I.injective ((h d).mp hp) r

theorem Point.unique (h : Point (M:=M) i x p) (g : Point (M:=M) i x q) : p = q :=
  Z.1.eq_of_same_members p q (fun d => (h d).trans (g d).symm)

theorem Point.extends (h : Point (M:=M) i x p) (e : Entry_d M i x q) :
    M.MemberSubset p q := by
  obtain ⟨d,pair,hd⟩ := e
  intro a ha
  exact kpair_unique_l M Z.1 pair ((h a).mp ha) ▸ hd

theorem Point.common (h : Point (M:=M) i x p) (g : Point (M:=M) j y q)
    (neq : i ≠ j) : Agree_d I p q := by
  intro r u v ru rv
  exact (neq ((h.read Z ru).1.trans (g.read Z rv).1.symm)).elim

variable (L : Levy Z w δ K P R)
include L

theorem shrink (hp : M.mem p P) (sub : M.MemberSubset q p) : M.mem q P := by
  obtain ⟨fn,values⟩ := (L.conditions p).mp hp
  refine (L.conditions q).mpr ⟨⟨pfn_subset_l I fn.1 sub,ZF.finite_subset_l I Z fn.2 sub⟩,?_⟩
  exact fun i x ⟨d,pair,hd⟩ => values i x ⟨d,pair,sub _ hd⟩

theorem at_entry (hp : M.mem p P) (e : Entry_d M i x p) :
    ∃ a, M.mem a P ∧ Point (M:=M) i x a ∧ M.MemberSubset a p := by
  obtain ⟨d,pair,hd⟩ := e
  obtain ⟨a,ha⟩ := KP.exists_singleton k d
  have sub : M.MemberSubset a p := fun t h => ((ha t).mp h).symm ▸ hd
  exact ⟨a,shrink Z L hp sub,fun t => (ha t).trans ⟨fun e => e.symm ▸ pair,
    fun r => kpair_unique_l M Z.1 r pair⟩,sub⟩

theorem mapped_empty (auto : Aut_d M P R P F) (pq : Entry_d M p q F)
    (empty : ∀ d, ¬ M.mem d p) : ∀ d, ¬ M.mem d q := by
  obtain ⟨r,hr⟩ := auto.onto p (auto.domain _ _ pq).1
  have rp := (L.order r p).mpr ⟨(auto.domain _ _ hr).1,(auto.domain _ _ pq).1,
    fun d h => (empty d h).elim⟩
  have le := ((L.order p q).mp ((auto.order _ _ _ _ hr pq).mp rp)).2.2
  exact fun d h => empty d (le _ h)

theorem mapped_point (auto : Aut_d M P R P F) (pq : Entry_d M p q F)
    (one : Point (M:=M) i x p) : ∃ j y, Point (M:=M) j y q := by
  have hq := (auto.domain _ _ pq).2
  obtain ⟨G,inv,back⟩ := aut_inverse_l Z auto
  have ne : ∃ d, M.mem d q := by
    apply Classical.byContradiction
    intro h
    obtain ⟨d,_,dp⟩ := one.entry Z
    exact mapped_empty Z L inv ((back q p).mpr pq) (fun t h' => h ⟨t,h'⟩) d dp
  obtain ⟨d,hd⟩ := ne
  obtain ⟨j,y,dy⟩ := ((L.conditions q).mp hq).1.1.1.1 d hd
  obtain ⟨b,hb,single,sub⟩ := at_entry Z L hq (show Entry_d M j y q from ⟨d,dy,hd⟩)
  obtain ⟨a,ab⟩ := auto.onto b hb
  have pa := (auto.order _ _ _ _ pq ab).mpr ((L.order q b).mpr ⟨hq,hb,sub⟩)
  have nonempty : ∃ c, M.mem c a := by
    apply Classical.byContradiction
    intro h
    obtain ⟨t,_,tb⟩ := single.entry Z
    exact mapped_empty Z L auto ab (fun t ht => h ⟨t,ht⟩) t tb
  obtain ⟨c,hc⟩ := nonempty
  have ap := ((L.order _ _).mp pa).2.2
  have eq := Z.1.eq_of_same_members a p (fun t => ⟨ap t,
    fun h => kpair_unique_l M Z.1 ((one c).mp (ap c hc)) ((one t).mp h) ▸ hc⟩)
  subst a
  exact ⟨j,y,auto.functional p b q ab pq ▸ single⟩

#print axioms mapped_point
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
