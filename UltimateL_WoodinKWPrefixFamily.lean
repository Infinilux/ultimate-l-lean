import UltimateL_WoodinKWDenseStep

/-! The whole family of initial Lévy carriers is a *set in the
ground*. A full member map carries this family to the exterior.
There is no need to quantify over stages or generics of a proper
class in the definition of the auxiliary forcing. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

theorem gh_kw_generic_congr {Q T S : N.Domain} {U : N.Domain → Prop}
    (same : ∀ p q,N.mem p Q → N.mem q Q → (Entry_d N p q T ↔ Entry_d N p q S))
    (g : Generic_d N Q T Q U) : Generic_d N Q S Q U := by
  refine ⟨g.proper,g.inhabited,?_,?_,?_⟩
  · intro p q up hq pq
    exact g.upward p q up hq ((same p q (g.proper p up).1 hq).mpr pq)
  · intro p q up uq
    obtain ⟨r,ur,rp,rq⟩ := g.directed p q up uq
    exact ⟨r,ur,(same r p (g.proper r ur).1 (g.proper p up).1).mp rp,
      (same r q (g.proper r ur).1 (g.proper q uq).1).mp rq⟩
  · intro p up D dense
    apply g.meets p up D
    intro q qp
    obtain ⟨r,rq,rd⟩ := dense q ⟨qp.1,qp.2.1,(same q p qp.1 (g.proper p up).1).mp qp.2.2⟩
    exact ⟨r,⟨rq.1,rq.2.1,(same r q rq.1 qp.1).mpr rq.2.2⟩,rd⟩

include C
theorem gh_kw_order_match {v α K₀ Q T δ K₁ P S : N.Domain}
    (low : Levy W v α K₀ Q T) (hi : Levy W v δ K₁ P S) (inc : N.MemberSubset Q P) :
    ∀ p q,N.mem p Q → N.mem q Q → (Entry_d N p q T ↔ Entry_d N p q S) := by
  intro p q hp hq
  exact (low.order p q).trans ((show (N.mem p Q ∧ N.mem q Q ∧ N.MemberSubset q p) ↔
    (N.mem p P ∧ N.mem q P ∧ N.MemberSubset q p) from
      ⟨fun h => ⟨inc p hp,inc q hq,h.2.2⟩,fun h => ⟨hp,hq,h.2.2⟩⟩).trans (hi.order p q).symm)

theorem gh_kw_prefix_family {v δ K₁ P S : N.Domain}
    (hw : N.IsOmega v) (od : N.IsOrdinal δ) (hi : Levy W v δ K₁ P S) :
    ∃ A,∀ Q,N.mem Q A ↔ ∃ α K₀ T,N.mem α δ ∧ Levy W v α K₀ Q T := by
  have zf := W
  obtain ⟨L,pow⟩ := ZF.exists_powerSet W P
  obtainₛ A,read := ⟪Q ∈ L | ∃ α ∈ δ, ∀ p, p ∈ Q ↔ p ∈ P ∧ LevyValues(v,α,p)⟫
  have char {α K₀ Q T} (lt : N.mem α δ) (low : Levy W v α K₀ Q T) (p) :
      N.mem p Q ↔ N.mem p P ∧ LevyValues v α p := by
    have oa := od.mem lt
    have inc := gh_kw_levy_inc C hw low hi oa (od.transitive α lt)
    refine ⟨fun h => ⟨inc p h,((low.conditions p).mp h).2⟩,?_⟩
    rintro ⟨pp,val⟩
    have fn := ((hi.conditions p).mp pp).1
    refine (low.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,val⟩
    intro x y xy
    obtain ⟨i,ia,n,nw,xn,yi⟩ := val x y xy
    exact ⟨(low.positions x).mpr ⟨i,ia,n,nw,xn⟩,oa.transitive i ia y yi⟩
  refine ⟨A,fun Q => (read Q).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,a,ad,defn⟩
    obtain ⟨K₀,B,T,low⟩ := levy_exists W v a
    have eq := W.1.eq_of_same_members Q B (fun p => (defn p).trans (char ad low p).symm)
    exact ⟨a,K₀,T,ad,eq.symm ▸ low⟩
  · rintro ⟨α,K₀,T,ad,low⟩
    exact ⟨(pow Q).mpr (fun p hp => ((char ad low p).mp hp).1),α,ad,char ad low⟩

#print axioms gh_kw_prefix_family
end UltimateL.Intro.RankMarker
