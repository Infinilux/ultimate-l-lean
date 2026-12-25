import UltimateL_WoodinKWAuxiliary

/-! The union is one actual generic for the ordinary finite-condition
Lévy forcing. No limit of the auxiliary filters is asserted to be
a condition, even if the height is countably cofinal. -/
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

include C
theorem gh_kw_weaken {v α K₀ Q T p q : N.Domain} (low : Levy W v α K₀ Q T)
    (hp : N.mem p Q) (sub : N.MemberSubset q p) : N.mem q Q := by
  obtain ⟨fn,val⟩ := (low.conditions p).mp hp
  refine (low.conditions q).mpr ⟨⟨pfn_subset_l I fn.1 sub,ZF.finite_subset_l I W fn.2 sub⟩,?_⟩
  rintro x y ⟨r,xy,rq⟩
  exact val x y ⟨r,xy,sub r rq⟩

theorem gh_kw_union_generic {v δ K₁ P S : N.Domain} {B O : M.Domain} {H : M.Domain → Prop}
    (hw : N.IsOmega v) (frame : GhKWPrefixOrder C e Ω v B O)
    (high : Levy W v δ K₁ P S) (height : e.map δ=Ω) (od : N.IsOrdinal δ)
    (gen : Generic_d M B O B H)
    (meets : ∀ D,Dense_set_d N P S P D → ∃ p,GhKWUnion e H p ∧ N.mem p D) :
    Generic_d N P S P (GhKWUnion e H) := by
  have inside {F} (hf : H F) : ∃ α K₀ Q T U, Levy W v α K₀ Q T ∧ N.MemberSubset Q P ∧
      Generic_d N Q T Q U ∧ ∀ p,M.mem (e.map p) F ↔ U p := by
    obtain ⟨α,K₀,Q,T,U,st,read⟩ := (frame.filters F).mp (gen.proper _ hf).1
    have ad : N.mem α δ := e.mem.mp (height.symm ▸ st.cut)
    have inc := gh_kw_levy_inc C hw st.levy high (od.mem ad) (od.transitive α ad)
    refine ⟨α,K₀,Q,T,U,st.levy,inc,st.generic,fun p => (read _).trans ⟨?_,?_⟩⟩
    · rintro ⟨q,uq,eq⟩
      exact e.inj eq ▸ uq
    · exact fun up => ⟨p,up,rfl⟩
  have proper p (gp : GhKWUnion e H p) : N.mem p P := by
    obtain ⟨F,hf,pf⟩ := gp
    obtain ⟨_,_,_,_,_,_,inc,g,read⟩ := inside hf
    exact inc p (g.proper p ((read p).mp pf)).1
  apply gh_kw_from_global W (Levy.poset W high) proper _ _ _ meets
  · obtain ⟨F,hf⟩ := gen.inhabited
    obtain ⟨_,_,_,_,_,_,_,g,read⟩ := inside hf
    obtain ⟨p,up⟩ := g.inhabited
    exact ⟨p,F,hf,(read p).mpr up⟩
  · rintro p q ⟨F,hf,pf⟩ _ pq
    obtain ⟨_,_,_,_,_,low,_,g,read⟩ := inside hf
    have up := (read p).mp pf
    have pp := (g.proper p up).1
    have sub := ((high.order p q).mp pq).2.2
    have qp := gh_kw_weaken C low pp sub
    exact ⟨F,hf,(read q).mpr (g.upward p q up qp ((low.order p q).mpr ⟨pp,qp,sub⟩))⟩
  · rintro p q ⟨F,hf,pf⟩ ⟨L,hl,ql⟩
    obtain ⟨D,hd,df,dl⟩ := gen.directed F L hf hl
    obtain ⟨_,_,_,_,_,low,inc,g,read⟩ := inside hd
    have up := (read p).mp (((frame.edge D F).mp df).2.2 _ pf)
    have uq := (read q).mp (((frame.edge D L).mp dl).2.2 _ ql)
    obtain ⟨r,ur,rp,rq⟩ := g.directed p q up uq
    have m := gh_kw_order_match C low high inc
    have rr := (g.proper r ur).1
    exact ⟨r,⟨D,hd,(read r).mpr ur⟩,(m r p rr (g.proper p up).1).mp rp,
      (m r q rr (g.proper q uq).1).mp rq⟩

#print axioms gh_kw_union_generic
end UltimateL.Intro.RankMarker
