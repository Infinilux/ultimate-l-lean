import UltimateL_TdRejectionSupport

/-! A finite word records the real in its left coordinate and a coherent
sequence of points in its right coordinate. For each position the point
is constrained by the support chosen for the preceding real prefix. -/
namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary

universe u
variable {M : Structure.{u}}

set_predicate SupportedLeft / supportedLeft_m (q k x) in M :=
  ⟪∃ p a, rd_entry0_sat_l(k,p,q) ∧ kpair0_sat_l(p,x,a)⟫

set_predicate SupportedRight / supportedRight_m (q k a) in M :=
  ⟪∃ p x, rd_entry0_sat_l(k,p,q) ∧ kpair0_sat_l(p,x,a)⟫

set_predicate SupportedWord / supportedWord_m (w labels supports p q) in M :=
  ⟪(∀ k j a b, KP.succ0_sat_l(k,j) → SupportedRight(q,k,a) →
      SupportedRight(q,j,b) → rd_entry0_sat_l(b,a,p)) ∧
    (∀ k n s a L, SupportedRight(q,k,a) → rd_entry0_sat_l(n,s,labels) →
      fn0_sat_l(k,w,s) → (∀ i x, rd_entry0_sat_l(i,x,s) → SupportedLeft(q,i,x)) →
      rd_entry0_sat_l(n,L,supports) → a ∈ L)⟫

theorem SupportedWord.subset {w labels supports p q t : M.Domain}
    (good : SupportedWord (M := M) w labels supports p q) (sub : M.MemberSubset t q) :
    SupportedWord (M := M) w labels supports p t := by
  have lift {k r} (edge : Rd_entry_d (M := M) k r t) : Rd_entry_d (M := M) k r q := by
    obtain ⟨z, hp, hz⟩ := edge
    exact ⟨z,hp,sub z hz⟩
  have right {k a} (h : SupportedRight (M := M) t k a) : SupportedRight (M := M) q k a := by
    obtain ⟨p,x,hp,ha⟩ := h
    exact ⟨p,x,lift hp,ha⟩
  refine ⟨fun k j a b sj ka jb => good.1 k j a b sj (right ka) (right jb), ?_⟩
  intro k n s a L ka ns fs onPrefix nl
  refine good.2 k n s a L (right ka) ns fs ?_ nl
  intro i x ix
  obtain ⟨p,a,ip,pa⟩ := onPrefix i x ix
  exact ⟨p,a,lift ip,pa⟩

theorem exists_supported_tree (Z : M.Models ZF) (w labels supports p F : M.Domain) :
    ∃ T, Tree_d F T ∧
      ∀ q, M.mem q T ↔ M.mem q F ∧ SupportedWord (M := M) w labels supports p q := by
  obtainₛ T, nodes := ⟪q ∈ F | SupportedWord(w,labels,supports,p,q)⟫
  refine ⟨T, ⟨fun q h => ((nodes q).mp h).1, ?_⟩, nodes⟩
  intro q hq t ht sub
  exact (nodes t).mpr ⟨ht, ((nodes q).mp hq).2.subset sub⟩

#print axioms exists_supported_tree
end UltimateL.Sealing.Measure
