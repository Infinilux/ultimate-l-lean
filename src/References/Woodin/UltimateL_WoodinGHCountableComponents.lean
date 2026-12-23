import UltimateL_WoodinGHCountableBounds

/-! By dependent choice select one presentation on a single bounded alphabet for each test applied to the tail. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (idx : Fseq_space_d J w w I) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (family : ∀ i, M.mem i w → ∀ E, GhIndexCell (M := M) R W i E → GhPresented Z w R θ E)

set_predicate GhTailComponent / ghTailComponent_m (w I W P i A) in M :=
  ⟪GhPresentation(w,P,I,A) ∧ ∀ y, Fn0_d(w,w,y) →
    (GhAccept(w,P,A,y) ↔ ∃ x, Fn0_d(w,w,x) ∧ GhTailPair(x,y) ∧ rd_entry0_sat_l(i,x,W))⟫

include real ad dc th idx family in
set_option maxHeartbeats 1800000 in
theorem gh_component_alphabets :
    ∃ P, M.mem P θ ∧ ∀ i, M.mem i w → ∃ A, GhTailComponent (M := M) w I W P i A := by
  obtainₛ S,un := ⟪w ∪ θ⟫
  obtainₛ B,_rel,get := ⟪i,p ∈ S | ∃ A, GhTailComponent(w,I,W,p,i,A)⟫ using J
  obtain ⟨_,_,_,_,g⟩ := gh_tail_graphs Z real.1 idx
  have read y x (yf : Fn0_d w w y) (xf : Fn0_d w w x) := (gh_tail_guards Z real.1 idx g xf yf).2
  have req i (iw : M.mem i w) : ∃ b, M.mem b θ ∧
      ∀ p, M.mem p θ → M.MemberSubset b p → Rd_entry_d i p B := by
    have test := gh_pc_project Z real ad dc th read (gh_pc_index_level Z real family iw)
    obtain ⟨b,bt,all⟩ := gh_pc_above Z real ad dc th idx (gh_pc_not Z real ad dc th test)
    refine ⟨b,bt,?_⟩
    intro p pt bp
    obtain ⟨A,pres,neg⟩ := all p pt bp
    exact (get _ _).mpr ⟨(un _).mpr (.inl iw),(un _).mpr (.inr pt),
      A,pres,fun y yf => (neg y yf).trans Classical.not_not⟩
  obtain ⟨P,pt,h⟩ := gh_countable_bound Z real dc th req
  exact ⟨P,pt,fun i iw => ((get i P).mp (h i iw)).2.2⟩

include real ad dc th idx family in
theorem gh_countable_components :
    ∃ P C F, M.mem P θ ∧ Fn0_d w C F ∧
      ∀ i A, Rd_entry_d i A F → GhTailComponent (M := M) w I W P i A := by
  obtain ⟨P,pt,all⟩ := gh_component_alphabets Z real ad dc th idx family
  let φ : BinarySchema 4 := ⟨closedₛ ghTailComponent_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,I,W,P].get i,fun _ => w⟩
  have sat i A : φ.denote ρ i A ↔ GhTailComponent (M := M) w I W P i A := by
    simp only [φ,schema_read,ghTailComponent_sat_l Z.1]
    rfl
  obtain ⟨C,F,fn,law⟩ := gh_countable_collect Z real.1 dc φ ρ (by
    intro i iw
    obtain ⟨A,a⟩ := all i iw
    exact ⟨A,(sat i A).mpr a⟩)
  exact ⟨P,C,F,pt,fn,fun i A ia => (sat i A).mp (law i A ia)⟩

#print axioms gh_component_alphabets
#print axioms gh_countable_components
end UltimateL.Intro.RankMarker
