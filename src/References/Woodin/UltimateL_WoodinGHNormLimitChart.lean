import UltimateL_WoodinGHNormLimit
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- Internally definable slices exist whether or not the full union
is presented. A choice of a chart is needed only *after* fixing b. -/
include real in
set_option maxHeartbeats 1750000 in
theorem gh_rank_comparison_union (lim : M.IsLimitOrdinal β)
    (all : ∀ b, M.mem b β → ∃ G, GhRankLabels (M:=M) w R z f g S F N b G)
    (labels : GhRankLabels (M:=M) w R z f g S F N β L)
    (union : GhUnionClosed Z w R θ β)
    (part : ∀ b, M.mem b β → ∀ G, GhRankLabels (M:=M) w R z f g S F N b G →
      GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C G z C)) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C L z C) := by
  intro p q pn qn
  obtain ⟨P,_,pl⟩ := pn.1
  obtain ⟨Q,_,ql⟩ := qn.1
  obtainₛ W,un := ⟪β ∪ R⟫
  obtainₛ E,_rel,read := ⟪b,x∈W | ∃ u v G, rd_entry0_sat_l(x,u,P) ∧ rd_entry0_sat_l(x,v,Q) ∧
    GhRankLabels(w,R,z,f,g,S,F,N,b,G) ∧ GhFlatCompare(w,R,z,f,g,C,G,z,C,u,v)⟫ using J
  have law b (bo : M.mem b β) x (xf : Fn0_d w w x) :
      Rd_entry_d b x E ↔ ∃ G, GhRankLabels (M:=M) w R z f g S F N b G ∧
      GhFlatCompare (M:=M) w R z f g C G z C (p x) (q x) := by
    refine (read _ _).trans ⟨?_,?_⟩
    · rintro ⟨_,_,u,v,G,xu,xv,bg,cmp⟩
      obtain rfl := (pl x xf u).mp xu
      obtain rfl := (ql x xf v).mp xv
      exact ⟨G,bg,cmp⟩
    · rintro ⟨G,bg,cmp⟩
      exact ⟨(un _).mpr (.inl bo),(un _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))),
        p x,q x,G,(pl x xf _).mpr rfl,(ql x xf _).mpr rfl,bg,cmp⟩
  have each b (bo : M.mem b β) : GhPointclass Z w R θ (fun x => Rd_entry_d b x E) := by
    obtain ⟨G,bg⟩ := all b bo
    apply gh_pc_congr Z (part b bo G bg pn qn)
    intro x xf
    refine Iff.trans ?_ (law b bo x xf).symm
    refine ⟨fun h => ⟨G,bg,h⟩,?_⟩
    rintro ⟨H,bh,u,v,hu,hv,r⟩
    have incl := gh_rank_label_sub (fun _ => id) bh bg
    exact ⟨u,v,gh_flat_hit_with_labels incl hu,gh_flat_hit_with_labels incl hv,r⟩
  apply gh_pc_congr Z (gh_pc_union Z real union each)
  intro x xf
  refine Iff.trans ?_ (gh_rank_comparison_at_limit Z lim all labels).symm
  exact exists_congr fun b => and_congr_right fun bo => law b bo x xf

include real ad dc th idx in
set_option maxHeartbeats 1700000 in
theorem gh_rank_chart_below_limit (lim : M.IsLimitOrdinal β)
    (level : Ja_d (M:=M) S β C)
    (ez : ∀ t, ¬ M.mem t z) (zero : Ja_d (M:=M) S z S)
    (fn : M.IsSetFunctionFromTo J F R S)
    (fib : ∀ i, M.mem i β → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (ih : ∀ a, M.mem a β → ∃ H, GhIndexedJensenChart Z w R θ f g S a H ∧ GhStageLift Z w R θ f g F H)
    (bo : M.mem B β) (short : GhUnionClosed Z w R θ B)
    (bg : GhRankLabels (M:=M) w R z f g S F N B G) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C G z C) := by
  let zk := ZF.models_kpi_l Z
  obtain ⟨a,ab,ba⟩ := lim.2.2 B bo
  have oa := lim.1.mem ab
  have za : M.mem z a := by
    rcases KP.ordinal_trichotomy_l K zero.1 oa with eq|lt|gt
    · subst a; exact (ez _ ba).elim
    · exact lt
    · exact (ez _ gt).elim
  obtain ⟨H,⟨U,ul,chart⟩,lift⟩ := ih a ab
  have uc := Relative.ja_mono_l S zk (lim.1.transitive a ab) ul level.2
  have su := Relative.ja_mono_l S zk (oa.transitive z za) zero.2 ul
  have stage i X (ib : M.mem i B) (ix : Relative.Ja_value_d S i X) :=
    Relative.ja_mem_l S zk (oa.transitive B ba i ib) ix ul
  have rc := gh_flat_closed_stage Z ⟨oa,ul⟩ ⟨B,ba⟩
  intro p q pn qn
  exact gh_rank_bounded_comparison Z real ad dc th idx ez short
    (fun i ib => fib i (lim.1.transitive B bo i ib)) chart lift stage
    (fun t x tx => su x (fn.output_mem_of_pairMember tx)) rc uc bg pn qn

#print axioms gh_rank_comparison_union
#print axioms gh_rank_chart_below_limit
end UltimateL.Intro.RankMarker
