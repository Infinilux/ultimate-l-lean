import UltimateL_WoodinSTNarrowFront

/-! Canonical lower supports. A size estimate may use an arbitrary
existential name table. It is *not* used to select a family of subcodes:
the least downward closure and its ordinal order type are unique.
No regularity or cofinality hypothesis on δ is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w δ κ ν T G h γ U Y Y' r s ρ σ : M.Domain}

set_predicate GhSTClosed / ghSTClosed_m (T G h γ Y) in M :=
  ⟪Y ⊆ T ∧ (∀ i ∈ γ, ∀ a, rd_entry0_sat_l(i,a,h) → a ∈ Y) ∧
    ∀ a ∈ Y, ∀ b ∈ T, rd_entry0_sat_l(b,a,G) → b ∈ Y⟫

set_predicate GhSTSupport / ghSTSupport_m (T G h γ Y) in M :=
  ⟪GhSTClosed(T,G,h,γ,Y) ∧ ∀ D, GhSTClosed(T,G,h,γ,D) → Y ⊆ D⟫

set_predicate GhSTSupportRank / ghSTSupportRank_m (T G h γ Y ρ r) in M using Z.1, J :=
  ⟪GhSTSupport(T,G,h,γ,Y) ∧ Or_subset_rank_d(Y,ρ,r)⟫

include Z in
theorem gh_st_support_exists (T G h γ : M.Domain)
    (bound : ∀ i, M.mem i γ → ∀ a, Rd_entry_d i a h → M.mem a T) :
    ∃ Y, GhSTSupport (M:=M) T G h γ Y := by
  obtainₛ Y,cut := ⟪b ∈ T | ∀ D, GhSTClosed(T,G,h,γ,D) → b ∈ D⟫
  refine ⟨Y,⟨fun b by' => ((cut b).mp by').1,?_,?_⟩,fun D cl b by' => ((cut b).mp by').2 D cl⟩
  · intro i ig a ia
    exact (cut a).mpr ⟨bound i ig a ia,fun _ cl => cl.2.1 i ig a ia⟩
  · intro a ay b bt ba
    exact (cut b).mpr ⟨bt,fun D cl => cl.2.2 a (((cut a).mp ay).2 D cl) b bt ba⟩

theorem gh_st_support_unique (od : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (p : GhSTSupportRank Z T G h γ Y ρ r) (q : GhSTSupportRank Z T G h γ Y' σ s) :
    Y=Y' ∧ ρ=σ ∧ r=s := by
  obtain ⟨⟨cl,min⟩,rk⟩ := p
  obtain ⟨⟨cl',min'⟩,sk⟩ := q
  obtain rfl := Z.1.eq_of_same_members Y Y' (fun b => ⟨min _ cl' b,min' _ cl b⟩)
  have same b : M.mem b Y ↔ M.mem b Y ∧ M.mem b δ :=
    ⟨fun by' => ⟨by',sub b (cl.1 b by')⟩,And.left⟩
  have eq : r=s := by
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K rk.2.1.1.1) (fn0_of_function_l K sk.2.1.1.1)
    intro b by'
    obtain ⟨i,_,bi⟩ := rk.2.1.1.1.2.2 b by'
    obtain ⟨j,_,bj⟩ := sk.2.1.1.1.2.2 b by'
    obtain rfl := or_subset_rank_restrict_l J Z od same rk sk bi bj
    exact ⟨i,bi,bj⟩
  subst s
  refine ⟨rfl,Z.1.eq_of_same_members ρ σ ?_,rfl⟩
  intro i
  constructor
  · intro ir
    obtain ⟨_,_,bi⟩ := rk.2.1.2 i ir
    exact sk.2.1.1.1.output_mem_of_pairMember bi
  intro is'
  obtain ⟨_,_,bi⟩ := sk.2.1.2 i is'
  exact rk.2.1.1.1.output_mem_of_pairMember bi

set_option maxHeartbeats 1600000 in
theorem gh_st_support_size (od : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w ν) (size : M.CardinalLessOrEqual J κ ν)
    (gc : M.MemberSubset γ κ) (ne : ∃ i, M.mem i γ) (nu : GhNarrow Z T G κ U)
    (single : ∀ i a b, Rd_entry_d i a h → Rd_entry_d i b h → a=b)
    (total : ∀ i, M.mem i γ → ∃ a, Rd_entry_d i a h)
    (inside : ∀ i, M.mem i γ → ∀ a, Rd_entry_d i a h → M.mem a U)
    (sup : GhSTSupport (M:=M) T G h γ Y) :
    M.CardinalLessOrEqual J Y ν := by
  classical
  obtain ⟨z,zg⟩ := ne
  obtain ⟨d,zd⟩ := total z zg
  have du := inside z zg d zd
  obtainₛ (point) l,fl,law := ⟪i ∈ κ ↦ a ∈ T |
    (i ∈ γ ∧ rd_entry0_sat_l(i,a,h)) ∨ (i ∉ γ ∧ a=d)⟫ using J
  case value =>
    intro i _
    by_cases ig : M.mem i γ
    · obtain ⟨a,ia⟩ := total i ig
      refine ⟨a,nu.1 a (inside i ig a ia),.inl ⟨ig,ia⟩,?_⟩
      exact fun b p => p.elim (fun ib => single i a b ia ib.2) (fun f => (f.1 ig).elim)
    exact ⟨d,nu.1 d du,.inr ⟨ig,rfl⟩,fun _ p => p.elim (fun f => (ig f.1).elim) (fun f => f.2.symm)⟩
  have inl i a (ia : Rd_entry_d i a l) : M.mem a U :=
    ((law i a).mp ia).2.elim (fun p => inside i p.1 a p.2) (fun p => p.2.symm ▸ du)
  obtain ⟨D,q,iq,dom,det,root,down⟩ := gh_infinitary_names Z od sub nu hw inf size fl inl
  obtainₛ A,cut := ⟪a ∈ T | ∃ u, rd_entry0_sat_l(u,a,D)⟫
  have cl : GhSTClosed (M:=M) T G h γ A := by
    refine ⟨fun a aa => ((cut a).mp aa).1,?_,?_⟩
    · intro i ig a ia
      obtain ⟨u,_,iu⟩ := iq.1.2.2 i (gc i ig)
      have il := (law i a).mpr ⟨gc i ig,.inl ⟨ig,ia⟩⟩
      exact (cut a).mpr ⟨nu.1 a (inside i ig a ia),u,root i u a iu il⟩
    intro a aa b bt ba
    obtain ⟨_,u,ua⟩ := (cut a).mp aa
    exact (cut b).mpr ⟨bt,down u a ua b bt ba⟩
  obtainₛ L,un := ⟪Y ∪ ν⟫
  obtainₛ P,_rel,read := ⟪a,u ∈ L | rd_entry0_sat_l(u,a,D)⟫ using J
  have number a (ay : M.mem a Y) : ∃ u, M.mem u ν ∧ Rd_entry_d a u P := by
    obtain ⟨_,u,ua⟩ := (cut a).mp (sup.2 _ cl a ay)
    have un' := (dom u a ua).1
    exact ⟨u,un',(read a u).mpr ⟨(un a).mpr (.inl ay),(un u).mpr (.inr un'),ua⟩⟩
  obtain ⟨p,ip⟩ := size
  obtain ⟨u,un',_⟩ := ip.1.2.2 z (gc z zg)
  obtain ⟨f,ff,pick⟩ := gh_play_choice Z inf.1.1 ⟨u,un'⟩ Y number
  refine ⟨f,fn0_function_l K ff,?_⟩
  intro a b i ai bi
  exact det i a b ((read a i).mp (pick a (ff.bound_l ai).1 i ai)).2.2
    ((read b i).mp (pick b (ff.bound_l bi).1 i bi)).2.2

theorem gh_st_support_rank_below (card : M.IsCardinal J δ) (sub : M.MemberSubset T δ)
    (nd : M.mem ν δ) (size : M.CardinalLessOrEqual J Y ν)
    (sup : GhSTSupport (M:=M) T G h γ Y) :
    ∃ ρ r, M.mem ρ δ ∧ GhSTSupportRank Z T G h γ Y ρ r := by
  have small : M.MemberSubset Y δ := fun a ay => sub a (sup.1.1 a ay)
  obtain ⟨ρ,r,rk⟩ := or_subset_rank_l J Z card.1 small
  obtain ⟨f,fi⟩ := size
  obtain ⟨g,gb⟩ := ZF.exists_inverseBijection Z J rk.2.1
  have bound := ZF.exists_compositionInjection Z J gb.1 fi
  have le := (or_subset_rank_below_l J Z card.1 small rk).2
  refine ⟨ρ,r,?_,sup,rk⟩
  rcases KP.ordinal_trichotomy_l K rk.1 card.1 with rfl|lt|gt
  · exact (ZF.cardinal_not_le_member_l J Z card nd bound).elim
  · exact lt
  exact (KP.mem_irrefl_d K δ (le _ gt)).elim

#print axioms gh_st_support_exists
#print axioms gh_st_support_unique
#print axioms gh_st_support_size
#print axioms gh_st_support_rank_below
end UltimateL.Intro.RankMarker
