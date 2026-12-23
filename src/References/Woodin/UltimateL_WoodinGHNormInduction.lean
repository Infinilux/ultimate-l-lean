import UltimateL_WoodinGHNormReassembly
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

/- Internal transfinite induction. The invariant keeps the specified
seed names, but not a chosen sequence of charts, so the limit argument
does not use any choice for uncountable families. -/

include real ad dc th idx in
set_option maxHeartbeats 2000000 in
theorem gh_rank_limit_advance (lim : M.IsLimitOrdinal β)
    (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (zero : Ja_d (M:=M) S z S)
    (seed : GhNativeAt Z w R θ f g S F)
    (single : ∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j)
    (names : ∀ i, M.mem i β → ∃ p, M.mem p R ∧ Rd_entry_d p i N)
    (fib : ∀ i, M.mem i β → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (union : GhUnionClosed Z w R θ β)
    (ih : ∀ a, M.mem a β → ∃ H, GhIndexedJensenChart Z w R θ f g S a H ∧ GhStageLift Z w R θ f g F H) :
    ∃ H, GhIndexedJensenChart Z w R θ f g S β H ∧ GhStageLift Z w R θ f g F H := by
  let zk := ZF.models_kpi_l Z
  have zb : M.mem z β := by
    rcases KP.ordinal_trichotomy_l K zero.1 lim.1 with rfl|lt|gt
    · obtain ⟨v,vb⟩ := lim.2.1; exact (ez _ vb).elim
    · exact lt
    · exact (ez _ gt).elim
  obtain ⟨C,top⟩ := Relative.ja_value_exists_l S zk β
  have level : Ja_d (M:=M) S β C := ⟨lim.1,top⟩
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z seed
  have fn := fn0_function_l K wc.function
  have sc := Relative.ja_mono_l S zk (lim.1.transitive z zb) zero.2 top
  have stage i X (ib : M.mem i β) (ix : Relative.Ja_value_d S i X) := Relative.ja_mem_l S zk ib ix top
  obtain ⟨L,labels⟩ := gh_rank_label_table Z w z f g N stage fn sc
  have all b (bo : M.mem b β) : ∃ G, GhRankLabels (M:=M) w R z f g S F N b G :=
    gh_rank_label_table Z w z f g N (fun i X ib => stage i X (lim.1.transitive _ bo _ ib)) fn sc
  have part b (bo : M.mem b β) G (bg : GhRankLabels (M:=M) w R z f g S F N b G) :
      GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g C G z C) := by
    intro p q pn qn
    exact gh_rank_chart_below_limit Z real ad dc th idx lim level ez zero fn fib ih bo
      (gh_flat_pad_union Z real ad dc th union (lim.1.transitive _ bo)) bg pn qn
  apply gh_rank_reassemble Z real ad dc th idx level ez zw zero zb seed single names labels
  intro p q pn qn
  exact gh_rank_comparison_union Z real lim all labels union part pn qn

include real ad dc th idx in
set_option maxHeartbeats 1850000 in
theorem gh_rank_internal_induction (ord : M.IsOrdinal β)
    (ez : ∀ t, ¬ M.mem t z) (zw : M.mem z w) (zero : Ja_d (M:=M) S z S)
    (seed : GhNativeAt Z w R θ f g S F)
    (single : ∀ p i j, Rd_entry_d p i N → Rd_entry_d p j N → i=j)
    (names : ∀ i, M.mem i β → ∃ p, M.mem p R ∧ Rd_entry_d p i N)
    (fib : ∀ i, M.mem i β → GhPointclass Z w R θ (fun p => Rd_entry_d p i N))
    (union : GhUnionClosed Z w R θ β) :
    ∃ H, GhIndexedJensenChart Z w R θ f g S β H ∧ GhStageLift Z w R θ f g F H := by
  let zk := ZF.models_kpi_l Z
  apply ord.inductionWithin (fun b => ∃ H,
    GhIndexedJensenChart Z w R θ f g S b H ∧ GhStageLift Z w R θ f g F H)
  · obtainₛ X,xx := ⟪b ∈ β | ¬ ∃ H, GhIndexedJensenChart(w,R,θ,f,g,S,b,H) ∧ GhStageLift(w,R,θ,f,g,F,H)⟫
    exact ⟨X,xx⟩
  · intro b ob le ih
    rcases Structure.IsOrdinal.classify Z.1 ob with emp|⟨c,oc,sc⟩|lim
    · have e := Z.1.eq_of_same_members b z (fun u => iff_of_false (emp u) (ez u))
      subst b
      exact ⟨F,⟨S,zero.2,seed⟩,gh_stage_lift_id Z real ad dc th idx F⟩
    · obtain ⟨H,⟨T,lo,chart⟩,fh⟩ := ih c sc.predecessor_mem
      obtain ⟨U,G,step,uc,hg⟩ := gh_fixed_jensen_succ_lift Z real ad dc th idx chart
      obtain ⟨V,hi⟩ := Relative.ja_value_exists_l S zk b
      have vu := jh_step_unique_l zk (Relative.ja_successor_l S zk oc sc lo hi) step
      exact ⟨G,⟨U,Eq.mp (congrArg (Relative.Ja_value_d S b) vu) hi,uc⟩,
        gh_stage_lift_comp Z real ad dc th idx fh hg⟩
    · have sub : M.MemberSubset b β := by
        rcases le with rfl|lt
        · exact fun _ => id
        · exact ord.transitive b lt
      exact gh_rank_limit_advance Z real ad dc th idx lim ez zw zero seed single
        (fun i ib => names _ (sub i ib)) (fun i ib => fib _ (sub i ib))
        (gh_flat_pad_union Z real ad dc th union sub) ih

#print axioms gh_rank_limit_advance
#print axioms gh_rank_internal_induction
end UltimateL.Intro.RankMarker
