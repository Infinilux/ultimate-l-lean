import UltimateL_WoodinGHJumpLength
import UltimateL_WoodinGHActualUnionRoot

/-! The seed of the actual solution, not merely a replacement seed,
is presented under decomposition at the first exit. In fact every
real set in the very same selected Jensen level is presented. There
is no hypothesis of tree representability or inaccessible κ here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2200000 in
theorem gh_exit_universal_rows {w R θ κ A B S T I : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (br : M.MemberSubset B R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (miss : ¬ GhPresented Z w R θ B)
    (bt : M.mem B T) :
    ∃ f g U V, Kc_index_d J w f g ∧ M.mem R T ∧ M.mem U T ∧ M.mem V T ∧
      ∀ W E, (∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A) →
        GhIndexUnion (M:=M) R W κ E →
        ∃ s, M.mem s R ∧ ∀ x, M.mem x E ↔ M.mem x R ∧ GhReadyRead w R f g U V s x := by
  have semi := unary_wadge_semilinearity_of_ad Z real ad
  obtain ⟨card,_,norm,_,_⟩ := gh_exit_package Z real ad dc th ko earlier fail
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨ι,inj⟩ := card.2
  obtain ⟨a,ak,_⟩ := inj.1.2.2 z zw
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z R
  obtain ⟨α,H,rw⟩ := ranked_wadge_of_internal_minima Z real semi pow
    (gh_wadge_minimal_of_degree_minimum Z real finite pow mn)
  obtain ⟨χ,_,hb⟩ := rw.2.2.1.2.1 B ((pow B).mpr br)
  have kd := gh_jump_length Z real ad dc th finite ko earlier norm rw hb miss
  obtain ⟨U,C,ut,ct,tab⟩ := gh_ready_real_table Z real seed tr st ready bt
  obtain ⟨η,F,ord,ce,ff,fo,cmp⟩ := gh_ready_real_rank Z rw hb tab
  have ke : M.MemberSubset κ η := fun i ik => ord.transitive _ ce i (kd i ik)
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨G,gf,go,get⟩ := gh_ready_pair_norm Z real idx ff fo
  have rt : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  obtain ⟨L,lt,cmp'⟩ := gh_ready_pair_comparison Z real idx lim seed.transitive lev rt ct cmp get
  obtain ⟨V,vt,cover⟩ := gh_ready_program_cover Z real ad seed tr st ready ord gf go lt cmp'
  refine ⟨f,g,U,V,idx,rt,ut,vt,?_⟩
  intro W E parts union
  have codes j (jk : M.mem j κ) : ∃ b, M.mem b R ∧
      ∀ x, M.mem x R → (Rd_entry_d b x U ↔ Rd_entry_d j x W) := by
    obtainₛ D,d := ⟪x ∈ R | rd_entry0_sat_l(j,x,W)⟫
    have dr : M.MemberSubset D R := fun x h => ((d x).mp h).1
    have pre := parts j jk D d
    have less := gh_wadge_strict_of_not_reverse Z real finite semi dr br
      (fun red => miss (gh_presented_down Z real ad dc th finite pre red))
    obtain ⟨b,brr,h⟩ := tab.1 D dr (.inl less)
    exact ⟨b,brr,fun x xr => (h x xr).trans ((d x).trans (and_iff_right xr))⟩
  exact gh_ready_union_program Z real idx ke ⟨a,ak⟩ ff fo get cover codes union

set_option maxHeartbeats 2200000 in
theorem gh_jump_union_inside {w R θ κ A B S T W E I : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (br : M.MemberSubset B R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (miss : ¬ GhPresented Z w R θ B)
    (bt : M.mem B T)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E) :
    M.mem E T := by
  obtain ⟨_,_,_,_,idx,rt,ut,vt,rows⟩ :=
    gh_exit_universal_rows Z real ad dc th finite mn ko earlier fail br seed tr st ready miss bt
  obtain ⟨s,sr,read⟩ := rows W E parts union
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  exact gh_ready_union_separation Z real idx lim seed.transitive lev rt ut vt sr read

variable {w R θ κ I W E f g x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))

include real ad dc th finite mn ko earlier fail parts union idx xr yes in
set_option maxHeartbeats 1800000 in
theorem gh_jump_actual_level :
    ∃ B S T, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      GhNativeRootDecoder (M:=M) T x φ ∧
      ∀ D, M.MemberSubset D R → M.mem D T → GhPresented Z w R θ D := by
  have er : M.MemberSubset E R := fun u h => ((union u).mp h).1
  obtain ⟨P,T,F,B,S,wf,rd,edge,anchors,br,seed,⟨st,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er φ cl).mp yes
  have small D (dr : M.MemberSubset D R) (dt : M.mem D T) : GhPresented Z w R θ D := by
    apply Classical.byContradiction
    intro miss
    exact gh_ready_literal_diagonal Z real idx wf rd edge anchors seed st ready
      (gh_jump_union_inside Z real ad dc th finite mn ko earlier fail dr seed wf.transitive
        st ready miss dt parts union)
  have bt : M.mem B T := by
    obtain ⟨p,hp,tc⟩ := seed
    exact wf.transitive S st B (tc.1 p tc.2.1 B ((hp B).mpr (.inl rfl)))
  exact ⟨B,S,T,br,small B br bt,seed,wf.transitive,⟨st,ready⟩,root,small⟩

include real ad dc th finite mn ko earlier fail parts union idx xr yes in
theorem gh_jump_named_root :
    ∃ B S, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      GhNamedOriginalRoot Z R θ S x φ := by
  obtain ⟨B,S,T,br,bp,seed,tr,ready,root,_⟩ :=
    gh_jump_actual_level Z real ad dc th finite mn ko earlier fail parts union idx xr φ cl yes
  exact ⟨B,S,br,bp,seed,(gh_named_root_iff_named_generator Z real th seed xr φ cl).mpr
    ⟨B,S,T,seed.contains_left Z,br,seed,tr,ready,root⟩⟩

#print axioms gh_exit_universal_rows
#print axioms gh_jump_union_inside
#print axioms gh_jump_actual_level
#print axioms gh_jump_named_root
end UltimateL.Intro.RankMarker
