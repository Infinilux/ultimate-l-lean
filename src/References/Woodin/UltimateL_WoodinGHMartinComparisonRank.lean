import UltimateL_WoodinGHMartinComparison
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Rank the actual comparison prewellorder by strict predecessor
sets. No choice of representatives and no external well-foundedness
enter the ordinal rank used by a single Moschovakis comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate GhMSPred / ghMSPred_m (X D A P) in M :=
  ⟪∀ B, B ∈ P ↔ B ∈ X ∧ rd_entry0_sat_l(B,A,D)⟫

set_option maxHeartbeats 2100000 in
theorem gh_ms_ordinal_of_preorder {X N D : M.Domain}
    (strict : ∀ A B, Rd_entry_d A B D ↔ Rd_entry_d A B N ∧ ¬ Rd_entry_d B A N)
    (trans : ∀ A B C, Rd_entry_d A B N → Rd_entry_d B C N → Rd_entry_d A C N)
    (total : ∀ A B, M.mem A X → M.mem B X → Rd_entry_d A B N ∨ Rd_entry_d B A N)
    (wf : Wf_rel_d X D) :
    ∃ α F, M.IsOrdinal α ∧ M.IsSetFunctionFromTo I F X α ∧ M.IsSetSurjectiveOnto I F X α ∧
      ∀ A B a b, Rd_entry_d A a F → Rd_entry_d B b F →
        (Rd_entry_d A B N ↔ a = b ∨ M.mem a b) := by
  have ltTrans {A B C} (ab : Rd_entry_d A B D) (bc : Rd_entry_d B C D) : Rd_entry_d A C D :=
    (strict A C).mpr ⟨trans A B C ((strict A B).mp ab).1 ((strict B C).mp bc).1,
      fun ca => ((strict A B).mp ab).2 (trans B C A ((strict B C).mp bc).1 ca)⟩
  have ltTie {A B C} (ab : Rd_entry_d A B N) (ca : Rd_entry_d C A D) : Rd_entry_d C B D :=
    (strict C B).mpr ⟨trans C A B ((strict C A).mp ca).1 ab,
      fun bc => ((strict C A).mp ca).2 (trans A B C ab bc)⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z X
  obtainₛ G,gf,read := ⟪A ∈ X ↦ V ∈ P | V ∈ P ∧ GhMSPred(X,D,A,V)⟫ using I
  case total =>
    intro A _
    obtainₛ V,v := ⟪B ∈ X | rd_entry0_sat_l(B,A,D)⟫
    exact ⟨V,(pow V).mpr (fun B bv => ((v B).mp bv).1),v⟩
  case unique =>
    rintro A _ V W ⟨_,v⟩ ⟨_,w⟩
    exact Z.1.eq_of_same_members V W (fun B => (v B).trans (w B).symm)
  obtain ⟨Q,ran⟩ := ZF.exists_range_of_setFunction Z I gf.1 gf.2.1
  have reps V (vQ : M.mem V Q) : ∃ A, M.mem A X ∧ Rd_entry_d A V G := by
    obtain ⟨A,aV⟩ := (ran V).mp vQ
    exact ⟨A,gf.input_mem_of_pairMember aV,aV⟩
  have pred {A V} (aV : Rd_entry_d A V G) : GhMSPred (M := M) X D A V := ((read A V).mp aV).2.2
  obtainₛ L,lr,l := ⟪V,W ∈ Q | V ⊆ W ∧ ¬ W ⊆ V⟫ using I
  have forward {A B V W} (aV : Rd_entry_d A V G) (bW : Rd_entry_d B W G) (ab : Rd_entry_d A B D) :
      Rd_entry_d V W L := by
    refine (l V W).mpr ⟨(ran V).mpr ⟨A,aV⟩,(ran W).mpr ⟨B,bW⟩,?_,?_⟩
    · intro C cv
      obtain ⟨cx,ca⟩ := (pred aV C).mp cv
      exact (pred bW C).mpr ⟨cx,ltTrans ca ab⟩
    · intro wv
      have aa := ((pred aV A).mp (wv A ((pred bW A).mpr ⟨gf.input_mem_of_pairMember aV,ab⟩))).2
      exact ((strict A A).mp aa).2 ((strict A A).mp aa).1
  have ties {A B V W} (aV : Rd_entry_d A V G) (bW : Rd_entry_d B W G)
      (ab : Rd_entry_d A B N) (ba : Rd_entry_d B A N) : M.SameMembers V W := by
    intro C
    exact (pred aV C).trans ((and_congr_right fun _ => ⟨ltTie ab,ltTie ba⟩).trans (pred bW C).symm)
  have compare {A B V W} (aV : Rd_entry_d A V G) (bW : Rd_entry_d B W G) :
      Rd_entry_d A B D ∨ Rd_entry_d B A D ∨ M.SameMembers V W := by
    by_cases ab : Rd_entry_d A B N
    · by_cases ba : Rd_entry_d B A N
      · exact .inr (.inr (ties aV bW ab ba))
      · exact .inl ((strict A B).mpr ⟨ab,ba⟩)
    · have ba := (total A B (gf.input_mem_of_pairMember aV) (gf.input_mem_of_pairMember bW)).resolve_left ab
      exact .inr (.inl ((strict B A).mpr ⟨ba,ab⟩))
  have backward {A B V W} (aV : Rd_entry_d A V G) (bW : Rd_entry_d B W G) (vw : Rd_entry_d V W L) :
      Rd_entry_d A B D := by
    rcases compare aV bW with ab|ba|tie
    · exact ab
    · exact (((l W V).mp (forward bW aV ba)).2.2.2 ((l V W).mp vw).2.2.1).elim
    · exact (((l V W).mp vw).2.2.2 (fun C h => (tie C).mpr h)).elim
  have wo : M.IsSetCodedWellOrder I L Q := by
    refine ⟨⟨lr.1,⟨?_,?_⟩,?_⟩,?_⟩
    · intro V _ vv
      exact ((l V V).mp vv).2.2.2 (fun _ h => h)
    · intro V vQ W wQ Y yQ vw wy
      obtain ⟨A,_,aV⟩ := reps V vQ
      obtain ⟨B,_,bW⟩ := reps W wQ
      obtain ⟨C,_,cY⟩ := reps Y yQ
      exact forward aV cY (ltTrans (backward aV bW vw) (backward bW cY wy))
    · intro V vQ W wQ
      obtain ⟨A,_,aV⟩ := reps V vQ
      obtain ⟨B,_,bW⟩ := reps W wQ
      rcases compare aV bW with ab|ba|tie
      · exact .inr (.inl (forward aV bW ab))
      · exact .inr (.inr (forward bW aV ba))
      · exact .inl tie
    · rintro S sub ⟨V,vs⟩
      obtainₛ U,u := ⟪A ∈ X | ∃ W ∈ S, rd_entry0_sat_l(A,W,G)⟫
      obtain ⟨A,ax,aV⟩ := reps V (sub V vs)
      obtain ⟨B,bu,min⟩ := wf U (fun C cu => ((u C).mp cu).1) ⟨A,(u A).mpr ⟨ax,V,vs,aV⟩⟩
      obtain ⟨_,W,ws,bW⟩ := (u B).mp bu
      refine ⟨W,ws,fun Y ys => ?_⟩
      obtain ⟨C,cx,cY⟩ := reps Y (sub Y ys)
      rcases compare bW cY with bc|cb|same
      · exact .inr (forward bW cY bc)
      · exact (min C ((u C).mpr ⟨cx,Y,ys,cY⟩) cb).elim
      · exact .inl same
  obtain ⟨α,typ,_⟩ := ZF.wellOrderType_existsUnique Z I wo
  have oα := typ.isOrdinal Z I wo
  obtain ⟨j,jc,jr⟩ := typ
  have jf : M.IsSetFunctionFromTo I j Q α := by
    refine ⟨jc.1,jc.2.1,?_⟩
    intro V vQ
    obtain ⟨a,va⟩ := (jc.2.1 V).mp vQ
    exact ⟨a,(jr a).mpr ⟨V,va⟩,va⟩
  have gQ : M.IsSetFunctionFromTo I G X Q := by
    refine ⟨gf.1,gf.2.1,?_⟩
    intro A ax
    obtain ⟨V,_,aV⟩ := gf.2.2 A ax
    exact ⟨V,(ran V).mpr ⟨A,aV⟩,aV⟩
  obtainₛ H,hf,h := ⟪j ∘ G⟫ via gQ,jf
  refine ⟨α,H,oα,hf,?_ ,?_⟩
  · intro a ha
    obtain ⟨V,va⟩ := (jr a).mp ha
    obtain ⟨A,ax,aV⟩ := reps V (jf.input_mem_of_pairMember va)
    exact ⟨A,ax,(h A a).mpr ⟨ax,V,aV,va⟩⟩
  · intro A B a b Ha Hb
    obtain ⟨ax,V,aV,va⟩ := (h A a).mp Ha
    obtain ⟨bx,W,bW,wb⟩ := (h B b).mp Hb
    have strictRank : Rd_entry_d A B D ↔ M.mem a b :=
      (Iff.intro (forward aV bW) (backward aV bW)).trans (jc.relation_iff_mem Z I wo va wb)
    have reverseRank : Rd_entry_d B A D ↔ M.mem b a :=
      (Iff.intro (forward bW aV) (backward bW aV)).trans (jc.relation_iff_mem Z I wo wb va)
    constructor
    · intro ab
      by_cases ba : Rd_entry_d B A N
      · obtain rfl := Z.1.eq_of_same_members V W (ties aV bW ab ba)
        exact .inl (jf.1.2 _ _ _ va wb)
      · exact .inr (strictRank.mp ((strict A B).mpr ⟨ab,ba⟩))
    · intro le
      rcases le with eq|lt
      · apply Classical.byContradiction
        intro no
        have ba := (total A B ax bx).resolve_left no
        exact KP.mem_irrefl_d K b (eq ▸ reverseRank.mp ((strict B A).mpr ⟨ba,no⟩))
      · exact ((strict A B).mp (strictRank.mpr lt)).1

theorem gh_ms_comparison_rank {w R δ X : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (ord : M.IsOrdinal δ)
    (func : ∀ A, M.mem A X → M.IsSetFunctionFromTo I A R δ) :
    ∃ α F, M.IsOrdinal α ∧ M.IsSetFunctionFromTo I F X α ∧ M.IsSetSurjectiveOnto I F X α ∧
      ∀ A B a b, Rd_entry_d A a F → Rd_entry_d B b F →
        (GhMSCompare Z w R A B ↔ a = b ∨ M.mem a b) := by
  obtain ⟨N,D,_,_,read,strict,_,trans,total,wf⟩ := gh_ms_comparison_order Z real ad dc ord func
  obtain ⟨α,F,ordα,ff,onto,rank⟩ := gh_ms_ordinal_of_preorder Z strict trans total wf
  refine ⟨α,F,ordα,ff,onto,fun A B a b Ha Hb => ?_⟩
  exact ((read A B).trans ((and_iff_right (ff.input_mem_of_pairMember Ha)).trans
    (and_iff_right (ff.input_mem_of_pairMember Hb)))).symm.trans (rank A B a b Ha Hb)

#print axioms gh_ms_ordinal_of_preorder
#print axioms gh_ms_comparison_rank
end UltimateL.Intro.RankMarker
