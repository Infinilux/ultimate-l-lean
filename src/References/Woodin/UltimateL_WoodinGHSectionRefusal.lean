import UltimateL_WoodinGHSectionRankStages

/-! An internal branch cannot traverse a labelled section. Conversely a failed projection has labels below the actual surjective section rank. -/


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
variable {δ ν ρ : M.Domain}
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (tree : Tree_d (M := M) H T)
variable {α β γ q p e : M.Domain}
    (hw : M.IsOmega w)
    (size : M.CardinalLessOrEqual J T ν) (ord : M.IsOrdinal ν)
    (all : ∀ δ, M.IsOrdinal δ → GhUnionClosed Z w R θ δ)

include hw space in
theorem gh_branch_longer (fq : M.IsSetFunctionFromTo J q w Q) (sh : M.mem s H)
    (sq : M.MemberSubset s q) :
    ∃ t, M.mem t H ∧ M.MemberSubset t q ∧ M.MemberSubset s t ∧ s ≠ t := by
  obtain ⟨n,nw,sf⟩ := (space s).mp sh
  obtain ⟨m,succ,mw⟩ := hw.1.2 n nw
  obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z hw fq mw
  have sub := ds_prefix_mono_l J sf tf.1 ((ds_restrict_iff_l J sf fq.1).mpr sq) cut
    (fun j jn => (succ j).mpr (.inl jn))
  refine ⟨t,(space _).mpr ⟨m,mw,tf⟩,(ds_restrict_iff_l J tf fq.1).mp cut,sub,?_⟩
  intro eq
  subst t
  obtain rfl := sf.2.1.eq Z.1 tf.2.1
  exact KP.mem_irrefl_d K _ succ.predecessor_mem

include hw space tree in
set_option maxHeartbeats 1900000 in
theorem gh_labelled_refusal (oa : M.IsOrdinal α) (xf : Fn0_d w w x)
    (label : GhSectionBounded (M := M) w Q T x α) : ¬ Tp_projection_d J w w Q H T x := by
  rintro ⟨q,proj⟩
  obtain ⟨C,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T x
  have br := (sec.branch_l Z hw space proj.1 xf).mpr ((mh_branch_iff_l Z hw space).mpr proj)
  obtainₛ D,get := ⟪i ∈ α | ∃ s ∈ C, s ⊆ q ∧ GhLabelledNode(w,Q,T,x,s,i)⟫
  have ne : ∃ i, M.mem i D := by
    obtain ⟨z,empty,zw⟩ := hw.1.1
    have zq : M.MemberSubset z q := fun i hi => (empty i hi).elim
    have zc := br z ((space z).mpr ⟨z,zw,fn0_function_l K (gh_empty_word empty Q)⟩) zq
    have zt := sec.1 z zc
    obtain ⟨i,ia,h⟩ := label z zt ((sec.2 z zt).mp zc)
    exact ⟨i,(get _).mpr ⟨ia,z,zc,zq,h⟩⟩
  obtain ⟨i,id',first⟩ := KP.mem_minimal_exists_d K ne
  obtain ⟨ia,s,sc,sq,h⟩ := (get i).mp id'
  obtain ⟨t,th,tq,st,diff⟩ := gh_branch_longer Z space hw proj.1 (tree.1 s (sec.1 s sc)) sq
  have tc := br t th tq
  have tt := sec.1 t tc
  obtain ⟨j,ji,k⟩ := gh_labelled_lower h tt ⟨st,diff,(sec.2 t tt).mp tc⟩
  exact first j ((get _).mpr ⟨oa.transitive i ia j ji,t,tc,tq,k⟩) ji

include dc hw space tree in
theorem gh_section_rank_onto (xf : Fn0_d w w x) (no : ¬ Tp_projection_d J w w Q H T x) :
    ∃ C α f, Mh_section_d w Q T x C ∧ Cg_rank_d w Q C α f ∧ M.IsSetSurjectiveOnto J f C α := by
  obtain ⟨L,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T x
  obtain ⟨β,g,rank,onto⟩ := tree_rank_onto_l Z hw dc space (sec.tree_l Z space tree)
    (fun q fq br => no ⟨q,(mh_branch_iff_l Z hw space).mp ((sec.branch_l Z hw space fq xf).mp br)⟩)
  exact ⟨L,β,g,sec,rank,onto⟩

theorem gh_labels_of_rank (sec : Mh_section_d w Q T x C) (rank : Cg_rank_d w Q C β f)
    (le : M.MemberSubset β α) : GhSectionBounded (M := M) w Q T x α := by
  intro s st fits
  obtain ⟨i,ib,h⟩ := rank.function.2.1 s ((sec.2 s st).mpr fits)
  refine ⟨i,le i ib,f,h,?_⟩
  rintro a b ab t tt ⟨sub,ne,m⟩
  obtain ⟨j,_,tj⟩ := rank.function.2.1 t ((sec.2 t tt).mpr m)
  exact ⟨j,rank.proper a t b j ab tj sub ne,tj⟩

#print axioms gh_branch_longer
#print axioms gh_labelled_refusal
#print axioms gh_section_rank_onto
#print axioms gh_labels_of_rank
end UltimateL.Intro.RankMarker
