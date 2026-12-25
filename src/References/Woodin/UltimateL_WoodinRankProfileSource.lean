import UltimateL_WoodinRankProfileTree

/-! Compile the labels of a genuine old branch into a single native
ordinal-valued run, and feed that run into the ordinary rank-profile
tree. This uses a label table on old nodes and no choice of
representatives along the new branch. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhRankProfileLabel / ghRankProfileLabel_m (w T z L i a) in M using Z.1, J :=
  ⟪∃ n ∈ w, Formula.satisfies_isSuccessor_iff(n,i) ∧ ∃ p ∈ T,
    Formula.satisfies_isRestriction_iff(p,z,n) ∧ rd_entry0_sat_l(p,a,L)⟫

/-- The label at coordinate i is read from the unique actual source
prefix of length i+1. The whole path is a ZF set function. -/
theorem gh_rank_profile_label_run {w Q H T α z L : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q H)
    (zf : M.IsSetFunctionFromTo J z w Q) (branch : Branch_d H T z)
    (label : M.IsSetFunctionFromTo J L T α) :
    ∃ f, Fn0_d w α f ∧
      ∀ i a, Rd_entry_d i a f ↔
        M.mem i w ∧ M.mem a α ∧ GhRankProfileLabel Z w T z L i a := by
  obtainₛ f, ff, read := ⟪i ∈ w ↦ a ∈ α | GhRankProfileLabel(w,T,z,L,i,a)⟫ using J
  case total =>
    intro i iw
    obtain ⟨n,ni,nw⟩ := hw.1.2 i iw
    obtain ⟨p,pf,pz,_⟩ := ds_prefix_l J Z hw zf nw
    have pk := (ds_restrict_iff_l J pf zf.1).mp pz
    have pt := branch p ((space p).mpr ⟨n,nw,pf⟩) pk
    obtain ⟨a,_,pa⟩ := label.2.2 p pt
    exact ⟨a,n,nw,ni,p,pt,pz,pa⟩
  case unique =>
    intro i _ a b ha hb
    obtain ⟨n,_,ni,p,_,pz,pa⟩ := ha
    obtain ⟨m,_,mi,q,_,qz,qb⟩ := hb
    obtain rfl : n=m := ni.eq Z.1 mi
    obtain rfl : p=q := pz.eq Z.1 qz
    exact label.1.2 p a b pa qb
  case bound =>
    intro i a _ ha
    obtain ⟨_,_,_,p,_,_,pa⟩ := ha
    exact label.output_mem_of_pairMember pa
  refine ⟨f,fn0_of_function_l K ff,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨iw,h⟩ := (read i a).mp ia
    exact ⟨iw,ff.output_mem_of_pairMember ia,h⟩
  · rintro ⟨iw,_,h⟩
    exact (read i a).mpr ⟨iw,h⟩

/-- Source-level laws for actual ranked columns of old nodes. Only in
this proof of positive completeness do we use coherent old prefixes;
the compiled tree never enforces coherence of old representatives. -/
structure GhRankProfileSource {w Q R B C F η T : M.Domain} (L : M.Domain) : Prop where
  row : ∀ p i n s old a, M.mem p T → GhRankProfileEnd Z w Q p i n s old →
    Rd_entry_d p a L → Rd_entry_d s a C
  drop : ∀ p q i n m s t old old' a d, M.mem p T → M.mem q T →
    M.MemberSubset p q → GhRankProfileEnd Z w Q p i n s old →
    GhRankProfileEnd Z w Q q n m t old' → Rd_entry_d p a L → Rd_entry_d q d L →
    ∀ y, M.mem y R → ¬ M.mem y B → M.MemberSubset t y →
    ∃ b, M.mem b η ∧ ∃ c, M.mem c η ∧ GhRankProfileValue F s a y b ∧
      GhRankProfileValue F t d y c ∧ M.mem c b

/-- Exact node and label read along a fixed original positive branch. -/
private theorem source_read {w κ Q H T α z L x f : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (zf : M.IsSetFunctionFromTo J z w Q)
    (left : M.IsLeftFunctionProjection J x z w w)
    (read : ∀ i a, Rd_entry_d i a f ↔
      M.mem i w ∧ M.mem a α ∧ GhRankProfileLabel Z w T z L i a)
    {i n s a : M.Domain} (ni : M.SuccessorOf n i)
    (sx : M.IsRestrictionOf J s x n) (ia : Rd_entry_d i a f) :
    ∃ p old, M.mem p T ∧ M.IsRestrictionOf J p z n ∧
      GhRankProfileEnd Z w Q p i n s old ∧ Rd_entry_d p a L := by
  obtain ⟨_,_,m,mw,mi,p,pt,pz,pa⟩ := (read i a).mp ia
  obtain rfl : n=m := ni.eq Z.1 mi
  obtain ⟨q,_,qz,t,old,tx,eq⟩ := gh_rank_profile_end_exists Z hw pair space zf left mw ni
  have qf := fn0_function_l K eq.2.1
  have qt : M.IsRestrictionOf J q z n := (ds_restrict_iff_l J qf zf.1).mpr qz
  have tf := eq.2.2.1.1
  have ts : M.IsRestrictionOf J t x n := (ds_restrict_iff_l J tf left.1.1).mpr tx
  obtain rfl : p=q := pz.eq Z.1 qt
  obtain rfl : s=t := sx.eq Z.1 ts
  exact ⟨p,old,pt,pz,eq,pa⟩

/-- Compile the actual ordinary rank-profile tree once the old tree's
column table and pointwise rank drop have been proved in the outer
model. No bound on that old tree's alphabet is used. -/
theorem gh_rank_profile_tree_from_source {w κ Q H T α R B C F η L : M.Domain}
    (real : Baire_d J w R) (oldPair : M.IsCartesianProduct J Q w κ)
    (oldSpace : Fseq_space_d J w Q H)
    (oldPositive : ∀ x, M.mem x R → M.mem x B → Tp_projection_d J w w Q H T x)
    (label : M.IsSetFunctionFromTo J L T α)
    (fn : M.IsSetFunction J F)
    (law : GhRankProfileSource Z (w:=w) (Q:=Q) (R:=R) (B:=B) (C:=C)
      (F:=F) (η:=η) (T:=T) L) :
    ∃ P G U, M.IsCartesianProduct J P w α ∧ Fseq_space_d J w P G ∧ Tree_d G U ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w P G U x ↔ M.mem x B) := by
  obtain ⟨P,pair⟩ := ZF.exists_cartesianProduct Z J w α
  obtain ⟨G,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  have positive : ∀ x, M.mem x R → M.mem x B →
      ∃ f, GhRankProfileRun Z (w:=w) (α:=α) (R:=R) (B:=B) (C:=C) (F:=F) (η:=η) x f := by
    intro x xr xb
    obtain ⟨z,zf,branch,left⟩ := oldPositive x xr xb
    obtain ⟨f,ff,read⟩ := gh_rank_profile_label_run Z real.1 oldSpace zf branch label
    refine ⟨f,ff,?_ ,?_⟩
    · intro i n s a ni sx ia
      obtain ⟨p,old,pt,_,ep,pa⟩ :=
        source_read Z real.1 oldPair oldSpace zf left read ni sx ia
      exact law.row p i n s old a pt ep pa
    · intro i n m s t a d ni mn sx tx ia nd
      obtain ⟨p,old,pt,pz,ep,pa⟩ :=
        source_read Z real.1 oldPair oldSpace zf left read ni sx ia
      obtain ⟨q,old',qt,qz,eq,qd⟩ :=
        source_read Z real.1 oldPair oldSpace zf left read mn tx nd
      have pof := fn0_function_l K ep.2.1
      have qof := fn0_function_l K eq.2.1
      have pq := ds_prefix_mono_l J pof qof.1 pz qz (fun i ii => (mn i).mpr (.inl ii))
      exact law.drop p q i n m s t old old' a d pt qt pq ep eq pa qd

  obtain ⟨U,ut,project⟩ := gh_rank_profile_tree_from_runs Z real pair space fn positive
  exact ⟨P,G,U,pair,space,ut,project⟩

#print axioms gh_rank_profile_label_run
#print axioms gh_rank_profile_tree_from_source
end UltimateL.Intro.RankMarker

