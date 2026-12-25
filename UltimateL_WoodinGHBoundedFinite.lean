import UltimateL_WoodinGHBoundedCuts

/-! Internal finite unions and intersections of ordinary positive trees.
A finite union requires no tags: once a branch misses a summand at
some node, all longer nodes must use the other summand. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem normalize_tree_pair {w A B : M.Domain}
    (hw : M.IsOmega w) (ha : GhPositiveTree Z w A) (hb : GhPositiveTree Z w B) :
    ∃ η Q F S T, M.IsInfiniteCardinal J w η ∧ M.IsCartesianProduct J Q w η ∧
      Fseq_space_d J w Q F ∧ Tree_d (M:=M) F S ∧ Tree_d (M:=M) F T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q F S x ↔ M.mem x A) ∧
        (Tp_projection_d J w w Q F T x ↔ M.mem x B) := by
  obtain ⟨κ,ok,L,H,U,ll,hh,ut,ul⟩ := ha
  obtain ⟨δ,od,N,G,V,nn,gg,vt,vl⟩ := hb
  obtainₛ X,un := ⟪κ ∪ δ⟫
  obtainₛ Y,un' := ⟪X ∪ w⟫
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber Z J Y
  have wy := (hart.2 w (hw.isOrdinal K)).mpr
    (ZF.exists_inclusionInjection Z J (fun x xw => (un' x).mpr (.inr xw)))
  have ky := (hart.2 κ ok).mpr (ZF.exists_inclusionInjection Z J
    (fun x xk => (un' x).mpr (.inl ((un x).mpr (.inl xk)))))
  have dy := (hart.2 δ od).mpr (ZF.exists_inclusionInjection Z J
    (fun x xd => (un' x).mpr (.inl ((un x).mpr (.inr xd)))))
  have inf : M.IsInfiniteCardinal J w η :=
    ⟨hart.isCardinal Z J,ZF.exists_inclusionInjection Z J (hart.1.transitive w wy)⟩
  obtain ⟨Q,pQ⟩ := ZF.exists_cartesianProduct Z J w η
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨_,ki⟩ := ZF.exists_inclusionInjection Z J (hart.1.transitive κ ky)
  obtain ⟨_,di⟩ := ZF.exists_inclusionInjection Z J (hart.1.transitive δ dy)
  obtain ⟨_,chart⟩ := exists_coord_inj Z ll pQ ki
  obtain ⟨_,chart'⟩ := exists_coord_inj Z nn pQ di
  obtain ⟨S,st,_,ss⟩ := recode_tree_of_inj Z hw chart hh fs ut
  obtain ⟨T,tt,_,tt'⟩ := recode_tree_of_inj Z hw chart' gg fs vt
  exact ⟨η,Q,F,S,T,inf,pQ,fs,st,tt,fun x xf =>
    ⟨(ss x).trans (ul x xf),(tt' x).trans (vl x xf)⟩⟩

theorem gh_positive_tree_join {w A B C : M.Domain}
    (hw : M.IsOmega w) (ha : GhPositiveTree Z w A) (hb : GhPositiveTree Z w B)
    (law : ∀ x, Fn0_d w w x → (M.mem x C ↔ M.mem x A ∨ M.mem x B)) :
    GhPositiveTree Z w C := by
  obtain ⟨η,Q,F,S,T,inf,pQ,fs,st,tt,read⟩ := normalize_tree_pair Z hw ha hb
  obtainₛ U,un := ⟪S ∪ T⟫
  have tree : Tree_d (M:=M) F U := by
    constructor
    · intro t tu
      exact ((un t).mp tu).elim (st.1 t) (tt.1 t)
    · intro q qu s sf sq
      exact (un s).mpr (((un q).mp qu).imp (fun v => st.2 q v s sf sq) (fun v => tt.2 q v s sf sq))
  refine ⟨η,inf.1.1,Q,F,U,pQ,fs,tree,?_⟩
  intro x xf
  rw [law x xf,← (read x xf).1,← (read x xf).2]
  constructor
  · rintro ⟨b,bf,br,left⟩
    by_cases yes : Branch_d (M:=M) F S b
    · exact .inl ⟨b,bf,yes,left⟩
    refine .inr ⟨b,bf,?_,left⟩
    have bad : ∃ s, M.mem s F ∧ M.MemberSubset s b ∧ ¬ M.mem s S := by
      apply Classical.byContradiction
      exact fun h => yes fun s sf sb => Classical.byContradiction fun no => h ⟨s,sf,sb,no⟩
    obtain ⟨s,sf,sb,no⟩ := bad
    intro t tf tb
    obtain ⟨m,mw,ms⟩ := (fs s).mp sf
    obtain ⟨n,nw,nt⟩ := (fs t).mp tf
    rcases ds_prefix_compare_l J Z.1 (hw.isOrdinal K) mw nw ms nt bf.1 sb tb with sm | tm
    · exact ((un t).mp (br t tf tb)).resolve_left (fun ts => no (st.2 t ts s sf sm))
    · exact tt.2 s (((un s).mp (br s sf sb)).resolve_left no) t tf tm
  · rintro (⟨b,bf,br,left⟩|⟨b,bf,br,left⟩)
    · exact ⟨b,bf,fun t tf tb => (un t).mpr (.inl (br t tf tb)),left⟩
    · exact ⟨b,bf,fun t tf tb => (un t).mpr (.inr (br t tf tb)),left⟩

set_option maxHeartbeats 1800000 in
theorem gh_positive_tree_meet {w A B C f g : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (ha : GhPositiveTree Z w A) (hb : GhPositiveTree Z w B)
    (law : ∀ x, Fn0_d w w x → (M.mem x C ↔ M.mem x A ∧ M.mem x B)) :
    GhPositiveTree Z w C := by
  obtain ⟨η,Q,F,S,T,inf,pQ,fs,st,tt,read⟩ := normalize_tree_pair Z hw ha hb
  obtain ⟨z,zero,zw⟩ := hw.1.1
  obtain ⟨n,sc,nw⟩ := hw.1.2 z zw
  obtainₛ P,pow := ⟪𝒫(F)⟫
  obtainₛ (point) D,df,rd := ⟪i ∈ w ↦ y ∈ P |
    (i ∈ n ∧ (∀ u, u ∈ y ↔ u ∈ S)) ∨ (¬ i ∈ n ∧ (∀ u, u ∈ y ↔ u ∈ T))⟫ using J
  case value =>
    intro i _
    by_cases h : M.mem i n
    · refine ⟨S,(pow S).mpr st.1,.inl ⟨h,fun _ => Iff.rfl⟩,?_⟩
      exact fun s hs => (Z.1.eq_of_same_members s S (hs.resolve_right (fun r => r.1 h)).2).symm
    · refine ⟨T,(pow T).mpr tt.1,.inr ⟨h,fun _ => Iff.rfl⟩,?_⟩
      exact fun s hs => (Z.1.eq_of_same_members s T (hs.resolve_left (fun r => h r.1)).2).symm
  obtain ⟨A',prod⟩ := ZF.exists_cartesianProduct Z J w Q
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw A'
  obtain ⟨U,tr,sm,_⟩ := gh_tail_matrix (Q:=Q) (f:=f) (g:=g) (G:=G) Z df zw
  obtain ⟨_,inj⟩ := ZF.infinite_product_l J Z hw inf inf.2
    (ZF.exists_inclusionInjection Z J (fun (_ : M.Domain) h => h)) pQ
  obtain ⟨_,chart⟩ := exists_coord_inj Z prod pQ inj
  obtain ⟨V,vt,_,same⟩ := recode_tree_of_inj Z hw chart gs fs tr
  refine ⟨η,inf.1.1,Q,F,V,pQ,fs,vt,?_⟩
  intro x xf
  rw [same x,gh_tail_matrix_projection Z hw inf.1.1 idx pQ prod fs gs df sm xf,
    law x xf,← (read x xf).1,← (read x xf).2]
  constructor
  · intro all
    exact ⟨all z S ((rd z S).mpr ⟨zw,.inl ⟨sc.predecessor_mem,fun _ => Iff.rfl⟩⟩) (zero z),
      all n T ((rd n T).mpr ⟨nw,.inr ⟨KP.mem_irrefl_d K n,fun _ => Iff.rfl⟩⟩) (zero n)⟩
  · rintro ⟨yesS,yesT⟩ i y iy _
    rcases ((rd i y).mp iy).2 with ⟨_,hs⟩|⟨_,ht⟩
    · exact (Z.1.eq_of_same_members y S hs).symm ▸ yesS
    · exact (Z.1.eq_of_same_members y T ht).symm ▸ yesT

#print axioms gh_positive_tree_join
#print axioms gh_positive_tree_meet
end UltimateL.Intro.RankMarker
