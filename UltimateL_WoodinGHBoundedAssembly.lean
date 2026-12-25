import UltimateL_WoodinGHBoundedTail

/-! Countable liminf on *one common ordinal alphabet* in ZF.
A tagged union forces one tail to work on a whole branch. The resulting
tree is recoded back down to the input infinite cardinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1800000 in
theorem gh_ordinal_projection_liminf {w η Q F X D f g : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w η) (idx : Kc_index_d J w f g)
    (pQ : M.IsCartesianProduct J Q w η) (fs : Fseq_space_d J w Q F)
    (df : M.IsSetFunctionFromTo J D w X) :
    ∃ T, Tree_d (M:=M) F T ∧ ∀ c, Fn0_d w w c →
      (Tp_projection_d J w w Q F T c ↔ ∃ k, M.mem k w ∧
         ∀ i y, Rd_entry_d i y D → ¬ M.mem i k → Tp_projection_d J w w Q F y c) := by
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z J w Q
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw A
  obtain ⟨old,⟨e,inj⟩,trees,rng⟩ :=
    gh_tail_matrix_range (Q:=Q) (f:=f) (g:=g) (G:=G) Z hw df
  obtain ⟨P,tags⟩ := ZF.exists_cartesianProduct Z J old Q
  obtain ⟨Y,letters⟩ := ZF.exists_cartesianProduct Z J w P
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨d,drop⟩ := tv_drop_l J Z tags letters prod
  obtain ⟨family,read,sep,ts⟩ := steel_tagged_family Z drop.1 hs gs trees
  obtain ⟨U,un,tr⟩ := tagged_tree_union_exists Z ts
  have smallQ := ZF.infinite_product_l J Z hw inf inf.2
    (ZF.exists_inclusionInjection Z J (fun (_ : M.Domain) h => h)) pQ
  obtain ⟨_,iw⟩ := inf.2
  have smallOld := ZF.exists_compositionInjection Z J inj iw
  obtain ⟨j,ji⟩ := ZF.infinite_product_l J Z hw inf smallOld smallQ tags
  obtain ⟨_,chart⟩ := exists_coord_inj Z letters pQ ji
  obtain ⟨T,tree,_,same⟩ := recode_tree_of_inj Z hw chart hs fs tr
  refine ⟨T,tree,fun c cf => (same c).trans ((tagged_union_projection Z hw hs ts sep un).trans ?_)⟩
  constructor
  · rintro ⟨V,vf,hit⟩
    obtain ⟨S,so,tag⟩ := (read V).mp vf
    obtain ⟨k,kw,sm⟩ := (rng S).mp so
    have one := (steel_tagged_projection Z hw so tags letters prod hs gs drop tag).mp hit
    exact ⟨k,kw,(gh_tail_matrix_projection Z hw inf.1.1 idx pQ prod fs gs df sm cf).mp one⟩
  · rintro ⟨k,kw,all⟩
    obtain ⟨S,_,sm,_⟩ := gh_tail_matrix (Q:=Q) (f:=f) (g:=g) (G:=G) Z df kw
    have so := (rng S).mpr ⟨k,kw,sm⟩
    obtain ⟨V,tag⟩ := steel_tagged_exists Z d H S
    have one := (gh_tail_matrix_projection Z hw inf.1.1 idx pQ prod fs gs df sm cf).mpr all
    exact ⟨V,(read V).mpr ⟨S,so,tag⟩,
      (steel_tagged_projection Z hw so tags letters prod hs gs drop tag).mpr one⟩

/-- Arbitrary answers away from each local domain are allowed.
Neither monotonicity of the predictions nor a code for the domains is required. -/
theorem gh_ordinal_projection_eventual {w η Q F X D f g E : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w η) (idx : Kc_index_d J w f g)
    (pQ : M.IsCartesianProduct J Q w η) (fs : Fseq_space_d J w Q F)
    (df : M.IsSetFunctionFromTo J D w X)
    (eventual : ∀ c, Fn0_d w w c → ∃ k, M.mem k w ∧
       ∀ i y, Rd_entry_d i y D → ¬ M.mem i k →
         (Tp_projection_d J w w Q F y c ↔ M.mem c E)) :
    ∃ T, Tree_d (M:=M) F T ∧ ∀ c, Fn0_d w w c →
      (Tp_projection_d J w w Q F T c ↔ M.mem c E) := by
  obtain ⟨T,tr,eq⟩ := gh_ordinal_projection_liminf Z hw inf idx pQ fs df
  refine ⟨T,tr,fun c cf => (eq c cf).trans ?_⟩
  obtain ⟨n,nw,ok⟩ := eventual c cf
  constructor
  · rintro ⟨k,kw,all⟩
    have ow := hw.isOrdinal K
    by_cases kn : M.mem k n
    · obtain ⟨y,_,ny⟩ := df.2.2 n nw
      have nk : ¬ M.mem n k := fun h => KP.mem_irrefl_d K n ((ow.mem nw).transitive k kn n h)
      exact (ok n y ny (KP.mem_irrefl_d K n)).mp (all n y ny nk)
    · obtain ⟨y,_,ky⟩ := df.2.2 k kw
      exact (ok k y ky kn).mp (all k y ky (KP.mem_irrefl_d K k))
  · intro ce
    exact ⟨n,nw,fun i y iy late => (ok i y iy late).mpr ce⟩

#print axioms gh_ordinal_projection_liminf
#print axioms gh_ordinal_projection_eventual
end UltimateL.Intro.RankMarker
