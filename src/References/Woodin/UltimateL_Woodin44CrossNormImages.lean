import UltimateL_Woodin44NormCompiledColumns
import UltimateL_Woodin44NormalizedLeftmost
/-! Full-image preservation of the actual compiler anchors and norm
tree. This bridges the larger ambient UB source to the same-real trace
model; it is not an assumption of full elementary absoluteness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem gh_paired_left_image {w κ Q x q : N.Domain}
    (pr : N.IsCartesianProduct I Q w κ) (qf : N.IsSetFunctionFromTo I q w Q)
    (left : N.IsLeftFunctionProjection I x q w w) :
    M.IsLeftFunctionProjection J (e.map x) (e.map q) (e.map w) (e.map w) := by
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨image_function_l e.map e.inj e.full left.1,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨i₀,a₀,ia₀,rfl,rfl⟩ := (image_entries_l e.map e.full left.1.1.1 i a).mp ia
    obtain ⟨c,h,ic,ch⟩ := (left.2 i₀ a₀).mp ia₀
    exact ⟨e.map c,e.map h,(rd i₀ c q).mp ic,image_kpair_l e.map e.full ch⟩
  · rintro ⟨c,h,ic,ch⟩
    obtain ⟨i₀,c₀,ic₀,rfl,rfl⟩ := (image_entries_l e.map e.full qf.1.1 i c).mp ic
    obtain ⟨a₀,_,h₀,_,ch₀⟩ := (pr c₀).mp (qf.output_mem_of_pairMember ic₀)
    have eq := (J.injective (image_kpair_l e.map e.full ch₀) ch).1
    exact eq ▸ (rd i₀ a₀ x).mp ((left.2 i₀ a₀).mpr ⟨c₀,h₀,ic₀,ch₀⟩)

theorem gh_compiler_anchors_image {w R E κ Q U A : N.Domain}
    (pr : N.IsCartesianProduct I Q w κ) (anc : AnchorWords W w R E Q U A) :
    AnchorWords Z (e.map w) (e.map R) (e.map E) (e.map Q) (e.map U) (e.map A) := by
  have nu := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full anc.fn
  refine ⟨nu,?_,?_,(image_subset_iff_l e.map e.inj e.full).mpr anc.real⟩
  · intro x q xq
    obtain ⟨x₀,q₀,xq₀,rfl,rfl⟩ := (image_entries_l e.map e.full anc.fn.1.1 x q).mp xq
    exact image_function_l e.map e.inj e.full (anc.typ _ _ xq₀)
  · intro x q xq
    obtain ⟨x₀,q₀,xq₀,rfl,rfl⟩ := (image_entries_l e.map e.full anc.fn.1.1 x q).mp xq
    exact gh_paired_left_image W Z e pr (anc.typ _ _ xq₀) (anc.left _ _ xq₀)

include Z in
theorem gh_compiler_normtree_image {w R E Q U A F T : N.Domain}
    (anc : AnchorWords W w R E Q U A) (tree : GhNormTree (M:=N) F A T) :
    GhNormTree (M:=M) (e.map F) (e.map A) (e.map T) := by
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  intro r
  constructor
  · intro rt
    obtain ⟨r₀,rt₀,rfl⟩ := (e.full T r).mp rt
    obtain ⟨rf₀,b,q,bq,rq⟩ := (tree r₀).mp rt₀
    exact ⟨e.mem.mpr rf₀,e.map b,e.map q,(rd b q A).mp bq,
      (image_subset_iff_l e.map e.inj e.full).mpr rq⟩
  · rintro ⟨rf,b,q,bq,rq⟩
    obtain ⟨r₀,rf₀,rfl⟩ := (e.full F r).mp rf
    obtain ⟨b₀,q₀,bq₀,rfl,rfl⟩ := (image_entries_l e.map e.full anc.fn.1.1 b q).mp bq
    exact e.mem.mpr ((tree r₀).mpr ⟨rf₀,b₀,q₀,bq₀,(image_subset_iff_l e.map e.inj e.full).mp rq⟩)

theorem gh_compiler_branch_image {w κ Q F T x q : N.Domain}
    (pr : N.IsCartesianProduct I Q w κ) (b : GhChartBranch W w Q F T x q) :
    GhChartBranch Z (e.map w) (e.map Q) (e.map F) (e.map T) (e.map x) (e.map q) := by
  refine ⟨image_function_l e.map e.inj e.full b.1,?_,gh_paired_left_image W Z e pr b.1 b.2.2⟩
  intro p pf pq
  obtain ⟨p₀,pf₀,rfl⟩ := (e.full F p).mp pf
  exact e.mem.mpr (b.2.1 p₀ pf₀ ((image_subset_iff_l e.map e.inj e.full).mp pq))

/-- If the actual image of the assigned branch is globally least,
then the same native assigned branch is globally least against every
native full competitor. -/
theorem gh_leftmost_image_reflect {w κ Q F T x q : N.Domain}
    (pr : N.IsCartesianProduct I Q w κ) (b : GhChartBranch W w Q F T x q)
    (left : GhChartLeftmost Z (e.map w) (e.map Q) (e.map F) (e.map T) (e.map x) (e.map q)) :
    GhChartLeftmost W w Q F T x q := by
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine ⟨b,?_⟩
  intro n nw a u α nu ua p pb past v β nv va lt
  have pb' := gh_compiler_branch_image W Z e pr pb
  have past' (k : M.Domain) (kn : M.mem k (e.map n)) (c : M.Domain) (kc : Rd_entry_d k c (e.map q)) : Rd_entry_d k c (e.map p) := by
    obtain ⟨i,ih,rfl⟩ := (e.full n k).mp kn
    obtain ⟨j,c₀,jc,eqi,rfl⟩ := (image_entries_l e.map e.full b.1.1.1 (e.map i) c).mp kc
    have ji : j=i := e.inj eqi
    subst j
    exact (rd i c₀ p).mp (past i ih c₀ jc)
  exact left.2 (e.map n) (e.mem.mpr nw) (e.map a) (e.map u) (e.map α)
    ((rd n u q).mp nu) (image_kpair_l e.map e.full ua) (e.map p) pb' past'
    (e.map v) (e.map β) ((rd n v p).mp nv) (image_kpair_l e.map e.full va) (e.mem.mpr lt)

#print axioms gh_compiler_anchors_image
#print axioms gh_compiler_normtree_image
#print axioms gh_leftmost_image_reflect
end UltimateL.Intro.RankMarker
