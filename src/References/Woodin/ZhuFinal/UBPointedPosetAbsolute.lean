import UBPointedTreeCode
import ColumnHCCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2100000

/-- Relative-degree equality on reals gives exactly the same actual
pointed-tree conditions. Trees are not tacitly identified with reals;
the uniform canonical code theorem supplies the equivalence. -/
theorem vp_tree_only_degree_invariant {w R F S T A : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w F)
    (same : ∀ x y,M.mem x R → M.mem y R → (RelLe S x y ↔ RelLe T x y)) :
    VpTreeOnly (M:=M) R S F A ↔ VpTreeOnly (M:=M) R T F A := by
  have one {S T : M.Domain}
      (same : ∀ x y,M.mem x R → M.mem y R → (RelLe S x y ↔ RelLe T x y))
      (p : VpTreeOnly (M:=M) R S F A) : VpTreeOnly (M:=M) R T F A := by
    obtain ⟨c,cr,code⟩ := vp_tree_real_code Z real space p.1.1.1
    exact ⟨p.1,fun y yr br=>(code T y).mpr ((same c y cr yr).mp ((code S y).mp (p.2 y yr br)))⟩
  exact ⟨one same,one (fun x y xr yr=>(same x y xr yr).symm)⟩

variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W

include Z W in
/-- Relative constructible membership is exact along a full map
containing every ordinal, since each literal Jensen layer is preserved. -/
theorem vp_la_image_iff (e : FullMap N M) {s x : N.Domain}
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a) :
    La_d s x ↔ La_d (e.map s) (e.map x) := by
  constructor
  · rintro ⟨a,Y,⟨oa,ay⟩,xy⟩
    exact ⟨e.map a,e.map Y,⟨image_ordinal_l e.map e.inj e.full W.1 (fun _=>KP.mem_minimal_exists_d K) oa,
      ja_value_image_l e.map e.inj e.full ay⟩,e.mem.mpr xy⟩
  · rintro ⟨a,Y,⟨oa,ay⟩,xy⟩
    obtain ⟨i,ei⟩ := ords a oa
    subst a
    obtain ⟨U,iu⟩ := ja_value_exists_l s (ZF.models_kpi_l W) i
    have eq := ja_value_unique_l (e.map s) (ZF.models_kpi_l Z)
      (ja_value_image_l e.map e.inj e.full iu) ay
    exact ⟨i,U,⟨image_ordinal_reflect_l e.map e.inj e.full Z.1 oa,iu⟩,e.mem.mp (eq.symm ▸ xy)⟩

include Z W in
theorem vp_seed_image (e : FullMap N M) {S y U : N.Domain} (seed : Seed (M:=N) S y U) :
    Seed (M:=M) (e.map S) (e.map y) (e.map U) := by
  obtain ⟨p,hp,ht⟩ := seed
  exact ⟨e.map p,image_pair_l e.map e.full hp,Tc_d.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l Z) e.map e.inj e.full ht⟩

include Z W in
theorem vp_rel_image_iff (e : FullMap N M) {S x y : N.Domain}
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a) :
    RelLe S x y ↔ RelLe (e.map S) (e.map x) (e.map y) := by
  obtain ⟨U,seed⟩ := seed_exists W S y
  have seed' := vp_seed_image Z W e seed
  exact (rel_le_seed W seed).trans ((vp_la_image_iff Z W e ords).trans (rel_le_seed Z seed').symm)

/-- The branch test is absolute for a full map, not a same-real
assumption about arbitrary subsets of the real space. -/
theorem vp_branch_image_iff (e : FullMap N M) {F T x : N.Domain} :
    Branch_d F T x ↔ Branch_d (e.map F) (e.map T) (e.map x) := by
  constructor
  · intro br s sf sx
    obtain ⟨s0,s0f,rfl⟩ := (e.full F s).mp sf
    exact e.mem.mpr (br s0 s0f ((image_subset_iff_l e.map e.inj e.full).mp sx))
  · intro br s sf sx
    exact e.mem.mp (br (e.map s) (e.mem.mpr sf) ((image_subset_iff_l e.map e.inj e.full).mpr sx))

theorem vp_tree_image_iff (e : FullMap N M) {F T : N.Domain} :
    Tree_d F T ↔ Tree_d (e.map F) (e.map T) := by
  constructor
  · intro tree
    refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr tree.1,?_⟩
    intro a at' b bf ba
    obtain ⟨a0,a0t,rfl⟩ := (e.full T a).mp at'
    obtain ⟨b0,b0f,rfl⟩ := (e.full F b).mp bf
    exact e.mem.mpr (tree.2 a0 a0t b0 b0f ((image_subset_iff_l e.map e.inj e.full).mp ba))
  · intro tree
    exact ⟨(image_subset_iff_l e.map e.inj e.full).mp tree.1,fun a at' b bf ba=>
      e.mem.mp (tree.2 _ (e.mem.mpr at') _ (e.mem.mpr bf) ((image_subset_iff_l e.map e.inj e.full).mpr ba))⟩

include Z W in
theorem vp_perfect_image_iff (e : FullMap N M) {R F T : N.Domain} :
    VpPerfectTree (M:=N) R F T ↔ VpPerfectTree (M:=M) (e.map R) (e.map F) (e.map T) := by
  constructor
  · rintro ⟨tree,⟨a,at'⟩,split⟩
    refine ⟨(vp_tree_image_iff e).mp tree,⟨e.map a,e.mem.mpr at'⟩,?_⟩
    intro s st
    obtain ⟨s0,s0t,rfl⟩ := (e.full T s).mp st
    obtain ⟨x,xr,y,yr,xb,yb,sx,sy,ne⟩ := split s0 s0t
    refine ⟨e.map x,e.mem.mpr xr,e.map y,e.mem.mpr yr,
      (vp_branch_image_iff e).mp xb,(vp_branch_image_iff e).mp yb,
      (image_subset_iff_l e.map e.inj e.full).mpr sx,(image_subset_iff_l e.map e.inj e.full).mpr sy,?_⟩
    intro eq
    exact ne (e.inj (Z.1.eq_of_same_members _ _ eq) ▸ fun _=>Iff.rfl)
  · rintro ⟨tree,⟨a,at'⟩,split⟩
    obtain ⟨a0,a0t,_⟩ := (e.full T a).mp at'
    refine ⟨(vp_tree_image_iff e).mpr tree,⟨a0,a0t⟩,?_⟩
    intro s st
    obtain ⟨x,xr,y,yr,xb,yb,sx,sy,ne⟩ := split (e.map s) (e.mem.mpr st)
    obtain ⟨x0,x0r,ex⟩ := (e.full R x).mp xr
    obtain ⟨y0,y0r,ey⟩ := (e.full R y).mp yr
    subst x
    subst y
    refine ⟨x0,x0r,y0,y0r,(vp_branch_image_iff e).mpr xb,(vp_branch_image_iff e).mpr yb,
      (image_subset_iff_l e.map e.inj e.full).mp sx,(image_subset_iff_l e.map e.inj e.full).mp sy,?_⟩
    intro eq
    exact ne (congrArg e.map (W.1.eq_of_same_members _ _ eq) ▸ fun _=>Iff.rfl)

include Z W in
/-- Pointed-tree predicates are absolute for a full all-ordinal map
with the same real and word carriers. -/
theorem vp_tree_only_image_iff (e : FullMap N M) {R S F T : N.Domain}
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a) :
    VpTreeOnly (M:=N) R S F T ↔ VpTreeOnly (M:=M) (e.map R) (e.map S) (e.map F) (e.map T) := by
  constructor
  · rintro ⟨perf,point⟩
    refine ⟨(vp_perfect_image_iff Z W e).mp perf,?_⟩
    intro y yr br
    obtain ⟨y0,y0r,rfl⟩ := (e.full R y).mp yr
    exact (vp_rel_image_iff Z W e ords).mp (point y0 y0r ((vp_branch_image_iff e).mpr br))
  · rintro ⟨perf,point⟩
    exact ⟨(vp_perfect_image_iff Z W e).mpr perf,fun y yr br=>
      (vp_rel_image_iff Z W e ords).mpr (point _ (e.mem.mpr yr) ((vp_branch_image_iff e).mp br))⟩

include Z W in
/-- All ambient trees on finite words are old if the model contains
the same reals and all ordinals. This uses the code theorem followed
by true constructible-layer capture, not a hidden AC assumption. -/
theorem vp_same_reals_tree_capture (e : FullMap N M) {w R F : N.Domain}
    (real : Baire_d J (e.map w) (e.map R))
    (space : Fseq_space_d J (e.map w) (e.map w) (e.map F))
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a)
    {T : M.Domain} (sub : M.MemberSubset T (e.map F)) :
    ∃ T0 : N.Domain,e.map T0=T := by
  obtain ⟨c,cr,code⟩ := vp_tree_real_code Z real space sub
  obtain ⟨c0,c0r,rfl⟩ := (e.full R c).mp cr
  have Trel := (code (e.map c0) (e.map c0)).mpr (rel_le_refl Z (e.map c0) (e.map c0))
  obtain ⟨U,seed⟩ := seed_exists W c0 c0
  have native := (rel_le_seed Z (vp_seed_image Z W e seed)).mp Trel
  exact la_full_image_contains W Z e ords native

include Z W in
/-- The same true pointed-tree condition set exists in the inner
all-ordinal same-real model. -/
theorem vp_pointed_poset_capture (e : FullMap N M) {w R S F Q : N.Domain} {Q' : M.Domain}
    (real : Baire_d J (e.map w) (e.map R))
    (space : Fseq_space_d J (e.map w) (e.map w) (e.map F))
    (ords : ∀ a,M.IsOrdinal a → ∃ i,e.map i=a)
    (localLaw : ∀ T,N.mem T Q ↔ VpTreeOnly (M:=N) R S F T)
    (bigLaw : ∀ T,M.mem T Q' ↔ VpTreeOnly (M:=M) (e.map R) (e.map S) (e.map F) T) :
    e.map Q=Q' := by
  apply Z.1.eq_of_same_members
  intro T
  constructor
  · intro tq
    obtain ⟨T0,T0q,rfl⟩ := (e.full Q T).mp tq
    exact (bigLaw _).mpr ((vp_tree_only_image_iff Z W e ords).mp ((localLaw T0).mp T0q))
  · intro tq
    have pt := (bigLaw T).mp tq
    obtain ⟨T0,eT⟩ := vp_same_reals_tree_capture Z W e real space ords pt.1.1.1
    subst T
    exact e.mem.mpr ((localLaw T0).mpr ((vp_tree_only_image_iff Z W e ords).mpr pt))

#print axioms vp_tree_only_degree_invariant
#print axioms vp_pointed_poset_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
