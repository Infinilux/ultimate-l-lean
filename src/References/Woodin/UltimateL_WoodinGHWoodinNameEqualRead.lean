import UltimateL_WoodinGHWoodinNameDiffTable

/-! The original HOD table can be read in the actual generic extension.
A table edge which is *not* accepted by G says that the two name values
agree on all exterior reals, not just the reals of that extension. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Sealing WoodinProduct.Hod
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate GhDiffEdge / ghDiffEdge_m (T a b q) in M :=
  ⟪∃ h k, kpair0_sat_l(h,a,b) ∧ kpair0_sat_l(k,h,q) ∧ k ∈ T⟫

set_predicate GhNameEqualHit / ghNameEqualHit_m (Y D T a b) in M using Z.1 :=
  ⟪∃ s ∈ D, ∃ t ∈ D, ∃ q, GhDiffEdge(T,s,t,q) ∧ ¬ q ∈ Y ∧
    nv_value_sat_l(Y,D,s,a) ∧ nv_value_sat_l(Y,D,t,b)⟫

include Z V in
theorem gh_diff_edge_image (e : FullMap N M) {T a b q : N.Domain} :
    GhDiffEdge T a b q ↔ GhDiffEdge (e.map T) (e.map a) (e.map b) (e.map q) := by
  constructor
  · rintro ⟨h,k,hp,kp,kt⟩
    exact ⟨e.map h,e.map k,image_kpair_l e.map e.full hp,image_kpair_l e.map e.full kp,e.mem.mpr kt⟩
  · rintro ⟨h,k,hp,kp,kt⟩
    obtain ⟨s,sp⟩ := (kp_pair_l (ZF.modelsKP V)).total a b
    obtain ⟨t,tp⟩ := (kp_pair_l (ZF.modelsKP V)).total s q
    obtain rfl : h=e.map s := J.unique hp (image_kpair_l e.map e.full sp)
    obtain rfl : k=e.map t := J.unique kp (image_kpair_l e.map e.full tp)
    exact ⟨s,t,sp,tp,e.mem.mp kt⟩

theorem gh_diff_edge_tag {w R S B L D T a b q : M.Domain} (tab : GhNameDiffTable Z w R S B L D T)
    (ad : M.mem a D) (bd : M.mem b D) : GhDiffEdge T a b q ↔ GhNameDiffTag Z w R S B L D a b q := by
  constructor
  · rintro ⟨h,k,hp,kp,kt⟩
    obtain ⟨a',_,b',_,q',h',pr,kr,tag⟩ := (tab k).mp kt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp kr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp pr
    exact tag
  · intro tag
    obtain ⟨h,hp⟩ := J.total a b
    obtain ⟨k,kp⟩ := J.total h q
    exact ⟨h,k,hp,kp,(tab k).mpr ⟨a,ad,b,bd,q,h,hp,kp,tag⟩⟩

include V in
theorem gh_name_equal_full {w R S L x : M.Domain} (e : FullMap N M) {B D T Y : N.Domain}
    (xr : M.mem x R) (filter : GhWideFilter Z w S (e.map B) L x (e.map Y))
    (tab : GhNameDiffTable Z w R S (e.map B) L (e.map D) (e.map T))
    (total : ∀ a, M.mem a (e.map D) → ∀ b, M.mem b (e.map D) →
      ∃ q, GhNameDiffTag Z w R S (e.map B) L (e.map D) a b q)
    {a b : N.Domain}
    (namedA : ∃ s, N.mem s D ∧ Nv_value_d Y D s a) (namedB : ∃ t, N.mem t D ∧ Nv_value_d Y D t b) :
    GhNameEqualHit Y D T a b ↔ ∀ y, M.mem y R →
      (GhWideCodeRead Z w S (e.map a) y ↔ GhWideCodeRead Z w S (e.map b) y) := by
  constructor
  · rintro ⟨s,sd,t,td,q,edge,nq,vs,vt⟩
    have tag := (gh_diff_edge_tag Z tab (e.mem.mpr sd) (e.mem.mpr td)).mp ((gh_diff_edge_image Z V e).mp edge)
    have read := tag.2 x xr (e.map Y) (e.map a) (e.map b) filter (gh_name_value_image Z V e vs) (gh_name_value_image Z V e vt)
    intro y yr
    apply Classical.byContradiction
    intro no
    exact nq (e.mem.mp (read.mpr ⟨y,yr,no⟩))
  · intro agree
    obtain ⟨s,sd,vs⟩ := namedA
    obtain ⟨t,td,vt⟩ := namedB
    obtain ⟨q,tag⟩ := total (e.map s) (e.mem.mpr sd) (e.map t) (e.mem.mpr td)
    obtain ⟨q',_,rfl⟩ := (e.full B q).mp tag.1
    have read := tag.2 x xr (e.map Y) (e.map a) (e.map b) filter (gh_name_value_image Z V e vs) (gh_name_value_image Z V e vt)
    refine ⟨s,sd,t,td,q',(gh_diff_edge_image Z V e).mpr ((gh_diff_edge_tag Z tab (e.mem.mpr sd) (e.mem.mpr td)).mpr tag),?_,vs,vt⟩
    intro qy
    obtain ⟨y,yr,no⟩ := read.mp (e.mem.mpr qy)
    exact no (agree y yr)

#print axioms gh_name_equal_full
end UltimateL.Intro.RankMarker
