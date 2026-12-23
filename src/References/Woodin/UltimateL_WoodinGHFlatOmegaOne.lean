import UltimateL_WoodinGHFlatBoundedComparison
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

variable {B C D H U V L G : M.Domain}

/- Padding a shorter union by empty rows. No uniform choice of
presentations for the rows is implicit here. -/
include real ad dc th in
theorem gh_flat_pad_union (union : GhUnionClosed Z w R θ Ω) (bo : M.MemberSubset B Ω) :
    GhUnionClosed Z w R θ B := by
  intro W all A ua
  obtainₛ V,un := ⟪Ω ∪ R⟫
  obtainₛ Q,_rel,read := ⟪i,x ∈ V | i ∈ B ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  apply union Q _ A
  · intro x
    refine (ua x).trans (and_congr_right fun xr => ?_)
    exact ⟨fun ⟨i,ib,ix⟩ => ⟨i,bo _ ib,(read i x).mpr
      ⟨(un _).mpr (.inl (bo _ ib)),(un _).mpr (.inr xr),ib,ix⟩⟩,
      fun ⟨i,_,ix⟩ => ⟨i,((read _ _).mp ix).2.2⟩⟩
  · intro i io Y cell
    by_cases ib : M.mem i B
    · apply all i ib
      intro x
      exact (cell x).trans (and_congr_right fun xr => ⟨fun h => ((read i x).mp h).2.2.2,
        fun h => (read i x).mpr ⟨(un _).mpr (.inl io),(un _).mpr (.inr xr),ib,h⟩⟩)
    · apply gh_index_member Z real cell
      apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_unconditional_top Z real ad dc th))
      intro x _
      exact ⟨fun h => (h trivial).elim,fun h => (ib ((read i x).mp h).2.2.1).elim⟩

include real ad dc th idx in
set_option maxHeartbeats 2000000 in
theorem gh_flat_unbounded_comparison
    (hΩ : M.IsHartogsNumber J Ω w) (level : Ja_d (M:=M) S Ω C)
    (ez : ∀ v, ¬ M.mem v z) (zw : M.mem z w) (zero : Ja_d (M:=M) S z S)
    (seed : GhNativeAt Z w R θ f g S F)
    (union : GhUnionClosed Z w R θ Ω) :
    GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g S F Ω C) := by
  have lim := co_hartogs_omega_limit_l K real.1 hΩ
  intro p q pn qn
  obtain ⟨P,_,pl⟩ := pn.1
  obtain ⟨Q,_,ql⟩ := qn.1
  obtainₛ W,un := ⟪Ω ∪ R⟫
  obtainₛ E,_rel,read := ⟪b,x∈W | ∃ u v, rd_entry0_sat_l(x,u,P) ∧ rd_entry0_sat_l(x,v,Q) ∧
    GhFlatCompare(w,R,z,f,g,S,F,b,C,u,v)⟫ using J
  have law b (bo : M.mem b Ω) x (xf : Fn0_d w w x) :
      Rd_entry_d b x E ↔ GhFlatCompare (M:=M) w R z f g S F b C (p x) (q x) := by
    refine (read _ _).trans ⟨?_,?_⟩
    · rintro ⟨_,_,u,v,xu,xv,cmp⟩
      obtain rfl := (pl x xf u).mp xu
      obtain rfl := (ql x xf v).mp xv
      exact cmp
    · intro cmp
      exact ⟨(un _).mpr (.inl bo),(un _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))),
        p x,q x,(pl x xf _).mpr rfl,(ql x xf _).mpr rfl,cmp⟩
  have each b (bo : M.mem b Ω) : GhPointclass Z w R θ (fun x => Rd_entry_d b x E) := by
    have short := gh_flat_pad_union Z real ad dc th union (hΩ.1.transitive b bo)
    apply gh_pc_congr Z (gh_flat_countable_comparison Z real ad dc th idx hΩ level ez zw zero seed bo short pn qn)
    exact fun x xf => (law b bo x xf).symm
  apply gh_pc_congr Z (gh_pc_union Z real union each)
  intro x xf
  constructor
  · rintro ⟨b,bo,bx⟩
    obtain ⟨u,v,h,k,r⟩ := (law b bo x xf).mp bx
    exact ⟨u,v,gh_flat_hit_mono (hΩ.1.transitive b bo) h,gh_flat_hit_mono (hΩ.1.transitive b bo) k,r⟩
  · rintro ⟨u,v,h,k,r⟩
    obtain ⟨i,io,ih⟩ := (gh_flat_hit_limit Z lim).mp h
    obtain ⟨j,jo,jk⟩ := (gh_flat_hit_limit Z lim).mp k
    obtain ⟨b,bo,bh,bk⟩ := gh_flat_pair_bound Z hΩ.1 io jo ih jk
    exact ⟨b,bo,(law b bo x xf).mpr ⟨u,v,bh,bk,r⟩⟩

include real ad dc th in
theorem gh_flat_separate_comparison
    (table : GhFlatTable (M:=M) w R z f g S F Ω C D)
    (fn : ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y)
    (pc : GhBinaryTest Z w R θ (GhFlatCompare (M:=M) w R z f g S F Ω C)) :
    GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D) ∧
    GhBinaryTest Z w R θ (GhMixedEdge (M:=M) D D) := by
  constructor
  · apply gh_pc_congr Z (pc (gh_real_id Z real) (gh_real_id Z real))
    intro p _
    exact ⟨fun ⟨x,_,px,_⟩ => ⟨x,(table _ _).mpr px⟩,
      fun ⟨x,px⟩ => ⟨x,x,(table _ _).mp px,(table _ _).mp px,.inl rfl⟩⟩
  · intro p q pn qn
    apply gh_pc_congr Z (gh_pc_and Z real ad dc th (pc pn qn) (gh_pc_not Z real ad dc th
      (gh_pc_eq Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) pn qn)))
    intro i _
    constructor
    · rintro ⟨⟨x,y,px,qy,r⟩,ne⟩
      exact ⟨x,y,(table _ _).mpr px,(table _ _).mpr qy,r.resolve_left ne⟩
    · rintro ⟨x,y,px,qy,xy⟩
      refine ⟨⟨x,y,(table _ _).mp px,(table _ _).mp qy,.inr xy⟩,fun eq => ?_⟩
      have e := fn _ x y px (eq.symm ▸ qy)
      exact KP.mem_irrefl_d K y (e ▸ xy)

#print axioms gh_flat_pad_union
#print axioms gh_flat_unbounded_comparison
#print axioms gh_flat_separate_comparison
end UltimateL.Intro.RankMarker
