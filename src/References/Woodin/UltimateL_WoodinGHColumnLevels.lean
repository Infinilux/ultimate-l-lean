import UltimateL_WoodinGHOriginalDiagonal
import UltimateL_WoodinGHLevelBoundary
import UltimateL_WoodinGHLocalCover
import UltimateL_WoodinGHSectionClosed

/-! Positive and negative tests for a fixed union length. The catalogue
may contain irrelevant sets. At each index one selected piece and one
exceptional point can be handled together. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ E A B C Y S D F H x p : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
private theorem gh_pc_optional {h : M.Domain → Prop} (no : ∀ x, ¬ h x) :
    GhPointclass Z w R θ h := by
  obtain ⟨z,e,_⟩ := real.1.1.1
  exact ⟨z,gh_presented_empty Z real ad dc th e,fun x _ => iff_of_false (e x) (no x)⟩

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_levels_of_catalogue (er : M.MemberSubset E R)
    (size : M.CardinalLessOrEqual J B κ) (exc : M.CardinalLessOrEqual J D κ)
    (hit : ∀ x, M.mem x E → M.mem x D ∨
      ∃ Y, M.mem Y B ∧ M.MemberSubset Y E ∧ GhPresented Z w R θ Y ∧ M.mem x Y) :
    GhLevelUnion Z w R θ κ E := by
  obtain ⟨F,fn,inj⟩ := size
  obtain ⟨G,gn,uniq⟩ := exc
  obtainₛ T,good := ⟪Y ∈ B | Y ⊆ E ∧ GhPresented(w,R,θ,Y)⟫ using J
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ V |
    (∃ Y ∈ T, rd_entry0_sat_l(Y,i,F) ∧ x ∈ Y) ∨ (x ∈ E ∧ rd_entry0_sat_l(x,i,G))⟫ using J
  have eq i (ik : M.mem i κ) x (xr : M.mem x R) :
      Rd_entry_d i x W ↔ (∃ Y, M.mem Y T ∧ Rd_entry_d Y i F ∧ M.mem x Y) ∨
        (M.mem x E ∧ Rd_entry_d x i G) :=
    (read i x).trans ((and_iff_right ((un _).mpr (.inl ik))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  refine ⟨W,?_,?_⟩
  · intro i ik A cell
    have left : GhPointclass Z w R θ (fun x => ∃ Y, M.mem Y T ∧ Rd_entry_d Y i F ∧ M.mem x Y) := by
      by_cases used : ∃ Y, M.mem Y T ∧ Rd_entry_d Y i F
      · obtain ⟨Y,yt,yi⟩ := used
        refine ⟨Y,((good Y).mp yt).2.2,fun x _ => ⟨fun xy => ⟨Y,yt,yi,xy⟩,?_⟩⟩
        rintro ⟨U,_,ui,xu⟩
        exact inj _ _ _ ui yi ▸ xu
      exact gh_pc_optional Z real ad dc th fun _ ⟨Y,yt,yi,_⟩ => used ⟨Y,yt,yi⟩
    have right : GhPointclass Z w R θ (fun x => M.mem x E ∧ Rd_entry_d x i G) := by
      by_cases used : ∃ x, M.mem x E ∧ Rd_entry_d x i G
      · obtain ⟨x,xe,xi⟩ := used
        refine gh_pc_congr Z (gh_pc_const Z real ad dc th
          (gh_pc_universe Z real ad dc th) (gh_real_id Z real) x) ?_
        intro y _
        change y = x ↔ _
        exact ⟨fun e => e.symm ▸ And.intro xe xi,fun h => uniq _ _ _ h.2 xi⟩
      exact gh_pc_optional Z real ad dc th fun x h => used ⟨x,h⟩
    apply gh_index_member Z real cell
    exact gh_pc_congr Z (gh_pc_or Z real ad dc th left right) fun x xf =>
      (eq i ik x ((real.2 x).mpr (fn0_function_l K xf))).symm
  intro x
  constructor
  · intro xe
    have xr := er x xe
    refine ⟨xr,?_⟩
    rcases hit x xe with xd|⟨Y,yb,safe,pres,xy⟩
    · obtain ⟨i,ik,xi⟩ := gn.2.2 x xd
      exact ⟨i,ik,(eq i ik x xr).mpr (.inr ⟨xe,xi⟩)⟩
    obtain ⟨i,ik,yi⟩ := fn.2.2 Y yb
    exact ⟨i,ik,(eq i ik x xr).mpr (.inl ⟨Y,(good Y).mpr ⟨yb,safe,pres⟩,yi,xy⟩)⟩
  rintro ⟨xr,i,ik,ix⟩
  rcases (eq i ik x xr).mp ix with ⟨Y,yt,_,xy⟩|⟨xe,_⟩
  · exact ((good Y).mp yt).2.1 x xy
  exact xe

include real ad dc th in
theorem gh_large_remainder (er : M.MemberSubset E R) (fail : ¬ GhLevelUnion Z w R θ κ E)
    (size : M.CardinalLessOrEqual J B κ) :
    ∃ D, M.MemberSubset D E ∧ ¬ M.CardinalLessOrEqual J D κ ∧
      ∀ Y, M.mem Y B → M.MemberSubset Y E → GhPresented Z w R θ Y →
        ∀ x, M.mem x D → ¬ M.mem x Y := by
  obtainₛ T,good := ⟪Y ∈ B | Y ⊆ E ∧ GhPresented(w,R,θ,Y)⟫ using J
  obtainₛ D,law := ⟪x ∈ E | ¬ ∃ Y ∈ T, x ∈ Y⟫
  refine ⟨D,fun x xd => ((law x).mp xd).1,?_,fun Y yb sub pres x xd xy =>
    ((law x).mp xd).2 ⟨Y,(good Y).mpr ⟨yb,sub,pres⟩,xy⟩⟩
  intro small
  apply fail
  apply gh_levels_of_catalogue Z real ad dc th er size small
  intro x xe
  by_cases h : ∃ Y, M.mem Y T ∧ M.mem x Y
  · obtain ⟨Y,yt,xy⟩ := h
    obtain ⟨yb,sub,pres⟩ := (good Y).mp yt
    exact .inr ⟨Y,yb,sub,pres,xy⟩
  exact .inl ((law x).mpr ⟨xe,h⟩)

include Z in
theorem gh_levels_of_local_cover (er : M.MemberSubset E R)
    (each : ∀ Y, M.mem Y B → GhPresented Z w R θ Y)
    (cov : LocalCover.Cover Z E B κ F) : GhLevelUnion Z w R θ κ E := by
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ V | ∃ Y, rd_entry0_sat_l(i,Y,F) ∧ x ∈ Y⟫ using J
  have eq i (ik : M.mem i κ) x (xr : M.mem x R) :
      Rd_entry_d i x W ↔ ∃ Y, Rd_entry_d i Y F ∧ M.mem x Y :=
    (read i x).trans ((and_iff_right ((un _).mpr (.inl ik))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  refine ⟨W,?_,?_⟩
  · intro i ik A cell
    obtain ⟨Y,yb,iy⟩ := cov.1.2.2 i ik
    have same : A = Y := by
      apply Z.1.eq_of_same_members
      intro x
      constructor
      · intro xa
        obtain ⟨xr,ix⟩ := (cell x).mp xa
        obtain ⟨U,iu,xu⟩ := (eq i ik x xr).mp ix
        exact cov.1.1.2 _ _ _ iu iy ▸ xu
      intro xy
      have xr := er x ((cov.2 x).mpr ⟨i,ik,Y,iy,xy⟩)
      exact (cell x).mpr ⟨xr,(eq i ik x xr).mpr ⟨Y,iy,xy⟩⟩
    exact same.symm ▸ each Y yb
  intro x
  exact ⟨fun xe => ⟨er x xe,(cov.2 x).mp xe |>.elim fun i h =>
    ⟨i,h.1,(eq i h.1 x (er x xe)).mpr h.2⟩⟩,
    fun ⟨xr,i,ik,ix⟩ => (cov.2 x).mpr ⟨i,ik,(eq i ik x xr).mp ix⟩⟩

include real ad dc th in
theorem gh_levels_modulo_small (er : M.MemberSubset E R) (sm : LocalCover.Small Z D)
    (hits : ∀ x, M.mem x E → ¬ M.mem x D →
      ∃ Y, M.MemberSubset Y E ∧ GhPresented Z w R θ Y ∧ Ob_d p Y ∧ M.mem x Y) :
    ∃ η, M.mem η θ ∧ GhLevelUnion Z w R θ η E := by
  obtainₛ U,pow := ⟪𝒫(E)⟫
  obtainₛ B,good := ⟪Y ∈ U | GhPresented(w,R,θ,Y)⟫ using J
  have safe Y (yb : M.mem Y B) := (pow Y).mp ((good Y).mp yb).1
  have one : LocalCover.Singletons (M := M) E B := by
    intro x xe
    obtainₛ Y,s := ⟪{x}⟫
    have sub : M.MemberSubset Y E := fun y hy => ((s y).mp hy).symm ▸ xe
    have pres := gh_presented_of_pc Z real (fun y hy => er y (sub y hy))
      (gh_pc_congr Z (gh_pc_const Z real ad dc th (gh_pc_universe Z real ad dc th)
        (gh_real_id Z real) x) fun y _ => (s y).symm)
    exact ⟨Y,(good Y).mpr ⟨(pow Y).mpr sub,pres⟩,s⟩
  obtain ⟨η,F,lt,cov⟩ := LocalCover.modulo_small Z (p := p) th er safe one sm
    (fun x xe miss => Classical.byContradiction fun no =>
      (hits x xe no).elim fun Y h => miss ⟨Y,(good Y).mpr ⟨(pow Y).mpr h.1,h.2.1⟩,h.2.2⟩)
  exact ⟨η,lt,gh_levels_of_local_cover Z er (fun Y yb => ((good Y).mp yb).2) cov⟩

#print axioms gh_levels_of_catalogue
#print axioms gh_large_remainder
#print axioms gh_levels_of_local_cover
#print axioms gh_levels_modulo_small
end UltimateL.Intro.RankMarker
