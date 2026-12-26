import UltimateL_WoodinGHUBMeetingStationary

/-! From a point meeting dense families with genuine old conditions
to a generic filter over the entire original structure. The support
contains all subsets of the forcing, but need not contain all points
of the space as named parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {N : Structure.{0}} {j : M.Domain → N.Domain} (el : Elementary j)
    {X T P U Y : M.Domain} (pos : OpenPoset (M:=M) X T P U)
    {B x : N.Domain} (point : N.mem x (j X))
    (images : ∀ a, N.mem a B ↔ ∃ p, M.mem p Y ∧ j p = a)
    (all : ∀ D, M.MemberSubset D P → M.mem D Y)
    (hit : GhUBMeets (M:=N) (j P) B x)

set_predicate GhUBOverlap / ghUBOverlap_m (p q) in M :=
  ⟪∃ x ∈ p, x ∈ q⟫

set_predicate GhUBIntersect / ghUBIntersect_m (p q r) in M :=
  ⟪∀ x, x ∈ r ↔ x ∈ p ∧ x ∈ q⟫

include el in
theorem gh_ub_el_sub {p q : M.Domain} (pq : M.MemberSubset p q) : N.MemberSubset (j p) (j q) := by
  let ρ : Env M 2 := ⟨fun i => [p,q].get i,fun _ => p⟩
  exact (Formula.satisfies_subset_iff (image_env_l j ρ) (.bound 0) (.bound 1)).mp
    ((el _ ((Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩) ρ).mp
      ((Formula.satisfies_subset_iff ρ (.bound 0) (.bound 1)).mpr pq))

include el in
theorem gh_ub_el_overlap {p q : M.Domain} (xp : N.mem x (j p)) (xq : N.mem x (j q)) :
    ∃ y, M.mem y p ∧ M.mem y q := by
  let ρ : Env M 2 := ⟨fun i => [p,q].get i,fun _ => p⟩
  exact (ghUBOverlap_sat_l ρ (.bound 0) (.bound 1)).mp
    ((el _ (ghUBOverlap_m_freeClosed _ _ rfl rfl) ρ).mpr
      ((ghUBOverlap_sat_l (image_env_l j ρ) (.bound 0) (.bound 1)).mpr ⟨x,xp,xq⟩))

include el pos in
private theorem gh_ub_old_common {p q : M.Domain} (hp : M.mem p P) (hq : M.mem q P)
    (xp : N.mem x (j p)) (xq : N.mem x (j q)) :
    ∃ r, M.mem r P ∧ N.mem x (j r) ∧ Entry_d M r p U ∧ Entry_d M r q U := by
  obtain ⟨y,yp,yq⟩ := gh_ub_el_overlap el xp xq
  obtain ⟨r,rt,rw⟩ := pos.top.1.2.2 p ((pos.carrier p).mp hp).1 q ((pos.carrier q).mp hq).1
  have yr := (rw _ (pos.subset hp _ yp)).mpr ⟨yp,yq⟩
  have rp := (pos.carrier r).mpr ⟨rt,y,yr⟩
  have row : GhUBIntersect (M:=M) p q r := fun a => ⟨fun ar =>
    (rw a (pos.subset rp _ ar)).mp ar,fun h => (rw a (pos.subset hp _ h.1)).mpr h⟩
  let ρ : Env M 3 := ⟨fun i => [p,q,r].get i,fun _ => p⟩
  have out : GhUBIntersect (M:=N) (j p) (j q) (j r) :=
    (ghUBIntersect_sat_l (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((el _ (ghUBIntersect_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
        ((ghUBIntersect_sat_l ρ (.bound 0) (.bound 1) (.bound 2)).mpr row))
  exact ⟨r,rp,(out x).mpr ⟨xp,xq⟩,(pos.order _ _).mpr ⟨rp,hp,fun a ar => ((row a).mp ar).1⟩,
    (pos.order _ _).mpr ⟨rp,hq,fun a ar => ((row a).mp ar).2⟩⟩

include el images all hit in
theorem gh_ub_meet_old (mem : ∀ a b, N.mem (j a) (j b) ↔ M.mem a b)
    {D : M.Domain} (sub : M.MemberSubset D P) (dense : GhUBDenseFamily (M:=M) P D) :
    ∃ q, M.mem q P ∧ N.mem x (j q) ∧ M.mem q D := by
  let ρ : Env M 2 := ⟨fun i => [P,D].get i,fun _ => P⟩
  have full : GhUBDenseFamily (M:=N) (j P) (j D) :=
    (ghUBDenseFamily_sat_l (image_env_l j ρ) (.bound 0) (.bound 1)).mp
      ((el _ (ghUBDenseFamily_m_freeClosed _ _ rfl rfl) ρ).mp
        ((ghUBDenseFamily_sat_l ρ (.bound 0) (.bound 1)).mpr dense))
  obtain ⟨a,ab,ad,xa⟩ := hit _ ((images _).mpr ⟨D,all D sub,rfl⟩) full
  obtain ⟨q,_,rfl⟩ := (images _).mp ab
  have qd := (mem q D).mp ad
  exact ⟨q,sub q qd,xa,qd⟩

include Z el pos point images all hit in
theorem gh_ub_old_generic (mem : ∀ a b, N.mem (j a) (j b) ↔ M.mem a b) :
    Generic_d M P U P (fun p => M.mem p P ∧ N.mem x (j p)) := by
  refine ⟨fun p h => ⟨h.1,fun eq => KP.mem_irrefl_d K P (eq ▸ h.1)⟩,?_,?_,?_,?_⟩
  · obtain ⟨y,yx,_⟩ := gh_ub_el_overlap el point point
    exact ⟨X,(pos.carrier X).mpr ⟨pos.top.1.1,y,yx⟩,point⟩
  · intro p q gp hq pq
    exact ⟨hq,gh_ub_el_sub el ((pos.order p q).mp pq).2.2 x gp.2⟩
  · intro p q gp gq
    obtain ⟨r,hr,xr,rp,rq⟩ := gh_ub_old_common el pos gp.1 gq.1 gp.2 gq.2
    exact ⟨r,⟨hr,xr⟩,rp,rq⟩
  intro p gp D below
  obtainₛ H,read := ⟪q ∈ P | q ∈ D ∨ ¬ GhUBOverlap(p,q)⟫
  have dense : GhUBDenseFamily (M:=M) P H := by
    intro q hq
    by_cases ok : GhUBOverlap (M:=M) p q
    · obtain ⟨y,yp,yq⟩ := ok
      obtain ⟨r,hr,_,rp,rq⟩ := pos.common gp.1 hq yp yq
      obtain ⟨a,⟨ha,_,ar⟩,ad⟩ := below r ⟨hr,fun eq => KP.mem_irrefl_d K P (eq ▸ hr),rp⟩
      exact ⟨a,ha,(read a).mpr ⟨ha,.inl ad⟩,fun z za =>
        ((pos.order _ _).mp rq).2.2 z (((pos.order _ _).mp ar).2.2 z za)⟩
    exact ⟨q,hq,(read q).mpr ⟨hq,.inr ok⟩,fun _ h => h⟩
  obtain ⟨q,hq,xq,qh⟩ := gh_ub_meet_old el images all hit mem (fun q h => ((read q).mp h).1) dense
  exact ⟨q,⟨hq,xq⟩,((read q).mp qh).2.resolve_right fun bad => bad (gh_ub_el_overlap el gp.2 xq)⟩

#print axioms gh_ub_old_generic
end UltimateL.Intro.RankMarker
