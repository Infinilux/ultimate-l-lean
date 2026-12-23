import UltimateL_WoodinGHVoteColumnCover

/-! A local transfer condition for a single evaluation. For a true
existential or a false universal we may use just one witness. A false
conjunction needs just one failing conjunct. Only the opposite two
quantifier cases can request a guard, at the current tuple. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

abbrev GhQueryCondition (M : Structure.{0}) :=
  ∀ {k}, Rt_form_m (k+1) → (Fin k → M.Domain) → Prop

def GhVoteReady (E R : M.Domain) (guard : GhQueryCondition M) :
    {k : Nat} → Rt_form_m k → (Fin k → M.Domain) → Prop
  | _, .neg p, v => GhVoteReady E R guard p v
  | _, .conj p q, v =>
    (GhVoteReady E R guard p v ∧ GhVoteReady E R guard q v) ∨
    (¬ Rt_truth_d E R p v ∧ GhVoteReady E R guard p v) ∨
    (¬ Rt_truth_d E R q v ∧ GhVoteReady E R guard q v)
  | _, .existsR p, v =>
    (∃ x, M.mem x R ∧ Rt_truth_d E R p (Fin.cases x v) ∧
      GhVoteReady E R guard p (Fin.cases x v)) ∨
    (guard p v ∧ ∀ x, M.mem x R → GhVoteReady E R guard p (Fin.cases x v))
  | _, .forallR p, v =>
    (∃ x, M.mem x R ∧ ¬ Rt_truth_d E R p (Fin.cases x v) ∧
      GhVoteReady E R guard p (Fin.cases x v)) ∨
    (guard (.neg p) v ∧ ∀ x, M.mem x R → GhVoteReady E R guard p (Fin.cases x v))
  | _, _, _ => True

def GhFixedAnswer (U R G f : M.Domain) : GhQueryCondition M :=
  fun p v => GhSliceLarge (M := M) U R G f
    (fun Y => ∃ x, M.mem x R ∧ Rt_truth_d Y R p (Fin.cases x v)) →
      ∃ x, M.mem x R ∧ GhSliceLarge (M := M) U R G f
        (fun Y => Rt_truth_d Y R p (Fin.cases x v))

variable (u : Maximal_d (ℳ := M) X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))

include Z u map red in
set_option maxHeartbeats 2600000 in
theorem gh_vote_of_ready {k} (p : Rt_form_m k) (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R)
    (ready : GhVoteReady (M := M) E R (GhFixedAnswer U R G f) p v) :
    Rt_truth_d E R p v ↔ GhSliceLarge (M := M) U R G f (fun Y => Rt_truth_d Y R p v) := by
  induction p with
  | falsum => exact (gh_slice_const Z u False).symm
  | equal i j => exact (gh_slice_const Z u (v i = v j)).symm
  | member i j => exact (gh_slice_const Z u (M.mem (v i) (v j))).symm
  | bounded φ cl d =>
    have eq (A B : M.Domain) :
        Rt_truth_d A R (.bounded φ cl d) v ↔ Rt_truth_d B R (.bounded φ cl d) v :=
      Formula.closed_env_l φ cl rfl
    constructor
    · intro h
      exact ⟨X,u.1.2.1,fun _ Y _ _ => (eq E Y).mp h⟩
    · intro h
      obtain ⟨_,Y,_,_,yes⟩ := gh_slice_witness Z u h
      exact (eq Y E).mp yes
  | holds i => exact gh_slice_atom Z map red (vr i)
  | neg p ih =>
    rw [GhVoteReady] at ready
    exact (not_congr (ih v vr ready)).trans (gh_slice_neg Z u p v).symm
  | conj p q ih jh =>
    rw [GhVoteReady] at ready
    rcases ready with ⟨a,b⟩|⟨no,a⟩|⟨no,b⟩
    · exact (and_congr (ih v vr a) (jh v vr b)).trans (gh_slice_and u).symm
    · exact iff_of_false (fun h => no h.1) fun h =>
        no ((ih v vr a).mpr (gh_slice_mono h (fun _ x => x.1)))
    · exact iff_of_false (fun h => no h.2) fun h =>
        no ((jh v vr b).mpr (gh_slice_mono h (fun _ x => x.2)))
  | existsR p ih =>
    rw [GhVoteReady] at ready
    rcases ready with ⟨x,xr,yes,a⟩|⟨guard,all⟩
    · have pass := (ih (Fin.cases x v) (Fin.cases xr vr) a).mp yes
      exact iff_of_true ⟨x,xr,yes⟩ (gh_slice_mono pass fun _ h => ⟨x,xr,h⟩)
    have step x (xr : M.mem x R) := ih (Fin.cases x v) (Fin.cases xr vr) (all x xr)
    constructor
    · rintro ⟨x,xr,h⟩
      exact gh_slice_mono ((step x xr).mp h) (fun _ hx => ⟨x,xr,hx⟩)
    · intro h
      obtain ⟨x,xr,hx⟩ := guard h
      exact ⟨x,xr,(step x xr).mpr hx⟩
  | forallR p ih =>
    rw [GhVoteReady] at ready
    rcases ready with ⟨x,xr,no,a⟩|⟨guard,all⟩
    · exact iff_of_false (fun h => no (h x xr)) fun h =>
        no ((ih (Fin.cases x v) (Fin.cases xr vr) a).mpr
          (gh_slice_mono h fun _ yes => yes x xr))
    have step x (xr : M.mem x R) := ih (Fin.cases x v) (Fin.cases xr vr) (all x xr)
    constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      have neg := (gh_slice_neg Z u (.forallR p) v).mpr bad
      obtain ⟨x,xr,miss⟩ := guard (gh_slice_mono neg (by
        intro Y no
        apply Classical.byContradiction
        intro none
        exact no (fun x xr => Classical.byContradiction fun notx => none ⟨x,xr,notx⟩)))
      exact (gh_slice_neg Z u p (Fin.cases x v)).mp miss ((step x xr).mp (h x xr))
    · intro h x xr
      exact (step x xr).mpr (gh_slice_mono h (fun _ yes => yes x xr))

#print axioms gh_vote_of_ready
end UltimateL.Intro.RankMarker
