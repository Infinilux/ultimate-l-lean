import UltimateL_WoodinGHVoteLocal

/-! A failed transfer has a first offending quantifier. Its body
transfers correctly at each individual real. The existential query
has no witness in the original predicate but has witnesses on almost
all slices. This uses the actual reduction of the given predicate. -/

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

def GhSpuriousQuery (E U R G f : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∃ k, ∃ p : Rt_form_m (k+1), (⟨k,p⟩ : GhRealQuery) ∈ qs ∧
    ∃ v : Fin k → M.Domain, (∀ i, M.mem (v i) R) ∧
    (∀ y, M.mem y R → ¬ Rt_truth_d E R p (Fin.cases y v)) ∧
    (∀ y, M.mem y R → ¬ GhSliceLarge (M := M) U R G f
      (fun Y => Rt_truth_d Y R p (Fin.cases y v))) ∧
    GhSliceLarge (M := M) U R G f
      (fun Y => ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v))

theorem gh_spurious_mono {qs ts : List GhRealQuery} (sub : ∀ q, q ∈ qs → q ∈ ts)
    (h : GhSpuriousQuery (M := M) E U R G f qs) :
    GhSpuriousQuery (M := M) E U R G f ts := by
  obtain ⟨k,p,hp,rest⟩ := h
  exact ⟨k,p,sub _ hp,rest⟩

variable (u : Maximal_d (ℳ := M) X U)
    (map : Map (M := M) w R f)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
      (M.mem x E ↔ GhVote (M := M) G y U))


include Z u map red in
set_option maxHeartbeats 2100000 in
theorem gh_vote_without_spurious {k} (p : Rt_form_m k)
    (none : ¬ GhSpuriousQuery (M := M) E U R G f (ghRealQueries p))
    (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R) :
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
  | neg p ih => exact (not_congr (ih none v vr)).trans (gh_slice_neg Z u p v).symm
  | conj p q ih jh =>
    exact (and_congr (ih (fun bad => none (gh_spurious_mono (fun _ h => List.mem_append.mpr (.inl h)) bad)) v vr)
      (jh (fun bad => none (gh_spurious_mono (fun _ h => List.mem_append.mpr (.inr h)) bad)) v vr)).trans (gh_slice_and u).symm
  | existsR p ih =>
    have step x (xr : M.mem x R) := ih (fun bad => none (gh_spurious_mono (fun _ h => List.mem_cons_of_mem _ h) bad))
      (Fin.cases x v) (Fin.cases xr vr)
    constructor
    · rintro ⟨x,xr,h⟩
      exact gh_slice_mono ((step x xr).mp h) (fun _ hx => ⟨x,xr,hx⟩)
    · intro h
      apply Classical.byContradiction
      intro no
      have fail : ∀ x, M.mem x R → ¬ Rt_truth_d E R p (Fin.cases x v) :=
        fun x xr yes => no ⟨x,xr,yes⟩
      exact none ⟨_,p,List.mem_cons_self ..,v,vr,fail,
        fun x xr yes => fail x xr ((step x xr).mpr yes),h⟩
  | forallR p ih =>
    have step x (xr : M.mem x R) := ih (fun bad => none (gh_spurious_mono (fun _ h => List.mem_cons_of_mem _ h) bad))
      (Fin.cases x v) (Fin.cases xr vr)
    constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      have neg := (gh_slice_neg Z u (.forallR p) v).mpr bad
      have existsBad := gh_slice_mono neg (q := fun Y =>
        ∃ x, M.mem x R ∧ Rt_truth_d Y R (.neg p) (Fin.cases x v)) (by
          intro Y no
          apply Classical.byContradiction
          intro none
          exact no (fun x xr => Classical.byContradiction fun notx => none ⟨x,xr,notx⟩))
      exact none ⟨_,.neg p,List.mem_cons_self ..,v,vr,fun x xr miss => miss (h x xr),
        fun x xr miss => (gh_slice_neg Z u p (Fin.cases x v)).mp miss
          ((step x xr).mp (h x xr)),existsBad⟩
    · intro h x xr
      exact (step x xr).mpr (gh_slice_mono h (fun _ all => all x xr))

#print axioms gh_spurious_mono
#print axioms gh_vote_without_spurious
end UltimateL.Intro.RankMarker
