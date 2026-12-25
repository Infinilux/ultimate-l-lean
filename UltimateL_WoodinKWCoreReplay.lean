import UltimateL_WoodinKWCoreInclusion
import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinDerivedHCSameReals

/-! Identify the old test inside the generated core universe and retain
the original witness as an actual member of its pointclass.  This does
not manufacture a bounded Hom* representation of that witness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro.WeakCollapse Internal
variable {N : Structure.{0}} (W : N.Models ZF)
set_option maxHeartbeats 1600000

def GhKWCoreReplay (j : FullMap N M) (A R : N.Domain) (Γ : M.Domain) : Prop :=
  ∃ U, ∃ t : Seed (M:=M) Γ (j.map R) U,
    let D := relativeModel Z U
    let B := la_model_zf_l U Z t.transitive
    let c : D.Domain := ⟨Γ,t.contains_left Z⟩
    ∃ k : FullMap N D, Im_d k.map ∧ (∀ x, (k.map x).val = j.map x) ∧
      k.map R = t.real Z ∧ (∃ s : N.Domain,
        Seed (M:=D) (k.map A) (t.real Z) (k.map s) ∧
        ∃ e : FullMap N (relativeModel B (k.map s)), Function.Surjective e.map ∧
          (∀ x, (e.map x).val = k.map x) ∧
          ∀ σ : Sentence, N.SatisfiesSentence σ ↔ (relativeModel B (k.map s)).SatisfiesSentence σ) ∧
      ∀ E, N.MemberSubset E R →
        D.mem (k.map E) c ∧ D.MemberSubset (k.map E) (t.real Z) ∧
        ∀ x f g, GhFixedGoal (M:=N) x f g E R ↔
          GhFixedGoal (M:=D) (k.map x) (k.map f) (k.map g) (k.map E) (t.real Z)

include W in
theorem gh_kw_core_replay (j : FullMap N M) (im : Im_d j.map)
    {A R S : N.Domain} (ar : N.MemberSubset A R) (a : Seed (M:=N) A R S)
    (all : ∀ x, La_d S x) {Γ : M.Domain}
    (cover : ∀ B, N.MemberSubset B R → M.mem (j.map B) Γ) :
    GhKWCoreReplay Z j A R Γ := by
  obtain ⟨U,t⟩ := seed_exists Z Γ (j.map R)
  obtain ⟨k,inner,sq,kr,ks,copy⟩ := gh_kw_nested_match Z W j im a all (cover _ ar) t
  refine ⟨U,t,k,inner,sq,kr,⟨S,ks,copy⟩,?_⟩
  intro E er
  refine ⟨show M.mem (k.map E).val Γ from (sq E).symm ▸ cover _ er,?_,?_⟩
  · rw [← kr]
    exact (image_subset_iff_l k.map k.inj k.full).mpr er
  · intro x f g
    unfold GhFixedGoal
    rw [← kr,rt_truth_of_full_real_set k]
    have eq : k.map ∘ (fun i : Fin 3 => [x,f,g].get i) =
        (fun i => [k.map x,k.map f,k.map g].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    rw [eq]
    exact Iff.rfl

#print axioms gh_kw_core_replay
end UltimateL.Intro.RankMarker
