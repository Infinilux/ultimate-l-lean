import UltimateL_WoodinGHConeGame
import YesMetaZFC.SetTheory.CountableChoice

/-! A fine measure on the power set of the reals, concentrating
on countable subsets. Its binary decision uses AD alone. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {ω R N P o a X G : M.Domain} (real : Baire_d J ω R)
    (np : Npair_d J ω N) (zero : ∀ z, ¬ M.mem z o) (ow : M.mem o ω)
    (resp : GhResponses (M := M) ω R P)

set_predicate GhBaseReal / ghBaseReal_m (ω R N P o c A) in M using Z :=
  ⟪∀ a X, GhGenerates(ω,R,N,P,o,a,X) → c ∈ X → X ∈ A⟫

set_predicate GhMartin / ghMartin_m (ω R N P o D U) in M using Z :=
  ⟪∀ A, A ∈ U ↔ A ⊆ D ∧ ∃ c ∈ R, GhBaseReal(ω,R,N,P,o,c,A)⟫

theorem gh_martin_exists (ω R N P o D : M.Domain) : ∃ U, GhMartin Z ω R N P o D U := by
  obtainₛ U,h := ⟪A ∈ 𝒫(D) | ∃ c ∈ R, GhBaseReal(ω,R,N,P,o,c,A)⟫
  exact ⟨U,h⟩

include real np ow zero in
theorem gh_pair_base {c d} (cr : M.mem c R) (dr : M.mem d R) :
    ∃ a, M.mem a R ∧ ∀ X, GhClosedReals Z ω R N P o X → M.mem a X → M.mem c X ∧ M.mem d X := by
  obtain ⟨s,su,sw⟩ := real.1.1.2 o ow
  have ne : s ≠ o := fun e => zero o (e ▸ su.predecessor_mem)
  obtainₛ (point) F,ff,h := ⟪i ∈ ω ↦ r ∈ R |
    (GhEqual(i,o) ∧ GhEqual(r,c)) ∨ (¬ GhEqual(i,o) ∧ GhEqual(r,d))⟫ using J
  case value =>
    intro i _
    by_cases eq : i = o
    · exact ⟨c,cr,.inl ⟨eq,rfl⟩,fun _ t => Eq.symm (t.resolve_right (fun v => v.1 eq)).2⟩
    · exact ⟨d,dr,.inr ⟨eq,rfl⟩,fun _ t => Eq.symm (t.resolve_left (fun v => eq v.1)).2⟩
  obtain ⟨a,ar,all⟩ := gh_pack_sequence Z (P := P) (o := o) real np (fn0_of_function_l K ff)
  exact ⟨a,ar,fun S cl ha =>
    ⟨all S cl ha o c ((h o c).mpr ⟨ow,.inl ⟨rfl,rfl⟩⟩),
     all S cl ha s d ((h s d).mpr ⟨sw,.inr ⟨ne,rfl⟩⟩)⟩⟩

variable {D U : M.Domain} (pow : M.IsPowerSetOf D R)
    (law : GhMartin Z ω R N P o D U)

include real np zero ow resp pow law in
theorem gh_martin_maximal (ad : AD_d J) : Maximal_d (ℳ := M) D U := by
  have sub x S (h : GhGenerates Z ω R N P o x S) := (pow S).mpr h.2.1.1
  have filt : IsFilter_d (ℳ := M) D U := by
    refine ⟨fun A h => ((law A).mp h).1,?_,?_,?_⟩
    · obtain ⟨a,ar,_⟩ := gh_hull_dichotomy Z real ow resp ad N D
      exact (law D).mpr ⟨fun _ h => h,a,ar,fun x S h _ => sub x S h⟩
    · intro A B au ab bd
      obtain ⟨_,c,cr,base⟩ := (law A).mp au
      exact (law B).mpr ⟨bd,c,cr,fun x S h cs => ab S (base x S h cs)⟩
    · intro A B au bu
      obtain ⟨l,c,cr,ca⟩ := (law A).mp au
      obtain ⟨_,d,dr,db⟩ := (law B).mp bu
      obtain ⟨a,ar,both⟩ := gh_pair_base Z (P := P) real np zero ow cr dr
      obtainₛ Y,r := ⟪x ∈ A | x ∈ B⟫
      refine ⟨Y,(law Y).mpr ⟨fun x h => l x ((r x).mp h).1,a,ar,?_⟩,
        fun x h => ((r x).mp h).1,fun x h => ((r x).mp h).2⟩
      intro x S h ax
      obtain ⟨cs,ds⟩ := both S h.2.1 ax
      exact (r S).mpr ⟨ca x S h cs,db x S h ds⟩
  have proper : Proper_d (ℳ := M) U := by
    intro A au
    obtain ⟨_,c,cr,base⟩ := (law A).mp au
    obtain ⟨S,h⟩ := gh_hull_exists Z (ω := ω) N P o cr
    exact ⟨S,base c S h h.1⟩
  apply maximal_of_decides_d K filt proper
  intro A B ax diff
  obtain ⟨c,cr,b,mono⟩ := gh_hull_dichotomy Z real ow resp ad N A
  by_cases hb : b
  · exact .inl ((law A).mpr ⟨ax,c,cr,fun x S h cs => (mono x S h cs).mpr hb⟩)
  · exact .inr ((law B).mpr ⟨fun x hx => ((diff x).mp hx).1,c,cr,
      fun x S h cs => (diff S).mpr ⟨sub x S h,fun sa => hb ((mono x S h cs).mp sa)⟩⟩)

#print axioms gh_martin_exists
#print axioms gh_pair_base
#print axioms gh_martin_maximal
end UltimateL.Intro.RankMarker
