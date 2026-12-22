import UltimateL_Intro_Theta

/-!
# Reading L(A,ℝ) inside a second inner model

All models and ordinals are internal.  In particular, neither structure
is assumed to be externally well-founded.  Equality of two Jensen
domains is sufficient, even when their transitive seeds differ.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem nested_jensen (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {S : M.Domain} (hs : M.TransitiveSet S) (T : N.Domain)
    (eq : ∀ y, La_d S y ↔ La_d (e T) y) :
    ∃ f : (relativeModel Z S).Domain → N.Domain,
      ClassMap (M := N) (N := relativeModel Z S) jensenClass T f ∧
      ∀ x, e (f x) = x.val := by
  let K := ZF.models_kpi_l Z
  let L := ZF.models_kpi_l ZN
  let i : FullMap N M := ⟨e, inner.inj, inner.full⟩
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP ZN) (ZF.modelsKP Z) e inner.inj inner.full
  have each (x : (relativeModel Z S).Domain) : ∃ y, La_d T y ∧ e y = x.val := by
    obtain ⟨y, hy, ey⟩ := relative_member K L K (FullMap.identity M) i
      (fun α ha => by
        obtain ⟨β, hb⟩ := inner.ord _ ha
        exact ⟨β, ord.mpr (hb.symm ▸ ha), hb.symm⟩)
      (S := e T) (T := T) rfl ((eq _).mp x.property)
    exact ⟨y, hy, ey.symm⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
  have value x := (hf x).2
  refine ⟨f, ⟨?_, ?_, ?_⟩, value⟩
  · intro x y xy
    exact Subtype.ext ((value x).symm.trans ((congrArg e xy).trans (value y)))
  · intro x y
    rw [← i.mem, show i.map (f x) = x.val from value x, la_full_l S K hs x (e y)]
    exact ⟨fun ⟨z,hz,h⟩ => ⟨z,hz,inner.inj ((value z).trans h)⟩,
      fun ⟨z,hz,h⟩ => ⟨z,hz,(value z).symm.trans (congrArg e h)⟩⟩
  · intro y
    have iff : Member (M := N) jensenClass T y ↔ La_d T y := by
      simp only [Member, jensenClass, schema_eval, la_sat_l (ZF.modelsKP ZN)]
      rfl
    refine iff.trans ⟨?_, fun ⟨x, h⟩ => h ▸ (hf x).1⟩
    intro hy
    obtain ⟨z, hz, ez⟩ := relative_member L K K i (FullMap.identity M)
      (fun α ha => ⟨e α, ord.mp ha, rfl⟩) (T := e T) rfl hy
    exact ⟨⟨z, (eq _).mpr hz⟩, inner.inj ((value _).trans ez.symm)⟩

theorem Seed.image (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {A R T : N.Domain} (h : Seed (M := N) A R T) : Seed (M := M) (e A) (e R) (e T) := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨e p, image_pair_l e inner.full hp,
    Tc_d.image_l (ZF.models_kpi_l ZN) (ZF.models_kpi_l Z) e inner.inj inner.full ht⟩

namespace Seed
variable (Z : M.Models ZF) {A R S : M.Domain} (h : Seed (M := M) A R S)

include h Z

theorem contains_left : La_d S A := by
  obtain ⟨p,hp,ht⟩ := h
  let K := ZF.models_kpi_l Z
  exact la_transitive_l S K ht.1 (la_seed_l S K) (ht.1 _ ht.2.1 _ ((hp A).mpr (.inl rfl)))

theorem contains_right : La_d S R := by
  obtain ⟨p,hp,ht⟩ := h
  let K := ZF.models_kpi_l Z
  exact la_transitive_l S K ht.1 (la_seed_l S K) (ht.1 _ ht.2.1 _ ((hp R).mpr (.inr rfl)))

def real : (relativeModel Z S).Domain := ⟨R, h.contains_right Z⟩

end Seed

def ThetaAt (Z : M.Models ZF) {A R S : M.Domain} (h : Seed (M := M) A R S)
    (θ : M.Domain) : Prop :=
  ∃ β : (relativeModel Z S).Domain, β.val = θ ∧
    Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z h.transitive))) (h.real Z) β

end UltimateL.Intro
