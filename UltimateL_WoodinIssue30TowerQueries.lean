import UltimateL_WoodinIssue30FactorImage
/-!
# Steel 6.6: finite Skolem queries on precisely the inverse collapse image

A query records both the existence formula and its open instance.
The first produces an object of the small model. The second identifies
its actual property after mapping back to the background.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

structure MapOn (X : M.Domain) (Φ : List Lr_formula) (π : N.Domain → M.Domain) : Prop where
  range : ∀ z, M.mem z X ↔ ∃ x, π x = z
  mem : ∀ x y, N.mem x y ↔ M.mem (π x) (π y)
  inj : Function.Injective π
  sat : ∀ q ∈ Φ, ∀ ρ : Env N q.1, Formula.satisfies ρ q.2.val ↔
    Formula.satisfies (image_env_l π ρ) q.2.val

noncomputable def asks {n} (φ : UnarySchema n) : List Lr_formula :=
  [⟨n,.existsE φ.code.erase,by exact φ.code.closed⟩,⟨n+1,φ.code.erase,φ.code.closed⟩]

namespace MapOn
variable (f : MapOn X Φ π)
include f

theorem in_range (x) : M.mem (π x) X := (f.range _).mpr ⟨x,rfl⟩

theorem map_query {n} (φ : UnarySchema n) (q : ∀ r ∈ asks φ, r ∈ Φ)
    (ρ : Env N n) (x : N.Domain) :
    φ.denote ρ x ↔ φ.denote (image_env_l π ρ) (π x) := by
  have eq : image_env_l π (ρ.push x) = (image_env_l π ρ).push (π x) := by
    unfold image_env_l
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [UnarySchema.denote_iff,UnarySchema.denote_iff,←eq]
  exact f.sat _ (q _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (ρ.push x)

theorem query [Nonempty N.Domain] {n} (φ : UnarySchema n) (q : ∀ r ∈ asks φ, r ∈ Φ)
    (ρ : Env M n) (inside : ∀ j, M.mem (ρ.bound j) X)
    (wanted : ∃ z, φ.denote ρ z) : ∃ z, M.mem z X ∧ φ.denote ρ z := by
  obtain ⟨v,h⟩ := Classical.axiomOfChoice (fun j => (f.range _).mp (inside j))
  let η : Env N n := ⟨v,fun _ => Classical.choice (inferInstance : Nonempty N.Domain)⟩
  have same z : φ.denote (image_env_l π η) z ↔ φ.denote ρ z := by
    rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
    exact Formula.closed_env_l φ.code.erase φ.code.closed
      (funext (Fin.cases rfl h))
  have transfer := f.sat _ (q _ (List.mem_cons_self ..)) η
  change Formula.satisfies η (.existsE φ.code.erase) ↔
    Formula.satisfies (image_env_l π η) (.existsE φ.code.erase) at transfer
  rw [Formula.satisfies_exists_iff,Formula.satisfies_exists_iff] at transfer
  obtain ⟨z,hz⟩ := wanted
  obtain ⟨x,hx⟩ := transfer.mpr ⟨z,(UnarySchema.denote_iff _ _ _).mp ((same z).mpr hz)⟩
  exact ⟨π x,f.in_range x,(same _).mp ((f.map_query φ q η x).mp
    ((UnarySchema.denote_iff _ _ _).mpr hx))⟩

end MapOn


theorem mapped_factors {V : Structure.{0}} (C : V.Models ZFC)
    {w X Y : V.Domain} (hw : V.IsOmega w) (D : Collapses C w X Y Φ) :
    ∃ (π : D.left.Domain → V.Domain) (σ : D.right.Domain → V.Domain)
      (j : D.left.Domain → D.right.Domain),
      MapOn X Φ π ∧ MapOn Y Φ σ ∧ (∀ x, σ (j x) = π x) ∧
      (∀ x, Entry_d V x.val (π x) D.P) ∧ (∀ y, Entry_d V y.val (σ y) D.S) ∧
      (∀ x, Entry_d V x.val (j x).val D.J) := by
  obtain ⟨π,σ,j,cp,cs,triangle,p,s,g⟩ := D.factors hw
  refine ⟨π,σ,j,⟨?_,fun x y => D.ground.mem_l Z hw (p x) (p y),?_,cp⟩,
    ⟨?_,fun x y => D.tower.mem_l Z hw (s x) (s y),?_,cs⟩,triangle,p,s,g⟩
  · intro z
    constructor
    · intro zx
      obtain ⟨x,xw,xz⟩ := D.ontoW.2 z zx
      exact ⟨⟨x,xw⟩,D.ground.unique_l (p _) xz⟩
    · rintro ⟨x,rfl⟩
      exact D.ontoW.1.1.output_mem_of_pairMember (p x)
  · intro x y eq
    exact Subtype.ext (D.ground.inj_l (p x) (eq.symm ▸ (p y) : Entry_d V y.val (π x) D.P))
  · intro z
    constructor
    · intro zy
      obtain ⟨y,yk,yz⟩ := D.ontoK.2 z zy
      exact ⟨⟨y,yk⟩,D.tower.unique_l (s _) yz⟩
    · rintro ⟨y,rfl⟩
      exact D.ontoK.1.1.output_mem_of_pairMember (s y)
  · intro x y eq
    exact Subtype.ext (D.tower.inj_l (s x) (eq.symm ▸ (s y) : Entry_d V y.val (σ x) D.S))

#print axioms MapOn.query
#print axioms mapped_factors
end UltimateL.Intro.WeakCollapse.Steel66
