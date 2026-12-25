import UltimateL_WoodinIssue30SeedRead
/-!
# Steel 6.5: no extra real is read by the bounded generics

All old coordinates of an arbitrary bounded check name are captured by
one formula over the same Y. This proves the reverse inclusion.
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

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


variable {Q τ : M.Domain}
include C in
theorem SeedReading.unique (hx : SeedReading (M:=M) w t Q a τ x)
    (hy : SeedReading (M:=M) w t Q a τ y) : x = y := by
  apply Z.1.eq_of_same_members
  intro z
  constructor
  · intro zx
    obtain ⟨i,iw,j,jw,pair⟩ := hx.1.1 z zx
    obtain ⟨z',pair',zy⟩ := (hy.2 i iw j jw).mpr ((hx.2 i iw j jw).mp ⟨z,pair,zx⟩)
    exact I.unique pair' pair ▸ zy
  · intro zy
    obtain ⟨i,iw,j,jw,pair⟩ := hy.1.1 z zy
    obtain ⟨z',pair',zx⟩ := (hx.2 i iw j jw).mpr ((hy.2 i iw j jw).mp ⟨z,pair,zy⟩)
    exact I.unique pair' pair ▸ zx

namespace TraceStages
variable (s : TraceStages C w Λ V b X π K) {O : Structure.{v}} {σ : O.Domain → M.Domain}

theorem image_of_named (p : Prepared C w Λ V θ H b χ L B X) (left : MapOn X Φ π)
    (right : MapOn Y Φ σ) (q : OnStages Φ) (accept : acceptQ ∈ Φ)
    (tests : ∀ r ∈ asks seedReading, r ∈ Φ)
    (im : Image C w Λ H X Y) (sub : M.MemberSubset X Y)
    (real : Fn0_d (M:=M) w w x) (named : s.Named x) : M.mem x Y := by
  obtain ⟨r,a,D,τ,_,_,_,_,_,read⟩ := named
  have dl := (left.mem _ _).mp r.below
  rw [s.parameters.2.1] at dl
  obtain ⟨t,hit⟩ := sp_inter_exists_l k (π r.level) X
  have ty := p.image_seed im dl (left.in_range r.height) (r.actual left q).2 hit
  have old i (iw : M.mem i w) : ∃ j, N.mem j s.n ∧ π j = i := by
    obtain ⟨j,rfl⟩ := (left.range i).mp (p.numbers.2 i iw)
    refine ⟨j,(left.mem _ _).mpr ?_,rfl⟩
    rwa [s.parameters.1]
  have hx : SeedReading (M:=M) w t (π r.Q) (π a) (π τ) x := by
    refine ⟨real,?_⟩
    intro i iw j jw
    obtain ⟨u,uw,rfl⟩ := old i iw
    obtain ⟨v,vw,rfl⟩ := old j jw
    exact (read u uw v vw).trans (r.read p left q accept hit a τ u v).symm
  let ρ : Env M 5 := ⟨fun i => [w,t,π r.Q,π a,π τ].get i,fun _ => w⟩
  have wy := sub w p.numbers.1
  have lift z := sub _ (left.in_range z)
  have inside : ∀ i, M.mem (ρ.bound i) Y := Fin.cases wy (Fin.cases ty
    (Fin.cases (lift r.Q) (Fin.cases (lift a) (Fin.cases (lift τ) (fun i => i.elim0)))))
  obtain ⟨y,yy,hy⟩ := right.exists_in seedReading tests ρ inside w wy
    (SeedReading (M:=M) w t (π r.Q) (π a) (π τ))
    (by intro z; simp only [seedReading,schema_eval,seedReading_sat_l Z.1];rfl) ⟨x,hx⟩
  exact SeedReading.unique (C:=C) hy hx ▸ yy
end TraceStages

#print axioms TraceStages.image_of_named
end UltimateL.Intro.WeakCollapse.Steel66
