import UltimateL_WoodinIssue30ActualFilters
/-! # The actual ordinal-alphabet filter pushes into the full checked Lévy interval. -/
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

open UltimateL.Sealing
open OrdinaryTailProof
variable {O : Structure.{v}} {i : FullMap M O} {J₀' : O.Models ZF}
  {Q S F : M.Domain} {g₀ g₁ : M.Domain → Prop}

variable (C : M.Models ZFC) (z : N.Models ZF) (j : FullMap M N)
  {r : N.Domain}
include C z

theorem closed_push :
    Push_generic_d (j.map Q) (j.map S) (j.map F) (Em_generic_d j.map g₀) =
      Em_generic_d j.map (Push_generic_d Q S F g₀) := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx,p,b,⟨a,ha,rfl⟩,ab,bx⟩
    obtain ⟨c,hc,rfl⟩ := (j.full Q x).mp hx
    obtain ⟨a',b',old,eq,rfl⟩ := image_entry_pull_l k z.1 j.map j.inj j.full ab
    obtain rfl := j.inj eq
    exact ⟨c,⟨hc,_,_,ha,old,(link_entry k z.1 j b' c S).mpr bx⟩,rfl⟩
  · rintro ⟨a,⟨ha,p,b,hp,pb,ba⟩,rfl⟩
    exact ⟨j.mem.mpr ha,j.map p,j.map b,⟨p,hp,rfl⟩,(link_entry k z.1 j p b F).mp pb,
      (link_entry k z.1 j b a S).mp ba⟩

theorem checked_graph (d : Dmap_d P R P Q S Q F)
    (old : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (ord : ∀ p q, Entry_d N p q r ↔ N.mem p (j.map P) ∧ N.mem q (j.map P) ∧ N.MemberSubset q p) :
    Dmap_d (j.map P) r (j.map P) (j.map Q) (j.map S) (j.map Q) (j.map F) := by
  have eq (p q : N.Domain) : Entry_d N p q r ↔ Entry_d N p q (j.map R) := by
    constructor
    · intro h
      obtain ⟨hp,hq,sub⟩ := (ord p q).mp h
      obtain ⟨a,ha,rfl⟩ := (j.full P p).mp hp
      obtain ⟨b,hb,rfl⟩ := (j.full P q).mp hq
      exact (link_entry k z.1 j a b R).mp ((old a b).mpr
        ⟨ha,hb,(image_subset_iff_l j.map j.inj j.full).mp sub⟩)
    · intro h
      obtain ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l k z.1 j.map j.inj j.full h
      obtain ⟨ha,hb,sub⟩ := (old a b).mp ab
      exact (ord _ _).mpr ⟨j.mem.mpr ha,j.mem.mpr hb,
        (image_subset_iff_l j.map j.inj j.full).mpr sub⟩
  have m := checked_dense C z j d
  refine ⟨m.total,m.domain,m.functional,?_,?_,m.dense⟩
  · exact fun p q x y px qy pq => m.mono p q x y px qy ((eq p q).mp pq)
  · intro p q x y px qy cp
    obtain ⟨a,⟨ap,ne,le⟩,lq⟩ := m.compat p q x y px qy cp
    exact ⟨a,⟨ap,ne,(eq a p).mpr le⟩,(eq a q).mpr lq⟩

#print axioms checked_graph
#print axioms closed_push
end UltimateL.Intro.WeakCollapse.Steel66
