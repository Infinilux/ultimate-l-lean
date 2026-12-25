import UltimateL_WoodinIssue30OrdinaryBound
/-!
# A finite test in W giving the precise bounded and dense requirements

The smaller model does not inherit all separation instances for free.
This one sentence supplies the old dense projection actually used.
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


open UltimateL.Sealing OrdinaryTailProof

set_predicate DenseFrom / denseFrom_m (P D p) in M :=
  ⟪∀ q ∈ P, p ⊆ q → ∃ r ∈ P, q ⊆ r ∧ r ∈ D⟫

set_predicate Matched / matched_m (B P D q) in M :=
  ⟪∃ r ∈ P, r ∈ D ∧ ∀ d ∈ B, d ⊆ r → d ⊆ q⟫

section
variable (J : M.Models KP)
set_predicate PrefixTasks / prefixTasks_m (a:2) bound in M using J :=
  ⟪∀ X P R, Standard(a[0] ,a[1] ,X,P,R) →
    (∀ p ∈ P, ∃ β ∈ a[1] , ∃ A B S, Standard(a[0] ,β,A,B,S) ∧ p ∈ B) ∧
    (∀ α ∈ a[1] , ∀ A B S, Standard(a[0] ,α,A,B,S) →
      ∀ p ∈ B, ∀ D, DenseFrom(P,D,p) → ∃ E, DenseFrom(B,E,p) ∧ ∀ q ∈ E, Matched(B,P,D,q))⟫
end
noncomputable def prefixQ : Lr_formula := ⟨2,prefixTasks_m,prefixTasks_m_freeClosed⟩

theorem dense_from {J : M.Models KP} {a p : M.Domain} (h : Standard J w a X P R) (hp : M.mem p P) :
    DenseFrom P D p ↔ Dense_d M P R P (fun r => M.mem r D) p := by
  constructor
  · intro d q below
    obtain ⟨r,hr,qr,rd⟩ := d q below.1 ((h.2.2 q p).mp below.2.2).2.2
    exact ⟨r,⟨hr,fun e => KP.mem_irrefl_d J P (e ▸ hr),
      (h.2.2 _ _).mpr ⟨hr,below.1,qr⟩⟩,rd⟩
  · intro d q hq pq
    obtain ⟨r,below,rd⟩ := d q ⟨hq,fun e => KP.mem_irrefl_d J P (e ▸ hq),
      (h.2.2 _ _).mpr ⟨hq,hp,pq⟩⟩
    exact ⟨r,below.1,((h.2.2 _ _).mp below.2.2).2.2,rd⟩

theorem project_dense (C : M.Models ZFC)
    (lim : M.IsLimitOrdinal Λ) {α A B S p : M.Domain}
    (high : Levy Z w Λ X P R) (low : Levy Z w α A B S)
    (al : M.mem α Λ) (d : DenseFrom P D p) :
    ∃ E, DenseFrom B E p ∧ ∀ q, M.mem q E → Matched B P D q := by
  obtainₛ E,read := ⟪q ∈ B | Matched(B,P,D,q)⟫
  refine ⟨E,?_,fun q h => ((read q).mp h).2⟩
  intro a ha pa
  have sub := ((as_standard Z).mpr low).subset ((as_standard Z).mpr high)
    (lim.1.transitive α al)
  obtain ⟨r,hr,ar,rd⟩ := d a (sub a ha) pa
  obtain ⟨Y,T,tail⟩ := ordinary_tail_exists C A P
  obtain ⟨q,t,hq,ht,join⟩ := ordinary_split C low high tail (lim.1.mem al) hr
  have include_low (b : M.Domain) (hb : M.mem b B) (br : M.MemberSubset b r) :
      M.MemberSubset b q :=
    fun x hx => (join_front tail ht join (old_front C low hb hx)).mp (br x hx)
  exact ⟨q,hq,include_low a ha ar,(read _).mpr ⟨hq,r,hr,rd,include_low⟩⟩


def Schedulable (K : N.Models KP) (w L₀ : N.Domain) :=
  ∀ X P R, Standard K w L₀ X P R →
    (∀ p, N.mem p P → ∃ β, N.mem β L₀ ∧ ∃ A B S, Standard K w β A B S ∧ N.mem p B) ∧
    (∀ α, N.mem α L₀ → ∀ A B S, Standard K w α A B S →
      ∀ p, N.mem p B → ∀ D, DenseFrom P D p →
        ∃ E, DenseFrom B E p ∧ ∀ q, N.mem q E → Matched B P D q)

theorem ambient_tasks (C : M.Models ZFC) (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) :
    Schedulable k w Λ := by
  intro X P R h
  have high := (as_standard Z).mp h
  constructor
  · intro p hp
    obtain ⟨β,bl,whereP⟩ := ordinary_bound C hw lim high hp
    obtain ⟨A,B,S,lev⟩ := levy_exists Z w β
    exact ⟨β,bl,A,B,S,(as_standard Z).mpr lev,whereP A B S lev⟩
  · intro α al A B S low p _ D dense
    exact project_dense C lim high ((as_standard Z).mp low) al dense

include C in
theorem MapOn.tasks (f : MapOn X Φ π) (test : prefixQ ∈ Φ)
    (K : N.Models KP) (n l : N.Domain) (hw : M.IsOmega (π n)) (lim : M.IsLimitOrdinal (π l)) :
    Schedulable K n l := by
  let ρ : Env N 2 := ⟨Fin.cases n (fun _ => l),fun _ => n⟩
  have e := f.sat prefixQ test ρ
  change Formula.satisfies ρ prefixTasks_m ↔ Formula.satisfies (image_env_l π ρ) prefixTasks_m at e
  rw [prefixTasks_sat_l K,prefixTasks_sat_l k] at e
  exact e.mpr (ambient_tasks C hw lim)

#print axioms MapOn.tasks
#print axioms project_dense
end UltimateL.Intro.WeakCollapse.Steel66
