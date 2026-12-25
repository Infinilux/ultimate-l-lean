import UltimateL_WoodinIssue30ReadAtPrefix
import UltimateL_WoodinIssue30TwoStepFormula
import UltimateL_WoodinIssue30IntermediateQuotient
/-!
# Compare an arbitrary actual intermediate filter at one fixed higher tower

The quotient's true order has cardinal ≤ the checked height of the
upper tower. Hence the larger bound in the second step is essential.
All real comparisons will be over the same full ambient copy.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace TowerView
open SmallStep
variable {M : Structure.{0}} {C : M.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w γ V P A S : M.Domain} {g h : M.Domain → Prop}
    (u : TowerView C w γ V P g) (wd : Woodin_d I γ)
    (O : Cond_order_d M A S A) (gen : Generic_d M A S A h)
local_alias "L" => extension_l M Z A S A h
local_alias "W" => preserves_zf_l O Z gen

include wd in
theorem cut_factors (cut : ∀ p, h p ↔ M.mem p A ∧ g p) : u.Factors O gen := by
  let E := u.ext
  have z := ZFC.models_zf_l u.zfc
  have i := kp_pair_l (ZF.modelsKP z)
  obtain ⟨X,hx⟩ := represented Z u.po u.generic u.j u.ground
  let D := u.j.map A
  obtainₛ Y,hit := ⟪x ∈ D | x ∈ X⟫ using i
  refine u.factors O gen (issue30_tower_size C u.omega wd u.rank u.carrier)
    (fun p hp => ((hit p).mp hp).1) ?_
  intro p
  apply (hit _).trans
  apply Iff.trans _ (cut p).symm
  apply and_congr u.j.mem ((hx _).trans ?_)
  exact ⟨by rintro ⟨a,hp,eq⟩; exact u.j.inj eq ▸ hp,fun hp => ⟨p,hp,rfl⟩⟩

variable {n : Nat} (φ : UnarySchema n) (a : Env M n)
    (stable : Formula.satisfies ((a.push w).push γ) (issue30Stable_m φ))
    (size : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual I A μ)
    (i : FullMap M L) (check : ∀ p, Gval_d M A S A h p (i.map p))

include stable size check in
theorem factor_reads (f : u.Factors O gen) :
    ∃ r : FullMap L u.ext, (∀ p, r.map (i.map p) = u.j.map p) ∧
      ∀ y, Fn0_d (M:=L) (i.map w) (i.map w) y →
        (φ.denote (image_env_l i.map a) y ↔ φ.denote (image_env_l u.j.map a) (r.map y)) := by
  obtain ⟨j,own,B,R,K,ord,bound,gg,iso⟩ := f
  have eq : j.map = i.map := funext fun p => (own p).unique_l O Z gen (check p)
  rw [eq] at bound iso
  have tw := issue30Stable_sound C φ a w γ stable
  obtain ⟨r,inj,full,over,reads⟩ := issue30_two_step_reads C tw size O gen
    u.po u.generic u.j.map u.ground i.map check B R K ord bound gg iso
  exact ⟨⟨r,inj,full⟩,over,reads⟩

include stable size check in
theorem read_through {N : Structure.{0}} (ext : Extensional N)
    (f : u.Factors O gen) (d : FullMap u.ext N) (e : FullMap L N)
    (agree : ∀ p, d.map (u.j.map p) = e.map (i.map p))
    {y : L.Domain} (real : Fn0_d (M:=L) (i.map w) (i.map w) y) :
    ∃ z, d.map z = e.map y ∧
      (φ.denote (image_env_l i.map a) y ↔ φ.denote (image_env_l u.j.map a) z) := by
  obtain ⟨r,over,reads⟩ := u.factor_reads O gen φ a stable size i check f
  refine ⟨r.map y,SmallStep.same_real C i (r.composed d) e ?_ W ext real,reads _ real⟩
  exact fun p => (congrArg d.map (over p)).trans (agree p)


include wd in
theorem table_factors {N : Structure.{0}} (e : FullMap M N) (X : N.Domain)
    (sub : N.MemberSubset X (e.map A)) (tab : Table e A g X)
    (values : ∀ p, N.mem (e.map p) X ↔ h p) :
    u.Factors O gen := by
  obtain ⟨j,Y,gj,sy,read⟩ := (Table.subvalue Z g e u.po u.generic A X sub).mp tab
  have eq : j.map = u.j.map := funext fun p => (gj p).unique_l u.po Z u.generic (u.ground p)
  rw [eq] at sy read
  exact u.factors O gen (issue30_tower_size C u.omega wd u.rank u.carrier) sy
    (fun p => (read p).trans (values p))

#print axioms cut_factors
#print axioms factor_reads
#print axioms read_through
#print axioms table_factors
end TowerView
end UltimateL.Intro.WeakCollapse.Steel66
