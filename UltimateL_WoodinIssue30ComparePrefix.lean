import UltimateL_WoodinIssue30UpperReads
/-!
# One and the same real in a lower tower and an ordinary prefix

The two forcings need not be mutually generic. Their extensions
compare via the actual coded higher tower. Its height bounds the
two quotient orders, and is not required to survive as a cardinal.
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

variable {N : Structure.{0}} (z : N.Models ZF) (e : FullMap M N)
  {D : N.Domain} (range : HasRange e D)

include z range in
theorem realize (coded : Realized e g) :
    ∃ d : FullMap u.ext N, ∀ a, d.map (u.j.map a) = e.map a := by
  obtain ⟨X,read⟩ := coded
  have sub : N.MemberSubset X (e.map P) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (read y).mp hy
    exact e.mem.mpr (u.generic.proper x hx).1
  have eq : (fun p => N.mem (e.map p) X) = g := by
    funext p
    apply propext
    exact (read _).trans ⟨by rintro ⟨a,hp,h⟩; exact e.inj h ▸ hp,fun hp => ⟨p,hp,rfl⟩⟩
  have witness := HasRange.extension z Z e range sub u.po (eq.symm ▸ u.generic)
  dsimp only at witness
  rw [eq] at witness
  obtain ⟨d,base⟩ := witness
  exact ⟨d,fun a => base _ _ (u.ground a)⟩

variable {δ V₀ P₀ α B : M.Domain} {G : M.Domain → Prop}
    (v : TowerView C w δ V₀ P₀ G) (wd₀ : Woodin_d I δ)
    (le : M.mem δ γ) (cut : ∀ p, G p ↔ M.mem p P₀ ∧ g p)
    (low : Levy Z w α B A S) (al : M.mem α γ)
    (gen : Generic_d M A S A h)
local_alias "L" => extension_l M Z A S A h

include u z range wd wd₀ le cut low al gen in
set_option maxHeartbeats 1250000 in
theorem compare_prefix (coded : Realized e g)
    {X : N.Domain} (sub : N.MemberSubset X (e.map A)) (tab : Table e A g X)
    (values : ∀ p, N.mem (e.map p) X ↔ h p)
    (i : FullMap M L) (check : ∀ p, Gval_d M A S A h p (i.map p))
    (d : FullMap L N) (over : ∀ a, d.map (i.map a) = e.map a)
    (m : FullMap v.ext N) (base : ∀ a, m.map (v.j.map a) = e.map a)
    {n : Nat} {φ : UnarySchema n} {a : Env M n}
    (stable : Formula.satisfies ((a.push w).push γ) (issue30Stable_m φ))
    {y : L.Domain} {x : v.ext.Domain}
    (ry : Fn0_d (M:=L) (i.map w) (i.map w) y)
    (rx : Fn0_d (M:=v.ext) (v.j.map w) (v.j.map w) x)
    (same : d.map y = m.map x) :
    φ.denote (image_env_l i.map a) y ↔ φ.denote (image_env_l v.j.map a) x := by
  obtain ⟨κ,ak,kg,wk,reg,_⟩ := woodin_inaccessible_above_l I C u.omega wd al
  have size := size_at C u.omega low (u.limit.1.mem al)
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive _ wk)⟩
    (reg.isCardinal.1.transitive _ ak)
  have size₀ := issue30_tower_size C u.omega wd₀ v.rank v.carrier
  obtain ⟨r,checks⟩ := u.realize z e range coded
  have small := u.table_factors wd (Levy.poset Z low) gen e X sub tab values
  have small₀ := u.cut_factors wd v.po v.generic cut
  obtain ⟨s,hs,lhs⟩ := u.read_through (Levy.poset Z low) gen φ a stable ⟨κ,kg,size⟩
    i check z.1 small r d (fun p => (checks p).trans (over p).symm) ry
  obtain ⟨t,ht,rhs⟩ := u.read_through v.po v.generic φ a stable ⟨δ,le,size₀⟩
    v.j v.ground z.1 small₀ r m (fun p => (checks p).trans (base p).symm) rx
  obtain rfl := r.inj (hs.trans (same.trans ht.symm))
  exact lhs.trans rhs.symm

#print axioms realize
#print axioms compare_prefix
end TowerView
end UltimateL.Intro.WeakCollapse.Steel66
