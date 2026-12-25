import UltimateL_WoodinIssue30LadderTower
import UltimateL_WoodinIssue30InternalStable
/-!
# Compare a tower point with any ordinary prefix over the same ladder

The higher tower, the capturing table, the restriction law, and both
size estimates are derived, not hypotheses on the queried real.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

variable (s : Ladder k e j w Λ b X H G)
  (v : TowerView C w δ V Q (StageCut e G Q))
  (wd : Woodin_d I δ) (dl : M.mem δ Λ)
  (z : N.Models ZF) {D : N.Domain} (range : HasRange e D)
  (low : Levy Z w α A P R) (al : M.mem α Λ) {f : M.Domain → Prop}
  (gen : Generic_d M P R P f) (restr : ∀ p, f p ↔ M.mem p P ∧ N.mem (e.map p) H)
local_alias "L" => extension_l M Z P R P f
include s wd dl z range low al gen restr in
set_option maxHeartbeats 1300000 in
theorem Ladder.compare
    (i : FullMap M L) (check : ∀ p, Gval_d M P R P f p (i.map p))
    (d : FullMap L N) (over : ∀ a, d.map (i.map a) = e.map a)
    (m : FullMap v.ext N) (base : ∀ a, m.map (v.j.map a) = e.map a)
    {n : Nat} {φ : UnarySchema n} {a : Env M n}
    (stable : ∀ γ, M.mem γ Λ → Formula.satisfies ((a.push w).push γ) (issue30Stable_m φ))
    {y : L.Domain} {x : v.ext.Domain}
    (ry : Fn0_d (M:=L) (i.map w) (i.map w) y)
    (rx : Fn0_d (M:=v.ext) (v.j.map w) (v.j.map w) x)
    (same : d.map y = m.map x) :
    φ.denote (image_env_l i.map a) y ↔ φ.denote (image_env_l v.j.map a) x := by
  obtain ⟨γ,U,S,B,P',T,Y,gl,ag,dg,rd,⟨W,rW,cW,oW⟩,g,std,hit,table⟩ :=
    s.above α δ al dl
  obtain rfl := (((as_standard Z).mpr low).unique std).2
  obtain ⟨u,_⟩ := stage_view (C:=C) v.omega rd.1.1 rW cW oW g
  have sub := Ct_carrier_d.mono_l I v.carrier u.carrier
    (v_transitive_l I u.rank V (ZF.v_mem_l I Z v.rank u.rank dg))
  have cut p : StageCut e G Q p ↔ M.mem p Q ∧ StageCut e G U p :=
    ⟨fun h => ⟨h.2,h.1,sub p h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
  have key p : N.mem (e.map p) Y ↔ f p :=
    (hit _).trans ((and_congr_left' e.mem).trans (restr p).symm)
  exact u.compare_prefix rd.1.1 z e range v wd dg cut low ag gen (stage_realized z e G U)
    (fun a h => ((hit a).mp h).1) table key i check d over m base (stable γ gl) ry rx same

#print axioms Ladder.compare
end UltimateL.Intro.WeakCollapse.Steel66
