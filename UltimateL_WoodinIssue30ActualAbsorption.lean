import UltimateL_WoodinIssue30AbsorbStep
/-!
# Old table to actual prefix absorption: no extra upper generic supplied

The predicate h reads the chosen ambient prefix itself. We move the
same old table to the lower tower, bound the quotient there, build the
new collapse in the upper tower, and absorb without choosing h afresh.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


open UltimateL.Sealing
variable (hw : M.IsOmega w) (q : OnStages Φ)
  (t u : s.stages.Stage) (ut : D.left.mem u.height t.height)
local_alias "Lₜ" => s.localGround hw q t
local_alias "zₜ" => ZFC.models_zf_l (s.level_zfc hw q t)
local_alias "iₜ" => kp_pair_l (ZF.modelsKP zₜ)
local_alias "nₜ" => s.levelOmega hw q t
local_alias "Qᵤ" => s.localTower hw q t u ut
local_alias "Gᵤ" => s.localFilter hw q t u
local_alias "eₜ" => s.levelMap hw q t

variable (v : s.stages.Stage) (vt : D.left.mem v.height t.height)
    (uv : D.left.mem u.height v.height)
local_alias "Gᵥ" => s.localFilter hw q t v
local_alias "Fᵤ" => s.slice hw q t u ut
local_alias "Fᵥ" => s.slice hw q t v vt


theorem interpret_table (A : Lₜ.Domain) (x : M.Domain) (sub : M.MemberSubset x A.val) :
    Table D.groundMap (eₜ.map A) (s.lowFilter u) x ↔
      ∃ y, Fᵤ.ext.MemberSubset y (Fᵤ.j.map A) ∧
        ∀ p : Lₜ.Domain, Fᵤ.ext.mem (Fᵤ.j.map p) y ↔ M.mem p.val x := by
  have cut := Table.restrict (e:=D.groundMap) (i:=s.ambient hw q t)
    (s.level_zfc hw q t) s.native (s.level_rich hw q t) (fun _ => rfl)
    (G:=s.lowFilter u) A Qᵤ (fun _ h => h.2) x
  apply cut.trans
  apply (Table.subvalue zₜ Gᵤ (s.ambient hw q t) Fᵤ.po Fᵤ.generic A x sub).trans
  constructor
  · rintro ⟨j,y,gr,sub',read⟩
    have eq p := (gr p).unique_l Fᵤ.po zₜ Fᵤ.generic (Fᵤ.ground p)
    exact ⟨y,(eq A) ▸ sub',fun p => (eq p) ▸ read p⟩
  · rintro ⟨y,sub',read⟩
    exact ⟨Fᵤ.j,y,Fᵤ.ground,sub',read⟩

include uv in
theorem actual_absorption {A R : Lₜ.Domain} {H : M.Domain}
    (bound : M.mem A.val u.level.val) (O : Cond_order_d Lₜ A R A)
    (gen : Generic_d Lₜ A R A (fun p => M.mem p.val H)) (sub : M.MemberSubset H A.val)
    (read : Table D.groundMap (eₜ.map A) (s.lowFilter u) H) :
    Fᵤ.Absorbed Fᵥ O gen := by
  obtain ⟨Y,ys,hr⟩ := (s.interpret_table hw q t u ut A H sub).mp read
  obtain ⟨card,fit,small⟩ := s.tower_size hw q t u ut
  obtain ⟨μ,lt,size⟩ := small A bound
  exact Fᵤ.absorb Fᵥ uv (s.local_cut hw q t u ut v uv) O gen card fit lt size ys
    (fun p => (hr p).symm)

end SmallFactor
#print axioms SmallFactor.interpret_table
#print axioms SmallFactor.actual_absorption
end UltimateL.Intro.WeakCollapse.Steel66
