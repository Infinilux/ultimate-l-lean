import UltimateL_CaptureProtect
import UltimateL_NamedReduction
import UltimateL_WindowHull
import UltimateL_ChartNoFailure

/-!
# The ground obstruction via countable reflecting windows

Use an elementary extension having high ZFC windows only at the
image of δ, then take a countable hull containing all 24 original
coordinates. The generic filters are constructed only on the latter.
Neither the original ground nor its elementary extension has to be
well founded or countable. The remaining local hypothesis concerns
only availability of the side-poset data from such windows.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.CollapseTrace
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {k : Kind} {ω δ V P R κ p X Y Q T f b w : D.Domain}
    {φ : Matrix} {v : Fin 10 → D.Domain}

open UltimateL.Window
variable (cuts : ∀ (M : Structure.{u}) (CM : M.Models ZFC) d, Rich CM d → AdmitsCuts CM d)
include cuts

theorem rich_no_bad_chart (rich : Rich C δ)
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (hp : D.mem p P) (tr : D.TransitiveSet X)
    (closed : ∀ a r, D.mem a P → Fn0_d a X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω))
    (forced : ForcedChart D P R P p b X T f v)
    (nw : Name_d D P w)
    (rej : Rejects D P R P p φ (v 9) w) : False := by
  let ps : Fin 24 → D.Domain :=
    Fin.cases ω (Fin.cases δ (Fin.cases V (Fin.cases P (Fin.cases R (Fin.cases κ (Fin.cases p (Fin.cases X (Fin.cases Y (Fin.cases Q (Fin.cases T (Fin.cases f (Fin.cases b (Fin.cases w (v))))))))))))))
  obtain ⟨M,CM,⟨enum,onto⟩,j,pe,h,eq,hr⟩ := rich_hull C rich 24 ps
  let t := fun i : Fin 10 => h i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have et : (fun i => j (t i)) = v := funext fun i => eq i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have e0 : j (h 0) = ω := eq 0
  have e1 : j (h 1) = δ := eq 1
  have e2 : j (h 2) = V := eq 2
  have e3 : j (h 3) = P := eq 3
  have e4 : j (h 4) = R := eq 4
  have e5 : j (h 5) = κ := eq 5
  have e6 : j (h 6) = p := eq 6
  have e7 : j (h 7) = X := eq 7
  have e8 : j (h 8) = Y := eq 8
  have e9 : j (h 9) = Q := eq 9
  have e10 : j (h 10) = T := eq 10
  have e11 : j (h 11) = f := eq 11
  have e12 : j (h 12) = b := eq 12
  have e13 : j (h 13) = w := eq 13
  rw [←e1] at sc
  rw [←e0,←e1,←e2,←e3,←e4] at tower
  rw [←e6,←e3] at hp
  rw [←e7] at tr
  rw [←e3,←e7] at closed
  rw [←e7,←e3,←e8,←e9,←e10] at table
  rw [←e11,←e5] at box
  rw [←e5,←e1,←e0] at level
  rw [←e3,←e4,←e6,←e12,←e7,←e10,←e11,←et] at forced
  rw [←e3,←e13] at nw
  rw [←e3,←e4,←e6,←e13,←et] at rej
  have tr' : M.TransitiveSet (h 7) := fun x hx y hy =>
    (mem_iff pe _ _).mpr (tr _ ((mem_iff pe _ _).mp hx) _ ((mem_iff pe _ _).mp hy))
  have ZM := ZFC.models_zf_l CM
  exact countable_no_bad_chart_of_cuts CM enum onto (cuts M CM _ (hr _ e1))
    (reflect_sc C CM j pe sc) (reflect_tower C CM j pe tower hp)
    ((mem_iff pe _ _).mpr hp) tr' (reflect_graphs C CM j pe closed)
    (elementary_table ZM Z j pe table)
    (reflect_box C CM j pe box) (reflect_level C CM j pe level)
    (elementary_chart ZM Z j pe forced)
    ((elementary_name ZM Z j pe).mpr nw) (reflect_reject j pe rej)

theorem no_bad_chart_of_cuts
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (hp : D.mem p P) (tr : D.TransitiveSet X)
    (closed : ∀ a r, D.mem a P → Fn0_d a X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω))
    (forced : ForcedChart D P R P p b X T f v)
    (nw : Name_d D P w)
    (rej : Rejects D P R P p φ (v 9) w) : False := by
  obtain ⟨N,CN,j,pe,rich⟩ := elementary_extension C (inaccessible C sc).1
  exact protect_chart C CN j pe sc tower hp tr closed table box level forced nw rej
    (rich_no_bad_chart CN cuts rich)

variable {J : D.Domain → Prop}
local_alias "EJ" => extension_l D Z P R P J

theorem chart_maximality_of_cuts
    (sc : SupercompactAt I δ) (tower : Tower I k ω δ V P R)
    (gen : Generic_d D P R P J) (gp : J b)
    (tr : D.TransitiveSet X)
    (closed : ∀ p r, D.mem p P → Fn0_d p X r → D.mem r X)
    (table : Fe_table_d false X P X Y Q T)
    (en : D.Domain → EJ.Domain) (ground : ∀ x, Gval_d D P R P J x (en x))
    {H B C₀ q U r u : EJ.Domain}
    (hH : ∀ y, EJ.mem y H ↔ ∃ p, J p ∧ en p = y)
    (chart : Chart (en X) H (en T) (en f) B C₀ q U r u)
    (κ : D.Domain) {φ : Matrix}
    (box : ∀ t y, Rd_entry_d (M:=D) t y f → MatrixDirectedBox C φ κ y)
    (level : (k = .full → κ = δ ∨ D.IsCardinalSuccessor I κ ω) ∧
      (k = .countable → D.IsCardinalSuccessor I κ ω)) :
    Maximality.Sat EJ φ u := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,t,ha,forced,ta⟩ := original_chart Z tower.order gen en ground hH gp chart
  obtain ⟨p,w,hp,pa,nw,rej⟩ := common_rejection C tower.order gen ha φ ta bad
  have low := forced.strengthen Z tower.order (gen.proper _ ha).1
    (gen.proper _ hp).1 (gen.proper _ hp).2 pa
  exact no_bad_chart_of_cuts C cuts sc tower (gen.proper _ hp).1 tr closed table box level low nw rej

end UltimateL.CoveringInternal
