import UltimateL_NamedDescent
import UltimateL_WindowHull
import UltimateL_NamedCuts
import UltimateL_CaptureProtect

/-! # Well-foundedness in each internal bounded quotient
No well-foundedness or ω-standardness of the original model is required.
Only a finite ground obstruction is moved to the elementary extension.
The original generic is neither enlarged nor replaced. -/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Sealing
open UltimateL.Prelim UltimateL.CollapseTrace UltimateL.Intro UltimateL.Seed

universe u
variable {D : Structure.{u}}


variable (C : D.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {k : Kind} {ω δ V P R p X Y Q T b : D.Domain} {v : Fin 4 → D.Domain}

theorem countable_no_descent_of_cuts
    (enum : Nat → D.Domain) (onto : Function.Surjective enum)
    (select : AdmitsCuts C δ) (sc : SupercompactAt I δ)
    (tower : Tower I k ω δ V P R) (hp : D.mem p P)
    (table : Fe_table_d false X P X Y Q T)
    (forced : ForcedDescent D P R p b X T v) : False := by
  let ps : Fin 7 → D.Domain := Fin.cases b (Fin.cases X (Fin.cases T v))
  obtain ⟨μ,B,base,lim,dm,_,ki,fi,_,tv⟩ := parameter_cut C tower.omega tower.limit.1 δ X p ps
  obtain ⟨θ,a,spec,_,_,_,_,J',O,real,K,s,h,eq⟩ := parameter_of_cuts C enum onto select sc tower
    hp lim dm base ki fi ps tv
  let t := fun i : Fin 4 => h i.succ.succ.succ
  have eb : (s.z.j (h 0)).val = b := eq 0
  have ex : (s.z.j (h 1)).val = X := eq 1
  have et : (s.z.j (h 2)).val = T := eq 2
  have ev : (fun i => (s.z.j (t i)).val) = v := funext fun i => eq i.succ.succ.succ
  apply s.descent_absurd real.toRankData (X:=h 1) (T:=h 2) (b:=h 0) (t:=t) (Y:=Y) (Q:=Q)
  · rw [spec.tower,ex,et]
    exact table
  · rw [spec.tower,spec.order,spec.condition,eb,ex,et,ev]
    exact forced

variable (cuts : ∀ (M : Structure.{u}) (CM : M.Models ZFC) d, Window.Rich CM d → AdmitsCuts CM d)
include cuts

theorem no_descent_rich
    (rich : Window.Rich C δ) (sc : SupercompactAt I δ)
    (tower : Tower I k ω δ V P R) (hp : D.mem p P)
    (table : Fe_table_d false X P X Y Q T)
    (forced : ForcedDescent D P R p b X T v) : False := by
  let ps : Fin 15 → D.Domain := Fin.cases ω (Fin.cases δ (Fin.cases V (Fin.cases P
    (Fin.cases R (Fin.cases p (Fin.cases X (Fin.cases Y
      (Fin.cases Q (Fin.cases T (Fin.cases b v))))))))))
  obtain ⟨M,CM,⟨enum,onto⟩,j,pe,h,eq,hr⟩ := Window.rich_hull C rich 15 ps
  let t := fun i : Fin 4 => h i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have et : (fun i => j (t i)) = v := funext fun i =>
    eq i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have e0 : j (h 0) = ω := eq 0
  have e1 : j (h 1) = δ := eq 1
  have e2 : j (h 2) = V := eq 2
  have e3 : j (h 3) = P := eq 3
  have e4 : j (h 4) = R := eq 4
  have e5 : j (h 5) = p := eq 5
  have e6 : j (h 6) = X := eq 6
  have e7 : j (h 7) = Y := eq 7
  have e8 : j (h 8) = Q := eq 8
  have e9 : j (h 9) = T := eq 9
  have e10 : j (h 10) = b := eq 10
  rw [←e1] at sc
  rw [←e0,←e1,←e2,←e3,←e4] at tower
  rw [←e5,←e3] at hp
  rw [←e6,←e3,←e7,←e8,←e9] at table
  rw [←e3,←e4,←e5,←e10,←e6,←e9,←et] at forced
  have ZM := ZFC.models_zf_l CM
  exact countable_no_descent_of_cuts CM enum onto (cuts M CM (h 1) (hr _ e1))
    (reflect_sc C CM j pe sc) (reflect_tower C CM j pe tower hp)
    ((mem_iff pe _ _).mpr hp) (elementary_table ZM Z j pe table)
    (elementary_descent ZM Z j pe forced)

variable {J : D.Domain → Prop} (tower : Tower I k ω δ V P R)
  (gen : Generic_d D P R P J)
local_alias "EJ" => extension_l D Z P R P J
include tower gen in
theorem bounded_quotient_of_cuts
    (sc : SupercompactAt I δ)
    {e : D.Domain → EJ.Domain} (inj : Function.Injective e)
    (full : ∀ x y, EJ.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d D P R P J x (e x))
    {A q B L : EJ.Domain} (quot : Fe_quotient_d Z (G:=J) e X A q B L) :
    Wf_rel_d B L := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨_,_,T,table⟩ := fe_table_exists_l Z false X P X
  obtain ⟨S,desc⟩ := descent_of_failure Z gen (preserves_zf_l tower.order Z gen)
    inj full hH table quot bad
  obtain ⟨p,t,hp,forced⟩ := force_descent Z tower.order gen e ground hH hb desc
  obtain ⟨N,CN,j,pe,rich⟩ := Window.elementary_extension C (inaccessible C sc).1
  exact protect_descent C CN j pe sc tower (gen.proper p hp).1 table forced
    (fun sc' tower' hp' table' forced' =>
      no_descent_rich CN cuts rich sc' tower' hp' table' forced')

end UltimateL.CoveringInternal
