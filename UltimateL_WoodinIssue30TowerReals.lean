import UltimateL_WoodinIssue30SmallFactor
/-!
# Steel 6.5 input: the uncollapse does not move a real

Even for a nonstandard ambient model there is no appeal to external
induction on the natural numbers. We use the coded map and its range.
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


theorem all_numbers (hw : M.IsOmega w) (f : Lr_map_d k w W P Φ) :
    ∀ i, M.mem i w → Rd_entry_d (M:=M) i i P := by
  obtainₛ D, rule := ⟪i ∈ w | ¬ Rd_entry_d(i,i,P)⟫ using I
  intro i iw
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,nd,minimal⟩ := KP.mem_minimal_exists_d k ⟨i,(rule i).mpr ⟨iw,bad⟩⟩
  obtain ⟨nw,fail⟩ := (rule n).mp nd
  obtain ⟨m,nm⟩ := f.value_l (f.trans w f.omega n nw)
  apply fail
  suffices n = m by exact this ▸ nm
  rcases Internal.omega_cases_l k hw nw with empty|⟨a,aw,s⟩
  · let ρ : Env M 1 := ⟨fun _ => n,fun _ => n⟩
    let η : Env M 1 := ⟨fun _ => m,fun _ => n⟩
    let φ : Formula 1 1 := .forallMem (.bound 0) (.mem .newest .newest)
    have h := f.delta_l Z hw φ (by repeat' first | exact rfl | constructor) (.forallMem _ (.mem ..)) ρ η (fun _ => nm)
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_mem_iff] at h
    have no : ∀ y, ¬M.mem y m :=
      fun y ym => KP.mem_irrefl_d k y (h.mp (fun u un => False.elim (empty _ un)) y ym)
    exact Z.1.eq_of_same_members n m (fun y =>
      ⟨fun h => False.elim (empty y h),fun h => False.elim (no y h)⟩)
  · have fix : Rd_entry_d (M:=M) a a P := Classical.byContradiction
      (fun no => minimal a ((rule a).mpr ⟨aw,no⟩) ((s a).mpr (.inr (fun _ => Iff.rfl))))
    have delta {d} {φ : Formula 1 d} (d : φ.IsDelta0) (c : φ.FreeClosed) := f.delta_l Z hw φ c d
    have t : M.SuccessorOf m a := by
      transferₛ from s via delta using [nm,fix,KP.succ0_delta_l] reading KP.succ0_sat_l
    exact s.eq Z.1 t

theorem same_real (hw : M.IsOmega w) (f : Lr_map_d k w W P Φ)
    (e : Rd_entry_d (M:=M) x y P) :
    (Fn0_d (M:=M) w w x ↔ Fn0_d (M:=M) w w y) ∧
    (Fn0_d (M:=M) w w x → x = y) := by
  have hw' := f.omega_l Z hw
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := f.delta_l Z hw φ c d
  have law : Fn0_d (M:=M) w w x ↔ Fn0_d (M:=M) w w y := by
    constructor
    · intro h
      transferₛ from h via delta using [hw',e,fn0_delta_l] reading fn0_sat_l
    · intro h
      transferₛ from h via delta using [hw',e,fn0_delta_l] reading fn0_sat_l
  refine ⟨law,?_⟩
  intro hx
  have hy := law.mp hx
  have dig i j (wi : M.mem i w) (wj : M.mem j w) :
      Rd_entry_d (M:=M) i j x ↔ Rd_entry_d (M:=M) i j y := by
    have ei := all_numbers (C:=C) hw f i wi
    have ej := all_numbers (C:=C) hw f j wj
    constructor
    · intro h
      transferₛ from h via delta using [ei,ej,e,rd_entry0_delta_l] reading rd_entry0_sat_l
    · intro h
      transferₛ from h via delta using [ei,ej,e,rd_entry0_delta_l] reading rd_entry0_sat_l
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro px
    obtain ⟨i,iw,j,jw,ij⟩ := hx.1 p px
    obtain ⟨p',h,py⟩ := (dig i j iw jw).mp ⟨p,ij,px⟩
    exact I.unique h ij ▸ py
  · intro py
    obtain ⟨i,iw,j,jw,ij⟩ := hy.1 p py
    obtain ⟨p',h,px⟩ := (dig i j iw jw).mpr ⟨p,ij,py⟩
    exact I.unique h ij ▸ px

#print axioms same_real
end UltimateL.Intro.WeakCollapse.Steel66

namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open FiniteShell
variable {M : Structure.{0}} {C : M.Models ZFC} {w X Y : M.Domain} {Φ : List Lr_formula}

theorem same_tower_reals (D : Collapses C w X Y Φ) (hw : M.IsOmega w) (z : M.Domain)
    (real : Fn0_d (M:=M) w w z) : M.mem z D.K ↔ M.mem z Y := by
  constructor
  · intro zk
    obtain ⟨y,zy⟩ := D.tower.value_l zk
    have eq := (same_real (C:=C) hw D.tower zy).2 real
    exact eq.symm ▸ D.ontoK.1.1.output_mem_of_pairMember zy
  · intro zy
    obtain ⟨x,xk,xz⟩ := D.ontoK.2 z zy
    have f := same_real (C:=C) hw D.tower xz
    exact f.2 (f.1.mpr real) ▸ xk

#print axioms same_tower_reals
end UltimateL.Intro.WeakCollapse.Steel66
