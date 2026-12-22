import UltimateL_SteelDrops

/-! Coding indexed systems and choosing whole families in the model. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v t
variable {M : Structure.{u}} {D : Structure.{v}} {ι : Type t}

/-- In addition to the external parametrization there must be ONE graph
inside the structure, with a set bounding its values. -/
def Coded (T : M.Domain) (r b : ι → M.Domain) : Prop :=
  ∃ Y F, Fn0_d (M := M) T Y F ∧ ∀ n, Rd_entry_d (M := M) (r n) (b n) F

def Covers (T : M.Domain) (r : ι → M.Domain) : Prop :=
  ∀ x, M.mem x T → ∃ n, r n = x

def Descent (T X : M.Domain) (r ν : ι → M.Domain) (next : ι → ι → Prop)
    (p : ι → ι → M.Domain) : Prop :=
  ∃ Y f, M.IsOrdinal Y ∧ Coded (M := M) T r f ∧
    (∀ n, Fn0_d (M := M) X Y (f n)) ∧
    ∀ n m, next n m → Drops (M := M) (ν m) (p n m) (f n) (f m)

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {T S X Y : M.Domain} {r b f ν : ι → M.Domain}

include C in
theorem choose_rows {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    (cover : Covers (M := M) T r) (inside : ∀ n, M.mem (r n) T)
    (total : ∀ n, ∃ y, M.mem y S ∧ φ.denote ρ (r n) y) :
    ∃ h, Coded (M := M) T r h ∧ ∀ n, M.mem (h n) S ∧ φ.denote ρ (r n) (h n) := by
  obtain ⟨H,fn,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X := T) (Y := S) (by
    intro x hx
    obtain ⟨n,rfl⟩ := cover x hx
    exact total n)
  have point n := fn.2.2 (r n) (inside n)
  let h n := Classical.choose (point n)
  have read n := Classical.choose_spec (point n)
  exact ⟨h,⟨S,H,fn0_of_function_l (ZF.modelsKP Z) fn,fun n => (read n).2⟩,
    fun n => ⟨(read n).1,law _ _ (read n).2⟩⟩

include C in
theorem choose_agreement (cover : Covers (M := M) T r)
    (measures : Coded (M := M) T r ν) (functions : Coded (M := M) T r f)
    (total : ∀ n, ∃ h, M.mem h S ∧ Agree (M := M) (ν n) (f n) h) :
    ∃ h, Coded (M := M) T r h ∧ ∀ n, M.mem (h n) S ∧ Agree (M := M) (ν n) (f n) (h n) := by
  obtain ⟨_,A,fa,ra⟩ := measures
  obtain ⟨_,B,fb,rb⟩ := functions
  let ρ : Env M 2 := ⟨fun i => [A,B].get i,fun _ => T⟩
  let φ : BinarySchema 2 := {code := closedₛ set[4] ⟪∃ a b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,a,⌜(.bound 2 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,b,⌜(.bound 3 : Term 4)⌝ₛ) ∧
    ⌜agree_m⌝ₚ(a,b,⌜(.newest : Term 4)⌝ₛ)⟫}
  have sat n y : φ.denote ρ (r n) y ↔ Agree (M := M) (ν n) (f n) y := by
    have aux : φ.denote ρ (r n) y ↔ ∃ a b, Rd_entry_d (M := M) (r n) a A ∧
        Rd_entry_d (M := M) (r n) b B ∧ Agree (M := M) a b y := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1,agree_sat_l Z.1,Definitional.Term.eval_weaken]
      rfl
    refine aux.trans ⟨?_,fun h => ⟨_,_,ra n,rb n,h⟩⟩
    rintro ⟨a,b,ia,ib,h⟩
    rw [← unique_edge fa ia (ra n),← unique_edge fb ib (rb n)]
    exact h
  obtain ⟨h,code,law⟩ := choose_rows C φ ρ cover (fun n => (fa.bound_l (ra n)).1) (S := S)
    (fun n => (total n).imp fun y hy => ⟨hy.1,(sat n y).mpr hy.2⟩)
  exact ⟨h,code,fun n => ⟨(law n).1,(sat n _).mp (law n).2⟩⟩

include C in
theorem compose_rows {H : M.Domain} (cover : Covers (M := M) T r)
    (functions : Coded (M := M) T r f)
    (hh : Fn0_d (M := M) S X H) (ff : ∀ n, Fn0_d (M := M) X Y (f n)) :
    ∃ h, Coded (M := M) T r h ∧ ∀ n, Cp0_d (M := M) S X Y H (f n) (h n) := by
  obtain ⟨_,A,fa,ra⟩ := functions
  obtain ⟨B,pool⟩ := ZF.exists_functionSpace Z I S Y
  let ρ : Env M 5 := ⟨fun i => [A,S,X,Y,H].get i,fun _ => T⟩
  let φ : BinarySchema 5 := {code := closedₛ (.existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3))
    (cp0_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1))))}
  have sat n y : φ.denote ρ (r n) y ↔ Cp0_d (M := M) S X Y H (f n) y := by
    have aux : φ.denote ρ (r n) y ↔ ∃ a, Rd_entry_d (M := M) (r n) a A ∧
        Cp0_d (M := M) S X Y H a y := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1,cp0_sat_l Z.1]
      rfl
    refine aux.trans ⟨?_,fun h => ⟨_,ra n,h⟩⟩
    rintro ⟨a,ia,h⟩
    rw [← unique_edge fa ia (ra n)]
    exact h
  obtain ⟨h,code,law⟩ := choose_rows C φ ρ cover (fun n => (fa.bound_l (ra n)).1) (S := B) (by
    intro n
    obtain ⟨y,hy⟩ := cp0_exists_l (ZF.modelsKP Z) hh (ff n)
    exact ⟨y,(pool y).mpr (fn0_function_l (ZF.modelsKP Z) hy.1),(sat n y).mpr hy⟩)
  exact ⟨h,code,fun n => (sat n _).mp (law n).2⟩

theorem Coded.map (z : M.Models ZF) (zd : D.Models ZF) (e : FullMap M D)
    (code : Coded (M := M) T r b) :
    Coded (M := D) (e.map T) (fun n => e.map (r n)) (fun n => e.map (b n)) := by
  obtain ⟨Y,F,fn,read⟩ := code
  exact ⟨_,_,(fe_fn_image_l z.1 zd.1 e.map e.inj e.full T Y F).mp fn,
    fun n => mapped_edge e (read n)⟩

theorem retarget_code {H : M.Domain} (cover : Covers (M := M) T r)
    (code : Coded (M := M) T r b) (into : ∀ n, M.mem (b n) H) :
    ∃ F, Fn0_d (M := M) T H F ∧ ∀ n, Rd_entry_d (M := M) (r n) (b n) F := by
  obtain ⟨Y,F,fn,read⟩ := code
  refine ⟨F,fn.retarget_l ?_,read⟩
  intro x y xy
  obtain ⟨n,rfl⟩ := cover x (fn.bound_l xy).1
  exact unique_edge fn (read n) xy ▸ into n

end UltimateL.Sealing.Measure
