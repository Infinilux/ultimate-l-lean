import ColumnActualFactorCollapse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)

def bindFinite {d : Nat} : (n : Nat) → Formula 1 (d+n) → Formula 1 d
  | 0,p => p
  | n+1,p => bindFinite n (.existsE p)

def finiteEnv {d n : Nat} (ρ : Env M d) (u : Fin n → M.Domain) : Env M (d+n) :=
  ⟨fun i => if h : i.val<n then u ⟨i.val,h⟩ else ρ.bound ⟨i.val-n,by omega⟩,ρ.free⟩

theorem finiteEnv_zero {d} (ρ : Env M d) (u : Fin 0 → M.Domain) : finiteEnv ρ u=ρ := by
  cases ρ with
  | mk b f =>
    congr

theorem finiteEnv_succ {d n} (ρ : Env M d) (u : Fin (n+1) → M.Domain) :
    finiteEnv ρ u = (finiteEnv ρ (fun i : Fin n=>u i.succ)).push (u 0) := by
  rw [finiteEnv, finiteEnv, Env.push, Env.mk.injEq]
  constructor
  · funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · have hj : j.val < d+n := j.isLt
      change (if h : j.val+1<n+1 then u ⟨j.val+1,h⟩ else ρ.bound ⟨j.val+1-(n+1),by omega⟩) =
        (if h : j.val<n then u ⟨j.val+1,by omega⟩ else ρ.bound ⟨j.val-n,by omega⟩)
      by_cases h : j.val<n
      · rw [dite_eq_left (show j.val+1<n+1 by omega),dite_eq_left h]
      · rw [dite_eq_right (show ¬j.val+1<n+1 by omega),dite_eq_right h]
        congr 2
        omega
  · rfl

theorem bindFinite_closed {d n} {p : Formula 1 (d+n)} (cl : p.FreeClosed) :
    (bindFinite n p).FreeClosed := by
  induction n with
  | zero => exact cl
  | succ n ih => exact ih cl

theorem bindFinite_read {d n} (ρ : Env M d) (p : Formula 1 (d+n)) :
    Formula.satisfies ρ (bindFinite n p) ↔ ∃ u : Fin n → M.Domain,Formula.satisfies (finiteEnv ρ u) p := by
  induction n with
  | zero =>
    simp only [bindFinite]
    exact ⟨fun h=>⟨Fin.elim0,(finiteEnv_zero ρ Fin.elim0).symm ▸ h⟩,fun ⟨u,h⟩=>finiteEnv_zero ρ u ▸ h⟩
  | succ n ih =>
    rw [bindFinite,ih]
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨v,hv⟩ := (Formula.satisfies_exists_iff _ _).mp h
      let w : Fin (n+1) → M.Domain := Fin.cases v u
      exact ⟨w,(finiteEnv_succ ρ w).symm ▸ hv⟩
    · rintro ⟨u,h⟩
      exact ⟨fun i=>u i.succ,(Formula.satisfies_exists_iff _ _).mpr ⟨u 0,finiteEnv_succ ρ u ▸ h⟩⟩

def finiteConj {d : Nat} : (n : Nat) → (Fin n → Formula 1 d) → Formula 1 d
  | 0,_ => .truth
  | n+1,f => .conj (f 0) (finiteConj n (fun i=>f i.succ))
theorem finiteConj_closed {d n} {f : Fin n→Formula 1 d} (cl : ∀i,(f i).FreeClosed) :
    (finiteConj n f).FreeClosed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨cl 0,ih (fun i=>cl i.succ)⟩
theorem finiteConj_read {d n} (ρ : Env M d) (f : Fin n→Formula 1 d) :
    Formula.satisfies ρ (finiteConj n f) ↔ ∀ i,Formula.satisfies ρ (f i) := by
  induction n with
  | zero => simp [finiteConj,Formula.satisfies_truth_iff]
  | succ n ih =>
    rw [finiteConj,Formula.satisfies_conj_iff,ih]
    exact ⟨fun ⟨a,b⟩ i=>Fin.cases a b i,fun h=>⟨h 0,fun i=>h i.succ⟩⟩
#print axioms bindFinite_read
#print axioms finiteConj_read
end UltimateL.RouteCol
