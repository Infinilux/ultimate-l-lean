import UltimateL_WoodinGHNormPackedLanesRead
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


/-- Eliminate a genuinely finite list of auxiliary real names. The
component sets those reals denote are never external formula arguments. -/
noncomputable def ghNormExistsBlock {k} : (n : Nat) → Rt_form_m (k+n) → Rt_form_m k
  | 0, φ => φ
  | n+1, φ => ghNormExistsBlock n (.existsR φ)

def ghNormBlockVals {D : Type} {k} : (n : Nat) → (Fin n→D) → (Fin k→D) → Fin (k+n)→D
  | 0, _, v => v
  | n+1, a, v => Fin.cases (a 0) (ghNormBlockVals n (a ∘ Fin.succ) v)

def ghNormNameIx {k} : (n : Nat) → Fin n → Fin (k+n)
  | 0, j => j.elim0
  | n+1, j => Fin.cases 0 (fun i=>(ghNormNameIx (k:=k) n i).succ) j

def ghNormOldIx {k} : (n : Nat) → (Fin k → Fin (k+n))
  | 0 => id
  | n+1 => fun i=>(ghNormOldIx n i).succ

theorem gh_norm_block_name {D : Type} {k n} (a : Fin n→D) (v : Fin k→D) (i : Fin n) :
    ghNormBlockVals n a v (ghNormNameIx n i)=a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases rfl (fun i=>ih (a ∘ Fin.succ) i) i

theorem gh_norm_block_old {D : Type} {k n} (a : Fin n→D) (v : Fin k→D) (i : Fin k) :
    ghNormBlockVals n a v (ghNormOldIx n i)=v i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (a ∘ Fin.succ)

theorem gh_norm_block_real {k n} {R : M.Domain} (a : Fin n→M.Domain) (v : Fin k→M.Domain)
    (ar : ∀i,M.mem (a i) R) (vr : ∀i,M.mem (v i) R) :
    ∀i,M.mem (ghNormBlockVals n a v i) R := by
  induction n with
  | zero => exact vr
  | succ n ih => exact Fin.cases (ar 0) (ih (a ∘ Fin.succ) (fun _=>ar _))

theorem gh_norm_exists_block_exact {k n} (H R : M.Domain) (φ : Rt_form_m (k+n)) (v : Fin k→M.Domain) :
    Rt_truth_d H R (ghNormExistsBlock n φ) v ↔ ∃a : Fin n→M.Domain,
      (∀i,M.mem (a i) R) ∧ Rt_truth_d H R φ (ghNormBlockVals n a v) := by
  induction n with
  | zero => exact ⟨fun h=>⟨Fin.elim0,fun i=>i.elim0,h⟩,fun ⟨_,_,h⟩=>h⟩
  | succ n ih =>
    change Rt_truth_d H R (ghNormExistsBlock n (.existsR φ)) v ↔ _
    rw [ih]
    constructor
    · rintro ⟨a,ar,u,ur,h⟩
      let a' : Fin (n+1)→M.Domain := Fin.cases u a
      exact ⟨a',Fin.cases ur ar,h⟩
    · rintro ⟨a,ar,h⟩
      exact ⟨a ∘ Fin.succ,(fun _=>ar _),a 0,ar 0,h⟩

#print axioms gh_norm_exists_block_exact
end UltimateL.Intro.RankMarker