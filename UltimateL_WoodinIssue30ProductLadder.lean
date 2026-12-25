import UltimateL_WoodinIssue30FilterLadder
/-!
# Product stages and exact filter cuts
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Steel66
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})
local_alias "V" => U.product M
variable (N : ι → Structure.{0}) (e : ∀ i, FullMap (M i) (N i))
local_alias "D" => U.product N
local_alias "E" => U.productFull e



theorem total_row (p : Row M)
    (P : ∀ i, (M i).Domain → Prop)
    (fallback : ∀ i, ∃ x, P i x)
    (good : U.large fun i => P i (p i)) :
    ∃ q : Row M, (∀ i, P i (q i)) ∧ U.give M p = U.give M q := by
  classical
  have choose (i) : ∃ x, P i x ∧ (P i (p i) → p i = x) := by
    by_cases h : P i (p i)
    · exact ⟨p i,h,fun _ => rfl⟩
    obtain ⟨d,hd⟩ := fallback i
    exact ⟨d,hd,fun u => (h u).elim⟩
  obtain ⟨q,spec⟩ := Classical.axiomOfChoice choose
  exact ⟨q,fun i => (spec i).1,(U.give_eq M).mpr (U.mono good (fun i h => (spec i).2 h))⟩

theorem stage_members (G : Row N) (Q p : Row M) :
    StageCut E (U.give N G) (U.give M Q) (U.give M p) ↔
      U.large (fun i => StageCut (e i) (G i) (Q i) (p i)) := by
  unfold StageCut
  rw [U.full_give,U.give_mem,U.give_mem,U.conj]

theorem stage_generic (ext : ∀ i, Extensional (M i)) (G : Row N) (Q T : Row M)
    (gen : ∀ i, Generic_d (M i) (Q i) (T i) (Q i) (StageCut (e i) (G i) (Q i))) :
    Generic_d V (U.give M Q) (U.give M T) (U.give M Q)
      (StageCut E (U.give N G) (U.give M Q)) :=
  U.row_generic M ext _ _ _ _ gen (U.stage_members M N e G Q)

theorem stage_table (ext : ∀ i, Extensional (M i))
    (G : Row N) (Q P : Row M) (X : Row N)
    (h : ∀ i, Table (e i) (P i) (StageCut (e i) (G i) (Q i)) (X i)) :
    Table E (U.give M P) (StageCut E (U.give N G) (U.give M Q)) (U.give N X) :=
  (U.row_table M N e ext _ _ _ _ (U.stage_members M N e G Q)).mpr (U.all h)

theorem stage_restriction (H R : Row N) (P : Row M)
    (h : ∀ i z, (N i).mem z (R i) ↔ (N i).mem z ((e i).map (P i)) ∧ (N i).mem z (H i))
    (z : D.Domain) :
    D.mem z (U.give N R) ↔ D.mem z (E.map (U.give M P)) ∧ D.mem z (U.give N H) := by
  obtain ⟨p,rfl⟩ := U.rep N z
  rw [U.full_give,U.give_mem,U.give_mem,U.give_mem,←U.conj]
  exact U.row_equiv fun i => h i (p i)


variable (T : ι → Structure.{0}) (j : ∀ i, (M i).Domain → (T i).Domain)
    (kp : ∀ i, (M i).Models KP) (h : V.Models KP)
    (n l a u : Row M) (H G : Row N)

set_option maxHeartbeats 1700000 in
theorem row_ladder (s : ∀ i, Ladder (kp i) (e i) (j i) (n i) (l i) (a i) (u i) (H i) (G i)) :
    Ladder h E (U.liftMap j) (U.give M n) (U.give M l) (U.give M a) (U.give M u)
      (U.give N H) (U.give N G) := by
  have ext (i) := (kp i).1
  refine ⟨(U.give_mem M).mpr (U.all fun i => (s i).low),
    (U.row_union M u a).mpr (U.all fun i => (s i).support),?_,?_,?_,?_,?_⟩
  · rw [U.full_give,U.give_mem]
    exact U.all fun i => (s i).start
  · intro p
    obtain ⟨x,rfl⟩ := U.rep M p
    rw [U.full_give,U.give_mem,U.row_seed]
    exact fun hp => U.mono hp (fun i hi => (s i).seed _ hi)
  · obtain ⟨d,good⟩ := Classical.axiomOfChoice fun i => (s i).ready
    exact ⟨U.give M d,(U.give_mem M).mpr (U.all fun i => (good i).1),
      (U.row_ready M kp h d u).mpr (U.all fun i => (good i).2)⟩
  · intro d dl ready
    obtain ⟨t,rfl⟩ := U.rep M d
    obtain ⟨d,ok,eq⟩ := U.total_row M t (fun i x => (M i).mem x (l i) ∧ ReadyStage (kp i) x (u i))
      (fun i => (s i).ready) (U.meet ((U.give_mem M).mp dl) ((U.row_ready M kp h t u).mp ready))
    rw [eq]
    obtain ⟨Q,left⟩ := Classical.axiomOfChoice fun i => (s i).atStage (d i) (ok i).1 (ok i).2
    obtain ⟨R,both⟩ := Classical.axiomOfChoice left
    exact ⟨U.give M Q,U.give M R,(U.row_rankOrder M kp h n d Q R).mpr
      (U.all fun i => (both i).1),U.stage_generic M N e ext G Q R (fun i => (both i).2)⟩
  · intro α δ al dl
    obtain ⟨x,rfl⟩ := U.rep M α
    obtain ⟨y,rfl⟩ := U.rep M δ
    have fb (i) : ∃ t, (M i).mem t (l i) := ⟨n i,(s i).low⟩
    obtain ⟨x',xl,ex⟩ := U.total_row M x (fun i z => (M i).mem z (l i)) fb ((U.give_mem M).mp al)
    obtain ⟨y',yl,ey⟩ := U.total_row M y (fun i z => (M i).mem z (l i)) fb ((U.give_mem M).mp dl)
    rw [ex,ey]
    obtain ⟨d,p⟩ := Classical.axiomOfChoice fun i => (s i).above _ _ (xl i) (yl i)
    obtain ⟨Q,p⟩ := Classical.axiomOfChoice p
    obtain ⟨R,p⟩ := Classical.axiomOfChoice p
    obtain ⟨A,p⟩ := Classical.axiomOfChoice p
    obtain ⟨P,p⟩ := Classical.axiomOfChoice p
    obtain ⟨S,p⟩ := Classical.axiomOfChoice p
    obtain ⟨X,p⟩ := Classical.axiomOfChoice p
    have last (i) := (p i).2.2.2.2.2
    exact ⟨U.give M d,U.give M Q,U.give M R,U.give M A,U.give M P,U.give M S,U.give N X,
      (U.give_mem M).mpr (U.all fun i => (p i).1),
      (U.give_mem M).mpr (U.all fun i => (p i).2.1),
      (U.give_mem M).mpr (U.all fun i => (p i).2.2.1),
      (U.row_ready M kp h d u).mpr (U.all fun i => (p i).2.2.2.1),
      (U.row_rankOrder M kp h n d Q R).mpr (U.all fun i => (p i).2.2.2.2.1),
      U.stage_generic M N e ext G Q R (fun i => (last i).1),
      (U.row_standard M kp h n x' A P S).mpr (U.all fun i => (last i).2.1),
      U.stage_restriction M N e H X P (fun i => (last i).2.2.1),
      U.stage_table M N e ext G Q P X (fun i => (last i).2.2.2)⟩

#print axioms total_row
#print axioms stage_generic
#print axioms stage_table
#print axioms stage_restriction
#print axioms row_ladder
end UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
