import UltimateL_WoodinIssue30TwoSortRows
/-!
# The product filter is genuinely generic over the product ground

The dense set quantified over in the conclusion need not be a
constant row. It is represented by a variable family of dense tests.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Steel66
variable {ι : Type} (U : Ultra ι) (M : ι → Structure.{0})
local_alias "V" => U.product M
variable (ext : ∀ i, Extensional (M i))
include ext

theorem row_below (B R p q : Row M) :
    Below_d V (U.give M B) (U.give M R) (U.give M B) (U.give M p) (U.give M q) ↔
      U.large (fun i => Below_d (M i) (B i) (R i) (B i) (p i) (q i)) := by
  unfold Below_d
  rw [U.conj,U.conj,U.neg,U.give_mem,U.give_eq,U.row_entry M ext]

theorem row_dense (B R p D : Row M) :
    Dense_d V (U.give M B) (U.give M R) (U.give M B)
      (fun q => V.mem q (U.give M D)) (U.give M p) ↔
    U.large (fun i => Dense_d (M i) (B i) (R i) (B i)
      (fun q => (M i).mem q (D i)) (p i)) := by
  unfold Dense_d
  apply U.row_forall M
  intro q
  rw [U.imp,U.row_below M ext]
  apply imp_congr_right
  intro _
  apply U.row_exists M
  intro r
  rw [U.conj,U.row_below M ext]
  exact Iff.rfl

theorem row_generic (B R : Row M) (G : V.Domain → Prop)
    (g : ∀ i, (M i).Domain → Prop)
    (gg : ∀ i, Generic_d (M i) (B i) (R i) (B i) (g i))
    (law : ∀ p, G (U.give M p) ↔ U.large (fun i => g i (p i))) :
    Generic_d V (U.give M B) (U.give M R) (U.give M B) G := by
  constructor
  · intro p
    obtain ⟨a,rfl⟩ := U.rep M p
    rw [law,U.give_mem,ne_eq,U.give_eq,←U.neg,←U.conj]
    exact fun h => U.mono h (fun i hi => (gg i).proper _ hi)
  · exact (U.row_exists M G g law).mpr (U.all (fun i => (gg i).inhabited))
  · intro p q
    obtain ⟨a,rfl⟩ := U.rep M p
    obtain ⟨b,rfl⟩ := U.rep M q
    rw [law,U.give_mem,U.row_entry M ext,law]
    exact fun ga hb ab => U.mono (U.meet ga (U.meet hb ab))
      (fun i hi => (gg i).upward _ _ hi.1 hi.2.1 hi.2.2)
  · intro p q
    obtain ⟨a,rfl⟩ := U.rep M p
    obtain ⟨b,rfl⟩ := U.rep M q
    rw [law,law]
    intro ga gb
    have good := U.mono (U.meet ga gb) (fun i h => (gg i).directed _ _ h.1 h.2)
    obtain ⟨c,hc⟩ := (U.exists_iff (fun i => (M i).nonempty) _).mp good
    refine ⟨U.give M c,?_⟩
    rw [law,U.row_entry M ext,U.row_entry M ext,←U.conj,←U.conj]
    exact hc
  · intro p
    obtain ⟨a,rfl⟩ := U.rep M p
    rw [law]
    intro ga D
    obtain ⟨d,rfl⟩ := U.rep M D
    rw [U.row_dense M ext]
    intro dense
    have good := U.mono (U.meet ga dense) (fun i h => (gg i).meets _ h.1 _ h.2)
    obtain ⟨c,hc⟩ := (U.exists_iff (fun i => (M i).nonempty) _).mp good
    refine ⟨U.give M c,?_⟩
    rw [law,U.give_mem,←U.conj]
    exact hc

#print axioms row_generic
end UltimateL.Intro.WeakCollapse.FiniteShell.Ultra
