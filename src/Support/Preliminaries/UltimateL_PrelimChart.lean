import YesMetaZFC.SetTheory.Stationary.FullExtensionQuotient
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # §2.17: A bounded certificate for the value of a representative
This is the recursion along the actual comparison table. Its use does not
assume a global well-founded collapse in arbitrary forcing extensions.
Only the chosen extension needs to furnish witnesses. -/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {E : Structure.{u}}

structure Chart (X H T g A C q U k a : E.Domain) : Prop where
  allowed : Fe_allowed_d X X H A
  quotient : Fn0_d A C q
  collapse : Fn0_d C U k
  reads : ∃ B, E.mem B C ∧ Rd_entry_d g B q ∧ Rd_entry_d B a k
  down : ∀ r B x, E.mem r A → E.mem B C → E.mem x U → Rd_entry_d r B q →
    Rd_entry_d B x k → ∀ y, E.mem y x → ∃ s D, E.mem s A ∧ E.mem D C ∧
      Rd_entry_d s D q ∧ Rd_entry_d D y k ∧ Fe_selected_d H T s r
  up : ∀ r B x s D y, E.mem r A → E.mem B C → E.mem x U → E.mem s A → E.mem D C →
    E.mem y U → Rd_entry_d r B q → Rd_entry_d B x k → Rd_entry_d s D q →
      Rd_entry_d D y k → Fe_selected_d H T s r → E.mem y x

end UltimateL.Prelim
