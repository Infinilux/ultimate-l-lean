import YesMetaZFC
import YesMetaZFC.Tactic.DSL
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
include Z
variable {k : Nat} (failure : BinarySchema k) (env : Env M k) (X : M.Domain)
theorem uniform_first_failure
    (ordinal : ∀ x a, M.mem x X → failure.denote env x a → M.IsOrdinal a) :
    ∃ b, M.IsOrdinal b ∧
      ∀ x, M.mem x X →
        ((∃ a, failure.denote env x a) ↔ ∃ a, M.mem a b ∧ failure.denote env x a) := by
  let someFailure : UnarySchema k := ⟨.existsE failure.code⟩
  have readExists x : someFailure.denote env x ↔ ∃ a, failure.denote env x a := by rfl
  obtain ⟨Y,ys⟩ := ZF.separation_exists_d Z someFailure env X
  have yread x : M.mem x Y ↔ M.mem x X ∧ ∃ a, failure.denote env x a :=
    (ys x).trans (and_congr Iff.rfl (readExists x))
  obtain ⟨C,covered⟩ := ZF.collection_exists_d Z failure env Y
    (fun x xy => ((yread x).mp xy).2)
  obtain ⟨T,tr,ct⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) C
  obtain ⟨b,bo,part⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  refine ⟨b,bo,?_⟩
  intro x xx
  constructor
  · intro has
    obtain ⟨a,ac,xa⟩ := covered x ((yread x).mpr ⟨xx,has⟩)
    exact ⟨a,(part a).mpr ⟨tr C ct a ac,ordinal x a xx xa⟩,xa⟩
  · rintro ⟨a,_,xa⟩
    exact ⟨a,xa⟩
theorem monotone_failure_stabilizes
    (ordinal : ∀ x a, M.mem x X → failure.denote env x a → M.IsOrdinal a)
    (mono : ∀ x a c, M.mem x X → M.IsOrdinal c → M.mem a c →
      failure.denote env x a → failure.denote env x c) :
    ∃ b, M.IsOrdinal b ∧
      ∀ c, M.IsOrdinal c → M.mem b c → ∀ x, M.mem x X →
        (failure.denote env x c ↔ ∃ a, failure.denote env x a) := by
  obtain ⟨b,bo,forallAt⟩ := uniform_first_failure Z failure env X ordinal
  refine ⟨b,bo,?_⟩
  intro c co bc x xx
  refine ⟨fun fail => ⟨c,fail⟩,?_⟩
  intro some
  obtain ⟨a,ab,xa⟩ := (forallAt x xx).mp some
  exact mono x a c xx co (co.transitive b bc a ab) xa
#print axioms uniform_first_failure
#print axioms monotone_failure_stabilizes
end UltimateL.HODSeat.UBScaleSource
