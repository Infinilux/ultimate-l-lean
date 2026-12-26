import ColumnLCFDMarkedRecovery
import YesMetaZFC.SetTheory.CumulativeRegularCover

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Pack finitely many prescribed sets inside one actual larger regular
rank; no real or uncountable family selection. -/
theorem lcfd_finite_regular_cover {w:M.Domain} (hw:M.IsOmega w) {n:Nat} (p:Fin n→M.Domain) :
    ∃η X,M.IsRegularCardinal I η ∧ M.mem w η ∧ V_d I η X ∧ ∀i,M.mem (p i) X := by
  have packet : ∀{n:Nat}(p:Fin n→M.Domain),∃a,∀ X,M.TransitiveSet X→M.mem a X→∀i,M.mem (p i) X := by
    intro n
    induction n with
    | zero =>
        intro p
        obtain ⟨a,_⟩:=KP.exists_empty K
        exact ⟨a,fun _ _ _ i=>Fin.elim0 i⟩
    | succ n ih =>
        intro p
        obtain ⟨a,h⟩:=ih (fun i=>p i.succ)
        obtain ⟨s,sp⟩:=KP.exists_pair K (p 0) a
        exact ⟨s,fun X tr hs=>Fin.cases (tr s hs (p 0) ((sp _).mpr (.inl rfl)))
          (h X tr (tr s hs a ((sp _).mpr (.inr rfl))))⟩
  obtain ⟨a,h⟩:=packet p
  obtain ⟨η,X,regular,wη,rank,ha⟩:=ZFC.v_regular_cover_l I AC hw a
  exact ⟨η,X,regular,wη,rank,h X (v_transitive_l I rank) ha⟩

include AC

/-- Three distinct literal natural tags, fixed by every actual critical
point above omega. -/
theorem lcfd_tags {w:M.Domain} (hw:M.IsOmega w) :
    ∃z o m,M.mem z w∧M.mem o w∧M.mem m w∧z≠o∧z≠m∧o≠m := by
  obtain ⟨o,⟨z,hz,succ⟩,ow⟩:=hw.exists_ordinalOne_mem
  have zw:=hw.transitive K o ow z succ.predecessor_mem
  obtain ⟨m,sm,mw⟩:=hw.1.2 o ow
  have zo : z≠o := fun e=>hz z (e.symm ▸ succ.predecessor_mem)
  have om : o≠m := fun e=>KP.mem_irrefl_d K o (e.symm ▸ sm.predecessor_mem)
  have zm : z≠m := fun e=>hz o (e.symm ▸ sm.predecessor_mem)
  exact ⟨z,o,m,zw,ow,mw,zo,zm,om⟩

#print axioms lcfd_finite_regular_cover
#print axioms lcfd_tags
end UltimateL.RouteLCFD
