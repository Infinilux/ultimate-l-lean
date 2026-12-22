import UltimateL_WoodinBoundedMeasuredSubtree
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

/-! # Capturing checked section generators in one ordinary Lévy stage

Any internally enumerated family of checked values is captured as an
actual set in one bounded initial stage. The last predicate records
the measure-one real-prefix sections to which this will be applied.
-/

namespace UltimateL.Sealing.LevySolovay
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
section CollapseCapture
open UltimateL.Sealing.Levy.CheckedRows
variable {A : Structure.{u}} (C : A.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l C
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)
variable {w δ K P U B : A.Domain} {G : A.Domain → Prop}
variable (high : Levy Z₀ w δ K P U) (gen : Generic_d A P U P G)
local_alias "E" => extension_l A Z₀ P U P G
local_alias "OE" => Levy.poset Z₀ high
local_alias "ZE" => preserves_zf_l OE Z₀ gen
variable (e : FullMap A E) (ground : ∀ x, Gval_d A P U P G x (e.map x))

include high gen ground in
/-- A nonempty countable family of checked objects, not just its
enumerating function, occurs as an actual set in one bounded stage. -/
theorem capture_countable_family
    (hw : A.IsOmega w) (wδ : A.mem w δ) (reg : A.IsRegularCardinal I₀ δ)
    (sl : A.IsStrongLimitCardinal I₀ δ)
    {a : E.Domain} (sub : E.MemberSubset a (e.map B))
    (numbered : ∃ f, Fn0_d (e.map w) a f ∧
      E.IsRangeOf (kp_pair_l (ZF.modelsKP ZE)) a f) :
    ∃ α, A.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z₀ w α K₀ P₀ U₀ ∧
      let H := fun p => A.mem p P₀ ∧ G p
      let D := extension_l A Z₀ P₀ U₀ P₀ H
      Generic_d A P₀ U₀ P₀ H ∧
      ∃ (j : FullMap A D) (i : FullMap D E),
        (∀ x, Gval_d A P₀ U₀ P₀ H x (j.map x)) ∧ (∀ x, i.map (j.map x) = e.map x) ∧
        ∃ b : D.Domain, i.map b = a := by
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨f,ff,onto⟩ := numbered
  have fn := fn0_function_l (ZF.modelsKP ZE) ff
  have enlarged : E.IsSetFunctionFromTo J f (e.map w) (e.map B) :=
    ⟨fn.1,fn.2.1,fun n hn => (fn.2.2 n hn).imp (fun _ h => ⟨sub _ h.1,h.2⟩)⟩
  obtain ⟨α,aδ,K₀,P₀,U₀,low,h,j,i,jg,comm,τ,f₀,fl,fh,ff₀,rf⟩ :=
    capture_at_inaccessible C high gen e ground hw wδ reg sl (fn0_of_function_l (ZF.modelsKP ZE) enlarged)
  let ZD := preserves_zf_l (Levy.poset Z₀ low) Z₀ h
  let ID := kp_pair_l (ZF.modelsKP ZD)
  have lf := fn0_function_l (ZF.modelsKP ZD) ff₀
  obtain ⟨b,bR⟩ := ZF.exists_range_of_setFunction ZD ID lf.1 lf.2.1
  have edge := image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP ZD)) ZE.1
  have eq : i.map b = a := ZE.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro by₀
      obtain ⟨z,zb,rfl⟩ := (i.full b y).mp by₀
      obtain ⟨n,nz⟩ := (bR z).mp zb
      exact (onto _).mpr ⟨i.map n,rf ▸ (edge _ _ _).mp nz⟩
    · intro ya
      obtain ⟨m,my⟩ := (onto y).mp ya
      obtain ⟨m₀,y₀,edge₀,rfl,rfl⟩ := (image_entries_l i.map i.full lf.1.1 m y).mp (rf.symm ▸ my)
      exact i.mem.mpr ((bR y₀).mpr ⟨m₀,edge₀⟩)
  exact ⟨α,aδ,K₀,P₀,U₀,low,h,j,i,jg,comm,b,eq⟩

end CollapseCapture
#print axioms capture_countable_family


section ActualGates
variable (C : M.Models ZFC)
local_alias "ZG" => ZFC.models_zf_l C
local_alias "IG" => kp_pair_l (ZF.modelsKP ZG)

set_predicate MeasureGate / measureGate_m (w P Q T s U n X E) in M using ZG.1, IG
    satisfies measureGate_sat_l :=
  ⟪n ∈ w ∧ Fn0_d(n,w,s) ∧ Rq_words_d(n,P,X) ∧ Td_tag_section_d(n,Q,X,T,s,E) ∧ E ∈ U⟫

end ActualGates
end UltimateL.Sealing.LevySolovay
