import ColumnVpRankCollection
import YesMetaZFC.SetTheory.HereditaryClosure

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2500000

/-- Actual H(χ)-small witness selection for one original formula.
The graph and its entire range are old members of the hereditary model,
by actual regular small-union bounds. No powerset axiom of H(χ) is used. -/
theorem zhu_hchi_witness {w χ H : M.Domain} (hw : M.IsOmega w)
    (reg : M.IsRegularCardinal I χ) (above : M.mem w χ) (layer : H_d I χ H)
    (ne : Nonempty {x // M.mem x H}) {n : Nat}
    (φ : BinarySchema n) (ρ : Env (rt_model_l H ne) n)
    (A : (rt_model_l H ne).Domain)
    (total : ∀ x,(rt_model_l H ne).mem x A→∃ y,φ.denote ρ x y) :
    ∃ B F : M.Domain,M.mem B H∧M.mem F H∧M.IsSetFunctionFromTo I F A.val B∧
      ∀ x y : (rt_model_l H ne).Domain,Rd_entry_d x.val y.val F→φ.denote ρ x y := by
  let N := rt_model_l H ne
  have tr := ZF.h_transitive_l I Z layer
  let η : Env M (n+1) := (image_env_l Subtype.val ρ).push H
  let e : Fin (n+2) → Term (n+3) := Fin.cases .newest
    (Fin.cases (.bound 1) (fun i=>.bound ⟨i.val+3,by omega⟩))
  let ψ : BinarySchema (n+1) := ⟨closedₛ[lr_rel_closed_l _ φ.code.closed _ _
    rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))] lr_rel_m φ.code.erase (.bound 2) e⟩
  have sat (x y : N.Domain) : ψ.denote η x.val y.val↔φ.denote ρ x y := by
    rw [BinarySchema.denote_iff,BinarySchema.denote_iff]
    simp only [ψ,Definitional.ClosedFormula.erase_of_open]
    exact vp_rt_rel_read CM tr ne φ.code.erase φ.code.closed ((ρ.push x).push y)
      ((η.push x.val).push y.val) (.bound 2) e rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  obtain ⟨J,jf,jr⟩ := ZFC.uniformize_formula_l I CM ψ η (X:=A.val) (Y:=H) (by
    intro x xa
    let x' : N.Domain := ⟨x,tr A.val A.property x xa⟩
    obtain ⟨y,hy⟩ := total x' xa
    exact ⟨y.val,y.property,(sat x' y).mpr hy⟩)
  obtain ⟨B,br⟩ := ZF.exists_range_of_setFunction Z I jf.1 jf.2.1
  have jB : M.IsSetFunctionFromTo I J A.val B := ⟨jf.1,jf.2.1,fun a aa=>by
    obtain ⟨y,_,ay⟩ := jf.2.2 a aa
    exact ⟨y,(br y).mpr ⟨a,ay⟩,ay⟩⟩
  have js : M.IsSetSurjectiveOnto I J A.val B := fun y yr=>by
    obtain ⟨a,ay⟩ := (br y).mp yr
    exact ⟨a,jf.input_mem_of_pairMember ay,ay⟩
  obtain ⟨T,μ,tc,mχ,sm⟩ := (layer A.val).mp A.property
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I
    (show M.MemberSubset A.val T from fun a aa=>tc.1 A.val tc.2.1 a aa)
  obtain ⟨g,gi⟩ := sm
  have As : M.CardinalLessOrEqual I A.val μ := ZF.exists_compositionInjection Z I ii gi
  have Bs := ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem mχ) As jB js
  have BH : M.mem B H := ZFC.h_small_closed_l I CM hw reg above layer (fun y yr=>by
    obtain ⟨a,ay⟩ := (br y).mp yr
    exact jf.output_mem_of_pairMember ay) mχ Bs
  have JH := ZFC.h_relation_l CM hw reg above layer A.property BH (fn0_of_function_l (ZF.modelsKP Z) jB).1
  exact ⟨B,J,BH,JH,jB,fun x y xy=>(sat x y).mp (jr x.val y.val xy)⟩

#print axioms zhu_hchi_witness
end UltimateL.RouteCol
