import ColumnVpCutMember
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem vp_rt_rel_read {D : M.Domain} (tr : M.TransitiveSet D)
    (ne : Nonempty {x // M.mem x D}) {n d}
    (φ : Formula 1 n) (hc : φ.FreeClosed)
    (ρ : Env (rt_model_l D ne) n) (η : Env M d) (T : Term d) (e : Fin n→Term d)
    (tD : T.eval η=D) (agree : ∀i,(e i).eval η=(ρ.bound i).val) :
    Formula.satisfies η (lr_rel_m φ T e)↔Formula.satisfies ρ φ := by
  obtain ⟨c,R,sm,rr⟩ := smdl_membership_l I Z (ne.elim fun x=>⟨x.val,x.property⟩)
  let σ : Env (smdl_structure_l I (R:=R) sm.2.1) n := ⟨ρ.bound,ρ.free⟩
  exact (lr_rel_decode_l I sm rr tr φ hc σ η T e tD agree).trans
    (smem_formula_l I ⟨sm,rr⟩ ne φ ρ).symm

/-- Native full Collection for each original formula in the true rank
union. Lower stages suffice as collecting sets, so no powerset or
replacement of the union is assumed. -/
theorem vp_rank_full_collection {B P θ F D κ : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (stages : ∀a Y,Rd_entry_d a Y F→M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ)
    (tr : M.TransitiveSet D) (ne : Nonempty {x // M.mem x D})
    {n} (φ : BinarySchema n) (ρ : Env (rt_model_l D ne) n)
    (A : (rt_model_l D ne).Domain)
    (h : ∀x,(rt_model_l D ne).mem x A→∃y,φ.denote ρ x y) :
    ∃Y : (rt_model_l D ne).Domain,
      ∀x,(rt_model_l D ne).mem x A→∃y,(rt_model_l D ne).mem y Y∧φ.denote ρ x y := by
  let N := rt_model_l D ne
  let η : Env M (n+1) := (image_env_l Subtype.val ρ).push D
  let e : Fin (n+2)→Term (n+3) := Fin.cases .newest
    (Fin.cases (.bound 1) (fun i=>.bound ⟨i.val+3,by omega⟩))
  let ψ : BinarySchema (n+1) := ⟨closedₛ[lr_rel_closed_l _ φ.code.closed _ _
    rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))] lr_rel_m φ.code.erase (.bound 2) e⟩
  have sat (x y : N.Domain) : ψ.denote η x.val y.val↔φ.denote ρ x y := by
    rw [BinarySchema.denote_iff,BinarySchema.denote_iff]
    simp only [ψ,Definitional.ClosedFormula.erase_of_open]
    exact vp_rt_rel_read C tr ne φ.code.erase φ.code.closed ((ρ.push x).push y)
      ((η.push x.val).push y.val) (.bound 2) e rfl (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  obtain ⟨J,jf,jr⟩ := ZFC.uniformize_formula_l I C ψ η (X:=A.val) (Y:=D) (by
    intro x xa
    let x' : N.Domain := ⟨x,tr A.val A.property x xa⟩
    obtain ⟨y,hy⟩ := h x' xa
    exact ⟨y.val,y.property,(sat x' y).mpr hy⟩)
  obtain ⟨R,rr⟩ := ZF.exists_range_of_setFunction Z I jf.1 jf.2.1
  have jR : M.IsSetFunctionFromTo I J A.val R := ⟨jf.1,jf.2.1,fun a aa=>by
    obtain ⟨y,yd,ay⟩ := jf.2.2 a aa
    exact ⟨y,(rr y).mpr ⟨a,ay⟩,ay⟩⟩
  have js : M.IsSetSurjectiveOnto I J A.val R := fun y yr=>by
    obtain ⟨a,ay⟩ := (rr y).mp yr
    exact ⟨a,jf.input_mem_of_pairMember ay,ay⟩
  have As := vp_growing_member_small Z read stages A.property
  have Rs := ZF.ordinal_image_bound_l I Z (reg.isCardinal.1.mem κθ) As jR js
  have Rd : M.MemberSubset R D := fun y yr=>by
    obtain ⟨a,ay⟩ := (rr y).mp yr
    exact jf.output_mem_of_pairMember ay
  obtain ⟨b,Y,bθ,bY,RY⟩ := vp_growing_small_bounded Z rec read reg κθ Rs Rd
  obtain ⟨c,cθ,bc⟩ := limit b bθ
  obtain ⟨U,cU⟩ := (rec.1.2.2 c).mp cθ
  let Y' : N.Domain := ⟨Y,(read Y).mpr ⟨c,U,cU,(vp_grow_chart_mono Z rec bY cU bc).1⟩⟩
  refine ⟨Y',?_⟩
  intro x xa
  obtain ⟨y,yd,xy⟩ := jf.2.2 x.val xa
  exact ⟨⟨y,yd⟩,RY y ((rr y).mpr ⟨x.val,xy⟩),(sat x ⟨y,yd⟩).mp (jr x.val y xy)⟩

#print axioms vp_rank_full_collection
end UltimateL.RouteCol

