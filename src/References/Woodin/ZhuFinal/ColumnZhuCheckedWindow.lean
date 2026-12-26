import ColumnZhuForceQuery
import YesMetaZFC.Model.Forcing.Ground.SourceExtension
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Stationary
variable {M N E:Structure.{0}} (ZM:M.Models ZF) (ZN:N.Models ZF)
local_alias "I"=>kp_pair_l (ZF.modelsKP ZM)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)

include ZM ZN in
/-- The checked source window and tower seed collapse are isomorphic
as actual membership structures: the two full maps into the common
forcing quotient agree on their carriers. All old names are read
literally without an external well-foundedness assumption. -/
theorem zhu_checked_window_iso
    (i:M.Domain→E.Domain) (ii:Function.Injective i)
    (ifull:∀a y,E.mem y (i a)↔∃x,M.mem x a∧i x=y)
    (π:N.Domain→E.Domain) (pi:Function.Injective π)
    (pfull:∀a y,E.mem y (π a)↔∃x,N.mem x a∧π x=y) {X c RX B d RB}
    (src:Smem_d I c X RX) (dst:Smem_d J d B RB)
    (eq:π B=i X) :
    let A:=smdl_structure_l I (R:=RX) src.1.2.1
    let C:=smdl_structure_l J (R:=RB) dst.1.2.1
    ∃ f:C.Domain→A.Domain,Function.Injective f∧Function.Surjective f∧Pe_d f∧
      ∀ p, i (f p).val=π p.val := by
  dsimp only
  let A:=smdl_structure_l I (R:=RX) src.1.2.1
  let C:=smdl_structure_l J (R:=RB) dst.1.2.1
  have total (p:C.Domain):∃ q:A.Domain,i q.val=π p.val:=by
    obtain ⟨q,qX,qp⟩:=(ifull X (π p.val)).mp (eq ▸ (image_member_l π pi pfull).mpr p.property)
    exact ⟨⟨q,qX⟩,qp⟩
  obtain ⟨f,read⟩:=Classical.axiomOfChoice total
  have inj:Function.Injective f:=fun p q h=>Subtype.ext (pi ((read p).symm.trans ((congrArg (fun z:A.Domain=>i z.val) h).trans (read q))))
  have surj:Function.Surjective f:=by
    intro q
    obtain ⟨p,pB,pq⟩:=(pfull B (i q.val)).mp (eq.symm ▸ (image_member_l i ii ifull).mpr q.property)
    exact ⟨⟨p,pB⟩,Subtype.ext (ii ((read ⟨p,pB⟩).trans pq))⟩
  have mem (p q:C.Domain):C.mem p q↔A.mem (f p) (f q) := by
    refine (smem_member_l J dst.1 dst.2 p q).trans ?_
    refine (image_member_l π pi pfull).symm.trans ?_
    rw [←read p,←read q]
    exact (image_member_l i ii ifull).trans (smem_member_l I src.1 src.2 (f p) (f q)).symm
  exact ⟨f,inj,surj,fun φ _ ρ=>formula_image_l f surj mem φ ρ,read⟩

#print axioms zhu_checked_window_iso
end UltimateL.RouteCol
