import ColumnZhuFixedFullSymmetricFactor

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {X E O Y:Structure.{0}} (XZ:X.Models ZF) (EZ:E.Models ZF)
    (OZ:O.Models ZF) (YZ:Y.Models ZF)
set_option maxHeartbeats 3000000

include XZ EZ YZ in
/-- Literal equal real graphs under one pair of full maps also agree
under a second pair which agrees on all corresponding natural labels. -/
theorem zhu_cross_real_equality
    (s:FullMap X O) (t:FullMap E O) (f:FullMap X Y) (k:FullMap E Y)
    {w0 x:X.Domain} {w1 y:E.Domain}
    (xr:Fn0_d w0 w0 x) (yr:Fn0_d w1 w1 y)
    (xy:s.map x=t.map y)
    (coords:∀a b,X.mem a w0→E.mem b w1→s.map a=t.map b→f.map a=k.map b):
    f.map x=k.map y := by
  have xx:=fn0_function_l (ZF.modelsKP XZ) xr
  have yy:=fn0_function_l (ZF.modelsKP EZ) yr
  have pairEq (p:X.Domain) (q:E.Domain) (px:X.mem p x) (qy:E.mem q y)
      (eq:s.map p=t.map q):f.map p=k.map q := by
    obtain ⟨i,a,pa⟩:=xx.1.1 p px
    obtain ⟨j,b,qb⟩:=yy.1.1 q qy
    obtain ⟨ij,ab⟩:=kpair_injective_l O
      (image_kpair_l s.map s.full pa) (eq.symm ▸ image_kpair_l t.map t.full qb)
    have ip:Rd_entry_d i a x:=⟨p,pa,px⟩
    have jq:Rd_entry_d j b y:=⟨q,qb,qy⟩
    have c1:=coords i j (xx.input_mem_of_pairMember ip) (yy.input_mem_of_pairMember jq) ij
    have c2:=coords a b (xx.output_mem_of_pairMember ip) (yy.output_mem_of_pairMember jq) ab
    exact kpair_unique_l Y YZ.1 (image_kpair_l f.map f.full pa)
      (c1.symm ▸ c2.symm ▸ image_kpair_l k.map k.full qb)
  apply YZ.1.eq_of_same_members
  intro a
  constructor
  · intro ha
    obtain ⟨p,px,rfl⟩:=(f.full x a).mp ha
    obtain ⟨q,qy,eq⟩:=(t.full y (s.map p)).mp (xy ▸ s.mem.mpr px)
    exact (k.full y (f.map p)).mpr ⟨q,qy,(pairEq p q px qy eq.symm).symm⟩
  · intro ha
    obtain ⟨q,qy,rfl⟩:=(k.full y a).mp ha
    obtain ⟨p,px,eq⟩:=(s.full x (t.map q)).mp (xy.symm ▸ t.mem.mpr qy)
    exact (f.full x (k.map q)).mpr ⟨p,px,pairEq p q px qy eq⟩

#print axioms zhu_cross_real_equality
end UltimateL.RouteCol
