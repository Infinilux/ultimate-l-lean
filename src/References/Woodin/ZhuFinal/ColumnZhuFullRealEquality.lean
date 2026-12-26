import ColumnZhuFixedJointFactor

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N E : Structure.{0}} (NZ : N.Models ZF) (EZ : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
set_option maxHeartbeats 3100000

include NZ EZ in
/-- Two full embeddings that agree pointwise on the two coordinates
of an actual function graph agree on that entire real graph. -/
theorem zhu_full_function_equal
    (a b : FullMap N E) {D R x : N.Domain}
    (f : Fn0_d D R x)
    (sameD : ∀ d,N.mem d D→a.map d=b.map d)
    (sameR : ∀ r,N.mem r R→a.map r=b.map r) : a.map x=b.map x := by
  have fn := fn0_function_l (ZF.modelsKP NZ) f
  have pairs p (hp : N.mem p x) : a.map p=b.map p := by
    obtain ⟨i,s,pp⟩ := fn.1.1 p hp
    have ent : Rd_entry_d i s x := ⟨p,pp,hp⟩
    have ie := sameD i (fn.input_mem_of_pairMember ent)
    have se := sameR s (fn.output_mem_of_pairMember ent)
    exact kpair_unique_l E EZ.1 (image_kpair_l a.map a.full pp)
      (ie.symm ▸ se.symm ▸ image_kpair_l b.map b.full pp)
  exact EZ.1.eq_of_same_members _ _ fun z=>⟨fun hz=>by
    obtain ⟨p,px,rfl⟩ := (a.full x z).mp hz
    exact (b.full x (a.map p)).mpr ⟨p,px,(pairs p px).symm⟩,
    fun hz=>by
    obtain ⟨p,px,rfl⟩ := (b.full x z).mp hz
    exact (a.full x (b.map p)).mpr ⟨p,px,pairs p px⟩⟩

#print axioms zhu_full_function_equal
end UltimateL.RouteCol
