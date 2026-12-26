import UBStrongCodePullback
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

structure VpSixTags (w t0 t1 t2 t3 t4 t5 : M.Domain) : Prop where
  w0 : M.mem t0 w
  w1 : M.mem t1 w
  w2 : M.mem t2 w
  w3 : M.mem t3 w
  w4 : M.mem t4 w
  w5 : M.mem t5 w
  h01 : M.mem t0 t1
  h12 : M.mem t1 t2
  h23 : M.mem t2 t3
  h34 : M.mem t3 t4
  h45 : M.mem t4 t5

theorem vp_six_tags {w : M.Domain} (hw : M.IsOmega w) :
    ∃ t0 t1 t2 t3 t4 t5,VpSixTags w t0 t1 t2 t3 t4 t5 := by
  obtain ⟨t0,_,w0⟩ := hw.1.1
  obtain ⟨t1,s1,w1⟩ := hw.1.2 t0 w0
  obtain ⟨t2,s2,w2⟩ := hw.1.2 t1 w1
  obtain ⟨t3,s3,w3⟩ := hw.1.2 t2 w2
  obtain ⟨t4,s4,w4⟩ := hw.1.2 t3 w3
  obtain ⟨t5,s5,w5⟩ := hw.1.2 t4 w4
  exact ⟨t0,t1,t2,t3,t4,t5,w0,w1,w2,w3,w4,w5,s1.predecessor_mem,s2.predecessor_mem,
    s3.predecessor_mem,s4.predecessor_mem,s5.predecessor_mem⟩

theorem vp_tuple_at_unique {D C cf d a b l z E T a' b' l' z' E' T' : M.Domain}
    (cfF : M.IsSetFunctionFromTo J cf D C)
    (h : VpLocalTuple cf d a b l z E T) (h' : VpLocalTuple cf d a' b' l' z' E' T') :
    a=a' ∧ b=b' ∧ l=l' ∧ z=z' ∧ E=E' ∧ T=T' := by
  obtain ⟨c,dc,tuple⟩ := h
  obtain ⟨c',dc',tuple'⟩ := h'
  have eq := cfF.1.2 d c' c dc' dc
  subst c'
  exact vp_tuple_decode_unique Z tuple tuple'

theorem vp_code_atoms_normal {D C cf d a b l z E T i j t k t0 t1 t2 t3 t4 t5 : M.Domain}
    (cfF : M.IsSetFunctionFromTo J cf D C) (loc : VpLocalTuple cf d a b l z E T) :
    VpCodeAtom cf d i j t k t0 t1 t2 t3 t4 t5 ↔
      (t=t0 ∧ i=j ∧ M.mem i a) ∨ (t=t1 ∧ i=j ∧ M.mem i b) ∨
      (t=t2 ∧ i=j ∧ i=z) ∨ (t=t3 ∧ M.mem i a ∧ M.mem j a ∧ Rd_entry_d i j l) ∨
      (t=t4 ∧ M.mem i b ∧ M.mem j a ∧ Rd_entry_d i j E) ∨
      (t=t5 ∧ i=j ∧ M.mem i a ∧ Rd_entry_d i k T) := by
  constructor
  · rintro ⟨a',b',l',z',E',T',loc',h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_tuple_at_unique Z cfF loc' loc
    exact h
  · exact fun h=>⟨a,b,l,z,E,T,loc,h⟩

/-- All six rows have their exact native meanings on any actual
nonempty canonical local code. -/
theorem vp_code_atoms_read {w D C cf d a b l z E T i j k t0 t1 t2 t3 t4 t5 : M.Domain}
    (hw : M.IsOmega w) (tags : VpSixTags w t0 t1 t2 t3 t4 t5)
    (cfF : M.IsSetFunctionFromTo J cf D C) (loc : VpLocalTuple cf d a b l z E T) :
    (VpCodeAtom cf d i j t0 k t0 t1 t2 t3 t4 t5 ↔ i=j ∧ M.mem i a) ∧
    (VpCodeAtom cf d i j t1 k t0 t1 t2 t3 t4 t5 ↔ i=j ∧ M.mem i b) ∧
    (VpCodeAtom cf d i j t2 k t0 t1 t2 t3 t4 t5 ↔ i=j ∧ i=z) ∧
    (VpCodeAtom cf d i j t3 k t0 t1 t2 t3 t4 t5 ↔ M.mem i a ∧ M.mem j a ∧ Rd_entry_d i j l) ∧
    (VpCodeAtom cf d i j t4 k t0 t1 t2 t3 t4 t5 ↔ M.mem i b ∧ M.mem j a ∧ Rd_entry_d i j E) ∧
    (VpCodeAtom cf d i j t5 k t0 t1 t2 t3 t4 t5 ↔ i=j ∧ M.mem i a ∧ Rd_entry_d i k T) := by
  have trans x y z (zw : M.mem z w) (xy : M.mem x y) (yz : M.mem y z) : M.mem x z :=
    ((hw.isOrdinal K).mem zw).transitive y yz x xy
  have ne x y (xy : M.mem x y) : x≠y := fun eq=>KP.mem_irrefl_d K y (eq ▸ xy)
  have h02 := trans _ _ _ tags.w2 tags.h01 tags.h12
  have h03 := trans _ _ _ tags.w3 h02 tags.h23
  have h04 := trans _ _ _ tags.w4 h03 tags.h34
  have h05 := trans _ _ _ tags.w5 h04 tags.h45
  have h13 := trans _ _ _ tags.w3 tags.h12 tags.h23
  have h14 := trans _ _ _ tags.w4 h13 tags.h34
  have h15 := trans _ _ _ tags.w5 h14 tags.h45
  have h24 := trans _ _ _ tags.w4 tags.h23 tags.h34
  have h25 := trans _ _ _ tags.w5 h24 tags.h45
  have h35 := trans _ _ _ tags.w5 tags.h34 tags.h45
  have n01 := ne _ _ tags.h01
  have n02 := ne _ _ h02
  have n03 := ne _ _ h03
  have n04 := ne _ _ h04
  have n05 := ne _ _ h05
  have n12 := ne _ _ tags.h12
  have n13 := ne _ _ h13
  have n14 := ne _ _ h14
  have n15 := ne _ _ h15
  have n23 := ne _ _ tags.h23
  have n24 := ne _ _ h24
  have n25 := ne _ _ h25
  have n34 := ne _ _ tags.h34
  have n35 := ne _ _ h35
  have n45 := ne _ _ tags.h45
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [vp_code_atoms_normal Z cfF loc] <;>
    simp [n01,n02,n03,n04,n05,n12,n13,n14,n15,n23,n24,n25,n34,n35,n45,
      Ne.symm n01,Ne.symm n02,Ne.symm n03,Ne.symm n04,Ne.symm n05,
      Ne.symm n12,Ne.symm n13,Ne.symm n14,Ne.symm n15,Ne.symm n23,Ne.symm n24,
      Ne.symm n25,Ne.symm n34,Ne.symm n35,Ne.symm n45]

#print axioms vp_code_atoms_read
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
