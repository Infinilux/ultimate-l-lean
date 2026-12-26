import ColumnPresentedDiagram
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
def vpTC : VpSmall 2 2 := (VpSmall.and (.bit 1 1 0) (VpSmall.and (VpSmall.allO (VpSmall.allO (VpSmall.imp (VpSmall.and (.bit 0 1 1) (VpSmall.and (.bit 0 0 0) (VpSmall.and (.bit 1 1 2) (.bit 1 0 1)))) (.bit 1 0 2)))) (VpSmall.allR (VpSmall.imp (VpSmall.and (.bit 0 1 1) (VpSmall.allO (VpSmall.allO (VpSmall.imp (VpSmall.and (.bit 1 1 1) (VpSmall.and (.bit 0 1 1) (VpSmall.and (.bit 1 0 0) (.bit 2 0 1)))) (.bit 0 0 0))))) (VpSmall.allO (VpSmall.imp (VpSmall.and (.bit 1 0 0) (.bit 2 0 1)) (.bit 0 0 0)))))))

def VpTCLabel (η X D E s p : M.Domain) : Prop :=
  Rd_entry_d p s E ∧
  (∀i,M.mem i η→∀j,M.mem j η→Rd_entry_d i i D∧Rd_entry_d j j D∧Rd_entry_d i s E∧Rd_entry_d j i E→Rd_entry_d j s E)∧
  ∀H,M.mem H X→(Rd_entry_d p p H∧
    ∀i,M.mem i η→∀j,M.mem j η→Rd_entry_d i i D∧Rd_entry_d i i H∧Rd_entry_d j j D∧Rd_entry_d j i E→Rd_entry_d j j H)→
      ∀i,M.mem i η→Rd_entry_d i i D∧Rd_entry_d i s E→Rd_entry_d i i H

theorem vp_tc_label_read {η X D E s p : M.Domain} :
    vpTC.nativeTruth η X (fun i=>[s,p].get i) (fun i=>[D,E].get i)↔VpTCLabel η X D E s p := by
  simp only [vpTC,VpTCLabel,VpSmall.nativeTruth,vpAllO_read,vpAllR_read,vpImp_read]
  rfl

/- The subset quantifier is over the actual universal relation rows,
so minimum transitive closure is checked against ALL actual sets,
not only the small Ready carrier's own available subsets. -/
set_option maxHeartbeats 3000000 in
theorem vp_tc_exact {η P X D E B L C F s p T q : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (model : VpDiagram η D E B L C F) (sT : Rd_entry_d s T F) (pq : Rd_entry_d p q F) :
    vpTC.nativeTruth η X (fun i=>[s,p].get i) (fun i=>[D,E].get i)↔Tc_d (M:=M) q T := by
  obtain ⟨field,edge,iso⟩ := model
  have ff := fn0_function_l K iso.function
  have sb := ff.input_mem_of_pairMember sT
  have pb := ff.input_mem_of_pairMember pq
  have tC := ff.output_mem_of_pairMember sT
  have qC := ff.output_mem_of_pairMember pq
  have eh {i j a b} (ia : Rd_entry_d i a F) (jb : Rd_entry_d j b F) :
      Rd_entry_d i j E↔M.mem a b := by
    have ib := ff.input_mem_of_pairMember ia
    have jb' := ff.input_mem_of_pairMember jb
    exact (show Rd_entry_d i j E↔Rd_entry_d i j L from ⟨fun h=>(edge _ _).mpr ⟨ib,jb',h⟩,fun h=>((edge _ _).mp h).2.2⟩).trans
      (iso.member _ ib _ jb' _ (ff.output_mem_of_pairMember ia) _ (ff.output_mem_of_pairMember jb) ia jb)
  rw [vp_tc_label_read]
  constructor
  · rintro ⟨ps,tr,min⟩
    refine ⟨?_,(eh pq sT).mp ps,?_⟩
    · intro a aT b ba
      obtain ⟨i,ib,ia⟩ := iso.onto a (iso.transitive T tC a aT)
      obtain ⟨j,jb,jb'⟩ := iso.onto b (iso.transitive a (ff.output_mem_of_pairMember ia) b ba)
      obtain ⟨ih,id⟩ := (field i).mp ib
      obtain ⟨jh,jd⟩ := (field j).mp jb
      exact (eh jb' sT).mp (tr i ih j jh ⟨id,jd,(eh ia sT).mpr aT,(eh jb' ia).mpr ba⟩)
    · intro V vt qv a aT
      obtainₛ H,hr,hread := ⟪i,j∈η | i=j∧∃v∈V,rd_entry0_sat_l(i,v,F)⟫ using I
      have hx := (pow H).mpr (fun t ht=>by
        obtain ⟨i,j,ij⟩ := hr.1 t ht
        obtain ⟨ih,jh⟩ := hr.2 i j ⟨t,ij,ht⟩
        exact (prod t).mpr ⟨i,ih,j,jh,ij⟩)
      have hp := (hread p p).mpr ⟨((field p).mp pb).1,((field p).mp pb).1,rfl,q,qv,pq⟩
      have closed : ∀i,M.mem i η→∀j,M.mem j η→Rd_entry_d i i D∧Rd_entry_d i i H∧Rd_entry_d j j D∧Rd_entry_d j i E→Rd_entry_d j j H := by
        intro i ih j jh h
        obtain ⟨_,_,_,v,vv,iv⟩ := (hread i i).mp h.2.1
        obtain ⟨b,bc,jb⟩ := ff.2.2 j ((field j).mpr ⟨jh,h.2.2.1⟩)
        have bV := vt v vv b ((eh jb iv).mp h.2.2.2)
        exact (hread j j).mpr ⟨jh,jh,rfl,b,bV,jb⟩
      obtain ⟨i,ib,ia⟩ := iso.onto a (iso.transitive T tC a aT)
      obtain ⟨ih,id⟩ := (field i).mp ib
      obtain ⟨_,_,_,v,vv,iv⟩ := (hread i i).mp (min H hx ⟨hp,closed⟩ i ih ⟨id,(eh ia sT).mpr aT⟩)
      exact (ff.1.2 _ _ _ iv ia) ▸ vv
  · intro tc
    refine ⟨(eh pq sT).mpr tc.2.1,?_,?_⟩
    · rintro i ih j jh ⟨id,jd,is,ji⟩
      obtain ⟨a,ac,ia⟩ := ff.2.2 i ((field i).mpr ⟨ih,id⟩)
      obtain ⟨b,bc,jb⟩ := ff.2.2 j ((field j).mpr ⟨jh,jd⟩)
      exact (eh jb sT).mpr (tc.1 a ((eh ia sT).mp is) b ((eh jb ia).mp ji))
    · rintro H hx ⟨hp,closed⟩ i ih ⟨id,is⟩
      obtainₛ V,vread := ⟪a∈C | ∃j∈B,rd_entry0_sat_l(j,a,F)∧rd_entry0_sat_l(j,j,H)⟫
      have vt : M.TransitiveSet V := by
        intro a av b ba
        obtain ⟨ac,j,jb,ja,jh⟩ := (vread a).mp av
        have bc := iso.transitive a ac b ba
        obtain ⟨k,kb,kv⟩ := iso.onto b bc
        obtain ⟨ji,jd⟩ := (field j).mp jb
        obtain ⟨ki,kd⟩ := (field k).mp kb
        exact (vread b).mpr ⟨bc,k,kb,kv,closed j ji k ki ⟨jd,jh,kd,(eh kv ja).mpr ba⟩⟩
      have qv := (vread q).mpr ⟨qC,p,pb,pq,hp⟩
      obtain ⟨a,ac,ia⟩ := ff.2.2 i ((field i).mpr ⟨ih,id⟩)
      have av := tc.2.2 V vt qv a ((eh ia sT).mp is)
      obtain ⟨_,j,jb,ja,jh⟩ := (vread a).mp av
      have eq := iso.injective _ ((field i).mpr ⟨ih,id⟩) _ jb _ ac ia ja
      exact eq.symm ▸ jh

#print axioms vp_tc_label_read
#print axioms vp_tc_exact
end UltimateL.RouteCol
