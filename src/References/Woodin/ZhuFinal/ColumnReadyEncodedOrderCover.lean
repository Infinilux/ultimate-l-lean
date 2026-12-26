import ColumnReadyEncodedOrder
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2100000

/-- Every ordinal admitting an actual injection into κ is genuinely
represented by one real code in the universal κ×κ chart. Diagonal
bits mark the varying domain, the strict edges read its order;
the target ordinal is the exact rank norm, not merely a bound. -/
theorem vp_encoded_order_covers {w R f g V a F κ D α : M.Domain}
    (prod : M.IsCartesianProduct I D κ κ)
    (univ : ∀P,M.MemberSubset P D→∃p,M.mem p R∧∀i,M.mem i D→
        (M.mem i P↔VpReadyFiberBit w R f g V p a F i))
    (ord : M.IsOrdinal α) (small : M.CardinalLessOrEqual I α κ) :
    ∃p C W H,M.mem p R∧VpEncodedOrderRead w R f g V p a F κ D C W∧VpFullNorm (M:=M) C W α H := by
  obtain ⟨J,ji⟩ := small
  obtain ⟨C,cr⟩ := ZF.exists_range_of_setFunction Z I ji.1.1 ji.1.2.1
  have cκ : M.MemberSubset C κ := fun c cc=>by
    obtain ⟨i,ic⟩ := (cr c).mp cc
    exact ji.1.output_mem_of_pairMember ic
  have jb : M.IsSetBijectionFromTo I J α C := by
    refine ⟨⟨⟨ji.1.1,ji.1.2.1,fun i ia=>?_⟩,ji.2⟩,fun c cc=>?_⟩
    · obtain ⟨c,_,ic⟩ := ji.1.2.2 i ia
      exact ⟨c,(cr c).mpr ⟨i,ic⟩,ic⟩
    · obtain ⟨i,ic⟩ := (cr c).mp cc
      exact ⟨i,ji.1.input_mem_of_pairMember ic,ic⟩
  obtain ⟨H,hb⟩ := ZF.exists_inverseBijection Z I jb
  obtainₛ W,ww,wr := ⟪i,j∈C|∃u∈α,∃v∈α,rd_entry0_sat_l(i,u,H)∧rd_entry0_sat_l(j,v,H)∧u∈v⟫ using I
  have comp i j u v (iu : Rd_entry_d i u H) (jv : Rd_entry_d j v H) : Rd_entry_d i j W↔M.mem u v := by
    constructor
    · intro h
      obtain ⟨_,_,u',_,v',_,iu',jv',uv⟩ := (wr i j).mp h
      exact (hb.1.1.1.2 _ _ _ iu' iu) ▸ (hb.1.1.1.2 _ _ _ jv' jv) ▸ uv
    · intro uv
      exact (wr i j).mpr ⟨hb.1.1.input_mem_of_pairMember iu,hb.1.1.input_mem_of_pairMember jv,
        u,hb.1.1.output_mem_of_pairMember iu,v,hb.1.1.output_mem_of_pairMember jv,iu,jv,uv⟩
  have wsub : M.MemberSubset W D := by
    intro z zw
    obtain ⟨i,j,pair⟩ := ww.1 z zw
    obtain ⟨ic,jc,_⟩ := (wr i j).mp ⟨z,pair,zw⟩
    exact (prod z).mpr ⟨i,cκ i ic,j,cκ j jc,pair⟩
  have strict i (h : Rd_entry_d i i W) : False := by
    obtain ⟨ic,_,_⟩ := (wr i i).mp h
    obtain ⟨j,ja,ij⟩ := hb.1.1.2.2 i ic
    exact KP.mem_irrefl_d K j ((comp i i j j ij ij).mp h)
  obtainₛ P,pr := ⟪z∈D| z∈W∨∃i∈C,kpair0_sat_l(z,i,i)⟫
  obtain ⟨p,prR,code⟩ := univ P (fun z zp=>((pr z).mp zp).1)
  have dcode i (ik : M.mem i κ) : M.mem i C↔VpEncodedDomain w R f g V p a F D i := by
    constructor
    · intro ic
      obtain ⟨z,pair⟩ := I.total i i
      have zd := (prod z).mpr ⟨i,ik,i,ik,pair⟩
      exact ⟨z,zd,pair,(code z zd).mp ((pr z).mpr ⟨zd,.inr ⟨i,ic,pair⟩⟩)⟩
    · rintro ⟨z,zd,pair,bit⟩
      rcases ((pr z).mp ((code z zd).mpr bit)).2 with zw|⟨i',ic,pair'⟩
      · exact (strict i ⟨z,pair,zw⟩).elim
      · exact (kpair_injective_l M pair pair').1.symm ▸ ic
  have wcode z (zd : M.mem z D) : M.mem z W↔VpEncodedOrder w R f g V p a F κ z := by
    constructor
    · intro zw
      obtain ⟨i,j,pair⟩ := ww.1 z zw
      obtain ⟨ic,jc,_⟩ := (wr i j).mp ⟨z,pair,zw⟩
      have ne : i≠j := by
        intro e
        subst j
        exact strict i ⟨z,pair,zw⟩
      exact ⟨(code z zd).mp ((pr z).mpr ⟨zd,.inl zw⟩),i,cκ i ic,j,cκ j jc,ne,pair⟩
    · rintro ⟨bit,i,ik,j,jk,ne,pair⟩
      rcases ((pr z).mp ((code z zd).mpr bit)).2 with zw|⟨h,hc,pair'⟩
      · exact zw
      · obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
        exact (ne rfl).elim
  exact ⟨p,C,W,H,prR,⟨cκ,wsub,dcode,wcode⟩,
    vp_full_norm_of_function Z ord hb.1.1 hb.2 comp⟩

#print axioms vp_encoded_order_covers
end UltimateL.RouteCol

