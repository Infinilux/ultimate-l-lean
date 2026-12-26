import UBVopenkaCanonicalEnum
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpIndexFilter / vpIndexFilter_m (a l z H) in M using Z.1 :=
  ⟪VpFilter(a,l,z,H)⟫
set_predicate VpIndexOutput / vpIndexOutput_m (a b l z F T y) in M using Z.1 :=
  ⟪∃ H,VpIndexFilter(a,l,z,H) ∧ (∀ i ∈ b,∃ j ∈ H,rd_entry0_sat_l(i,j,F)) ∧
    (∀ k,k ∈ y ↔ ∃ j ∈ H,rd_entry0_sat_l(j,k,T))⟫

/-- All edge maps are actual relations on the chosen ordinal carriers.
No host-indexed choice of conditions is used. -/
set_predicate VpIndexMaps / vpIndexMaps_m (a b C L z F T f g l z' E U) in M using Z.1,J :=
  ⟪rd_entry0_sat_l(z',z,f) ∧
    (∀ i j,rd_entry0_sat_l(i,j,l) ↔ ∃ p q,
      rd_entry0_sat_l(i,p,f) ∧ rd_entry0_sat_l(j,q,f) ∧ rd_entry0_sat_l(p,q,L)) ∧
    (∀ i j,rd_entry0_sat_l(i,j,E) ↔ ∃ D p,
      rd_entry0_sat_l(i,D,g) ∧ rd_entry0_sat_l(j,p,f) ∧ p ∈ D) ∧
    (∀ j k,rd_entry0_sat_l(j,k,U) ↔ ∃ p,
      rd_entry0_sat_l(j,p,f) ∧ rd_entry0_sat_l(p,k,T)) ∧
    (∀ r ∈ l, ∃ i j,kpair0_sat_l(r,i,j)) ∧
    (∀ r ∈ E, ∃ i j,kpair0_sat_l(r,i,j)) ∧
    (∀ r ∈ U, ∃ j k,kpair0_sat_l(r,j,k))⟫

theorem vp_index_maps {a b C L z F T f g P : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C) (gg : M.IsSetBijectionFromTo J g b F)
    (zc : M.mem z C) (bound : ∀ q k,Rd_entry_d q k T → M.mem k P) :
    ∃ l z' E U,VpIndexMaps a b C L z F T f g l z' E U := by
  obtain ⟨z',_,zz⟩ := ff.2 z zc
  obtainₛ V,v := ⟪a ∪ b⟫
  obtainₛ l,rl,ll := ⟪i,j ∈ V | ∃ p q,rd_entry0_sat_l(i,p,f) ∧ rd_entry0_sat_l(j,q,f) ∧ rd_entry0_sat_l(p,q,L)⟫ using J
  have lawl i j : Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L :=
    (ll i j).trans ⟨fun h => h.2.2,fun ⟨p,q,ip,jq,pq⟩ =>
      ⟨(v i).mpr (.inl (ff.1.1.input_mem_of_pairMember ip)),
        (v j).mpr (.inl (ff.1.1.input_mem_of_pairMember jq)),p,q,ip,jq,pq⟩⟩
  obtainₛ E,re,le := ⟪i,j ∈ V | ∃ D p,rd_entry0_sat_l(i,D,g) ∧ rd_entry0_sat_l(j,p,f) ∧ p ∈ D⟫ using J
  have lawE i j : Rd_entry_d i j E ↔ ∃ D p,Rd_entry_d i D g ∧ Rd_entry_d j p f ∧ M.mem p D :=
    (le i j).trans ⟨fun h => h.2.2,fun ⟨D,p,id,jp,pD⟩ =>
      ⟨(v i).mpr (.inr (gg.1.1.input_mem_of_pairMember id)),
        (v j).mpr (.inl (ff.1.1.input_mem_of_pairMember jp)),D,p,id,jp,pD⟩⟩
  obtainₛ W,u := ⟪a ∪ P⟫
  obtainₛ U,ru,lu := ⟪j,k ∈ W | ∃ p,rd_entry0_sat_l(j,p,f) ∧ rd_entry0_sat_l(p,k,T)⟫ using J
  have lawU j k : Rd_entry_d j k U ↔ ∃ p,Rd_entry_d j p f ∧ Rd_entry_d p k T :=
    (lu j k).trans ⟨fun h => h.2.2,fun ⟨p,jp,pk⟩ =>
      ⟨(u j).mpr (.inl (ff.1.1.input_mem_of_pairMember jp)),
        (u k).mpr (.inr (bound p k pk)),p,jp,pk⟩⟩
  exact ⟨l,z',E,U,zz,lawl,lawE,lawU,rl.1,re.1,ru.1⟩

#print axioms vp_index_maps
end UltimateL.HODSeat.RelativeDegree.Vopenka
