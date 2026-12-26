import UBVopenkaIndexCode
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

theorem vp_index_filter_equiv {a b C L z F T f g l z' E U H H' : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C) (gg : M.IsSetBijectionFromTo J g b F)
    (maps : VpIndexMaps a b C L z F T f g l z' E U)
    (sub : M.MemberSubset H a) (sub' : M.MemberSubset H' C)
    (read : ∀ i p,Rd_entry_d i p f → (M.mem i H ↔ M.mem p H')) :
    VpFilter a l z' H ↔ VpFilter C L z H' := by
  -- Keep the existing public parameter for compatibility.
  have _ := gg
  have total i ia : ∃ p,Rd_entry_d i p f := (ff.1.1.2.2 i ia).imp fun _ h => h.2
  have onto p pc : ∃ i,Rd_entry_d i p f := (ff.2 p pc).imp fun _ h => h.2
  have edge i j p q (ip : Rd_entry_d i p f) (jq : Rd_entry_d j q f) :
      Rd_entry_d i j l ↔ Rd_entry_d p q L := by
    constructor
    · rintro h
      obtain ⟨p',q',ip',jq',pq⟩ := maps.2.1 i j |>.mp h
      have ep := ff.1.1.1.2 i p' p ip' ip
      have eq := ff.1.1.1.2 j q' q jq' jq
      exact ep ▸ eq ▸ pq
    · exact fun h => (maps.2.1 i j).mpr ⟨p,q,ip,jq,h⟩
  constructor
  · rintro ⟨_,nz,non,up,dir⟩
    refine ⟨sub',fun h => nz ((read z' z maps.1).mpr h),?_,?_,?_⟩
    · obtain ⟨i,ih⟩ := non
      obtain ⟨p,ip⟩ := total i (sub i ih)
      exact ⟨p,(read i p ip).mp ih⟩
    · intro p ph q qc pq
      obtain ⟨i,ip⟩ := onto p (sub' p ph)
      obtain ⟨j,jq⟩ := onto q qc
      exact (read j q jq).mp (up i ((read i p ip).mpr ph) j
        (ff.1.1.input_mem_of_pairMember jq) ((edge i j p q ip jq).mpr pq))
    · intro p ph q qh
      obtain ⟨i,ip⟩ := onto p (sub' p ph)
      obtain ⟨j,jq⟩ := onto q (sub' q qh)
      obtain ⟨k,kh,ki,kj⟩ := dir i ((read i p ip).mpr ph) j ((read j q jq).mpr qh)
      obtain ⟨v,kv⟩ := total k (sub k kh)
      exact ⟨v,(read k v kv).mp kh,(edge k i v p kv ip).mp ki,(edge k j v q kv jq).mp kj⟩
  · rintro ⟨_,nz,non,up,dir⟩
    refine ⟨sub,fun h => nz ((read z' z maps.1).mp h),?_,?_,?_⟩
    · obtain ⟨p,ph⟩ := non
      obtain ⟨i,ip⟩ := onto p (sub' p ph)
      exact ⟨i,(read i p ip).mpr ph⟩
    · intro i ih j ja ij
      obtain ⟨p,ip⟩ := total i (sub i ih)
      obtain ⟨q,jq⟩ := total j ja
      exact (read j q jq).mpr (up p ((read i p ip).mp ih) q
        (ff.1.1.output_mem_of_pairMember jq) ((edge i j p q ip jq).mp ij))
    · intro i ih j jh
      obtain ⟨p,ip⟩ := total i (sub i ih)
      obtain ⟨q,jq⟩ := total j (sub j jh)
      obtain ⟨v,vh,vp,vq⟩ := dir p ((read i p ip).mp ih) q ((read j q jq).mp jh)
      obtain ⟨k,kv⟩ := onto v (sub' v vh)
      exact ⟨k,(read k v kv).mpr vh,(edge k i v p kv ip).mpr vp,(edge k j v q kv jq).mpr vq⟩

theorem vp_index_hits_equiv {a b C L z F T f g l z' E U H H' : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C) (gg : M.IsSetBijectionFromTo J g b F)
    (maps : VpIndexMaps a b C L z F T f g l z' E U)
    (sub : M.MemberSubset H a) (sub' : M.MemberSubset H' C)
    (read : ∀ i p,Rd_entry_d i p f → (M.mem i H ↔ M.mem p H')) :
    (∀ i,M.mem i b → ∃ j,M.mem j H ∧ Rd_entry_d i j E) ↔
    (∀ D,M.mem D F → ∃ q,M.mem q H' ∧ M.mem q D) := by
  -- Keep the existing public parameter for compatibility.
  have _ := sub
  constructor
  · intro hits D dF
    obtain ⟨i,ib,iD⟩ := gg.2 D dF
    obtain ⟨j,jh,ij⟩ := hits i ib
    obtain ⟨D',p,id',jp,pD'⟩ := (maps.2.2.1 i j).mp ij
    have eq := gg.1.1.1.2 i D' D id' iD
    exact ⟨p,(read j p jp).mp jh,eq ▸ pD'⟩
  · intro hits i ib
    obtain ⟨D,dF,id⟩ := gg.1.1.2.2 i ib
    obtain ⟨p,ph,pD⟩ := hits D dF
    obtain ⟨j,ja,jp⟩ := ff.2 p (sub' p ph)
    exact ⟨j,(read j p jp).mpr ph,(maps.2.2.1 i j).mpr ⟨D,p,id,jp,pD⟩⟩

theorem vp_index_digits_equiv {a b C L z F T f g l z' E U H H' y : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C)
    (maps : VpIndexMaps a b C L z F T f g l z' E U)
    (sub' : M.MemberSubset H' C)
    (read : ∀ i p,Rd_entry_d i p f → (M.mem i H ↔ M.mem p H')) :
    (∀ k,M.mem k y ↔ ∃ j,M.mem j H ∧ Rd_entry_d j k U) ↔
    (∀ k,M.mem k y ↔ ∃ p,M.mem p H' ∧ Rd_entry_d p k T) := by
  have eq k : (∃ j,M.mem j H ∧ Rd_entry_d j k U) ↔ ∃ p,M.mem p H' ∧ Rd_entry_d p k T := by
    constructor
    · rintro ⟨j,jh,jk⟩
      obtain ⟨p,jp,pk⟩ := (maps.2.2.2.1 j k).mp jk
      exact ⟨p,(read j p jp).mp jh,pk⟩
    · rintro ⟨p,ph,pk⟩
      obtain ⟨j,ja,jp⟩ := ff.2 p (sub' p ph)
      exact ⟨j,(read j p jp).mpr ph,(maps.2.2.2.1 j k).mpr ⟨p,jp,pk⟩⟩
  exact ⟨fun h k => (h k).trans (eq k),fun h k => (h k).trans (eq k).symm⟩

/-- Exact re-indexing: a new generic-code output is the same literal
real, not a projection-equivalent or altered marked test. -/
theorem vp_index_output_equiv {a b C L z F T f g l z' E U y : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C) (gg : M.IsSetBijectionFromTo J g b F)
    (maps : VpIndexMaps a b C L z F T f g l z' E U) :
    VpIndexOutput a b l z' E U y ↔ VpCodeOutput C L z F T y := by
  constructor
  · rintro ⟨H,filter,hits,digits⟩
    obtainₛ H',h := ⟪p ∈ C | ∃ i ∈ H,rd_entry0_sat_l(i,p,f)⟫
    have sub' : M.MemberSubset H' C := fun p ph => ((h p).mp ph).1
    have read i p (ip : Rd_entry_d i p f) : M.mem i H ↔ M.mem p H' := by
      constructor
      · intro ih
        exact (h p).mpr ⟨ff.1.1.output_mem_of_pairMember ip,i,ih,ip⟩
      · intro ph
        obtain ⟨_,j,jh,jp⟩ := (h p).mp ph
        exact ff.1.2 j i p jp ip ▸ jh
    exact ⟨H',(vp_index_filter_equiv Z ff gg maps filter.1 sub' read).mp filter,
      (vp_index_hits_equiv Z ff gg maps filter.1 sub' read).mp hits,
      (vp_index_digits_equiv Z ff maps sub' read).mp digits⟩
  · rintro ⟨H',filter,hits,digits⟩
    obtainₛ H,h := ⟪i ∈ a | ∃ p ∈ H',rd_entry0_sat_l(i,p,f)⟫
    have sub : M.MemberSubset H a := fun i ih => ((h i).mp ih).1
    have read i p (ip : Rd_entry_d i p f) : M.mem i H ↔ M.mem p H' := by
      constructor
      · intro ih
        obtain ⟨_,q,qh,iq⟩ := (h i).mp ih
        exact ff.1.1.1.2 i q p iq ip ▸ qh
      · intro ph
        exact (h i).mpr ⟨ff.1.1.input_mem_of_pairMember ip,p,ph,ip⟩
    exact ⟨H,(vp_index_filter_equiv Z ff gg maps sub filter.1 read).mpr filter,
      (vp_index_hits_equiv Z ff gg maps sub filter.1 read).mpr hits,
      (vp_index_digits_equiv Z ff maps filter.1 read).mpr digits⟩

#print axioms vp_index_output_equiv
end UltimateL.HODSeat.RelativeDegree.Vopenka
