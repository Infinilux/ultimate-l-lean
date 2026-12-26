import UBStrongCodeQuotientBottom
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

/-- A true local indexed output gives the identical literal output
of the actual induced quotient code. No global generic filter is
needed: this works on the strategy-closed range of a single factor. -/
theorem vp_induced_output_pushforward {a b l z E T c B L z' E' T' cut Q P v y : M.Domain}
    (inj : M.IsSetInjectionFromTo J v cut Q)
    (sa : M.MemberSubset a cut) (sb : M.MemberSubset b cut)
    (range : ∀ q,M.mem q P ↔ VpRange v q)
    (cond : ∀ i q,Rd_entry_d i q v → (M.mem i a ↔ M.mem q c))
    (dense : ∀ i q,Rd_entry_d i q v → (M.mem i b ↔ M.mem q B))
    (zero : Rd_entry_d z z' v)
    (order : ∀ i j q r,Rd_entry_d i q v → Rd_entry_d j r v → M.mem i a → M.mem j a →
      (Rd_entry_d i j l ↔ Rd_entry_d q r L))
    (inc : ∀ i j q r,Rd_entry_d i q v → Rd_entry_d j r v → M.mem i b → M.mem j a →
      (Rd_entry_d i j E ↔ Rd_entry_d q r E'))
    (digit : ∀ i q k,Rd_entry_d i q v → M.mem i a → (Rd_entry_d i k T ↔ Rd_entry_d q k T'))
    (out : VpIndexOutput a b l z E T y) :
    VpGameOutput c B L z' E' T' P y := by
  -- Keep the existing public parameter for compatibility.
  have _ := sb
  obtain ⟨H,filter,hits,output⟩ := out
  obtainₛ F,fl := ⟪q ∈ Q | ∃ i ∈ H,rd_entry0_sat_l(i,q,v)⟫
  have read i q (iq : Rd_entry_d i q v) : M.mem i H ↔ M.mem q F := by
    constructor
    · intro ih
      exact (fl q).mpr ⟨inj.1.output_mem_of_pairMember iq,i,ih,iq⟩
    · intro qF
      obtain ⟨_,j,jh,jq⟩ := (fl q).mp qF
      exact inj.2 j i q jq iq ▸ jh
  have pull q (qF : M.mem q F) : ∃ i,M.mem i H ∧ M.mem i a ∧ Rd_entry_d i q v := by
    obtain ⟨_,i,ih,iq⟩ := (fl q).mp qF
    exact ⟨i,ih,filter.1 i ih,iq⟩
  refine ⟨F,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨i,ih⟩ := filter.2.2.1
    have ia := filter.1 i ih
    obtain ⟨q,qq,iq⟩ := inj.1.2.2 i (sa i ia)
    exact ⟨q,(read i q iq).mp ih,(cond i q iq).mp ia⟩
  · intro q qF
    obtain ⟨i,ih,ia,iq⟩ := pull q qF
    refine ⟨(cond i q iq).mp ia,(range q).mpr ⟨i,iq⟩,?_⟩
    intro eq
    have same := Z.1.eq_of_same_members q z' eq
    have iz := inj.2 i z z' (same ▸ iq) zero
    exact filter.2.1 (iz ▸ ih)
  · intro q qF r rp hr
    obtain ⟨rc,rn,qr⟩ := hr
    obtain ⟨i,ih,ia,iq⟩ := pull q qF
    obtain ⟨j,jr⟩ := (range r).mp rp
    have ja := (cond j r jr).mpr rc
    exact (read j r jr).mp (filter.2.2.2.1 i ih j ja ((order i j q r iq jr ia ja).mpr qr))
  · intro q qF r rF
    obtain ⟨i,ih,ia,iq⟩ := pull q qF
    obtain ⟨j,jh,ja,jr⟩ := pull r rF
    obtain ⟨k,kh,ki,kj⟩ := filter.2.2.2.2 i ih j jh
    have ka := filter.1 k kh
    obtain ⟨s,_,ks⟩ := inj.1.2.2 k (sa k ka)
    exact ⟨s,(read k s ks).mp kh,(order k i s q ks iq ka ia).mp ki,(order k j s r ks jr ka ja).mp kj⟩
  · intro q qb qp
    obtain ⟨i,iq⟩ := (range q).mp qp
    have ib := (dense i q iq).mpr qb
    obtain ⟨j,jh,ij⟩ := hits i ib
    have ja := filter.1 j jh
    obtain ⟨r,_,jr⟩ := inj.1.2.2 j (sa j ja)
    exact ⟨r,(read j r jr).mp jh,(inc i j q r iq jr ib ja).mp ij⟩
  · intro k
    refine (output k).trans ⟨?_,?_⟩
    · rintro ⟨i,ih,ik⟩
      have ia := filter.1 i ih
      obtain ⟨q,_,iq⟩ := inj.1.2.2 i (sa i ia)
      exact ⟨q,(read i q iq).mp ih,(digit i q k iq ia).mp ik⟩
    · rintro ⟨q,qF,qk⟩
      obtain ⟨i,ih,ia,iq⟩ := pull q qF
      exact ⟨i,ih,(digit i q k iq ia).mpr qk⟩

#print axioms vp_induced_output_pushforward
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
