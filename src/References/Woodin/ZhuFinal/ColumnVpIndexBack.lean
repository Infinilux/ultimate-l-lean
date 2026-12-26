import ColumnVpIndexFrom
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_range_output_of_index {w Q C B L z E T tc tb tz teq tl te tt u play c P y : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q) (yf : M.IsSetFunctionFromTo J y w w)
    (digits : ∀ p k,Rd_entry_d p k T → ∃ j,M.mem j w ∧ ∃ n,M.mem n w ∧ KPair_d M k j n)
    (match' : VpMatches Z w C B L z E T tc tb tz teq tl te tt u play c)
    (pr : VpPlayRange (M:=M) w play P) (out : VpIndexedOutput Z w tc tb tz tl te tt u c y) :
    VpGameOutput (M:=M) C B L z E T P y := by
  obtain ⟨I,ne,cond,up,direct,dense,digit⟩ := out
  obtainₛ H,hr := ⟪p ∈ P | ∃ i ∈ I,rd_entry0_sat_l(i,p,play)⟫
  have iw i (ii : M.mem i I) := (cond i ii).1
  have take p (ph : M.mem p H) := (hr p).mp ph
  have add i p (ii : M.mem i I) (ip : Rd_entry_d i p play) := (hr p).mpr ⟨(pr p).mpr ⟨i,iw i ii,ip⟩,i,ii,ip⟩
  refine ⟨H,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · obtain ⟨i,ii⟩ := ne
    obtain ⟨p,pQ,ip⟩ := pf.2.2 i (iw i ii)
    exact ⟨p,add i p ii ip,(match'.cond i p (iw i ii) ip).mp (cond i ii).2.1⟩
  · intro p ph
    obtain ⟨pP,i,ii,ip⟩ := take p ph
    exact ⟨(match'.cond i p (iw i ii) ip).mp (cond i ii).2.1,pP,
      fun eq=>(cond i ii).2.2 ((match'.zero i p (iw i ii) ip).mpr (Z.1.eq_of_same_members _ _ eq))⟩
  · intro p ph q qP ⟨qc,ne,pq⟩
    obtain ⟨_,i,ii,ip⟩ := take p ph
    obtain ⟨j,jw,jq⟩ := (pr q).mp qP
    exact add j q (up i ii j jw ⟨(match'.cond j q jw jq).mpr qc,
      fun h=>ne ((match'.zero j q jw jq).mp h ▸ fun _=>Iff.rfl),
      (match'.order i j p q (iw i ii) jw ip jq).mpr pq⟩) jq
  · intro p ph q qh
    obtain ⟨_,i,ii,ip⟩ := take p ph
    obtain ⟨_,j,ji,jq⟩ := take q qh
    obtain ⟨k,ki,kp,kq⟩ := direct i ii j ji
    obtain ⟨r,rQ,kr⟩ := pf.2.2 k (iw k ki)
    exact ⟨r,add k r ki kr,(match'.order k i r p (iw k ki) (iw i ii) kr ip).mp kp,
      (match'.order k j r q (iw k ki) (iw j ji) kr jq).mp kq⟩
  · intro p pb pP
    obtain ⟨i,iw',ip⟩ := (pr p).mp pP
    obtain ⟨j,ji,hit⟩ := dense i iw' ((match'.dense i p iw' ip).mpr pb)
    obtain ⟨q,qQ,jq⟩ := pf.2.2 j (iw j ji)
    exact ⟨q,add j q ji jq,(match'.incidence i j p q iw' (iw j ji) ip jq).mp hit⟩
  · intro k
    constructor
    · intro ky
      obtain ⟨j,n,kjn⟩ := yf.1.1 k ky
      have jn : Rd_entry_d j n y := ⟨k,kjn,ky⟩
      obtain ⟨i,ii,hit⟩ := (digit j (yf.input_mem_of_pairMember jn) n (yf.output_mem_of_pairMember jn)).mp jn
      obtain ⟨p,pQ,ip⟩ := pf.2.2 i (iw i ii)
      obtain ⟨k',k'jn,pk'⟩ := (match'.digit i j n p (iw i ii) (yf.input_mem_of_pairMember jn)
        (yf.output_mem_of_pairMember jn) ip).mp hit
      exact ⟨p,add i p ii ip,kpair_unique_l M Z.1 kjn k'jn ▸ pk'⟩
    · rintro ⟨p,ph,pk⟩
      obtain ⟨_,i,ii,ip⟩ := take p ph
      obtain ⟨j,jw,n,nw,kjn⟩ := digits p k pk
      have hit := (match'.digit i j n p (iw i ii) jw nw ip).mpr ⟨k,kjn,pk⟩
      obtain ⟨k',k'jn,k'y⟩ := (digit j jw n nw).mpr ⟨i,ii,hit⟩
      exact kpair_unique_l M Z.1 kjn k'jn ▸ k'y

include Z in
theorem vp_indexed_good_iff {w R Q C B L z E T tc tb tz teq tl te tt u play c P A : M.Domain}
    (real : Baire_d J w R) (pf : M.IsSetFunctionFromTo J play w Q)
    (digits : ∀ p k,Rd_entry_d p k T → ∃ j,M.mem j w ∧ ∃ n,M.mem n w ∧ KPair_d M k j n)
    (match' : VpMatches Z w C B L z E T tc tb tz teq tl te tt u play c)
    (pr : VpPlayRange (M:=M) w play P) :
    VpIndexedGood Z w R A tc tb tz tl te tt u c ↔ VpGameGood (M:=M) R A C B L z E T P := by
  exact ⟨fun h y yr out=>h y yr (vp_index_output_of_range Z pf match' pr out),
    fun h y yr out=>h y yr (vp_range_output_of_index Z pf ((real.2 y).mp yr) digits match' pr out)⟩

#print axioms vp_range_output_of_index
#print axioms vp_indexed_good_iff
end UltimateL.RouteCol
