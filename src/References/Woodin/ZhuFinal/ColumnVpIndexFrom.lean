import ColumnVpAuditMatches
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpIndexedOutput / vpIndexedOutput_m (w tc tb tz tl te tt u c y) in M using Z,J :=
  ⟪∃ I,(∃ i,i ∈ I) ∧
    (∀ i ∈ I,i ∈ w ∧ VpAuditRead(u,c,tc,i,i,i) ∧ ¬ VpAuditRead(u,c,tz,i,i,i)) ∧
    (∀ i ∈ I,∀ j ∈ w,
      VpAuditRead(u,c,tc,j,j,j) ∧ ¬ VpAuditRead(u,c,tz,j,j,j) ∧
      VpAuditRead(u,c,tl,i,j,i) → j ∈ I) ∧
    (∀ i ∈ I,∀ j ∈ I,∃ k ∈ I,VpAuditRead(u,c,tl,k,i,k) ∧ VpAuditRead(u,c,tl,k,j,k)) ∧
    (∀ i ∈ w,VpAuditRead(u,c,tb,i,i,i) → ∃ k ∈ I,VpAuditRead(u,c,te,i,k,i)) ∧
    ∀ j ∈ w,∀ n ∈ w,rd_entry0_sat_l(j,n,y) ↔ ∃ i ∈ I,VpAuditRead(u,c,tt,i,j,n)⟫

set_predicate VpIndexedGood / vpIndexedGood_m (w R A tc tb tz tl te tt u c) in M using Z,J :=
  ⟪∀ y ∈ R,VpIndexedOutput(w,tc,tb,tz,tl,te,tt,u,c,y) → y ∈ A⟫

include Z in
theorem vp_index_output_of_range {w Q C B L z E T tc tb tz teq tl te tt u play c P y : M.Domain}
    (pf : M.IsSetFunctionFromTo J play w Q)
    (match' : VpMatches Z w C B L z E T tc tb tz teq tl te tt u play c)
    (pr : VpPlayRange (M:=M) w play P) (out : VpGameOutput (M:=M) C B L z E T P y) :
    VpIndexedOutput Z w tc tb tz tl te tt u c y := by
  obtain ⟨H,h,dense,digit⟩ := out
  obtainₛ I,ir := ⟪i ∈ w | ∃ p ∈ H,rd_entry0_sat_l(i,p,play)⟫
  have take i (ii : M.mem i I) := (ir i).mp ii
  have add i p (iw : M.mem i w) (ph : M.mem p H) (ip : Rd_entry_d i p play) := (ir i).mpr ⟨iw,p,ph,ip⟩
  refine ⟨I,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,ph,pc⟩ := h.1
    obtain ⟨i,iw,ip⟩ := (pr p).mp (h.2.1 p ph).2.1
    exact ⟨i,add i p iw ph ip⟩
  · intro i ii
    obtain ⟨iw,p,ph,ip⟩ := take i ii
    obtain ⟨pc,_,ne⟩ := h.2.1 p ph
    exact ⟨iw,(match'.cond i p iw ip).mpr pc,fun hit=>ne ((match'.zero i p iw ip).mp hit ▸ fun _=>Iff.rfl)⟩
  · intro i ii j jw ⟨cond,nb,ord⟩
    obtain ⟨iw,p,ph,ip⟩ := take i ii
    obtain ⟨q,qQ,jq⟩ := pf.2.2 j jw
    have qP := (pr q).mpr ⟨j,jw,jq⟩
    have qc := (match'.cond j q jw jq).mp cond
    have ne : ¬ ∀ x,M.mem x q ↔ M.mem x z := fun eq=>nb ((match'.zero j q jw jq).mpr (Z.1.eq_of_same_members _ _ eq))
    exact add j q jw (h.2.2.1 p ph q qP ⟨qc,ne,(match'.order i j p q iw jw ip jq).mp ord⟩) jq
  · intro i ii j ji
    obtain ⟨iw,p,ph,ip⟩ := take i ii
    obtain ⟨jw,q,qh,jq⟩ := take j ji
    obtain ⟨r,rh,rp,rq⟩ := h.2.2.2 p ph q qh
    obtain ⟨k,kw,kr⟩ := (pr r).mp (h.2.1 r rh).2.1
    exact ⟨k,add k r kw rh kr,(match'.order k i r p kw iw kr ip).mpr rp,
      (match'.order k j r q kw jw kr jq).mpr rq⟩
  · intro i iw b
    obtain ⟨p,pQ,ip⟩ := pf.2.2 i iw
    obtain ⟨q,qh,pq⟩ := dense p ((match'.dense i p iw ip).mp b) ((pr p).mpr ⟨i,iw,ip⟩)
    obtain ⟨k,kw,kq⟩ := (pr q).mp (h.2.1 q qh).2.1
    exact ⟨k,add k q kw qh kq,(match'.incidence i k p q iw kw ip kq).mpr pq⟩
  · intro j jw n nw
    constructor
    · rintro ⟨k,kjn,ky⟩
      obtain ⟨p,ph,pk⟩ := (digit k).mp ky
      obtain ⟨i,iw,ip⟩ := (pr p).mp (h.2.1 p ph).2.1
      exact ⟨i,add i p iw ph ip,(match'.digit i j n p iw jw nw ip).mpr ⟨k,kjn,pk⟩⟩
    · rintro ⟨i,ii,hit⟩
      obtain ⟨iw,p,ph,ip⟩ := take i ii
      obtain ⟨k,kjn,pk⟩ := (match'.digit i j n p iw jw nw ip).mp hit
      exact ⟨k,kjn,(digit k).mpr ⟨p,ph,pk⟩⟩
#print axioms vp_index_output_of_range
end UltimateL.RouteCol
