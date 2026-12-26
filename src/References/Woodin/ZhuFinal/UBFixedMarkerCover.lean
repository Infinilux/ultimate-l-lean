import UBFixedHCMarkerExtension
import UltimateL_WoodinGHReadyRootsCofinal
import UBDerivedHCCounted
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2000000
theorem vp_baire_union_surj {ω R S H U f g : M.Domain}
    (real : Baire_d I ω R) (un : M.IsUnionOfTwo U S H)
    (fF : M.IsSetFunctionFromTo I f R S) (fO : M.IsSetSurjectiveOnto I f R S)
    (gF : M.IsSetFunctionFromTo I g R H) (gO : M.IsSetSurjectiveOnto I g R H) :
    ∃ a, M.IsSetFunctionFromTo I a R U ∧ M.IsSetSurjectiveOnto I a R U := by
  obtain ⟨J,j⟩ := npair_exists_l I Z real.1
  obtain ⟨b,bR,c,cR,neq⟩ := UltimateL.Intro.Remark44.distinct Z real
  obtainₛ (point) F,hF,read := ⟪x ∈ R ↦ v ∈ U | ∃ p ∈ R, ∃ q ∈ R,
    Rp_d(J,p,q,x) ∧ ((p = b ∧ rd_entry0_sat_l(q,v,f)) ∨
      (p ≠ b ∧ rd_entry0_sat_l(q,v,g)))⟫ using I
  case value =>
    intro x hx
    obtain ⟨p,q,fp,fq,pq⟩ := rp_decode_l I Z j ((real.2 x).mp hx)
    have pr := (real.2 p).mpr fp
    have qr := (real.2 q).mpr fq
    have unique {p' q'} (pR : M.mem p' R) (qR : M.mem q' R) (pq' : Rp_d I J p' q' x) :=
      rp_injective_l I Z.1 j fp fq ((real.2 p').mp pR) ((real.2 q').mp qR) pq pq'
    by_cases h : p = b
    · obtain ⟨v,vs,qv⟩ := fF.2.2 q qr
      refine ⟨v,(un v).mpr (.inl vs),⟨p,pr,q,qr,pq,.inl ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => fF.1.2 _ _ _ qv hy.2) (fun hy => (hy.1 h).elim)
    · obtain ⟨v,vh,qv⟩ := gF.2.2 q qr
      refine ⟨v,(un v).mpr (.inr vh),⟨p,pr,q,qr,pq,.inr ⟨h,qv⟩⟩,?_⟩
      rintro y ⟨p',hp',q',hq',pq',law⟩
      obtain ⟨rfl,rfl⟩ := unique hp' hq' pq'
      exact law.elim (fun hy => (h hy.1).elim) (fun hy => gF.1.2 _ _ _ qv hy.2)
  refine ⟨F,hF,?_⟩
  intro v hv
  rcases (un v).mp hv with vs | vh
  · obtain ⟨q,qr,qv⟩ := fO v vs
    obtain ⟨x,fx,bq⟩ := rp_exists_l I Z j ((real.2 b).mp bR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,b,bR,q,qr,bq,.inl ⟨rfl,qv⟩⟩⟩
  · obtain ⟨q,qr,qv⟩ := gO v vh
    obtain ⟨x,fx,cq⟩ := rp_exists_l I Z j ((real.2 c).mp cR) ((real.2 q).mp qr)
    have xr := (real.2 x).mpr fx
    exact ⟨x,xr,(read x v).mpr ⟨xr,c,cR,q,qr,cq,.inr ⟨neq.symm,qv⟩⟩⟩


/-- An actual nonempty counted set is a real-surjection target, no AC. -/
theorem vp_counted_baire_cover {w R P b : M.Domain}
    (real : Baire_d I w R) (cnt : M.CardinalLessOrEqual I P w)
    (bp : M.mem b P) :
    ∃F,M.IsSetFunctionFromTo I F R P∧M.IsSetSurjectiveOnto I F R P := by
  obtain ⟨j,ji⟩ := cnt
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtainₛ (point) F,ff,fr := ⟪r∈R ↦ a∈P | ∃i∈w,rd_entry0_sat_l(o,i,r) ∧
    (rd_entry0_sat_l(a,i,j) ∨ (a=b ∧ ¬∃t∈P,rd_entry0_sat_l(t,i,j)))⟫ using I
  case value =>
    intro r rr
    obtain ⟨i,iw,ri⟩ := ((real.2 r).mp rr).2.2 o ow
    by_cases h : ∃t,M.mem t P∧Rd_entry_d t i j
    · obtain ⟨t,tp,ti⟩ := h
      refine ⟨t,tp,⟨i,iw,ri,.inl ti⟩,?_⟩
      rintro y ⟨k,kw,rk,law⟩
      have eq := ((real.2 r).mp rr).1.2 o i k ri rk
      subst k
      exact law.elim (fun yj=>ji.2 t y i ti yj) (fun bad=>(bad.2 ⟨t,tp,ti⟩).elim)
    · refine ⟨b,bp,⟨i,iw,ri,.inr ⟨rfl,h⟩⟩,?_⟩
      rintro y ⟨k,kw,rk,law⟩
      have eq := ((real.2 r).mp rr).1.2 o i k ri rk
      subst k
      exact law.elim (fun yj=>(h ⟨y,ji.1.input_mem_of_pairMember yj,yj⟩).elim) (fun bad=>bad.1.symm)
  refine ⟨F,ff,?_⟩
  intro a ap
  obtain ⟨i,iw,ai⟩ := ji.1.2.2 a ap
  obtain ⟨r,rf,rh⟩ := ZF.exists_constantFunction Z I (source:=w) iw
  have rr := (real.2 r).mpr rf
  exact ⟨r,rr,(fr r a).mpr ⟨rr,i,iw,(rh o i).mpr ⟨ow,rfl⟩,.inl ai⟩⟩

#print axioms vp_baire_union_surj
#print axioms vp_counted_baire_cover
end UltimateL.RouteCol
