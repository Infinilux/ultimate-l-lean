import ColumnReadyResponseBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

set_predicate VpPackedBound / vp_packed_bound_m (R A E w L H T idx z B p x v) in M :=
  ⟪∃n∈w,∃c∈R,∃a∈R,VpReadBound(w,w,L,p,a)∧rd_entry0_sat_l(z,n,a)∧VpReadBound(w,w,H,p,c)∧
    ∃r∈R,VpFollowBound(w,T,H,idx,c,r)∧VpReadBound(w,w,L,r,x)∧
    ∃y∈R,VpReadBound(w,w,H,r,y)∧rd_entry0_sat_l(x,y,A)∧rd_entry0_sat_l(y,x,A)∧
    ∃e∈B,rd_entry0_sat_l(y,e,E)∧rd_entry0_sat_l(n,v,e)⟫
theorem vp_packed_bound_delta {n} (R A E w L H T idx z B p x v : Term n) :
    (vp_packed_bound_m R A E w L H T idx z B p x v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (vp_read_bound_delta ..)
    (.conj (rd_entry0_delta_l ..) (.conj (vp_read_bound_delta ..)
      (.existsMem _ (.conj (vp_follow_bound_delta ..) (.conj (vp_read_bound_delta ..)
        (.existsMem _ (.conj (vp_read_bound_delta ..) (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))))))))

theorem vp_packed_bound_exact {w R A E L H T idx z B p x v : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H)
    (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx)
    (pr : M.mem p R) (xr : M.mem x R)
    (cover : ∀y e,Rd_entry_d y e E→M.mem e B) :
    VpPackedBound R A E w L H T idx z B p x v↔VpPackedRaw Z R A E w L H idx z p x v := by
  have pf := (real.2 p).mp pr
  have xf := (real.2 x).mp xr
  constructor
  · rintro ⟨n,nw,c,cr,a,ar,la,zn,hc,r,rr,fol,lx,y,yr,hy,xy,yx,e,eb,ye,nv⟩
    have cf := (real.2 c).mp cr
    have af := (real.2 a).mp ar
    have rf := (real.2 r).mp rr
    have yf := (real.2 y).mp yr
    obtain ⟨s,dec⟩ := gs_decode_l I Z num.function.1 cf
    exact ⟨n,nw,c,cr,a,ar,(vp_read_bound_exact Z clock.left.1 pf af).mp la,
      zn,(vp_read_bound_exact Z clock.right.1 pf cf).mp hc,s,gs_decode_re Z num dec,r,rr,
      (vp_follow_bound_exact Z real clock words num rr dec).mp fol,
      (vp_read_bound_exact Z clock.left.1 rf xf).mp lx,y,yr,
      (vp_read_bound_exact Z clock.right.1 rf yf).mp hy,xy,yx,e,ye,nv⟩
  · rintro ⟨n,nw,c,cr,a,ar,la,zn,hc,s,rs,r,rr,fol,lx,y,yr,hy,xy,yx,e,ye,nv⟩
    have cf := (real.2 c).mp cr
    have af := (real.2 a).mp ar
    have rf := (real.2 r).mp rr
    have yf := (real.2 y).mp yr
    obtain ⟨t,dec⟩ := gs_decode_l I Z num.function.1 cf
    have st := re_unique_l I Z.1 rs (gs_decode_re Z num dec)
    subst t
    exact ⟨n,nw,c,cr,a,ar,(vp_read_bound_exact Z clock.left.1 pf af).mpr la,
      zn,(vp_read_bound_exact Z clock.right.1 pf cf).mpr hc,r,rr,
      (vp_follow_bound_exact Z real clock words num rr dec).mpr fol,
      (vp_read_bound_exact Z clock.left.1 rf xf).mpr lx,y,yr,
      (vp_read_bound_exact Z clock.right.1 rf yf).mpr hy,xy,yx,e,cover y e ye,ye,nv⟩

#print axioms vp_packed_bound_exact
end UltimateL.RouteCol
