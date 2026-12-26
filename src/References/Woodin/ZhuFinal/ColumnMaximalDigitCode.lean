import UBMaximalTraceCone
import UBRelativeSectionReaderImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1200000
set_predicate VpRealDigitCode / vp_real_digit_code_m (R L H o x n m r) in M using I :=
  ⟪∃p∈R,∃a∈R,∃b∈R,re_sat_l(L,p,x)∧re_sat_l(H,p,a)∧
    re_sat_l(L,r,p)∧re_sat_l(H,r,b)∧rd_entry0_sat_l(o,n,a)∧rd_entry0_sat_l(o,m,b)⟫

theorem vp_real_digit_code_exists {w R L H o x n m : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H)
    (ow : M.mem o w) (xr : M.mem x R) (nw : M.mem n w) (mw : M.mem m w) :
    ∃r,M.mem r R∧VpRealDigitCode Z R L H o x n m r := by
  obtain ⟨a,af,ar⟩ := fn0_constant_l K (A:=w) nw
  have af' := fn0_function_l K af
  obtain ⟨p,pf,l,h⟩ := clock.join ((real.2 x).mp xr) af'
  obtain ⟨b,bf,br⟩ := fn0_constant_l K (A:=w) mw
  have bf' := fn0_function_l K bf
  obtain ⟨r,rf,lp,hb⟩ := clock.join pf bf'
  exact ⟨r,(real.2 r).mpr rf,p,(real.2 p).mpr pf,a,(real.2 a).mpr af',b,(real.2 b).mpr bf',
    l,h,lp,hb,(ar o n).mpr ⟨ow,rfl⟩,(br o m).mpr ⟨ow,rfl⟩⟩

theorem vp_real_digit_code_unique {w R L H o x n m r x' n' m' : M.Domain}
    (real : Baire_d I w R)
    (a : VpRealDigitCode Z R L H o x n m r) (bb : VpRealDigitCode Z R L H o x' n' m' r) :
    x=x'∧n=n'∧m=m' := by
  obtain ⟨p,pr,a,ar,b,br,px,pa,rp,rb,an,bm⟩ := a
  obtain ⟨p',pr',a',ar',b',br',px',pa',rp',rb',an',bm'⟩ := bb
  have pq := re_unique_l I Z.1 rp' rp
  subst p'
  have aq := re_unique_l I Z.1 pa' pa
  subst a'
  have bq := re_unique_l I Z.1 rb' rb
  subst b'
  exact ⟨re_unique_l I Z.1 px px',((real.2 a).mp ar).1.2 _ _ _ an an',((real.2 b).mp br).1.2 _ _ _ bm bm'⟩
#print axioms vp_real_digit_code_exists
#print axioms vp_real_digit_code_unique
end UltimateL.RouteCol
