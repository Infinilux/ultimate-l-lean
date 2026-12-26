import UBStrongLocalCode
import UltimateL_Intro_Shift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.RouteOrdGame
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- All digit predicates of one actual real-valued map form a SINGLE
real subset. There is no simultaneous choice of infinity-Borel codes. -/
theorem vp_digit_payoff_exists {w R z F:M.Domain}
    (real:Baire_d J w R) (_zero:∀u,¬M.mem u z)
    (fn:M.IsSetFunctionFromTo J F R R) :
    ∃B,M.MemberSubset B R∧
      ∀x y n m p c,M.mem x R→Rd_entry_d x y F→M.mem n w→M.mem m w→
      M.mem p R→M.mem c R→Rd_entry_d z m p→Shift w p x→
      Rd_entry_d z n c→Shift w c p→(M.mem c B↔Rd_entry_d n m y) := by
  obtainₛ B,br:=⟪c∈R | ∃n∈w,∃m∈w,∃p∈R,∃x∈R,∃y∈R,
    rd_entry0_sat_l(z,n,c)∧Shift(w,c,p)∧rd_entry0_sat_l(z,m,p)∧
    Shift(w,p,x)∧rd_entry0_sat_l(x,y,F)∧rd_entry0_sat_l(n,m,y)⟫
  refine ⟨B,fun c cb=>((br c).mp cb).1,?_⟩
  intro x y n m p c xr xy nw mw pr cr mp px nc cp
  constructor
  · intro cb
    obtain ⟨_,n',_,m',_,p',p'r,x',x'r,y',_,n'c,cp',m'p',p'x',x'y',bit⟩:=(br c).mp cb
    have en:=((real.2 c).mp cr).1.2 z n' n n'c nc
    have ep:=shift_unique Z real p'r pr cp' cp
    subst p'
    have em:=((real.2 p).mp pr).1.2 z m' m m'p' mp
    have ex:=shift_unique Z real x'r xr p'x' px
    subst x'
    have ey:=fn.1.2 x y' y x'y' xy
    exact en ▸ em ▸ ey ▸ bit
  · intro bit
    exact (br c).mpr ⟨cr,n,nw,m,mw,p,pr,x,xr,y,fn.output_mem_of_pairMember xy,nc,cp,mp,px,xy,bit⟩

/-- A single actual local pointwise code for all digits of F. -/
theorem vp_digit_local_code {w R z F:M.Domain}
    (real:Baire_d J w R) (zero:∀u,¬M.mem u z)
    (fn:M.IsSetFunctionFromTo J F R R) (inf:LocalInfinityClause Z R) :
    ∃S,(∀a,M.mem a S→M.IsOrdinal a)∧∃φ:Formula 1 2,φ.FreeClosed∧
      ∀x y n m p c,M.mem x R→Rd_entry_d x y F→M.mem n w→M.mem m w→
      M.mem p R→M.mem c R→Rd_entry_d z m p→Shift w p x→
      Rd_entry_d z n c→Shift w c p→
      (Formula.satisfies (⟨fun i=>[S,c].get i,fun _=>S⟩:Env M 2) (vpPay_m φ)↔Rd_entry_d n m y) := by
  obtain ⟨B,sub,read⟩:=vp_digit_payoff_exists Z real zero fn
  obtain ⟨S,so,φ,cl,pay⟩:=vp_actual_local_code Z inf sub
  exact ⟨S,so,φ,cl,fun x y n m p c xr xy nw mw pr cr mp px nc cp=>
    (pay c cr).symm.trans (read x y n m p c xr xy nw mw pr cr mp px nc cp)⟩
#print axioms vp_digit_payoff_exists
#print axioms vp_digit_local_code
end UltimateL.RouteCol

