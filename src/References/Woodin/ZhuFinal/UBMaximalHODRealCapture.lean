import RecoveryOldMaximalFunctionClosure
import ColumnVpStrategicMinbad
import UBMaximalTraceCone
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2600000

set_predicate VpMissingHODPick / vpMissingHODPick_m (S R x y) in M using Z,Z.1,J :=
  ⟪∃p C,kpair0_sat_l(p,S,x) ∧ (∀r,r∈C↔r∈R∧¬relLe_sat_l(S,r,x)) ∧
     (VpLeastObIn(C,p,y)∨(y=x∧∀r∈C,¬ob_sat_l(p,r)))⟫

theorem vp_missing_hod_pick_unique {S R x a b : M.Domain}
    (ha : VpMissingHODPick Z S R x a) (hb : VpMissingHODPick Z S R x b) : a=b := by
  obtain ⟨p,C,pp,cr,ha⟩ := ha
  obtain ⟨q,D,qp,dr,hb⟩ := hb
  have pq := kpair_unique_l M Z.1 pp qp
  subst q
  have eq := Z.1.eq_of_same_members C D fun r=>(cr r).trans (dr r).symm
  subst D
  rcases ha with ha|⟨ae,an⟩ <;> rcases hb with hb|⟨be,bn⟩
  · exact vp_least_ob_in_unique Z ha hb
  · obtain ⟨ac,r,re,_⟩ := ha
    exact (bn a ac ((ob_code_l J Z).mpr ⟨r,re⟩)).elim
  · obtain ⟨bc,r,re,_⟩ := hb
    exact (an b bc ((ob_code_l J Z).mpr ⟨r,re⟩)).elim
  · exact Z.1.eq_of_same_members a b fun v=>(ae v).trans (be v).symm

theorem vp_missing_hod_pick_exists {S R x : M.Domain} (xr : M.mem x R) :
    ∃ y,M.mem y R∧VpMissingHODPick Z S R x y := by
  obtain ⟨p,pp⟩ := J.total S x
  obtainₛ C,cr := ⟪r∈R | ¬relLe_sat_l(S,r,x)⟫
  by_cases obs : ∃y,M.mem y C∧Ob_d p y
  · obtain ⟨y,hit⟩ := vp_least_ob_in_exists Z obs
    exact ⟨y,((cr y).mp hit.1).1,p,C,pp,cr,.inl hit⟩
  · exact ⟨x,xr,p,C,pp,cr,.inr ⟨(fun _=>Iff.rfl),fun r rc h=>obs ⟨r,rc,h⟩⟩⟩

include Z in
/-- A maximal ordinal code captures all real OD_{S,x} values on one
actual S-cone. Only the least bad real is selected at each x; this is
a genuine function, not a uniformization of arbitrary witnesses. -/
theorem vp_maximal_hod_real_capture {w R S o : M.Domain}
    (real : Baire_d J w R) (sord : ∀a,M.mem a S→M.IsOrdinal a)
    (inf : LocalInfinityClause Z R) (empty : ∀a,¬M.mem a o)
    (maximal : ∀P,(∀a,M.mem a P→M.IsOrdinal a)→
      ∃c,M.mem c R∧∀x,M.mem x R→RelLe (M:=M) o c x→RelativeIncl R P S x) :
    ∃ c,M.mem c R∧∀x,M.mem x R→RelLe S c x→∀p,KPair_d M p S x→
      ∀y,M.mem y R→(RelLe S y x↔Ob_d p y) := by
  obtainₛ (point) F,ff,fr := ⟪x∈R ↦ y∈R | VpMissingHODPick(S,R,x,y)⟫ using J
  case value =>
    intro x xr
    obtain ⟨y,yr,hit⟩ := vp_missing_hod_pick_exists Z (S:=S) xr
    exact ⟨y,yr,hit,fun b bh=>vp_missing_hod_pick_unique Z hit bh⟩
  obtain ⟨c,cr,closure⟩ := vp_maximal_function_closed Z real ff inf empty maximal
  refine ⟨c,cr,?_⟩
  intro x xr cx p pp y yr
  obtain ⟨U,su⟩ := seed_exists Z S x
  constructor
  · intro yx
    exact relative_factor_all_ob Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) su pp y ((rel_le_seed Z su).mp yx)
  · intro yo
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,_,xv⟩ := ff.2.2 x xr
    obtain ⟨q,C,qp,Cread,pick⟩ := ((fr x v).mp xv).2
    have pq := kpair_unique_l M Z.1 pp qp
    subst q
    have yc := (Cread y).mpr ⟨yr,bad⟩
    rcases pick with hit|⟨_,miss⟩
    · obtain ⟨x',xr',cx',xx',x'x⟩ := vp_same_degree_base Z real sord xr cr su cx
      have vx' := closure x' xr' cx' x v xv xx'
      exact ((Cread v).mp hit.1).2 (rel_le_trans Z vx' x'x)
    · exact miss y yc yo

#print axioms vp_maximal_hod_real_capture
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
