import UltimateL_WoodinGHSlidingPrefix
import UltimateL_WoodinGHReadyWadgeTable
import UltimateL_WoodinGHSlidingHard
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


set_predicate GhChartReads / ghChartReads_m (w R F U V E d A B k) in M :=
  ⟪GhReadyMap(w,R,F,U,V,E,d,k) ∧ ∀ x ∈ R, ∀ y ∈ R,
    Decodes(w,F,U,V,E,d,k,x,y,y) → (x ∈ A ↔ y ∈ B)⟫

theorem gh_chart_reads_delta {n} (w R F U V E d A B k : Term n) :
    (ghChartReads_m w R F U V E d A B k).IsDelta0 :=
  .conj (ghReadyMap_delta ..) (.forallMem _ (.forallMem _
    (.imp (decodes_delta ..) (.iff (.mem _ _) (.mem _ _)))))

variable {v : UltimateL.Intro.Wadge.Basis M} (basis : v.Valid Z R)

include Z in
theorem gh_chart_reads_unique (ar : M.MemberSubset A R) (cr : M.MemberSubset C R)
    (a : GhChartReads (M:=M) w R F U V E d A B k)
    (c : GhChartReads (M:=M) w R F U V E d C B k) : A = C := by
  refine Z.1.eq_of_same_members A C fun x => ?_
  have eq (xr : M.mem x R) : M.mem x A ↔ M.mem x C := by
    obtain ⟨y,yr,read⟩ := a.1.1 x xr
    exact (a.2 x xr y yr read).trans (c.2 x xr y yr read).symm
  exact ⟨fun h => (eq (ar _ h)).mp h,fun h => (eq (cr _ h)).mpr h⟩

include basis in
theorem gh_chart_iff :
    (∃ k, M.mem k R ∧ GhChartReads (M:=M) v.w R v.T v.U v.V v.E v.d A B k) ↔
    WadgeRed (D:=M) v.w R A B := by
  constructor
  · rintro ⟨k,_,good,law⟩
    obtain ⟨h,cont,read⟩ := gh_good_map_graph (b:=v) Z good
    exact ⟨h,(gh_continuous_iff_prefix_map Z basis.reals basis.finite).mp cont,fun x xr y yr xy =>
      law x xr y yr ((read x xr y yr).mpr xy)⟩
  · rintro ⟨h,map,law⟩
    obtain ⟨k,kr,good,read⟩ := gh_good_map_code Z basis
      ((gh_continuous_iff_prefix_map Z basis.reals basis.finite).mpr map)
    exact ⟨k,kr,good,fun x xr y yr rd => law x xr y yr ((read x xr y yr).mp rd)⟩

set_predicate GhChartPair / ghChartPair_m (w R F U V E d P p) in M :=
  ⟪∃ A ∈ P, ∃ B ∈ P, kpair0_sat_l(p,A,B) ∧
    (∃ k ∈ R, GhChartReads(w,R,F,U,V,E,d,A,B,k)) ∧
    ¬ ∃ k ∈ R, GhChartReads(w,R,F,U,V,E,d,B,A,k)⟫

theorem gh_chart_pair_delta {n} (w R F U V E d P p : Term n) :
    (ghChartPair_m w R F U V E d P p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .conj (.existsMem _ (gh_chart_reads_delta ..)) (.neg (.existsMem _ (gh_chart_reads_delta ..)))

include basis in
set_option maxHeartbeats 1800000 in
/-- A bounded strict Wadge comparator on an arbitrary *set* of real sets
in a ready level.  No choice of a naming map for the set is needed. -/
theorem gh_sliding_order (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S)
    (up : Ja_d (M:=M) S β T) (rt : M.mem R T)
    (carried : M.mem v.w T ∧ M.mem v.T T ∧ M.mem v.U T ∧ M.mem v.V T ∧ M.mem v.E T ∧ M.mem v.d T)
    (pt : M.mem P T) :
    ∃ W, M.mem W T ∧ ∀ A B, M.mem A P → M.mem B P →
      (Rd_entry_d A B W ↔ WadgeStrict (D:=M) v.w R A B) := by
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghChartPair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ gh_chart_pair_delta .. }
  let ρ : Env M 8 := ⟨fun i => [v.w,R,v.T,v.U,v.V,v.E,v.d,P].get i,fun _ => R⟩
  obtain ⟨Q,qt,qr⟩ := (plain_jensen_limit_rud Z lim up).exists_l K .prod pt pt pt
  obtain ⟨W,wt,law⟩ := plain_jensen_limit_separation Z lim tr up qt φ ρ
    (Fin.cases carried.1 (Fin.cases rt (Fin.cases carried.2.1 (Fin.cases carried.2.2.1
      (Fin.cases carried.2.2.2.1 (Fin.cases carried.2.2.2.2.1
        (Fin.cases carried.2.2.2.2.2 (Fin.cases pt (fun i => i.elim0)))))))))
  have read p : M.mem p W ↔ M.mem p Q ∧ GhChartPair (M:=M) v.w R v.T v.U v.V v.E v.d P p := by
    rw [law]
    simp only [schema_read,φ,ghChartPair_sat_l Z.1]
    rfl
  refine ⟨W,wt,?_⟩
  intro A B ap bp
  constructor
  · rintro ⟨p,pab,pw⟩
    obtain ⟨_,C,_,D,_,pcd,h,n⟩ := (read p).mp pw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pab pcd
    exact ⟨(gh_chart_iff Z basis).mp h,mt (gh_chart_iff Z basis).mpr n⟩
  · rintro ⟨h,n⟩
    obtain ⟨p,pab⟩ := J.total A B
    exact ⟨p,pab,(read p).mpr ⟨(qr p).mpr ⟨A,B,ap,bp,pab⟩,A,ap,B,bp,pab,
      (gh_chart_iff Z basis).mpr h,mt (gh_chart_iff Z basis).mp n⟩⟩

#print axioms gh_sliding_order
#print axioms gh_chart_reads_unique
end UltimateL.Intro.RankMarker
