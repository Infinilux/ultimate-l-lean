import UltimateL_WoodinGHSlidingRanks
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


/- P is the actual real part; H gives its Wadge ranks; C reads the names.
T is a set of finite ordinal words, L its internal length-lex order, Q = T × R.
For fixed r and i only, take the first successful word. -/
set_predicate GhChartCandidate / ghChartCandidate_m (P Q C H p r i) in M :=
  ⟪∃ a ∈ Q, ∃ B ∈ P, kpair0_sat_l(a,p,r) ∧ rd_entry0_sat_l(a,B,C) ∧ rd_entry0_sat_l(B,i,H)⟫

theorem gh_chart_candidate_delta {n} (P Q C H p r i : Term n) :
    (ghChartCandidate_m P Q C H p r i).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

set_predicate GhChartSelected / ghChartSelected_m (P Q C H T L r i B) in M :=
  ⟪rd_entry0_sat_l(B,i,H) ∧ ∃ p ∈ T, ∃ a ∈ Q,
    kpair0_sat_l(a,p,r) ∧ rd_entry0_sat_l(a,B,C) ∧
    ∀ q ∈ T, GhChartCandidate(P,Q,C,H,q,r,i) → ¬ rd_entry0_sat_l(q,p,L)⟫

theorem gh_chart_selected_delta {n} (P Q C H T L r i B : Term n) :
    (ghChartSelected_m P Q C H T L r i B).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
    .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .imp (gh_chart_candidate_delta ..) (.neg (rd_entry0_delta_l ..))

variable (order : M.IsSetCodedWellOrder J L T)
    (prod : M.IsCartesianProduct J Q T R)
    (names : ∀ Y, M.mem Y P → ∃ p, M.mem p T ∧ ∃ r, M.mem r R ∧ GhLocalNameVal (M:=M) C p r Y)
    (unique : ∀ p r Y D, GhLocalNameVal (M:=M) C p r Y → GhLocalNameVal (M:=M) C p r D → Y = D)

include order prod names in
set_option maxHeartbeats 900000 in
theorem gh_chart_selected (yp : M.mem Y P) (yi : Rd_entry_d Y i H) :
    ∃ r, M.mem r R ∧ ∃ B, M.mem B P ∧ GhChartSelected (M:=M) P Q C H T L r i B := by
  obtain ⟨p,pt,r,rr,a,apr,ay⟩ := names Y yp
  obtainₛ D,read := ⟪s ∈ T | GhChartCandidate(P,Q,C,H,s,r,i)⟫
  have pd := (read p).mpr ⟨pt,a,(prod a).mpr ⟨p,pt,r,rr,apr⟩,Y,yp,apr,ay,yi⟩
  obtain ⟨s,sd,min⟩ := order.least D (fun _ h => ((read _).mp h).1) ⟨p,pd⟩
  obtain ⟨st,u,uq,B,bp,usr,ub,bi⟩ := (read s).mp sd
  refine ⟨r,rr,B,bp,bi,s,st,u,uq,usr,ub,?_⟩
  intro q qt good qs
  rcases min q ((read q).mpr ⟨qt,good⟩) with eq|sq
  · obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact order.linear.2.1.1 s st qs
  exact order.linear.2.1.1 s st (order.linear.2.1.2 s st q qt s st sq qs)

include order unique in
theorem gh_chart_selected_unique (bp : M.mem B P) (dp : M.mem D P)
    (hb : GhChartSelected (M:=M) P Q C H T L r i B)
    (hd : GhChartSelected (M:=M) P Q C H T L r i D) :
    B = D := by
  obtain ⟨bi,p,pt,a,aq,apr,ab,noP⟩ := hb
  obtain ⟨di,q,qt,u,uq,uqr,ud,noQ⟩ := hd
  rcases order.linear.2.2 p pt q qt with eq|pq|qp
  · obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact unique _ _ _ _ ⟨a,apr,ab⟩ ⟨u,uqr,ud⟩
  · exact (noQ p pt ⟨a,aq,B,bp,apr,ab,bi⟩ pq).elim
  exact (noP q qt ⟨u,uq,D,dp,uqr,ud,di⟩ qp).elim

#print axioms gh_chart_selected
#print axioms gh_chart_selected_unique
end UltimateL.Intro.RankMarker
