import UltimateL_WoodinGHNormSuccessorUnion

/-! A Jensen successor of an internally real-named predecessor has no
object collecting *all* its own subsets of Baire space. No chart of
the entire successor and no ambient-to-internal transfer are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2100000
variable {w R f g V U F P : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

set_predicate GhNormSmallEnclosure / ghNormSmallEnclosure_m (U R a) in M :=
  ⟪∃ A ∈ U, Formula.satisfies_isTransitive_iff(A) ∧ a ∈ A ∧
    ∃ F ∈ U, GhNormPartialNames(R,A,F)⟫

include real idx in
theorem gh_norm_successor_small_enclosure (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R V F)
    (a : M.Domain) (au : M.mem a U) : GhNormSmallEnclosure (M:=M) U R a := by
  let k := ZF.models_kpi_l Z
  obtain ⟨rud,sub,vu⟩ := jh_step_spec_l k level
  have tr := jh_step_transitive_l k tv level
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  obtain ⟨B,BF,bu,sing,bfu,bnames⟩ := gh_norm_successor_single_cover Z tv level vu ru fr
  obtain ⟨W,WF,wu,ww,wfu,wnames⟩ := gh_norm_successor_union_cover Z real idx tv level ru vu bu fu names bfu bnames
  have vw := (ww V).mpr (.inr ((sing V).mpr rfl))
  have tw : M.TransitiveSet W := by
    intro b bw c cb
    rcases (ww b).mp bw with bv|bb
    · exact (ww c).mpr (.inl (tv b bv c cb))
    · obtain rfl := (sing b).mp bb
      exact (ww c).mpr (.inl cb)
  obtain ⟨X,hX,cl⟩ := level
  obtainₛ D,dd := ⟪x ∈ U | GhNormSmallEnclosure(U,R,x)⟫
  have inside {z} (en : GhNormSmallEnclosure (M:=M) U R z) : M.mem z D := by
    obtain ⟨A,aU,tA,zA,L,lU,ls⟩ := en
    exact (dd z).mpr ⟨tr A aU z zA,A,aU,tA,zA,L,lU,ls⟩
  have closed : Rd_closed_d D := by
    intro op a b c ad bd cd y go
    obtain ⟨A,aU,tA,aa,Fa,fa,na⟩ := ((dd a).mp ad).2
    obtain ⟨B,bU,tB,bb,Fb,fb,nb⟩ := ((dd b).mp bd).2
    obtain ⟨C,cU,tC,cc,Fc,fc,nc⟩ := ((dd c).mp cd).2
    obtain ⟨AB,H,abu,ab,hu,nh⟩ := gh_norm_successor_union_cover Z real idx tv ⟨X,hX,cl⟩ ru aU bU fa na fb nb
    obtain ⟨ABC,L,abcu,abc,lu,nl⟩ := gh_norm_successor_union_cover Z real idx tv ⟨X,hX,cl⟩ ru abu cU hu nh fc nc
    have tAB : M.TransitiveSet AB := fun v vv u uv =>
      (ab u).mpr (((ab v).mp vv).imp (fun h=>tA v h u uv) (fun h=>tB v h u uv))
    have tABC : M.TransitiveSet ABC := fun v vv u uv =>
      (abc u).mpr (((abc v).mp vv).imp (fun h=>tAB v h u uv) (fun h=>tC v h u uv))
    obtain ⟨S,step⟩ := rd_step_exists_l K ABC
    obtain ⟨su,G,gu,ng⟩ := gh_norm_successor_step_cover Z real idx tv ⟨X,hX,cl⟩ ru abcu tABC step lu nl
    apply inside
    exact ⟨S,su,rd_step_transitive_l Z.1 tABC step,(step y).mpr
      (.inr ⟨op,a,b,c,(abc a).mpr (.inl ((ab a).mpr (.inl aa))),
        (abc b).mpr (.inl ((ab b).mpr (.inr bb))),(abc c).mpr (.inr cc),go⟩),G,gu,ng⟩
  apply ((dd a).mp ((rd_closure_spec_l k cl).2.2 D closed ?_ a au)).2
  intro x xx
  apply inside
  refine ⟨W,wu,tw,?_,WF,wfu,wnames⟩
  rcases (hX x).mp xx with xv|eqV
  · exact (ww x).mpr (.inl xv)
  · obtain rfl := Z.1.eq_of_same_members _ _ eqV
    exact vw

set_predicate GhNormNamesDiag / ghNormNamesDiag_m (P F x) in M :=
  ⟪¬∃ Y ∈ P, rd_entry0_sat_l(x,Y,F) ∧ x ∈ Y⟫

include real idx in
theorem gh_norm_successor_no_full_powerset (tv : M.TransitiveSet V) (level : Jh_step_d V U)
    (ru : M.mem R U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R V F)
    (pu : M.mem P U) (power : ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R) : False := by
  obtain ⟨A,_,tA,pa,H,hu,nh⟩ := gh_norm_successor_small_enclosure Z real idx tv level ru fu names P pu
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghNormNamesDiag_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))) }
  let ρ : Env M 2 := ⟨fun i=>[P,H].get i,fun _=>P⟩
  obtain ⟨D,du,dd⟩ := gh_norm_successor_separation Z tv level ru φ ρ
    (Fin.cases pu (Fin.cases hu (fun i=>i.elim0)))
  have law x : M.mem x D ↔ M.mem x R ∧ ¬∃ Y, M.mem Y P ∧ Rd_entry_d x Y H ∧ M.mem x Y := by
    rw [dd x];apply and_congr_right; intro _
    simp only [φ,schema_eval,ghNormNamesDiag_sat_l Z.1];rfl
  have dp := (power D).mpr ⟨du,fun x xd => ((law x).mp xd).1⟩
  have da := tA P pa D dp
  obtain ⟨q,qr,qd⟩ := nh.1 D da
  have no : ¬M.mem q D := fun yes => ((law q).mp yes).2 ⟨D,dp,qd,yes⟩
  apply no ((law q).mpr ⟨qr,?_⟩)
  rintro ⟨Y,yp,qy,yes⟩
  exact no (nh.unique Z qr (tA P pa Y yp) da qy qd ▸ yes)

#print axioms gh_norm_successor_small_enclosure
#print axioms gh_norm_successor_no_full_powerset
end UltimateL.Intro.RankMarker
