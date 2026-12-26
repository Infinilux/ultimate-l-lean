import AvgTreeClosure
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- The upstream CC definition gives a common point. Actual maximality
upgrades this to literal measure-one countable intersection. -/
theorem avg_cc_intersection {w D U G:M.Domain}
    (hw:M.IsOmega w)(ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (gf:M.IsSetFunctionFromTo J G w U):
    ∃A,M.mem A U∧∀d,M.mem d A↔M.mem d D∧
      ∀i,M.mem i w→∀B,Rd_entry_d i B G→M.mem d B:=by
  obtainₛ A,ar:=⟪d∈D | ∀i∈w,∀B,rd_entry0_sat_l(i,B,G)→d∈B⟫
  refine ⟨A,?_,ar⟩
  obtainₛ C,cr:=⟪d∈D | d∉A⟫
  obtainₛ P,pow:=⟪𝒫(D)⟫
  rcases maximal_decides_d K pow ultra (fun d da=>((ar d).mp da).1) cr with yes|cu
  · exact yes
  have bad:False:=by
    obtainₛ (point) H,hf,hr:=⟪i∈w ↦ B∈U | ∃E,
      rd_entry0_sat_l(i,E,G) ∧ ∀ d,d∈B↔d∈E∧d∈C⟫ using J
    case value=>
      intro i iw
      obtain ⟨E,eu,ie⟩:=gf.2.2 i iw
      obtainₛ B,br:=⟪d∈E | d∈C⟫
      obtain ⟨Q,qu,qe,qc⟩:=ultra.1.2.2.2 E C eu cu
      have bu:=ultra.1.2.2.1 Q B qu (fun d dq=>(br d).mpr ⟨qe d dq,qc d dq⟩)
        (fun d db=>ultra.1.1 E eu d ((br d).mp db).1)
      refine ⟨B,bu,⟨E,ie,br⟩,?_⟩
      rintro B' ⟨E',iE',br'⟩
      obtain rfl:=gf.1.2 i E' E iE' ie
      exact Z.1.eq_of_same_members _ _ (fun d=>(br d).trans (br' d).symm)
    obtain ⟨d,dd,hit⟩:=cc H (fn0_of_function_l K hf)
    have all i B (iw:M.mem i w)(ib:Rd_entry_d i B G):M.mem d B∧M.mem d C:=by
      obtain ⟨Q,_,iq⟩:=hf.2.2 i iw
      obtain ⟨_,B',iB',law⟩:=(hr i Q).mp iq
      obtain rfl:=gf.1.2 i B' B iB' ib
      exact (law d).mp (hit i Q iw iq)
    obtain ⟨z,_,zw⟩:=hw.1.1
    obtain ⟨B,_,zb⟩:=gf.2.2 z zw
    exact ((cr d).mp (all z B zw zb).2).2 ((ar d).mpr ⟨dd,fun i h B e=>(all i B h e).1⟩)
  exact bad.elim

set_predicate AvgHereEq / avgHereEq_m (H H' i d) in M using Z.1 :=
  ⟪∃ g h v,rd_entry0_sat_l(i,g,H)∧rd_entry0_sat_l(i,h,H')∧
    rd_entry0_sat_l(d,v,g)∧rd_entry0_sat_l(d,v,h)⟫

/-- Two lists of section names reading the same average-node ranks
agree on all of its finitely many coordinates on one measure-one set. -/
theorem avg_rep_agrees {w D U n X δ k B p H H':M.Domain}
    (hw:M.IsOmega w)(nw:M.mem n w)(ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (rk:RelBoundedRank Z X U δ k)
    (pf:M.IsSetFunctionFromTo J p n B)
    
    (r:AvgRankAt p H k)(s:AvgRankAt p H' k):
    ∃A,M.mem A U∧∀d,M.mem d A→∀i,M.mem i n→AvgHereEq H H' i d:=by
  obtainₛ (point) F,ff,fr:=⟪i∈w ↦ A∈U | ∀ d,d∈A↔d∈D∧(i∉n∨AvgHereEq(H,H',i,d))⟫ using J
  case value=>
    intro i _
    obtainₛ A,ar:=⟪d∈D | i∉n∨AvgHereEq(H,H',i,d)⟫
    have au:M.mem A U:=by
      by_cases inn:M.mem i n
      · obtain ⟨v,_,iv⟩:=pf.2.2 i inn
        obtain ⟨g,a,j,ig,vaj,gj⟩:=r i v iv
        obtain ⟨h,a',j',ih,vaj',hj⟩:=s i v iv
        obtain ⟨_,rfl⟩:=kpair_injective_l M vaj vaj'
        obtain ⟨C,cu,cl⟩:=((rk.read g h j j gj hj).1.mp rfl)
        exact ultra.1.2.2.1 C A cu (fun d dc=>by
          obtain ⟨u,du,du'⟩:=cl d dc
          exact (ar d).mpr ⟨ultra.1.1 C cu d dc,.inr ⟨g,h,u,ig,ih,du,du'⟩⟩)
          (fun d da=>((ar d).mp da).1)
      · exact ultra.1.2.2.1 D A ultra.1.2.1 (fun d dd=>(ar d).mpr ⟨dd,.inl inn⟩)
          (fun d da=>((ar d).mp da).1)
    exact ⟨A,au,ar,fun A' ar'=>Z.1.eq_of_same_members _ _ (fun d=>(ar d).trans (ar' d).symm)⟩
  obtain ⟨A,au,read⟩:=avg_cc_intersection Z hw ultra cc ff
  refine ⟨A,au,?_⟩
  intro d da i inn
  have iw: M.mem i w:=(hw.isOrdinal K).transitive n nw i inn
  obtain ⟨C,_,ic⟩:=ff.2.2 i iw
  exact (((fr i C).mp ic).2 d |>.mp (((read d).mp da).2 i iw C ic)).2.resolve_left (fun ni=>ni inn)

#print axioms avg_cc_intersection
#print axioms avg_rep_agrees
end UltimateL.RouteCol.AvgTree
