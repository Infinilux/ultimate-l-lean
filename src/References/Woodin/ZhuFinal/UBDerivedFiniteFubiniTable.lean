import UBDerivedFiniteFubiniCore
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_finite_iter_table {w F X U E:M.Domain}(hw:M.IsOmega w):
    ∃ P C D G,M.IsPowerSetOf P F∧M.IsCartesianProduct J C F P∧M.IsPowerSetOf D C∧
      M.IsSetFunctionFromTo J G w D∧∀ n V,Rd_entry_d n V G→VpIterTable (M:=M) F P X U E G n V := by
  obtain ⟨P,pow⟩:=ZF.exists_powerSet Z F
  obtain ⟨C,prod⟩:=ZF.exists_cartesianProduct Z J F P
  obtain ⟨D,pd⟩:=ZF.exists_powerSet Z C
  obtain ⟨R,wf,edge⟩:=wf_membership_l Z w
  let φ:BinarySchema 6:=⟨closedₛ vp_iter_table_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ:Env M 5:=⟨fun i=>[E,U,X,P,F].get i,fun _=>F⟩
  have read G n V : φ.denote (ρ.push G) n V↔VpIterTable (M:=M) F P X U E G n V:=by
    simp only [φ,schema_eval]
    -- the five original parameters occur one slot above the graph
    exact vp_iter_table_sat_l Z Z (((ρ.push G).push n).push V) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ht n G (nw:M.mem n w) (fn:M.IsSetFunction J G)
      (ready:∀ m,M.mem m w→Rd_entry_d m n R→∃ A,M.mem A D∧Rd_entry_d m A G):
      ∃ V,M.mem V D∧φ.denote (ρ.push G) n V:=by
    obtainₛ V,vr:=⟪p ∈ C | ∃ t A,kpair0_sat_l(p,t,A)∧VpIterBody(F,P,X,U,E,G,n,t,A)⟫
    refine ⟨V,(pd V).mpr (fun p pp=>((vr p).mp pp).1),(read G n V).mpr fun p=>?_⟩
    exact (vr p).trans ⟨And.right,fun h=>by obtain ⟨t,A,pt,body⟩:=h;exact ⟨(prod p).mpr ⟨t,body.1,A,body.2.1,pt⟩,t,A,pt,body⟩⟩
  have hu n G H V V' (nw:M.mem n w) (fg:M.IsSetFunction J G) (fh:M.IsSetFunction J H)
      (agree:∀ m A,M.mem m w→Rd_entry_d m n R→(Rd_entry_d m A G↔Rd_entry_d m A H))
      (hv:φ.denote (ρ.push G) n V) (hv':φ.denote (ρ.push H) n V'):V=V':=by
    have same t A:VpIterBody (M:=M) F P X U E G n t A↔VpIterBody (M:=M) F P X U E H n t A:=by
      refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
      apply exists_congr;intro m
      apply exists_congr;intro W;apply and_congr_right;intro succ
      have mn:=(succ m).mpr (.inr (fun _=>Iff.rfl))
      have mw:=(hw.isOrdinal K).transitive n nw m mn
      exact and_congr (agree m W mw ((edge m n).mpr ⟨mw,nw,mn⟩)) Iff.rfl
    exact Z.1.eq_of_same_members V V' fun p=>((read G n V).mp hv p).trans ((exists_congr fun t=>exists_congr fun A=>and_congr Iff.rfl (same t A)).trans ((read H n V').mp hv' p).symm)
  obtain ⟨G,gf,law⟩:=wf_bounded_recursion_l J ht hu Z wf
  exact ⟨P,C,D,G,pow,prod,pd,gf,fun n V nv=>(read G n V).mp (law n V nv)⟩

#print axioms vp_finite_iter_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
