import AvgTreeDown
namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

theorem avg_projection_down {w D Λ U δ k B X Y F FB Kt T x:M.Domain}
    (hw:M.IsOmega w)(dc:Dc_d J w)
    (ultra:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (bp:M.IsCartesianProduct J B w δ)(yp:M.IsCartesianProduct J Y w Λ)
    (bs:Fseq_space_d J w B FB)(fs:Fseq_space_d J w Y F)
    (sects:∀f,M.mem f X→M.IsSetFunctionFromTo J f D Λ)
    (rk:RelBoundedRank Z X U δ k)(kt:M.IsSetFunction J Kt)
    (law:∀p,M.mem p T↔M.mem p FB∧AvgNode w B Y F X U Kt k p)
    (hit:Tp_projection_d J w w B FB T x):
    ∃ A,M.mem A U∧∀d,M.mem d A→∃ t,Rd_entry_d d t Kt∧Tp_projection_d J w w Y F t x:=by
  obtain ⟨b,bf,br,xp⟩:=hit
  obtain ⟨H,hf,rank⟩:=avg_choose_reps Z hw dc bp bf rk
  obtain ⟨A,au,good⟩:=avg_prefix_common Z hw ultra cc bs bf hf sects rk rank br law
  refine ⟨A,au,?_⟩
  intro d da
  have dd:=ultra.1.1 A au d da
  obtain ⟨q,qf,qg⟩:=avg_local_word_exists Z bp yp bf hf sects dd
  obtain ⟨z,_,zw⟩:=hw.1.1
  obtain ⟨_,_,_,_,t,dt,_⟩:=good d da z zw
  refine ⟨t,dt,q,qf,(tree_branch_l J Z hw fs qf).mpr ?_,avg_left_projection Z bf qf xp qg⟩
  intro n nw
  obtain ⟨p,G,pr,gr,t',dt',q',q'F,q't',q'f,loc⟩:=good d da n nw
  have eq:=kt.2 d t' t dt' dt
  subst t'
  obtainₛ q₀,qr:=⟪q ↾ n⟫ using J
  have nwsub:= (hw.isOrdinal K).transitive.memberSubset nw
  have pf:=pr.isSetFunctionFromTo bf nwsub
  have gf:=gr.isSetFunctionFromTo hf nwsub
  have q₀f:=qr.isSetFunctionFromTo qf nwsub
  have read:=avg_local_restrict Z pr gr qr qg
  have eq:=avg_local_unique Z pf gf sects q₀f (fn0_function_l K q'f) read loc
  exact ⟨q₀,eq.symm ▸ q't',qr⟩

#print axioms avg_projection_down
end UltimateL.RouteCol.AvgTree
