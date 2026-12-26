import ColumnZhuArithmeticNpairOD
import ColumnZhuPositiveBoolean
import ColumnZhuPointwiseNames
import UltimateL_WoodinGHSliceReads
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

def ZhuGoodArithmetic (w R A z f g one y r d:M.Domain):Prop:=
  ∃b,M.mem b R∧ZhuInitialCode Z A w z f g y b∧ZhuArithmeticAt w z f g one b r d

/-- The actual largest-Suslin closure is applied only once, to the
one already-constructed predecessor certificate plus its SCS arithmetic read. -/
theorem zhu_good_arithmetic_pc {w R θ κ A z f g one Y ρ:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
    (card:M.IsInfiniteCardinal J w κ)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B)
    (ze:∀t,¬M.mem t z)(zw:M.mem z w)(idx:Kc_index_d J w f g)(ow:M.mem one w)
    (rt:M.mem ρ θ)(yp:GhOrdinaryProjection Z w ρ Y)(ys:M.MemberSubset Y R)
    (read:∀t y b,M.mem t R→M.mem y R→M.mem b R→GhSplit Z w t y b→
      (M.mem t Y↔ZhuInitialCode Z A w z f g y b))
    {y r d:M.Domain→M.Domain}(yn:GhRealName (M:=M) w y)(rn:GhRealName (M:=M) w r)(dn:GhRealName (M:=M) w d):
    ZhuSuslinPC Z w R κ (fun t=>ZhuGoodArithmetic Z w R A z f g one (y t) (r t) (d t)):=by
  obtain ⟨l,h,co,sp⟩:=gh_coordinates_split Z real
  have pos:ZhuSuslinPC Z w R κ (fun t=>M.mem t Y):=⟨Y,ys,cover Y ys ⟨ρ,th.1.mem rt,yp⟩,fun _ _=>Iff.rfl⟩
  let body (t u:M.Domain):Prop:=M.mem u Y∧l u=y t∧ZhuArithmeticAt w z f g one (h u) (r t) (d t)
  have test:ZhuSuslinPC Z w R κ (fun t=>body (l t) (h t)):=by
    apply zpc_and Z real card (zpc_subst Z real card co.2.1 pos)
    apply zpc_and Z real card
    · exact zpc_from_pc Z real ad dc th cover
        (gh_pc_eq Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (gh_real_comp Z real co.1 co.2.1) (gh_real_comp Z real yn co.1))
    · exact zpc_from_pc Z real ad dc th cover
        (zhu_arithmetic_literal_pc Z real ad dc th ze zw idx ow
          (fun t i=>[h (h t),r (l t),d (l t)].get i)
          (Fin.cases (gh_real_comp Z real co.2.1 co.2.1) (Fin.cases (gh_real_comp Z real rn co.1)
            (Fin.cases (gh_real_comp Z real dn co.1) (fun i=>i.elim0)))))
  refine zpc_congr Z (zpc_ex Z real card co test) ?_
  intro t tf
  have yr: M.mem (y t) R:=(real.2 _).mpr (fn0_function_l K (yn.2.2 t tf))
  constructor
  · rintro ⟨u,ur,uy,eq,cert⟩
    have uf:=fn0_of_function_l K ((real.2 _).mp ur)
    have br:M.mem (h u) R:=(real.2 _).mpr (fn0_function_l K (co.2.1.2.2 u uf))
    exact ⟨h u,br,(read u (y t) (h u) ur yr br (eq ▸ sp u uf)).mp uy,cert⟩
  · rintro ⟨b,br,init,cert⟩
    obtain ⟨u,ur,pair⟩:=gh_split_pair Z real yr br
    have uf:=fn0_of_function_l K ((real.2 _).mp ur)
    obtain ⟨eq,eq'⟩:=gh_split_eq Z real.1 (sp u uf) pair
    exact ⟨u,ur,(read u (y t) b ur yr br pair).mpr init,eq,eq'.symm▸cert⟩

include Z in
theorem zhu_good_arithmetic_rank {w R A z f g one y r d NP U C L:M.Domain}
    (real:Baire_d J w R)(ze:∀t,¬M.mem t z)(zw:M.mem z w)(idx:Kc_index_d J w f g)
    (np:Npair_d J w NP)(nr:∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g)
    (seed:Seed (M:=M) A y U)
    (wo:M.IsSetCodedWellOrder J L C)
    (read:∀v,M.mem v C↔M.mem v R∧La_d U v)
    (rel:∀v t,Rd_entry_d v t L↔M.mem v C∧M.mem t C∧ZhuBefore Z A y v t)
    (h:ZhuGoodArithmetic Z w R A z f g one y r d):
    M.mem r C∧∃a,M.IsWellOrderCollapseValue J L C r a∧ZhuDiagramRank Z w NP one d a:=by
  obtain ⟨b,_,init,c,u,P,H,D,T,F,cert⟩:=h
  obtain ⟨iso,pc,pu,raw⟩:=cert
  obtain ⟨r',rc,P',H',c',u',nm,pc',pu',pr,edge⟩:=zhu_initial_to_good Z real seed read rel init
  obtain ⟨c0,r0,u0,P0,H0,nm0,p0,pu0,diag⟩:=init
  have eq:c=c':=zhu_literal_hc_name_unique Z real ze zw idx ⟨D,T,F,iso⟩ nm
  obtain ⟨rfl,rfl⟩:=J.injective pc (eq.symm▸pc')
  obtain ⟨rfl,rfl⟩:=J.injective pu pu'
  have eq0:c=c0:=zhu_literal_hc_name_unique Z real ze zw idx ⟨D,T,F,iso⟩ nm0
  obtain ⟨rfl,rfl⟩:=J.injective pc (eq0.symm▸p0)
  obtain ⟨rfl,rfl⟩:=J.injective pu pu0
  exact ⟨rc,zhu_raw_diagram_rank Z np nr wo rc pr diag.2.2.2.1 edge ⟨iso,pc,pu,raw⟩⟩

include Z in
theorem zhu_good_arithmetic_exists {w R A z f g one y r U C L:M.Domain}
    (real:Baire_d J w R)(_ze:∀t,¬M.mem t z)(zw:M.mem z w)(idx:Kc_index_d J w f g)
    (ow:M.mem one w)(ne:z≠one)(seed:Seed (M:=M) A y U)
    (count:M.CardinalLessOrEqual J C w)
    (read:∀v,M.mem v C↔M.mem v R∧La_d U v)
    (rel:∀v t,Rd_entry_d v t L↔M.mem v C∧M.mem t C∧ZhuBefore Z A y v t)
    (rc:M.mem r C):
    ∃d,M.mem d R∧ZhuGoodArithmetic Z w R A z f g one y r d:=by
  obtain ⟨b,br,init,_,P,H,c,u,⟨D,T,F,iso⟩,pc,pu,_,_⟩:=
    zhu_initial_clean_name_exists Z real zw idx seed count read rel rc
  obtain ⟨d,df,raw⟩:=zhu_raw_diagram_exists Z (P:=P) (H:=H) (F:=F) idx zw ow ne
  exact ⟨d,(real.2 d).mpr df,b,br,init,c,u,P,H,D,T,F,iso,pc,pu,raw⟩

#print axioms zhu_good_arithmetic_pc
#print axioms zhu_good_arithmetic_rank
#print axioms zhu_good_arithmetic_exists
end UltimateL.RouteCol
