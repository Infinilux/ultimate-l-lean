import ColumnZhuArithmeticPositive
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
open UltimateL.RouteOrdGame
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- The actual original full predecessor tree is read in the fixed
arithmetic triple alphabet. All three tracks are literal, and the
ordinary positive alphabet is the largest Suslin κ<Θ. -/
theorem zhu_good_packed_source {w R θ A₀ T₀ δ κ A z f g o:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R)(seed:Seed (M:=M) A₀ R T₀)
    (all:∀x,La_d T₀ x)(empty:∀x,¬M.mem x o)(ze:∀x,¬M.mem x z)(zw:M.mem z w)
    (idx:Kc_index_d J w f g)
    (det:∀γ,M.mem γ θ→OrdinalPullbackDetAt Z w γ R)
    (wk:M.mem w δ)(dt:M.mem δ θ)(reg:M.IsRegularCardinal J δ)(sub:M.MemberSubset A δ)
    (nonmax:∀α Q,M.mem α δ→M.MemberSubset Q α→∃P,
      (∀a,M.mem a P→M.IsOrdinal a)∧∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x)
    (card:M.IsInfiniteCardinal J w κ)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→GhOrdinaryProjection Z w κ B):
    ∃NP one V,Od_d NP∧Npair_d J w NP∧
      (∀i j k,Np_d J NP i j k↔Rd_entry_d k i f∧Rd_entry_d k j g)∧
      M.mem one w∧z≠one∧M.MemberSubset V R∧GhOrdinaryProjection Z w κ V∧
      ∀t y r d u,M.mem t R→M.mem y R→M.mem r R→M.mem d R→M.mem u R→
        Rp_d J NP y u t→Rp_d J NP r d u→
        (M.mem t V↔ZhuGoodArithmetic Z w R A z f g one y r d):=by
  obtain ⟨Y,ρ,ρt,yp,ys,yr⟩:=zhu_initial_positive Z real ad dc th sub0 seed all empty ze idx det wk dt reg sub nonmax
  obtain ⟨NP,nop,np,nr⟩:=zhu_raw_np_od Z real.1 idx
  obtain ⟨one,succ,ow⟩:=real.1.1.2 z zw
  have ne:z≠one:=fun eq=>KP.mem_irrefl_d K z (eq.symm▸succ.predecessor_mem)
  obtain ⟨l,h,ln,hn,split⟩:=zhu_rp_projection_names Z real np nop
  obtain ⟨V,vs,vp,vr⟩:=zhu_good_arithmetic_pc Z real ad dc th card cover ze zw idx ow ρt yp ys yr
    ln (gh_real_comp Z real ln hn) (gh_real_comp Z real hn hn)
  refine ⟨NP,one,V,nop,np,nr,ow,ne,vs,vp,?_⟩
  intro t y r d u tr yr rr dr ur pair pair'
  let tf:=fn0_of_function_l K ((real.2 t).mp tr)
  let yf:=(real.2 y).mp yr
  let rf:=(real.2 r).mp rr
  let df:=(real.2 d).mp dr
  let uf:=(real.2 u).mp ur
  obtain ⟨eq,eu⟩:=rp_injective_l J Z.1 np (fn0_function_l K (ln.2.2 t tf))
    (fn0_function_l K (hn.2.2 t tf)) yf uf (split t tf) pair
  have hf:=hn.2.2 t tf
  obtain ⟨er,ed⟩:=rp_injective_l J Z.1 np (fn0_function_l K (ln.2.2 (h t) hf))
    (fn0_function_l K (hn.2.2 (h t) hf)) rf df (split (h t) hf) (eu.symm▸pair')
  exact (vr t tf).trans (by change ZhuGoodArithmetic Z w R A z f g one (l t) (l (h t)) (h (h t))↔_; rw [eq,er,ed])

#print axioms zhu_good_packed_source
end UltimateL.RouteCol
