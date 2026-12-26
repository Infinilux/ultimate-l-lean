import ColumnZhuEffectiveTermFunctional
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 4500000

include Z in
theorem eff_term_pair {H a b:M.Domain}(rud:Rd_closed_d H)(ah:M.mem a H)(bh:M.mem b H):
    ∃q,M.mem q H∧KPair_d M q a b:=by
  obtain ⟨q,hq⟩:=J.total a b
  exact ⟨q,rud .opair a b a ah bh ah q (rd_opair_value_l Z.1 hq),hq⟩

include Z in
theorem eff_term_code {w H t:M.Domain}(hw:M.IsOmega w)(tr:M.TransitiveSet H)(rud:Rd_closed_d H)
    (wh:M.mem w H)(th:M.mem t H)(n:Nat):
    ∃u i,M.mem u H∧M.mem i w∧Num_d n i∧KPair_d M u i t:=by
  obtain ⟨i,in'⟩:=num_exists_l K n
  have iw:=num_mem_l Z.1 hw in'
  obtain ⟨u,uh,ui⟩:=eff_term_pair Z rud (tr w wh i iw) th
  exact ⟨u,i,uh,iw,in',ui⟩

include Z in
/-- Every actual member of the finitely generated rudimentary closure
has a name in the fixed counted base H. The named term syntax does
not use an enumeration of arbitrary ambient reals. -/
theorem eff_term_cover {w H y S C p h D:M.Domain}
    (ctx:EffRudContext w H y S C)
    (pp:∀v,M.mem v p↔v=H∨v=y)
    (_hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (yf:M.IsSetFunctionFromTo J y w w)(table:EffTermTable w H C h y p D):
    ∀x,M.mem x C→∃u,M.mem u H∧Rd_entry_d u x D:=by
  have law:=eff_term_table_unfold Z table
  have base x (xh:M.mem x H):∃u,M.mem u H∧Rd_entry_d u x D:=by
    obtain ⟨n,nw,nx⟩:=ho x xh
    obtain ⟨u,i,uh,iw,iz,ui⟩:=eff_term_code Z ctx.hw ctx.trH ctx.rudH ctx.wh (ctx.trH w ctx.wh n nw) 0
    exact ⟨u,uh,(law u x).mpr ⟨uh,ctx.low Z xh,i,iw,n,ctx.trH w ctx.wh n nw,ui,.inl ⟨iz,nx⟩⟩⟩
  have pC:M.mem p C:=by
    obtain ⟨p',ppr,tc⟩:=ctx.seed
    have eq:p'=p:=Z.1.eq_of_same_members _ _ fun x=>(ppr x).trans (pp x).symm
    exact eq▸(rd_closure_spec_l P ctx.cl).2.1 p' tc.2.1
  obtain ⟨u₁,i₁,u₁h,i₁w,n₁,ui₁⟩:=eff_term_code Z ctx.hw ctx.trH ctx.rudH ctx.wh ctx.wh 1
  obtain ⟨u₂,i₂,u₂h,i₂w,n₂,ui₂⟩:=eff_term_code Z ctx.hw ctx.trH ctx.rudH ctx.wh ctx.wh 2
  obtain ⟨u₃,i₃,u₃h,i₃w,n₃,ui₃⟩:=eff_term_code Z ctx.hw ctx.trH ctx.rudH ctx.wh ctx.wh 3
  have hName:Rd_entry_d u₁ H D:=(law u₁ H).mpr ⟨u₁h,ctx.hmem Z,i₁,i₁w,w,ctx.wh,ui₁,.inr (.inl ⟨n₁,rfl⟩)⟩
  have yName:Rd_entry_d u₂ y D:=(law u₂ y).mpr ⟨u₂h,ctx.ymem Z,i₂,i₂w,w,ctx.wh,ui₂,.inr (.inr (.inl ⟨n₂,rfl⟩))⟩
  have pName:Rd_entry_d u₃ p D:=(law u₃ p).mpr ⟨u₃h,pC,i₃,i₃w,w,ctx.wh,ui₃,.inr (.inr (.inr (.inl ⟨n₃,rfl⟩)))⟩
  obtainₛ B,br:=⟪x∈C | ∃u∈H,rd_entry0_sat_l(u,x,D)⟫
  have rd x:M.mem x B↔∃u,M.mem u H∧Rd_entry_d u x D:=
    (br x).trans ⟨And.right,fun h=>by obtain ⟨u,uh,ux⟩:=h;exact ⟨((law u x).mp ux).2.1,u,uh,ux⟩⟩
  have hb:M.mem H B:=(rd H).mpr ⟨u₁,u₁h,hName⟩
  have yb:M.mem y B:=(rd y).mpr ⟨u₂,u₂h,yName⟩
  have pb:M.mem p B:=(rd p).mpr ⟨u₃,u₃h,pName⟩
  have Hsub:M.MemberSubset H B:=fun x xh=>(rd x).mpr (base x xh)
  have Bclosed:Rd_closed_d B:=by
    intro k a b c ab bb cb v rv
    obtain ⟨u,uh,ua⟩:=(rd a).mp ab
    obtain ⟨s,sh,sb⟩:=(rd b).mp bb
    obtain ⟨t,th,tc⟩:=(rd c).mp cb
    obtain ⟨v₀,vh,vst⟩:=eff_term_pair Z ctx.rudH sh th
    obtain ⟨b₀,bh,buv⟩:=eff_term_pair Z ctx.rudH uh vh
    obtain ⟨z,i,zh,iw,tag,zib⟩:=eff_term_code Z ctx.hw ctx.trH ctx.rudH ctx.wh bh (pc_tag_l k+4)
    have aC:=((law u a).mp ua).2.1
    have bC:=((law s b).mp sb).2.1
    have cC:=((law t c).mp tc).2.1
    have vC:=ctx.rud Z k a b c aC bC cC v rv
    exact (rd v).mpr ⟨z,zh,(law z v).mpr ⟨zh,vC,i,iw,b₀,bh,zib,.inr (.inr (.inr (.inr
      ⟨k,rd_menu_mem_l k,tag,u,uh,v₀,vh,s,sh,t,th,buv,vst,a,aC,b,bC,c,cC,ua,sb,tc,rv⟩)))⟩⟩
  obtainₛ B₀,b₀:=⟪H ∪ {H}⟫
  obtainₛ B₁,b₁:=⟪B₀ ∪ {y}⟫
  obtainₛ B₂,b₂:=⟪B₁ ∪ {p}⟫
  have bRead x:M.mem x B₂↔M.mem x H∨x=H∨x=y∨x=p:=by
    rw [b₂ x,b₁ x,b₀ x];simp only [or_assoc]
  have sub₂:M.MemberSubset B₂ B:=fun x hx=>((bRead x).mp hx).elim (Hsub x)
    (fun h=>h.elim (fun h=>h.symm▸hb) (fun h=>h.elim (fun h=>h.symm▸yb) (fun h=>h.symm▸pb)))
  have tr₂:M.TransitiveSet B₂:=by
    intro x hx z zx
    apply (bRead z).mpr
    rcases (bRead x).mp hx with xh|rfl|rfl|rfl
    · exact .inl (ctx.trH x xh z zx)
    · exact .inl zx
    · exact .inl (ctx.real_subset Z yf z zx)
    · exact ((pp z).mp zx).elim (fun eq=>.inr (.inl eq)) (fun eq=>.inr (.inr (.inl eq)))
  obtain ⟨p',pp',tc⟩:=ctx.seed
  have eq:p'=p:=Z.1.eq_of_same_members _ _ fun x=>(pp' x).trans (pp x).symm
  have sB:M.MemberSubset S B:=fun x xs=>sub₂ x (tc.2.2 B₂ tr₂ (eq.symm▸(bRead p).mpr (.inr (.inr (.inr rfl)))) x xs)
  have cB: M.MemberSubset C B:=(rd_closure_spec_l P ctx.cl).2.2 B Bclosed sB
  exact fun x xc=>(rd x).mp (cB x xc)

#print axioms eff_term_pair
#print axioms eff_term_code
#print axioms eff_term_cover
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
