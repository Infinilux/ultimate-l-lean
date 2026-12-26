import ColumnZhuEffectiveTermTable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
/-- The least term closure is a genuine partial function, even in
models whose internal naturals are nonstandard. -/
theorem eff_term_table_functional {w H C h y p D:M.Domain}
    (hf:M.IsSetFunctionFromTo J h w H)(table:EffTermTable w H C h y p D):
    ∀u x v,Rd_entry_d u x D→Rd_entry_d u v D→x=v:=by
  have law:=eff_term_table_unfold Z table
  obtainₛ V,vr:=⟪H ∪ C⟫
  obtainₛ Q,_rel,qr:=⟪u,x∈V | rd_entry0_sat_l(u,x,D)∧
    ∀v,rd_entry0_sat_l(u,v,D)→GhEqual(x,v)⟫ using J
  have sub u x (ux:Rd_entry_d u x Q):Rd_entry_d u x D:=((qr u x).mp ux).2.2.1
  have cl:EffTermClosed w H C h y p Q:=by
    intro u uh x xc b
    refine (qr u x).mpr ⟨(vr u).mpr (.inl uh),(vr x).mpr (.inr xc),
      eff_term_table_closed table u uh x xc (eff_term_step_mono sub b),?_⟩
    intro v uv
    obtain ⟨i,iw,t,th,uit,b₀⟩:=b
    obtain ⟨_,_,i',iw',t',th',uit',b₁⟩:=(law u v).mp uv
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M uit uit'
    rcases b₀ with ⟨tagA,xread⟩|⟨tagA,xe⟩|⟨tagA,xe⟩|⟨tagA,xe⟩|
      ⟨k,km,tagA,a,ah,s,sh,b,bh,c,ch,tas,sbc,a₀,aC,b₀,bC,c₀,cC,aa,bb,cc,op⟩ <;>
      rcases b₁ with ⟨tagB,vread⟩|⟨tagB,ve⟩|⟨tagB,ve⟩|⟨tagB,ve⟩|
      ⟨l,lm,tagB,a',ah',s',sh',b',bh',c',ch',tas',sbc',a₁,aC',b₁,bC',c₁,cC',aa',bb',cc',op'⟩
    all_goals try (have neq:=num_injective_l K tagA tagB;omega)
    · exact hf.1.2 t x v xread vread
    · exact xe.trans ve.symm
    · exact xe.trans ve.symm
    · exact xe.trans ve.symm
    · obtain rfl:=pc_tag_inj_l (Nat.add_right_cancel (num_injective_l K tagA tagB))
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M tas tas'
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M sbc sbc'
      obtain rfl:=((qr a a₀).mp aa).2.2.2 a₁ aa'
      obtain rfl:=((qr b b₀).mp bb).2.2.2 b₁ bb'
      obtain rfl:=((qr c c₀).mp cc).2.2.2 c₁ cc'
      exact rd_fun_unique_l Z.1 op op'
  exact fun u x v ux uv=>((qr u x).mp (((table u x).mp ux).2.2 Q cl)).2.2.2 v uv

#print axioms eff_term_table_functional
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
