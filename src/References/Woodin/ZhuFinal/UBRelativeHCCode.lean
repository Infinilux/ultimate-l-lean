import UBRelativeHCResponse
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate VpHCStrategyCode / vp_hc_strategy_code_m (w o f g R S L H idx c s) in M using Z,J,Z.1 :=
  ⟪∃ σ,re_sat_l(idx,c,σ)∧∀ r∈R,Gm_follows_d[false] (w,σ,r)→
    ∃ x∈R,∃ t∈R,re_sat_l(L,r,x)∧re_sat_l(H,r,t)∧RelLe(S,x,t)∧VpHCResponse(w,o,f,g,R,S,L,H,s,t)⟫

include Z in
theorem vp_hc_strategy_code_exists {w o f g R S L H D s T idx:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (space:RelDegreeSpace R S D) (sf:M.IsSetFunction J s)
    (words:Fseq_space_d J w w T) (num:Gs_number_d J w T idx)
    (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (loc:∀ y,M.mem y R→∀ d,RelDegree R S y d→
      ∃ a b,Entry_d M d a s∧M.mem b R∧RelLe S b y∧HCDecoded (M:=M) w o f g b a) :
    ∃ c,M.mem c R∧VpHCStrategyCode Z w o f g R S L H idx c s := by
  obtain ⟨B,sub,pos,br⟩ := vp_hc_response_positive Z real space sf clock uniform loc
  obtain ⟨c,σ,cr,dec,win⟩ := positive_response_game Z real ad words num clock uniform pos
  exact ⟨c,cr,σ,gs_decode_re Z num dec,fun r rr follow=>by
    obtain ⟨x,xr,t,tr,tB,xt,tt,le⟩ := win r rr follow
    exact ⟨x,xr,t,tr,xt,tt,le,((br t).mp tB).2⟩⟩

include Z in
theorem vp_hc_strategy_code_unique {w o f g R S L H D U s t T idx c:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (words:Fseq_space_d J w w T) (num:Gs_number_d J w T idx)
    (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (cr:M.mem c R) (ix:Kc_index_d J w f g)
    (sc:VpHCStrategyCode Z w o f g R S L H idx c s)
    (tc:VpHCStrategyCode Z w o f g R S L H idx c t) :
    RelEq U s t := by
  obtain ⟨σ,dec⟩ := gs_decode_l J Z num.function.1 ((real.2 c).mp cr)
  obtain ⟨σ',eq,sw⟩ := sc
  obtain rfl := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  obtain ⟨τ,eq,tw⟩ := tc
  obtain rfl := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  obtainₛ A,sa := ⟪d∈D | ∃ v,entry_sat_l(d,v,s)∧entry_sat_l(d,v,t)⟫
  obtainₛ C,ca := ⟪d∈D | d∉A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have ultra := relative_martin_maximal Z real ad space law
  rcases maximal_decides_d K pow ultra (fun d da=>((sa d).mp da).1) ca with au|cu
  · exact ⟨A,au,fun d da=>((sa d).mp da).2⟩
  · obtain ⟨_,b,br,cone⟩ := (law C).mp cu
    obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cr br
    obtain ⟨r,rr,_,follow,even⟩ := relative_play_split Z real words num cr pr dec cp clock uniform false
    obtain ⟨x,xr,y,yr,even',odd,xy,y₀,y₀R,b₀,b₀R,d₀,a₀,ye,bread,deg₀,da₀,code₀⟩ := sw r rr follow
    obtain ⟨x',xr',y',yr',even'',odd',xy',y₁,y₁R,b₁,b₁R,d₁,a₁,ye',bread',deg₁,da₁,code₁⟩ := tw r rr follow
    have ex : x=p := re_unique_l J Z.1 even' even
    subst x
    have ey : y'=y := re_unique_l J Z.1 odd' odd
    subst y'
    have eb : b₁=b₀ := re_unique_l J Z.1 bread' bread
    subst b₁
    have ed : d₁=d₀ := (relative_degree_eq Z yr yr deg₁ deg₀).mpr ⟨rel_le_refl Z S y,rel_le_refl Z S y⟩
    subst d₁
    have ea : a₁=a₀ := hc_decode_unique Z real.1 ix (fn0_of_function_l K ((real.2 b₀).mp b₀R)) code₁ code₀
    subst a₁
    exact (((ca d₀).mp (cone y yr d₀ (rel_le_trans Z bp xy) deg₀)).2
      ((sa d₀).mpr ⟨(space d₀).mpr ⟨y,yr,deg₀⟩,a₀,da₀,da₁⟩)).elim

#print axioms vp_hc_strategy_code_exists
#print axioms vp_hc_strategy_code_unique
end UltimateL.HODSeat.RelativeDegree
