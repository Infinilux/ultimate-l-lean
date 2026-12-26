import UBRelativeQuotient
import ColumnHCDecodeUnique
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include Z in
theorem vp_relative_exact_join {w R S L H x b : M.Domain}
    (real:Baire_d J w R) (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (xr:M.mem x R) (br:M.mem b R) (bx:RelLe S b x) :
    ∃ t,M.mem t R∧Re_d J L t x∧Re_d J H t b∧RelLe S x t∧RelLe S t x := by
  obtain ⟨A,seed⟩ := seed_exists Z S x
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,l,h,ve,le,he,turn⟩ := uniform x A seed
  let x' : N.Domain := ⟨x,seed.contains_right Z⟩
  let b' : N.Domain := ⟨b,(rel_le_seed Z seed).mp bx⟩
  have xf : N.IsSetFunctionFromTo I x' v v := by
    apply function_down Z W e
    change M.IsSetFunctionFromTo J x v.val v.val
    rw [ve]; exact (real.2 x).mp xr
  have bf : N.IsSetFunctionFromTo I b' v v := by
    apply function_down Z W e
    change M.IsSetFunctionFromTo J b v.val v.val
    rw [ve]; exact (real.2 b).mp br
  obtain ⟨t,tf,xr',br'⟩ := turn.join xf bf
  have tR : M.mem t.val R := (real.2 t.val).mpr (ve ▸ image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf)
  have xl := re_image Z W e turn.left.1 tf xr'
  have bh := re_image Z W e turn.right.1 tf br'
  have xl' : Re_d J L t.val x := le ▸ xl
  have bh' : Re_d J H t.val b := he ▸ bh
  exact ⟨t.val,tR,xl',bh',clock_reindex_relative Z ((real.2 t.val).mp tR) clock uniform false xl',
    (rel_le_seed Z seed).mpr t.property⟩

set_predicate VpHCResponse / vp_hc_response_m (w o f g R S L H s t) in M using J :=
  ⟪∃ y∈R,∃ b∈R,∃ d a,re_sat_l(L,t,y)∧re_sat_l(H,t,b)∧
    RelDegree(R,S,t,d)∧entry_sat_l(d,a,s)∧HCDecoded(w,o,f,g,b,a)⟫

include Z in
theorem vp_hc_response_positive {w o f g R S L H D s: M.Domain}
    (real:Baire_d J w R) (space:RelDegreeSpace R S D) (sf:M.IsSetFunction J s)
    (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (loc:∀ y,M.mem y R→∀ d,RelDegree R S y d→
      ∃ a b,Entry_d M d a s∧M.mem b R∧RelLe S b y∧HCDecoded (M:=M) w o f g b a) :
    ∃ B,M.MemberSubset B R∧RelPositive R S B∧∀ t,M.mem t B↔M.mem t R∧VpHCResponse Z w o f g R S L H s t := by
  -- Keep the existing public parameter for compatibility.
  have _ := sf
  have _ := space
  obtainₛ B,br := ⟪t∈R | VpHCResponse(w,o,f,g,R,S,L,H,s,t)⟫
  refine ⟨B,fun t tb=>((br t).mp tb).1,?_,br⟩
  intro y yr
  obtain ⟨d,dy⟩ := relative_degree Z R S y
  obtain ⟨a,b,da,bR,by₀,code⟩ := loc y yr d dy
  obtain ⟨t,tR,ty,tb,yt,te⟩ := vp_relative_exact_join Z real clock uniform yr bR by₀
  obtain ⟨d',dt⟩ := relative_degree Z R S t
  obtain rfl := (relative_degree_eq Z yr tR dy dt).mpr ⟨yt,te⟩
  exact ⟨t,tR,(br t).mpr ⟨tR,y,yr,b,bR,d,a,ty,tb,dt,da,code⟩,yt⟩

#print axioms vp_relative_exact_join
#print axioms vp_hc_response_positive
end UltimateL.HODSeat.RelativeDegree
