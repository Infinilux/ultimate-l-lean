import ColumnZhuPositiveBoolean
import UltimateL_WoodinGHOrdinalNameFibers
import UltimateL_WoodinGHRankLift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate ZhuSignedRows / zhuSignedRows_m (R A P B c d) in M :=
  ⟪∀x∈R,(x∈B↔∃v∈R,GhRun(P,c,x,v)∧v∈A)∧
    (x∉B↔∃v∈R,GhRun(P,d,x,v)∧v∈A)⟫

set_predicate ZhuAllowedCode / zhuAllowedCode_m (w R A P F H t) in M using Z :=
  ⟪∃u∈R,∃p∈R,GhSplit(w,t,u,p)∧∃c∈R,∃d∈R,GhSplit(w,p,c,d)∧
    ∃i B,rd_entry0_sat_l(u,i,F)∧rd_entry0_sat_l(i,B,H)∧ZhuSignedRows(R,A,P,B,c,d)⟫

include Z in
theorem zhu_signed_code_exists {w R A P B:M.Domain}
    (_real:Baire_d J w R) (resp:GhResponses (M:=M) w R P)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→Reduces (M:=M) w R B A)
    (two:GhTwoSuslin Z w R B):
    ∃c d,M.mem c R∧M.mem d R∧ZhuSignedRows R A P B c d:=by
  obtain ⟨br,D,α,β,neg,oa,pos,ob,dual⟩:=two
  obtain ⟨f,ff,fr⟩:=cover B br ⟨α,oa,pos⟩
  obtain ⟨g,gf,gr⟩:=cover D (fun x xd=>((neg x).mp xd).1) ⟨β,ob,dual⟩
  obtain ⟨c,cr,cl⟩:=resp f ff
  obtain ⟨d,dr,dl⟩:=resp g gf
  refine ⟨c,d,cr,dr,?_⟩
  intro x xr
  constructor
  · constructor
    · intro xb
      obtain ⟨y,yr,xy⟩:=ff.1.2.1 x xr
      exact ⟨y,yr,(cl x y xr yr).mpr xy,(fr x xr y yr xy).mp xb⟩
    · rintro ⟨y,yr,xy,ya⟩
      exact (fr x xr y yr ((cl x y xr yr).mp xy)).mpr ya
  · constructor
    · intro xb
      obtain ⟨y,yr,xy⟩:=gf.1.2.1 x xr
      exact ⟨y,yr,(dl x y xr yr).mpr xy,(gr x xr y yr xy).mp ((neg x).mpr ⟨xr,xb⟩)⟩
    · rintro ⟨y,yr,xy,ya⟩
      exact ((neg x).mp ((gr x xr y yr ((dl x y xr yr).mp xy)).mpr ya)).2

include Z in
/-- One genuine SCS selection of signed reductions for any wellordered
family indexed by a presented norm. No choice of a sequence of
reduction codes is made. -/
theorem zhu_signed_family_select {w R θ A P η F H Q:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (resp:GhResponses (M:=M) w R P)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→Reduces (M:=M) w R B A)
    (ord:M.IsOrdinal η) (fn:M.IsSetFunctionFromTo J F R η)
    (onto:M.IsSetSurjectiveOnto J F R η) (cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F))
    (hf:M.IsSetFunctionFromTo J H η Q)
    (two:∀i B,Rd_entry_d i B H→GhTwoSuslin Z w R B):
    ∃ O,GhPointclass Z w R θ (fun t=>M.mem t O)∧
      (∀t,M.mem t O→M.mem t R∧ZhuAllowedCode Z w R A P F H t)∧
      ∀i B,Rd_entry_d i B H→∃t u p c d,M.mem t O∧M.mem u R∧M.mem p R∧
        GhSplit Z w t u p∧M.mem c R∧M.mem d R∧GhSplit Z w p c d∧
        ZhuSignedRows R A P B c d:=by
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  obtain ⟨G,lift⟩:=gh_rank_lift Z real co spl fn onto
  obtain ⟨U,op,cov⟩:=gh_pc_coding Z real ad dc th ord lift.1
    (gh_pc_lifted_rank Z real co spl @cmp lift) lift.2.1
  obtainₛ V,vr:=⟪t∈R | ZhuAllowedCode(w,R,A,P,F,H,t)⟫ using J
  have hit i (ii:M.mem i η):∃t,M.mem t R∧M.mem t V∧Rd_entry_d t i G:=by
    obtain ⟨u,ur,ui⟩:=onto i ii
    obtain ⟨B,_,ib⟩:=hf.2.2 i ii
    obtain ⟨c,d,cr,dr,sig⟩:=zhu_signed_code_exists Z real resp cover (two i B ib)
    obtain ⟨p,pr,ps⟩:=gh_split_pair Z real cr dr
    obtain ⟨t,tr,ts⟩:=gh_split_pair Z real ur pr
    exact ⟨t,tr,(vr t).mpr ⟨tr,u,ur,p,pr,ts,c,cr,d,dr,ps,i,B,ui,ib,sig⟩,
      (lift.2.2 t u p tr ur pr ts i).mpr ui⟩
  obtain ⟨p,pr,safe,meet⟩:=cov V hit
  obtainₛ O,orr:=⟪t∈R |rd_entry0_sat_l(p,t,U)⟫ using J
  have pc:GhPointclass Z w R θ (fun t=>M.mem t O):=by
    apply gh_pc_congr Z (gh_pc_pin_real Z real ad dc th co pr (fun t p=>Rd_entry_d p t U) (op co.2.1 co.1))
    intro t tf
    exact ((orr t).trans (and_iff_right ((real.2 t).mpr (fn0_function_l K tf)))).symm
  refine ⟨O,pc,?_,?_⟩
  · intro t to
    obtain ⟨tr,pt⟩:=(orr t).mp to
    exact (vr t).mp (safe t tr pt)
  · intro i B ib
    obtain ⟨t,tr,pt,ti⟩:=meet i (hf.input_mem_of_pairMember ib)
    obtain ⟨_,u,ur,p',pr',ts,c,cr,d,dr,ps,j,D,uj,jd,sig⟩:=(vr t).mp (safe t tr pt)
    have ui:Rd_entry_d u i F:=(lift.2.2 t u p' tr ur pr' ts i).mp ti
    obtain rfl:=fn.1.2 _ _ _ ui uj
    obtain rfl:=hf.1.2 _ _ _ ib jd
    exact ⟨t,u,p',c,d,(orr t).mpr ⟨tr,pt⟩,ur,pr',ts,cr,dr,ps,sig⟩

#print axioms zhu_signed_code_exists
#print axioms zhu_signed_family_select
end UltimateL.RouteCol
