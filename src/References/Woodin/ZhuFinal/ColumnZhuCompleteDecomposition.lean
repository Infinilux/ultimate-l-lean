import ColumnZhuCompleteUnionWitness
import ColumnZhuPositiveCoding
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem vp_complete_union_decomposition {w R θ δ A H Q B:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (hf:M.IsSetFunctionFromTo J H δ Q)
    (rows:∀i C,Rd_entry_d i C H→GhTwoSuslin Z w R C)
    (union:∀x,M.mem x A↔∃i C,Rd_entry_d i C H∧M.mem x C)
    (br:M.MemberSubset B R) (red:Reduces (M:=M) w R B A):
    ∃G P,M.IsSetFunctionFromTo J G δ P∧
      (∀i C,Rd_entry_d i C G→GhTwoSuslin Z w R C)∧
      ∀x,M.mem x B↔∃i C,Rd_entry_d i C G∧M.mem x C:=by
  obtain ⟨f,ff,law⟩:=red
  obtainₛ P,pw:=⟪𝒫(R)⟫
  obtainₛ (point) G,gf,gr:=⟪i∈δ ↦ D∈P |∃C,rd_entry0_sat_l(i,C,H)∧
    ∀x,x∈D↔x∈R∧∃y,rd_entry0_sat_l(x,y,f)∧y∈C⟫ using J
  case value =>
    intro i id
    obtain ⟨C,_,ic⟩:=hf.2.2 i id
    obtainₛ D,dr:=⟪x∈R |∃y,rd_entry0_sat_l(x,y,f)∧y∈C⟫ using J
    refine ⟨D,(pw D).mpr (fun x xd=>((dr x).mp xd).1),⟨C,ic,dr⟩,?_⟩
    rintro D' ⟨C',ic',dr'⟩
    obtain rfl:=hf.1.2 _ _ _ ic ic'
    exact Z.1.eq_of_same_members _ _ fun x=>(dr x).trans (dr' x).symm
  refine ⟨G,P,gf,?_,?_⟩
  · intro i D id
    obtain ⟨_,C,ic,dr⟩:=(gr i D).mp id
    obtain ⟨I,idx⟩:=ZF.fseq_space_exists_l J Z real.1 w
    exact gh_two_suslin_of_presented Z real ad dc th (gh_presented_preimage Z real ad dc th idx
      (gh_martin_two_suslin Z real ad dc th (rows i C ic)).1
      ((gh_continuous_iff_prefix_map Z real idx).mpr ff) dr)
  · intro x
    constructor
    · intro xb
      obtain ⟨y,yr,xy⟩:=ff.1.2.1 x (br x xb)
      obtain ⟨i,C,ic,yc⟩:=(union y).mp ((law x (br x xb) y yr xy).mp xb)
      obtain ⟨D,_,id⟩:=gf.2.2 i (hf.input_mem_of_pairMember ic)
      obtain ⟨_,C',ic',dr⟩:=(gr i D).mp id
      obtain rfl:=hf.1.2 _ _ _ ic ic'
      exact ⟨i,D,id,(dr x).mpr ⟨br x xb,y,xy,yc⟩⟩
    · rintro ⟨i,D,id,xd⟩
      obtain ⟨_,C,ic,dr⟩:=(gr i D).mp id
      obtain ⟨xr,y,xy,yc⟩:=(dr x).mp xd
      obtain ⟨p,pxy,pf⟩:=xy
      obtain ⟨a,_,b,br,bp⟩:=ff.1.1 p pf
      obtain ⟨rfl,rfl⟩:=J.injective pxy bp
      exact (law x xr y br ⟨p,pxy,pf⟩).mpr ((union y).mpr ⟨i,C,ic,yc⟩)

#print axioms vp_complete_union_decomposition
end UltimateL.RouteCol
