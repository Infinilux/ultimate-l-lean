import UBDerivedProbeUnionSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_widen_branch_literal {w Q Y F G T b:M.Domain}
    (sub:M.MemberSubset Q Y)(small:Fseq_space_d I w Q F)(big:Fseq_space_d I w Y G)
    (bf:M.IsSetFunctionFromTo I b w Q)(br:Branch_d F T b):
    M.IsSetFunctionFromTo I b w Y∧Branch_d G T b:=by
  have larger:M.IsSetFunctionFromTo I b w Y:=⟨bf.1,bf.2.1,fun i iw=>by
    obtain ⟨x,xq,ix⟩:=bf.2.2 i iw
    exact ⟨x,sub x xq,ix⟩⟩
  refine ⟨larger,?_⟩
  intro s sg sb
  obtain ⟨n,nw,fs⟩:=(big s).mp sg
  have f: M.IsSetFunctionFromTo I s n Q:=⟨fs.1,fs.2.1,fun i iw=>by
    obtain ⟨x,xy,ix⟩:=fs.2.2 i iw
    obtain ⟨p,pair,ps⟩:=ix
    exact ⟨x,bf.output_mem_of_pairMember ⟨p,pair,sb p ps⟩,⟨p,pair,ps⟩⟩⟩
  exact br s ((small s).mpr ⟨n,nw,f⟩) sb

variable {N:Structure.{0}} (ZN:N.Models ZF)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)
variable (j:M.Domain→N.Domain)(ji:Function.Injective j)
  (jf:∀a x,N.mem x (j a)↔∃b,M.mem b a∧j b=x)
include Z ZN ji jf in
theorem vp_probe_drop_image {Y X d : M.Domain} (drop : Tv_drop_d I Y X d) :
    Tv_drop_d J (j Y) (j X) (j d) := by
  have ent := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have lift p q (h : Tv_drop_value_d I p q) : Tv_drop_value_d J (j p) (j q) := by
    obtain ⟨a,b,c,v,av,bc,ac⟩ := h
    exact ⟨j a,j b,j c,j v,image_kpair_l j jf av,image_kpair_l j jf bc,image_kpair_l j jf ac⟩
  refine ⟨image_function_l j ji jf drop.1,fun p q => ⟨?_,?_⟩⟩
  · intro pq
    obtain ⟨p',q',pq',rfl,rfl⟩ := (image_entries_l j jf drop.1.1.1 p q).mp pq
    obtain ⟨hp,h⟩ := (drop.2 p' q').mp pq'
    exact ⟨(jf Y (j p')).mpr ⟨p',hp,rfl⟩,lift _ _ h⟩
  · rintro ⟨pY,h⟩
    obtain ⟨p',hp,rfl⟩ := (jf Y p).mp pY
    obtain ⟨q',_,pq'⟩ := drop.1.2.2 p' hp
    have eq := (lift _ _ ((drop.2 p' q').mp pq').2).unique_l J h
    exact eq ▸ (ent p' q' d).mp pq'


#print axioms vp_widen_branch_literal
#print axioms vp_probe_drop_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
