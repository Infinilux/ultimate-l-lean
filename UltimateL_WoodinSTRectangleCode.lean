import UltimateL_WoodinSTStrongOutput
import UltimateL_WoodinSTCellBound

/-! First-order map taking an actual rectangle e to one raw strong
code. The same four normalization tags, atom labels and Hartogs
number are used for every e. Its particular product is recorded
in the correctness proof, not assumed small. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S δ z a b c d e κ T₀ F₀ pc bc oc hc X P Q B τ Y r : M.Domain}

include Z in
theorem gh_st_raw_pack (X P Q B τ Y : M.Domain) :
    ∃ r, GhSTRaw (M:=M) r X P Q B τ Y := by
  obtain ⟨v,ty⟩ := J.total τ Y
  obtain ⟨u,uv⟩ := J.total B v
  obtain ⟨t,pq⟩ := J.total P Q
  obtain ⟨s,tu⟩ := J.total t u
  obtain ⟨r,xs⟩ := J.total X s
  exact ⟨r,s,t,u,v,xs,tu,pq,uv,ty⟩

include Z in
theorem gh_st_raw_unique {s : M.Domain}
    (h : GhSTRaw (M:=M) r X P Q B τ Y) (g : GhSTRaw (M:=M) s X P Q B τ Y) : r=s := by
  obtain ⟨_,_,_,_,p,q,t,u,v⟩ := h
  obtain ⟨_,_,_,_,p',q',t',u',v'⟩ := g
  obtain rfl := J.unique v v'
  obtain rfl := J.unique u u'
  obtain rfl := J.unique t t'
  obtain rfl := J.unique q q'
  exact J.unique p p'

set_option maxHeartbeats 4200000 in
set_predicate GhSTProduce / ghSTProduce_m (w R S z a b c d κ F₀ pc bc oc hc e r) in M using Z, Z.1, J :=
  ⟪∃ A Y T H L F i X P Q B τ, GhSTSource(w,R,S,z,a,b,c,d,e,A,Y,T,H,L,F,i) ∧
    GhSTOutput(w,A,R,Y,T,H,L,F,i,κ,F₀,pc,bc,oc,hc,X,P,Q,B,τ) ∧ GhSTRaw(r,X,P,Q,B,τ,Y)⟫

theorem gh_st_produce_unique {s : M.Domain}
    (native : GhSTNativeRow Z w δ S z e)
    (labels : GhLarsonAtomLabels Z w T₀ F₀ pc bc oc hc)
    (h : GhSTProduce Z w R S z a b c d κ F₀ pc bc oc hc e r)
    (g : GhSTProduce Z w R S z a b c d κ F₀ pc bc oc hc e s) : r=s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,m,u⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p',m',u'⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_st_source_unique Z native p p'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_output_unique Z labels m m'
  exact gh_st_raw_unique Z u u'

def GhSTProductBound (w R δ z e X : M.Domain) : Prop :=
  ∃ A ξ D U κ o W V H γ q, GhSTPacket Z w z e A ∧ M.mem ξ δ ∧ M.MemberSubset A ξ ∧
    GhSDegrees A R D ∧ GhSCone (M:=M) R D U ∧ FilterZF.Maximal_d (ℳ:=M) D U ∧ FilterZF.Cc_d w D U ∧
    GhLarsonOmegaTwoProduct Z w A R D U κ o W V H γ q ∧ M.MemberSubset X γ

set_option maxHeartbeats 3500000 in
theorem gh_st_produce_exists (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ)
    (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w) (words : Fseq_space_d J w w S)
    (four : GhSTFour (M:=M) w a b c d) (hart : M.IsHartogsNumber J κ w)
    (labels : GhLarsonAtomLabels Z w T₀ F₀ pc bc oc hc)
    (native : GhSTNativeRow Z w δ S z e) (ne : ∃ x, M.mem x R ∧ GhSTSpot Z e x z) :
    ∃ r, GhSTProduce Z w R S z a b c d κ F₀ pc bc oc hc e r ∧
      ∃ X P Q B τ Y, GhSTRaw (M:=M) r X P Q B τ Y ∧
        (∀ x, M.mem x Y ↔ M.mem x R ∧ GhSTSpot Z e x z) ∧
        GhSTProductBound Z w R δ z e X ∧
        ∃ Hs O Runs Pay, GhLarsonStrongCodeOutput Z w X Hs O Runs Pay P Q B τ Y := by
  obtain ⟨A,Y,T,H,L,F,i,ξ,ν,A₀,read,bd,sub,base,src,fields⟩ :=
    gh_st_source_exists Z real hz zw inf wd words four native
  have rcc := gh_choice_of_dc Z real.1 (baire_nonempty_l J Z real) dc
  obtain ⟨D,U,deg,mu,ultra,cc⟩ := gh_s_cone_ultrafilter Z real ad rcc A
  obtain ⟨κ',o,W,V,Hwide,γ,q,prod⟩ :=
    gh_larson_actual_omega_two_product Z real ad dc (inf.1.1.mem bd) sub deg ultra cc
  obtain rfl := gh_st_hartogs_unique Z hart prod.hartogs
  obtain ⟨x,xr,hit⟩ := ne
  have pos : ∃ x, Fn0_d w w x ∧ M.mem x Y :=
    ⟨x,fn0_of_function_l K ((real.2 x).mp xr),(read.2.1 x).mpr ⟨xr,hit⟩⟩
  obtain ⟨X,Hs,O,Runs,Pay,P,Q,B,τ,spec,code,lo⟩ :=
    gh_st_output_exists Z real ad dc labels deg mu ultra cc (inf.1.1.mem bd) sub base src fields prod pos
  obtain ⟨r,raw⟩ := gh_st_raw_pack Z X P Q B τ Y
  exact ⟨r,⟨A,Y,T,H,L,F,i,X,P,Q,B,τ,read,spec,raw⟩,X,P,Q,B,τ,Y,raw,read.2.1,
    ⟨A,ξ,D,U,_,o,W,V,Hwide,γ,q,read.1,bd,sub,deg,mu,ultra,cc,prod,lo⟩,Hs,O,Runs,Pay,code⟩

#print axioms gh_st_produce_exists
#print axioms gh_st_produce_unique
end UltimateL.Intro.RankMarker
