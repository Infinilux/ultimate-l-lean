import UBStrongCodePrunedChain
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

theorem vp_omega_chain_mono {w T W : M.Domain}
    (hw : M.IsOmega w) (Wf : M.IsSetFunctionFromTo J W w T)
    (step : ∀ i j u v,M.SuccessorOf j i → Rd_entry_d i u W → Rd_entry_d j v W →
      M.MemberSubset u v) :
    ∀ j,M.mem j w → ∀ i u v,M.mem i j ∨ i=j → Rd_entry_d i u W → Rd_entry_d j v W →
      M.MemberSubset u v := by
  apply hw.induction (fun j=>∀ i u v,M.mem i j ∨ i=j → Rd_entry_d i u W → Rd_entry_d j v W → M.MemberSubset u v)
  · obtainₛ S,sl := ⟪j ∈ w | ∀ i u v,(i ∈ j ∨ i=j) → rd_entry0_sat_l(i,u,W) → rd_entry0_sat_l(j,v,W) → u ⊆ v⟫
    exact ⟨S,sl⟩
  · intro j empty i u v le iu jv
    rcases le with lt|eq
    · exact (empty i lt).elim
    · subst i
      have eq := Wf.1.2 j u v iu jv
      exact eq ▸ fun x hx=>hx
  · intro k kw ih j jk i u v le iu jv
    rcases le with ij|eq
    · obtain ⟨s,_,ks⟩ := Wf.2.2 k kw
      have ik : M.mem i k ∨ i=k := ((jk i).mp ij).elim .inl (fun h=>.inr (Z.1.eq_of_same_members i k h))
      exact fun x xu=>step k j s v jk ks jv x (ih i u s ik iu ks x xu)
    · subst i
      have eq := Wf.1.2 j u v iu jv
      exact eq ▸ fun x hx=>hx

theorem vp_chain_common_stage {w T W i j u v : M.Domain}
    (hw : M.IsOmega w) (Wf : M.IsSetFunctionFromTo J W w T)
    (mono : ∀ j,M.mem j w → ∀ i u v,M.mem i j ∨ i=j → Rd_entry_d i u W → Rd_entry_d j v W →
      M.MemberSubset u v)
    (iu : Rd_entry_d i u W) (jv : Rd_entry_d j v W) :
    ∃ k t,Rd_entry_d k t W ∧ M.MemberSubset u t ∧ M.MemberSubset v t := by
  have iw := Wf.input_mem_of_pairMember iu
  have jw := Wf.input_mem_of_pairMember jv
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem jw) with eq|lt|gt
  · exact ⟨j,v,jv,mono j jw i u v (.inr eq) iu jv,fun _ h=>h⟩
  · exact ⟨j,v,jv,mono j jw i u v (.inl lt) iu jv,fun _ h=>h⟩
  · exact ⟨i,u,iu,fun _ h=>h,mono i iw j v u (.inl gt) jv iu⟩

set_predicate VpUnionChart / vpUnionChart_m (W v) in M :=
  ⟪∀ t,t ∈ v ↔ ∃ n u,rd_entry0_sat_l(n,u,W) ∧ t ∈ u⟫

/-- The union of the actual monotone partial isomorphisms is
itself an actual partial isomorphism. -/
theorem vp_chain_union {w T E W U G d a Q H σ : M.Domain}
    (hw : M.IsOmega w) (Wf : M.IsSetFunctionFromTo J W w T)
    (tl : VpLocalSpace U G d a Q T) (el : VpLocalEdges H σ T a E)
    (step : ∀ i j u v,M.SuccessorOf j i → Rd_entry_d i u W → Rd_entry_d j v W →
      ∃ k,VpHere E u k v) :
    ∃ v,VpUnionChart W v ∧ VpPartialIso U G d a Q v := by
  have mono := vp_omega_chain_mono Z hw Wf (fun i j u v ji iu jv=>by
    obtain ⟨k,edge⟩ := step i j u v ji iu jv
    exact ((vp_local_edges_read Z el).mp edge).2.2.2.1)
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K a Q
  obtainₛ v,vl := ⟪t ∈ P | ∃ n u,rd_entry0_sat_l(n,u,W) ∧ t ∈ u⟫
  have chart : VpUnionChart W v := by
    intro t
    refine (vl t).trans ⟨And.right,?_⟩
    rintro ⟨n,u,nu,tu⟩
    exact ⟨(prod t).mpr (((tl u).mp (Wf.output_mem_of_pairMember nu)).1 t tu),n,u,nu,tu⟩
  refine ⟨v,chart,?_,?_,?_⟩
  · intro t tv
    obtain ⟨n,u,nu,tu⟩ := (chart t).mp tv
    exact ((tl u).mp (Wf.output_mem_of_pairMember nu)).1 t tu
  · intro i j q r iq jr
    obtain ⟨p,ip,pv⟩ := iq
    obtain ⟨p',jp,p'v⟩ := jr
    obtain ⟨n,u,nu,pu⟩ := (chart p).mp pv
    obtain ⟨m,u',mu',p'u'⟩ := (chart p').mp p'v
    obtain ⟨k,t,kt,ut,u't⟩ := vp_chain_common_stage Z hw Wf mono nu mu'
    exact ((tl t).mp (Wf.output_mem_of_pairMember kt)).2.1 i j q r ⟨p,ip,ut p pu⟩ ⟨p',jp,u't p' p'u'⟩
  · intro l R i j q r lR iq jr
    obtain ⟨p,ip,pv⟩ := iq
    obtain ⟨p',jp,p'v⟩ := jr
    obtain ⟨n,u,nu,pu⟩ := (chart p).mp pv
    obtain ⟨m,u',mu',p'u'⟩ := (chart p').mp p'v
    obtain ⟨k,t,kt,ut,u't⟩ := vp_chain_common_stage Z hw Wf mono nu mu'
    exact ((tl t).mp (Wf.output_mem_of_pairMember kt)).2.2 l R i j q r lR
      ⟨p,ip,ut p pu⟩ ⟨p',jp,u't p' p'u'⟩

theorem vp_union_range {W u q : M.Domain} (chart : VpUnionChart W u) :
    VpRange u q ↔ ∃ n v,Rd_entry_d n v W ∧ VpRange v q := by
  constructor
  · rintro ⟨i,t,ti,tu⟩
    obtain ⟨n,v,nv,tv⟩ := (chart t).mp tu
    exact ⟨n,v,nv,i,t,ti,tv⟩
  · rintro ⟨n,v,nv,i,t,ti,tv⟩
    exact ⟨i,t,ti,(chart t).mpr ⟨n,v,nv,tv⟩⟩

#print axioms vp_omega_chain_mono
#print axioms vp_chain_union
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
