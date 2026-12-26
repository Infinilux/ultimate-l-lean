import UBStrongCodeWordStage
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

set_predicate VpClosedRange / vpClosedRange_m (H σ v) in M :=
  ⟪∀ h ∈ H,∀ q,rd_entry0_sat_l(h,q,σ) → (∀ t,VpRange(h,t) → VpRange(v,t)) → VpRange(v,q)⟫

/-- A nondead actual factor whose cutoff is countable admits a
total actual isomorphism onto a strategy-closed quotient substructure.
Every finite history is interpreted internally. -/
theorem vp_nondead_full_iso {w U G d a Q H σ T E e u : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (Hf : Fseq_space_d J w Q H)
    (tl : VpLocalSpace U G d a Q T) (el : VpLocalEdges H σ T a E)
    (ef : M.IsSetFunctionFromTo J e w a) (eo : M.IsSetSurjectiveOnto J e w a)
    (ut : M.mem u T) (nd : ¬ ∃ b,VpDeadRank T a E u b) :
    ∃ v,VpPartialIso U G d a Q v ∧ M.IsSetInjectionFromTo J v a Q ∧ VpClosedRange H σ v := by
  obtain ⟨W,Wf,next⟩ := vp_pruned_chain Z hw dc ef ut nd
  have step i j v v' (ji : M.SuccessorOf j i) (iv : Rd_entry_d i v W) (jv' : Rd_entry_d j v' W) :
      ∃ k,VpHere E v k v' := by
    obtain ⟨k,_,ik⟩ := ef.2.2 i (Wf.input_mem_of_pairMember iv)
    exact ⟨k,next i j v v' k ji iv jv' ik⟩
  have mono := vp_omega_chain_mono Z hw Wf (fun i j u v ji iu jv=>by
    obtain ⟨k,edge⟩ := step i j u v ji iu jv
    exact ((vp_local_edges_read Z el).mp edge).2.2.2.1)
  obtain ⟨v,chart,iso⟩ := vp_chain_union Z hw Wf tl el step
  have inUnion i t (it : Rd_entry_d i t W) : M.MemberSubset t v :=
    fun p pt=>(chart p).mpr ⟨i,t,it,pt⟩
  have total i (ia : M.mem i a) : ∃ q,M.mem q Q ∧ Rd_entry_d i q v := by
    obtain ⟨n,nw,ni⟩ := eo i ia
    obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
    obtain ⟨t,_,nt⟩ := Wf.2.2 n nw
    obtain ⟨t',_,mt'⟩ := Wf.2.2 m mw
    obtain ⟨q,iq⟩ := ((vp_local_edges_read Z el).mp (next n m t t' i mn nt mt' ni)).2.2.2.2.1
    obtain ⟨p,piq,pt'⟩ := iq
    have pv := inUnion m t' mt' p pt'
    obtain ⟨i',_,q',qq,piq'⟩ := iso.1 p pv
    obtain ⟨rfl,rfl⟩ := J.injective piq' piq
    exact ⟨_,qq,p,piq,pv⟩
  have fn : M.IsSetFunction J v := ⟨fun p pv=>by
    obtain ⟨i,_,q,_,iq⟩ := iso.1 p pv
    exact ⟨i,q,iq⟩,fun i q r iq ir=>(iso.2.1 i i q r iq ir).mp rfl⟩
  have fn' : M.IsSetFunctionFromTo J v a Q := ⟨fn,fun i=>⟨fun ia=>(total i ia).imp fun q h=>h.2,
    fun ⟨q,p,ip,pv⟩=>by
      obtain ⟨i',ia,q',_,ip'⟩ := iso.1 p pv
      obtain ⟨rfl,rfl⟩ := J.injective ip' ip
      exact ia⟩,total⟩
  refine ⟨v,iso,⟨fn',fun i j q iq jq=>(iso.2.1 i j q q iq jq).mpr rfl⟩,?_⟩
  intro h hH q hq covered
  obtain ⟨n,nw,hf⟩ := (Hf h).mp hH
  obtain ⟨j,t,jt,hit⟩ := vp_finite_word_stage Z hw Wf mono chart hf nw covered
  have jw := Wf.input_mem_of_pairMember jt
  obtain ⟨k,kj,kw⟩ := hw.1.2 j jw
  obtain ⟨t',_,kt'⟩ := Wf.2.2 k kw
  obtain ⟨a',edge⟩ := step j k t t' kj jt kt'
  have qr := ((vp_local_edges_read Z el).mp edge).2.2.2.2.2 h hH q hq hit
  exact vp_range_subset (inUnion k t' kt') qr

#print axioms vp_nondead_full_iso
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
