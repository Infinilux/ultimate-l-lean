import UBStrongCodeNondead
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
set_option maxHeartbeats 2600000

set_predicate VpChainStep / vpChainStep_m (E e s t) in M :=
  ⟪∃ i u j v a,kpair0_sat_l(s,i,u) ∧ kpair0_sat_l(t,j,v) ∧
    Formula.satisfies_isSuccessor_iff(j,i) ∧ rd_entry0_sat_l(i,a,e) ∧ VpHere(E,u,a,v)⟫

/-- A pruned labelled graph admits a true internal omega chain
that meets every scheduled label. The step from n to n+1
uses the exact nth entry of e. -/
theorem vp_pruned_chain {w T L E e u : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ef : M.IsSetFunctionFromTo J e w L)
    (ut : M.mem u T) (nd : ¬ ∃ b,VpDeadRank T L E u b) :
    ∃ W,M.IsSetFunctionFromTo J W w T ∧
      ∀ i j v v' a,M.SuccessorOf j i → Rd_entry_d i v W → Rd_entry_d j v' W →
        Rd_entry_d i a e → VpHere E v a v' := by
  obtain ⟨Y,γ,r,cert,killed,read,pruned⟩ := vp_pruning_rank_dichotomy Z T L E
  obtainₛ N,nl := ⟪v ∈ T | v ∉ Y⟫
  have un := (nl u).mpr ⟨ut,fun h=>nd ((killed u).mp h)⟩
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K w N
  obtainₛ R,_rel,rl := ⟪s,t ∈ P | VpChainStep(E,e,s,t)⟫ using J
  have serial s (sp : M.mem s P) : ∃ t,M.mem t P ∧ Rd_entry_d s t R := by
    obtain ⟨i,iw,v,vn,siv⟩ := (prod s).mp sp
    obtain ⟨j,ji,jw⟩ := hw.1.2 i iw
    obtain ⟨a,al,ia⟩ := ef.2.2 i iw
    obtain ⟨v',vt',vy',edge⟩ := pruned v ((nl v).mp vn).1 ((nl v).mp vn).2 a al
    obtain ⟨t,tjv'⟩ := J.total j v'
    have tp := (prod t).mpr ⟨j,jw,v',(nl v').mpr ⟨vt',vy'⟩,tjv'⟩
    exact ⟨t,tp,(rl s t).mpr ⟨sp,tp,i,v,j,v',a,siv,tjv',ji,ia,edge⟩⟩
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨s,sou⟩ := J.total o u
  obtain ⟨F,Ff,start,next⟩ := dc P R s ((prod s).mpr ⟨o,ow,u,un,sou⟩) serial
  have coords : ∀ i,M.mem i w → ∀ t,Rd_entry_d i t F → ∃ v,KPair_d M t i v := by
    apply hw.induction (fun i=>∀ t,Rd_entry_d i t F → ∃ v,KPair_d M t i v)
    · obtainₛ S,sl := ⟪i ∈ w | ∀ t,rd_entry0_sat_l(i,t,F) → ∃ v,kpair0_sat_l(t,i,v)⟫
      exact ⟨S,sl⟩
    · intro z ez t zt
      have eq := Z.1.eq_of_same_members z o fun x=>iff_of_false (ez x) (empty x)
      exact ⟨u,(Ff.1.2 z t s zt (start z ez)).symm ▸ eq.symm ▸ sou⟩
    · intro i iw ih j ji t jt
      obtain ⟨s',_,is'⟩ := Ff.2.2 i iw
      obtain ⟨v,s'iv⟩ := ih s' is'
      obtain ⟨i',u',j',v',a,s'i'u',tj'v',ji',ia,edge⟩ :=
        ((rl s' t).mp (next i j s' t ji is' jt)).2.2
      obtain ⟨rfl,rfl⟩ := J.injective s'i'u' s'iv
      exact ⟨v',Structure.SuccessorOf.eq Z.1 ji' ji ▸ tj'v'⟩
  obtainₛ (point) W,Wf,law := ⟪i ∈ w ↦ v ∈ T | ∃ t,rd_entry0_sat_l(i,t,F) ∧ kpair0_sat_l(t,i,v)⟫ using J
  case value =>
    intro i iw
    obtain ⟨t,tp,it⟩ := Ff.2.2 i iw
    obtain ⟨v,tiv⟩ := coords i iw t it
    obtain ⟨j,jw,v',vn,tjv'⟩ := (prod t).mp tp
    obtain ⟨rfl,rfl⟩ := J.injective tiv tjv'
    refine ⟨_,((nl _).mp vn).1,⟨t,it,tiv⟩,?_⟩
    rintro v'' ⟨t',it',ti'⟩
    have eq := Ff.1.2 i t' t it' it
    subst t'
    exact (J.injective tiv ti').2
  refine ⟨W,Wf,fun i j v v' a ji iv jv' ia=>?_⟩
  obtain ⟨_,s,is,tiv⟩ := (law i v).mp iv
  obtain ⟨_,t,jt,tjv'⟩ := (law j v').mp jv'
  obtain ⟨i',u',j',v'',b,si'u',tj'v'',ji',ib,edge⟩ := ((rl s t).mp (next i j s t ji is jt)).2.2
  obtain ⟨rfl,rfl⟩ := J.injective si'u' tiv
  obtain ⟨rfl,rfl⟩ := J.injective tj'v'' tjv'
  exact ef.1.2 _ b a ib ia ▸ edge

#print axioms vp_pruned_chain
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
