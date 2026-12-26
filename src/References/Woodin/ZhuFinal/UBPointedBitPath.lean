import UBPointedConverseSplit
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

/-- The graph of an arbitrary input real is read by one actual
natural pairing coordinate at every internal stage. -/
set_predicate VpBit / vpBit_m (P x n) in M using J :=
  ⟪∃ i j,Np_d(P,i,j,n) ∧ rd_entry0_sat_l(i,j,x)⟫
set_predicate VpBitStep / vpBitStep_m (P x L H n a b) in M using Z,J,Z.1 :=
  ⟪VpBit(P,x,n) ∧ rd_entry0_sat_l(a,b,L) ∨ ¬ VpBit(P,x,n) ∧ rd_entry0_sat_l(a,b,H)⟫
set_predicate VpChainIndexed / vpChainIndexed_m (V U C n) in M :=
  ⟪∀ p ∈ V,rd_entry0_sat_l(n,p,C) → ∃ a ∈ U,KPair_d(p,n,a)⟫

/-- Use actual internal DC on indexed finite splitting nodes to
realize all bits of a prescribed real, with literal left/right choices.
This does not assume host-standard omega. -/
theorem vp_bit_path {w F P U L H a x : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (split : Split_d J w F P U L H) (au : M.mem a U) :
    ∃ C,M.IsSetFunctionFromTo J C w U ∧
      (∀ o,(∀ q,¬ M.mem q o) → Rd_entry_d o a C) ∧
      ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
        VpBitStep Z P x L H n b c := by
  obtain ⟨V,vr⟩ := ZF.exists_cartesianProduct Z J w U
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨root,rt⟩ := J.total o a
  have rv := (vr root).mpr ⟨o,ow,a,au,rt⟩
  obtainₛ Q,_qr,qr := ⟪p,q ∈ V | ∃ n ∈ w,∃ m ∈ w,∃ b ∈ U,∃ c ∈ U,
    KPair_d(p,n,b) ∧ KPair_d(q,m,c) ∧ KP.succ0_sat_l(m,n) ∧ VpBitStep(P,x,L,H,n,b,c)⟫ using J
  have serial p (pv : M.mem p V) : ∃ q,M.mem q V ∧ Rd_entry_d p q Q := by
    obtain ⟨n,nw,b,bu,pb⟩ := (vr p).mp pv
    obtain ⟨m,sm,mw⟩ := hw.1.2 n nw
    have child : ∃ c,M.mem c U ∧ VpBitStep Z P x L H n b c := by
      by_cases h : VpBit Z P x n
      · obtain ⟨c,cu,bc⟩ := split.2.1.2.2 b bu
        exact ⟨c,cu,.inl ⟨h,bc⟩⟩
      · obtain ⟨c,cu,bc⟩ := split.2.2.1.2.2 b bu
        exact ⟨c,cu,.inr ⟨h,bc⟩⟩
    obtain ⟨c,cu,bc⟩ := child
    obtain ⟨q,qc⟩ := J.total m c
    have qv := (vr q).mpr ⟨m,mw,c,cu,qc⟩
    exact ⟨q,qv,(qr p q).mpr ⟨pv,qv,n,nw,m,mw,b,bu,c,cu,pb,qc,sm,bc⟩⟩
  obtain ⟨G,gf,start,chain⟩ := dc V Q root rv serial
  have indexed : ∀ n,M.mem n w → VpChainIndexed (M:=M) V U G n := by
    apply hw.induction (fun n=>VpChainIndexed (M:=M) V U G n)
    · obtainₛ A,ar := ⟪n ∈ w | VpChainIndexed(V,U,G,n)⟫
      exact ⟨A,ar⟩
    · intro z ze p pv zp
      have eq : z=o := Z.1.eq_of_same_members _ _ fun q=>⟨fun qz=>(ze q qz).elim,fun qo=>(oe q qo).elim⟩
      subst z
      have pr := gf.1.2 o p root zp (start o oe)
      exact ⟨a,au,pr.symm ▸ rt⟩
    · intro n nw ih m sm q qv mq
      obtain ⟨p,pv,np⟩ := gf.2.2 n nw
      obtain ⟨b,bu,pb⟩ := ih p pv np
      obtain ⟨_,_,n',n'w,m',m'w,b',b'u,c,cu,pb',qc,sm',step⟩ :=
        (qr p q).mp (chain n m p q sm np mq)
      obtain ⟨en,eb⟩ := kpair_injective_l M pb pb'
      subst n'
      obtain rfl := Structure.SuccessorOf.eq Z.1 sm' sm
      exact ⟨c,cu,qc⟩
  obtainₛ (point) C,cf,cr := ⟪n ∈ w ↦ b ∈ U | ∃ p ∈ V,
    rd_entry0_sat_l(n,p,G) ∧ KPair_d(p,n,b)⟫ using J
  case value =>
    intro n nw
    obtain ⟨p,pv,np⟩ := gf.2.2 n nw
    obtain ⟨b,bu,pb⟩ := indexed n nw p pv np
    refine ⟨b,bu,⟨p,pv,np,pb⟩,?_⟩
    rintro c ⟨q,qv,nq,qc⟩
    obtain eq := gf.1.2 n q p nq np
    subst q
    exact (kpair_injective_l M pb qc).2
  refine ⟨C,cf,?_,?_⟩
  · intro z ze
    have eq : z=o := Z.1.eq_of_same_members _ _ fun q=>⟨fun qz=>(ze q qz).elim,fun qo=>(oe q qo).elim⟩
    subst z
    exact (cr o a).mpr ⟨ow,root,rv,start o oe,rt⟩
  · intro n m b c sm nb mc
    obtain ⟨_,p,pv,np,pb⟩ := (cr n b).mp nb
    obtain ⟨_,q,qv,mq,qc⟩ := (cr m c).mp mc
    obtain ⟨_,_,n',_,m',_,b',_,c',_,pb',qc',_,step⟩ := (qr p q).mp (chain n m p q sm np mq)
    obtain ⟨en,eb⟩ := kpair_injective_l M pb pb'
    obtain ⟨em,ec⟩ := kpair_injective_l M qc qc'
    exact en.symm ▸ eb.symm ▸ ec.symm ▸ step

#print axioms vp_bit_path
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
