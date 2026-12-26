import UBBooleanReachExtend
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate ForestReach / forestReach_m (w μ U E roots z q) in M using Z, Z.1, I :=
  ⟪∃ j r P, rd_entry0_sat_l(j,r,roots) ∧ ReachCode(w,μ,U,E,r,z,P,q)⟫

include Z in
theorem child_index_edge {U E p q i : M.Domain} (idx : ChildIndex Z U E p q i) :
    M.mem q U ∧ Rd_entry_d q p E := by
  obtain ⟨S,R,α,F,ch,qi⟩ := idx
  exact (ch.1 q).mp (ch.2.2.2.2.1.bound_l qi).1

include Z in
theorem reachable_forest_small {w μ κ U E ν roots z Q : M.Domain}
    (hw : M.IsOmega w) (ze : ∀ t, ¬ M.mem t z) (zw : M.mem z w)
    (oμ : M.IsOrdinal μ) (wμ : M.MemberSubset w μ)
    (oκ : M.IsOrdinal κ) (uκ : M.MemberSubset U κ)
    (rootFn : M.IsSetFunctionFromTo I roots ν U)
    (rootsLow : ∀ j r, Rd_entry_d j r roots → M.mem r Q)
    (νμ : M.MemberSubset ν μ)
    (lowStep : ∀ p q, M.mem p Q → M.mem q U → Rd_entry_d q p E → M.mem q Q)
    (small : ∀ p q i, M.mem p Q → ChildIndex Z U E p q i → M.mem i μ) :
    ∃ S, M.MemberSubset S U ∧ M.MemberSubset S Q ∧ M.CardinalLessOrEqual I S μ ∧
      (∀ j r, Rd_entry_d j r roots → M.mem r S) ∧
      (∀ p, M.mem p S → ∀ q, M.mem q U → Rd_entry_d q p E → M.mem q S) ∧
      ∀ q, M.mem q S ↔ M.mem q U ∧ ForestReach Z w μ U E roots z q := by
  have pathLow r P q (rQ : M.mem r Q) (reach : ReachCode Z w μ U E r z P q) :
      M.mem q Q := by
    obtain ⟨n,nw,H,pf,m,mw,suc,hf,zr,nq,walk⟩ := reach
    obtainₛ A,cut := ⟪i ∈ m | ∃ s, rd_entry0_sat_l(i,s,H) ∧ s ∉ Q⟫
    classical
    apply Classical.byContradiction
    intro nqnot
    obtain ⟨j,jA,min⟩ := KP.mem_minimal_exists_d K ⟨n,(cut n).mpr ⟨suc.predecessor_mem,q,nq,nqnot⟩⟩
    obtain ⟨jm,s,js,sn⟩ := (cut j).mp jA
    have jw := (hw.isOrdinal K).transitive m mw j jm
    rcases Internal.omega_cases_eq_l K hw ze jw with eq|⟨i,iw,sji⟩
    · exact sn (((fn0_function_l K hf).1.2 j r s (eq.symm ▸ zr) js) ▸ rQ)
    · have ijn : M.mem i n := by
        rcases (suc j).mp jm with jn|eq
        · exact ((hw.isOrdinal K).mem nw).transitive j jn i sji.predecessor_mem
        · exact (Z.1.eq_of_same_members j n eq) ▸ sji.predecessor_mem
      have im := (suc i).mpr (.inl ijn)
      obtain ⟨t,tu,it⟩ := hf.2.1 i im
      have tQ : M.mem t Q := Classical.byContradiction fun tn=>
        min i ((cut i).mpr ⟨im,t,it,tn⟩) sji.predecessor_mem
      obtain ⟨k,km,ik⟩ := pf.2.1 i ijn
      have e := child_index_edge Z (walk i ijn j jm sji t s k it js ik)
      exact sn (lowStep t s tQ e.1 e.2)
  obtainₛ S,sr := ⟪q ∈ U | ForestReach(w,μ,U,E,roots,z,q)⟫
  have Ssub : M.MemberSubset S U := fun q qs=>((sr q).mp qs).1
  have SQ : M.MemberSubset S Q := by
    intro q qs
    obtain ⟨_,j,r,P,jr,path⟩ := (sr q).mp qs
    exact pathLow r P q (rootsLow j r jr) path
  have initial j r (jr : Rd_entry_d j r roots) : M.mem r S :=
    (sr r).mpr ⟨rootFn.output_mem_of_pairMember jr,j,r,z,jr,reach_root Z hw ze zw (rootFn.output_mem_of_pairMember jr)⟩
  have closed p (ps : M.mem p S) q (qu : M.mem q U) (edge : Rd_entry_d q p E) : M.mem q S := by
    obtain ⟨_,j,r,P,jr,path⟩ := (sr p).mp ps
    obtain ⟨i,idx⟩ := child_index_total Z oκ uκ qu edge
    obtain ⟨P',path'⟩ := reach_extend Z hw zw path qu (small p q i (SQ p ps) idx) idx
    exact (sr q).mpr ⟨qu,j,r,P',jr,path'⟩
  obtain ⟨Words,words⟩ := ZF.fseq_space_exists_l I Z hw μ
  have μle : M.CardinalLessOrEqual I μ μ := by
    obtain ⟨f,fb⟩ := ZF.exists_identityBijection Z I μ
    exact ⟨f,fb.1⟩
  have wordBound := ZF.fseq_ordinal_bound_l I Z hw oμ wμ μle words
  obtainₛ Pair,prod := ⟪ν × Words⟫ using I
  have νle := ZF.exists_inclusionInjection Z I νμ
  have pairBound : M.CardinalLessOrEqual I Pair μ := by
    obtain ⟨δ,oδ,hs⟩ := KP.ordinal_successor_l K oμ
    have μδ := hs.predecessor_mem
    obtain ⟨κ,hκ,inf,⟨g,hg⟩,_⟩ := ZF.common_cardinal_l I Z oδ
      (ordinal_down_l K (hw.isOrdinal K) oδ wμ μδ) μδ μδ
    obtain ⟨e,ei⟩ := νle
    obtain ⟨f,fi⟩ := wordBound
    obtain ⟨j,ji⟩ := ZF.infinite_product_l I Z hw inf
      (ZF.exists_compositionInjection Z I ei hg) (ZF.exists_compositionInjection Z I fi hg) prod
    have subκ : M.MemberSubset κ μ := ((hs κ).mp hκ).elim (oμ.transitive κ) (fun eq x hx => (eq x).mp hx)
    obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z I subκ
    exact ZF.exists_compositionInjection Z I ji ki
  obtain ⟨J,jInj⟩ := pairBound
  -- For each reachable node there is at least one pair (root index,
  -- address word); different endpoints cannot use the same pair.
  let φ : M.Domain → M.Domain → Prop := fun q b=>∃ j r P c, Rd_entry_d j r roots ∧
      ReachCode Z w μ U E r z P q ∧ KPair_d M c j P ∧ Rd_entry_d c b J
  have total q (qs : M.mem q S) : ∃ b, M.mem b μ ∧ φ q b := by
    obtain ⟨_,j,r,P,jr,path⟩ := (sr q).mp qs
    obtain ⟨n,nw,H,walk⟩ := path
    have pw := (words P).mpr ⟨n,nw,fn0_function_l K walk.1⟩
    obtain ⟨c,cp⟩ := I.total j P
    obtain ⟨b,bμ,cb⟩ := jInj.1.2.2 c ((prod c).mpr ⟨j,rootFn.input_mem_of_pairMember jr,P,pw,cp⟩)
    exact ⟨b,bμ,j,r,P,c,jr,⟨n,nw,H,walk⟩,cp,cb⟩
  have indexUnique q q' b (qb : φ q b) (q'b : φ q' b) : q=q' := by
    obtain ⟨j,r,P,c,jr,path,cp,cb⟩ := qb
    obtain ⟨i,t,P',d,it,path',dp,db⟩ := q'b
    obtain rfl := jInj.2 c d b cb db
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp dp
    obtain rfl := rootFn.1.2 j r t jr it
    exact reach_code_unique Z hw ze oκ uκ path path'
  have minimum q (qs : M.mem q S) :
      ∃ b, M.mem b μ ∧ φ q b ∧ ∀ c, M.mem c b → ¬ φ q c := by
    obtainₛ B,read := ⟪b ∈ μ | ∃ j r P c, rd_entry0_sat_l(j,r,roots) ∧
      ReachCode(w,μ,U,E,r,z,P,q) ∧ kpair0_sat_l(c,j,P) ∧ rd_entry0_sat_l(c,b,J)⟫
    obtain ⟨b,bμ,qb⟩ := total q qs
    obtain ⟨m,mb,min⟩ := KP.mem_minimal_exists_d K ⟨b,(read b).mpr ⟨bμ,qb⟩⟩
    exact ⟨m,((read m).mp mb).1,((read m).mp mb).2,fun c cm qc=>min c ((read c).mpr
      ⟨oμ.transitive m ((read m).mp mb).1 c cm,qc⟩) cm⟩
  obtainₛ (point) G,gf,gr := ⟪q ∈ S ↦ b ∈ μ |
    (∃ j r P c, rd_entry0_sat_l(j,r,roots) ∧ ReachCode(w,μ,U,E,r,z,P,q) ∧ kpair0_sat_l(c,j,P) ∧ rd_entry0_sat_l(c,b,J)) ∧
    (∀ a ∈ b, ¬ (∃ j r P c, rd_entry0_sat_l(j,r,roots) ∧ ReachCode(w,μ,U,E,r,z,P,q) ∧ kpair0_sat_l(c,j,P) ∧ rd_entry0_sat_l(c,a,J)))⟫ using I
  case unique =>
    intro q qs b a bmin amin
    have bμ : M.mem b μ := by
      obtain ⟨j,r,P,c,jr,path,cp,cb⟩ := bmin.1
      exact jInj.1.output_mem_of_pairMember cb
    have aμ : M.mem a μ := by
      obtain ⟨j,r,P,c,jr,path,cp,ca⟩ := amin.1
      exact jInj.1.output_mem_of_pairMember ca
    rcases oμ.compare_eq_l Z.1 bμ aμ with e|ba|ab'
    · exact e
    · exact (amin.2 b ba bmin.1).elim
    · exact (bmin.2 a ab' amin.1).elim
  case bound =>
    intro q b qs h
    obtain ⟨j,r,P,c,jr,path,cp,cb⟩ := h.1
    exact jInj.1.output_mem_of_pairMember cb
  have injective : M.IsSetInjectionFromTo I G S μ :=
    ⟨gf,fun q q' b qb q'b=>indexUnique q q' b ((gr q b).mp qb).2.1 ((gr q' b).mp q'b).2.1⟩
  exact ⟨S,Ssub,SQ,⟨G,injective⟩,initial,closed,sr⟩

#print axioms reachable_forest_small
end UltimateL.HODSeat.UBScaleSource
