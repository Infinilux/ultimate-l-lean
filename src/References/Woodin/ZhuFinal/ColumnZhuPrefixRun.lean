import ColumnZhuPrefixTransition
import ColumnZhuEvalAmbientCounted
import YesMetaZFC.SetTheory.Card.CountablePair

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4900000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- A genuine internal omega run of captured prefix states, not a meta
sequence which might miss nonstandard natural indices. Each old dense
test and each evaluated literal natural relation is encountered. -/
structure ZhuPrefixRun
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (P0 R0 ninit Hinit : M.Domain) where
  states : M.Domain
  challenges : M.Domain
  F : M.Domain
  E : M.Domain
  f : M.IsSetFunctionFromTo I F w states
  e : M.IsSetFunctionFromTo I E w challenges
  onto : M.IsSetSurjectiveOnto I E w challenges
  state : ∀ s,M.mem s states↔ZhuPrefixState CM w η S.X S.W0 S.F0 s
  tests : ∀ a,M.mem a challenges↔M.mem a S.W0∨M.mem a S.U∨M.mem a w
  initial : ∀ o,(∀ x,¬M.mem x o)→∃ s,Rd_entry_d o s F∧KPair_d M s ninit Hinit
  step : ∀ i j s t a,M.SuccessorOf j i→Rd_entry_d i s F→Rd_entry_d j t F→Rd_entry_d i a E→
    ZhuPrefixChallenge CM w η S.X S.W0 S.F0 S.U P0 R0 s a t
  chain : ∀ i j s t,M.mem i j→Rd_entry_d i s F→Rd_entry_d j t F→ZhuPrefixForward s t R0

/-- Actual state space is bounded by w×U because every valid filter
has a true bounded birth. Challenge set has a genuine internal
countable enumeration, obtained from both literal collapses. -/
theorem zhu_prefix_run
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {L : M.Domain} (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (ηX : M.mem η S.X) {HF P R P0 R0 n0 H0 : M.Domain}
    (hf : V_d I w HF) (hfX : M.mem HF S.X)
    (prod : Fp_product_d Z w η P R) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (init : ZhuPrefixRow CM w η S.X S.W0 S.F0 n0 H0) :
    Nonempty (ZhuPrefixRun CM S P0 R0 n0 H0) := by
  let W0 := S.W0
  let U := S.U
  let X := S.X
  let F0 := S.F0
  obtainₛ E,es := ⟪W0 ∪ U⟫
  obtainₛ D,ds := ⟪E ∪ w⟫
  have tests a : M.mem a D↔M.mem a S.W0∨M.mem a S.U∨M.mem a w := by
    rw [ds,es]
    exact or_assoc
  obtain ⟨g,gi⟩ := ZF.exists_inverseBijection Z I (S.F0iso.bijection_l (ZF.modelsKP Z))
  obtain ⟨h,hi⟩ := S.counted
  have cw := ZF.exists_compositionInjection Z I gi.1 hi
  have cu := zhu_eval_collapse_ambient_counted CM hw S.counted S.Gsub S.Eread
    ⟨w,S.XE _ S.omegaIn⟩ S.FUiso
  have ce' := ZF.countable_union_two_l I Z hw cw cu es
  obtain ⟨f,fI⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset w w from fun _ h=>h)
  obtain ⟨gD,gd⟩ := ZF.countable_union_two_l I Z hw ce' ⟨f,fI⟩ ds
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨enum,enumF,enRead⟩ := ZF.injection_retract_l I Z gd (fun _ h=>h)
    ((tests o).mpr (.inr (.inr ow)))
  have onto : M.IsSetSurjectiveOnto I enum w D := by
    intro a ha
    obtain ⟨i,iw,ai⟩ := gd.1.2.2 a ha
    exact ⟨i,iw,enRead a i ai⟩
  obtainₛ B,br := ⟪w×U⟫ using I
  obtainₛ T,tr := ⟪s∈B | ZhuPrefixState(w,η,X,W0,F0,s)⟫ using I
  have states s : M.mem s T↔ZhuPrefixState CM w η S.X S.W0 S.F0 s :=
    (tr s).trans ⟨And.right,fun h=>by
      obtain ⟨n,K,sp,row⟩ := h
      exact ⟨(br s).mpr ⟨n,row.1,K,zhu_prefix_row_born_in_U CM S hw fn woodin inc row,sp⟩,
        n,K,sp,row⟩⟩
  obtain ⟨sinit,sp⟩ := I.total n0 H0
  have initT := (states sinit).mpr ⟨n0,H0,sp,init⟩
  let χ : UnarySchema 10 := { code := closedₛ (zhu_prefix_challenge_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 8 := ⟨fun i=>[w,η,S.X,S.W0,S.F0,S.U,P0,R0].get i,fun _=>w⟩
  have read s a t : χ.denote ((ρ.push s).push a) t↔
      ZhuPrefixChallenge CM w η S.X S.W0 S.F0 S.U P0 R0 s a t := by
    change Formula.satisfies (((ρ.push s).push a).push t) (zhu_prefix_challenge_m
      (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
      (.bound 2) (.bound 1) .newest)↔_
    exact zhu_prefix_challenge_read CM (((ρ.push s).push a).push t) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 2) (.bound 1) .newest
  have dc := ZFDC.dc_l (ZFC.models_zfdc_l CM) hw
  obtain ⟨F,fF,zF,steps⟩ := dc.parameter_l I Z hw χ ρ enumF initT (by
    intro s a hs ha
    obtain ⟨t,st,ht⟩ := zhu_prefix_transition CM S hw fn woodin inc ηX hf hfX prod pe re ((states s).mp hs)
    exact ⟨t,(states t).mpr st,(read s a t).mpr ht⟩)
  have step i j s t a (succ : M.SuccessorOf j i) (is : Rd_entry_d i s F)
      (jt : Rd_entry_d j t F) (ia : Rd_entry_d i a enum) :=
    (read s a t).mp (steps i j s t succ is jt a ia)
  let ψ : BinarySchema 1 := { code := closedₛ zhu_prefix_forward_m (.bound 1) .newest (.bound 2) }
  let σ : Env M 1 := ⟨fun _=>R0,fun _=>R0⟩
  have fwd s t : ψ.denote σ s t↔ZhuPrefixForward s t R0 := by
    change Formula.satisfies ((σ.push s).push t) (zhu_prefix_forward_m (.bound 1) .newest (.bound 2))↔_
    exact zhu_prefix_forward_read Z.1 ((σ.push s).push t) (.bound 1) .newest (.bound 2)
  have trans s t v (hs : M.mem s T) (ht : M.mem t T) (hv : M.mem v T)
      (st : ψ.denote σ s t) (tv : ψ.denote σ t v) : ψ.denote σ s v := by
    obtain ⟨n,K,l,J,sp,tp,nl,fwd1⟩ := (fwd s t).mp st
    obtain ⟨l',J',r,H,tp',vp,lr,fwd2⟩ := (fwd t v).mp tv
    obtain ⟨r',H',vp',rw,born,Cn,Rn,b,C0,Rn0,old,cE,rE,gen⟩ := (states v).mp hv
    obtain ⟨rEq,HEq⟩ := kpair_injective_l M vp vp'
    subst r' H'
    obtain ⟨lEq,JEq⟩ := kpair_injective_l M tp tp'
    subst l' J'
    have nr := (hw.members_areOrdinals (ZF.modelsKP Z) r rw).transitive l lr n nl
    obtain ⟨n',K',sp',nw,kBorn,Cs,Rs,bs,Cs0,Rs0,sold,se,sr,sgen⟩ := (states s).mp hs
    obtain ⟨nEq,KEq⟩ := kpair_injective_l M sp sp'
    subst n' K'
    obtain ⟨l',J',tp',lw,jBorn,Cl,Rl,bl,Cl0,Rl0,lold,le,lt,lgen⟩ := (states t).mp ht
    obtain ⟨lEq,JEq⟩ := kpair_injective_l M tp tp'
    subst l' J'
    have subS := zhu_collapsed_prefix_subset CM S prod nw sold pe se
    have subT := zhu_collapsed_prefix_subset CM S prod lw lold pe le
    have subV := zhu_collapsed_prefix_subset CM S prod rw old pe cE
    refine (fwd s v).mpr ⟨n,K,r,H,sp,vp,nr,?_⟩
    intro q qK
    obtain ⟨p,pJ,pq⟩ := fwd1 q qK
    obtain ⟨u,uH,up⟩ := fwd2 p pJ
    have pP := subT p (lgen.proper p pJ).1
    exact ⟨u,uH,(zhu_collapsed_prefix_order CM S hw prod pe re
      (subV u (gen.proper u uH).1) (subS q (sgen.proper q qK).1)).mpr
      (((zhu_collapsed_prefix_order CM S hw prod pe re (subV u (gen.proper u uH).1) pP).mp up).trans_l I
        ((zhu_collapsed_prefix_order CM S hw prod pe re pP (subS q (sgen.proper q qK).1)).mp pq))⟩
  have chain := ZF.rel_chain_l I Z ψ σ hw fF trans (fun i j s t succ is jt=>by
    obtain ⟨a,_,ia⟩ := enumF.2.2 i (fF.input_mem_of_pairMember is)
    exact (fwd s t).mpr (step i j s t a succ is jt ia).1)
  exact ⟨{
    states := T
    challenges := D
    F := F
    E := enum
    f := fF
    e := enumF
    onto := onto
    state := states
    tests := tests
    initial := fun o em=>⟨sinit,zF o em,sp⟩
    step := step
    chain := fun i j s t ij is jt=>(fwd s t).mp (chain i j s t ij is jt) }⟩

#print axioms zhu_prefix_run
end UltimateL.RouteCol
