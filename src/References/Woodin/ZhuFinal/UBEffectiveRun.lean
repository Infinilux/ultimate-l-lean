import UBEffectiveCompose
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate EffHistory / eff_history_m (w F O σ x n t) in M using Z.1 :=
  ⟪fn0_sat_l(n,w,t) ∧ ∀i∈n,∀v∈w,rd_entry0_sat_l(i,v,t) →
    ((∃j∈w,rd_entry0_sat_l(j,i,O)∧rd_entry0_sat_l(j,v,x)) ∨
      ((∀j∈w,¬rd_entry0_sat_l(j,i,O))∧∃s∈F,fn0_sat_l(i,w,s)∧
        (∀p∈s,p∈t)∧rd_entry0_sat_l(s,v,σ)))⟫
theorem eff_history_delta {n} (w F O σ x k t:Term n):
    (eff_history_m w F O σ x k t).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.disj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.conj (.forallMem _ (.neg (rd_entry0_delta_l ..))) (.existsMem _
        (.conj (fn0_delta_l ..) (.conj (.forallMem _ (.mem ..)) (rd_entry0_delta_l ..)))))))))

def EffRun (w F O σ x r:M.Domain):Prop :=
  ∀i,M.mem i w→∀v,Rd_entry_d i v r→
    (∃j,M.mem j w∧Rd_entry_d j i O∧Rd_entry_d j v x) ∨
      ((∀j,M.mem j w→¬Rd_entry_d j i O) ∧
        ∃s,M.mem s F∧M.IsRestrictionOf J s r i∧Rd_entry_d s v σ)

include Z in
theorem eff_run_prefix {w F O σ x r n t:M.Domain}
    (hw:M.IsOmega w)(_space:Fseq_space_d J w w F)(rf:M.IsSetFunctionFromTo J r w w)
    (nw:M.mem n w)(tf:M.IsSetFunctionFromTo J t n w)(pref:M.IsRestrictionOf J t r n)
    (run:EffRun Z w F O σ x r):
    EffHistory w F O σ x n t:=by
  refine ⟨fn0_of_function_l K tf,?_⟩
  intro i in' v _ iv
  have iw := hw.transitive K n nw i in'
  rcases run i iw v ((pref.2 i v).mp iv).2 with h|⟨no,s,sF,sr,sv⟩
  · exact .inl h
  · have sf:=sr.isSetFunctionFromTo rf (hw.transitive K i iw)
    have sub : M.MemberSubset s t :=
      ds_prefix_mono_l J sf tf.1 sr pref ((hw.members_areOrdinals K n nw).transitive i in')
    exact .inr ⟨no,s,sF,fn0_of_function_l K sf,sub,sv⟩

include Z in
theorem eff_history_agrees {w F O σ x r n t:M.Domain}
    (hw:M.IsOmega w)(_space:Fseq_space_d J w w F)
    (of:M.IsSetInjectionFromTo J O w w)(xf:M.IsSetFunctionFromTo J x w w)
    (σf:M.IsSetFunctionFromTo J σ F w)(rf:M.IsSetFunctionFromTo J r w w)
    (nw:M.mem n w)(run:EffRun Z w F O σ x r)
    (good:EffHistory w F O σ x n t):
    M.IsRestrictionOf J t r n:=by
  have tf:=fn0_function_l K good.1
  obtainₛ D,dr := ⟪i∈n | ∃a b,rd_entry0_sat_l(i,a,t)∧rd_entry0_sat_l(i,b,r)∧a≠b⟫
  have same i (in':M.mem i n) a b (ia:Rd_entry_d i a t)(ib:Rd_entry_d i b r):a=b:=by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,jD,least⟩:=KP.mem_minimal_exists_d K ⟨i,(dr i).mpr ⟨in',a,b,ia,ib,ne⟩⟩
    obtain ⟨jn,u,v,ju,jv,uv⟩:=(dr j).mp jD
    have jw:=hw.transitive K n nw j jn
    have eqprev k (kj:M.mem k j) p q (kp:Rd_entry_d k p t)(kq:Rd_entry_d k q r):p=q:=by
      apply Classical.byContradiction
      intro no
      exact least k ((dr k).mpr ⟨(hw.members_areOrdinals K n nw).transitive j jn k kj,p,q,kp,kq,no⟩) kj
    rcases good.2 j jn u (tf.output_mem_of_pairMember ju) ju with ⟨k,kw,kj,ku⟩|⟨no,s,sF,st,sub,su⟩
    · rcases run j jw v jv with ⟨l,lw,lj,lv⟩|⟨no,_,_,_,_⟩
      · obtain rfl:=of.2 k l j kj lj
        exact uv (xf.1.2 k u v ku lv)
      · exact no k kw kj
    · rcases run j jw v jv with ⟨l,lw,lj,_⟩|⟨_,s',s'F,sr,s'v⟩
      · exact no l lw lj
      · have sf:=fn0_function_l K st
        have s'f:=sr.isSetFunctionFromTo rf (hw.transitive K j jw)
        have ss' : s=s':=by
          apply sf.1.1.eq_of_pairMember_iff Z.1 s'f.1.1
          intro k a
          constructor
          · intro ka
            have kj:=sf.input_mem_of_pairMember ka
            obtain ⟨b,_,kb⟩:=s'f.2.2 k kj
            have kt : Rd_entry_d k a t := ⟨ka.choose,ka.choose_spec.1,sub _ ka.choose_spec.2⟩
            exact (eqprev k kj a b kt ((sr.2 k b).mp kb).2).symm ▸ kb
          · intro ka
            have kj:=s'f.input_mem_of_pairMember ka
            obtain ⟨b,_,kb⟩:=sf.2.2 k kj
            have kt : Rd_entry_d k b t := ⟨kb.choose,kb.choose_spec.1,sub _ kb.choose_spec.2⟩
            exact (eqprev k kj b a kt ((sr.2 k a).mp ka).2) ▸ kb
        exact uv (σf.1.2 s u v su (ss'.symm ▸ s'v))
  refine ⟨tf.1.1,fun i v=>?_⟩
  constructor
  · intro iv
    have in':=tf.input_mem_of_pairMember iv
    obtain ⟨a,_,ia⟩:=rf.2.2 i (hw.transitive K n nw i in')
    exact ⟨in',(same i in' v a iv ia).symm ▸ ia⟩
  · rintro ⟨in',iv⟩
    obtain ⟨a,_,ia⟩:=tf.2.2 i in'
    exact (same i in' a v ia iv) ▸ ia

set_predicate EffRunDigit / eff_run_digit_m (w F O σ x p) in M using Z.1 satisfies eff_run_digit_read :=
  ⟪∃i∈w,∃v∈w,kpair0_sat_l(p,i,v)∧∃n∈w,∃t∈F,
    EffHistory(w,F,O,σ,x,n,t)∧rd_entry0_sat_l(i,v,t)⟫
theorem eff_run_digit_delta {n} (w F O σ x p:Term n):
    (eff_run_digit_m w F O σ x p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (eff_history_delta ..) (rd_entry0_delta_l ..))))))

include Z in
theorem eff_run_mem {w H y S C F O σ x r:M.Domain}(c:EffRudContext w H y S C)
    (fh:M.mem F H)(oh:M.mem O H)(space:Fseq_space_d J w w F)
    (of:M.IsSetInjectionFromTo J O w w)(xf:M.IsSetFunctionFromTo J x w w)(xc:M.mem x C)
    (σf:M.IsSetFunctionFromTo J σ F w)(σc:M.mem σ C)(rf:M.IsSetFunctionFromTo J r w w)
    (run:EffRun Z w F O σ x r):
    M.mem r C:=by
  obtain ⟨X,xH,xlaw⟩:=c.rudH.exists_l K .prod c.wh c.wh c.wh
  let φ:Delta0UnarySchema 5:={
    code := closedₛ eff_run_digit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ eff_run_digit_delta .. }
  let ρ:Env M 5:=⟨fun i=>[w,F,O,σ,x].get i,fun _=>w⟩
  apply c.sep Z φ ρ (Fin.cases (c.enclose_low Z c.wh) (Fin.cases (c.enclose_low Z fh)
    (Fin.cases (c.enclose_low Z oh) (Fin.cases (c.enclose Z σc
      (eff_function_subset Z c.rudH (c.trH F fh) (c.trH w c.wh) σf))
      (Fin.cases (c.enclose Z xc (c.real_subset Z xf)) (fun i=>i.elim0)))))) (c.enclose_low Z xH)
  intro p
  have read : φ.toUnarySchema.denote ρ p ↔ EffRunDigit w F O σ x p:=by
    simp only [schema_read,φ];rw [eff_run_digit_read Z];rfl
    all_goals exact Z
  rw [read]
  constructor
  · intro pr
    obtain ⟨i,iw,v,vw,pair⟩:=(fn0_of_function_l K rf).1 p pr
    obtain ⟨n,ns,nw⟩:=c.hw.1.2 i iw
    obtain ⟨t,tf,tp,_⟩:=ds_prefix_l J Z c.hw rf nw
    have good:=eff_run_prefix Z c.hw space rf nw tf tp run
    exact ⟨(xlaw p).mpr ⟨i,v,iw,vw,pair⟩,i,iw,v,vw,pair,n,nw,t,(space t).mpr ⟨n,nw,tf⟩,
      good,(tp.2 i v).mpr ⟨ns.predecessor_mem,p,pair,pr⟩⟩
  · rintro ⟨_,i,_,v,_,pair,n,nw,t,_,good,iv⟩
    have tp:=eff_history_agrees Z c.hw space of xf σf rf nw run good
    obtain ⟨q,qp,qr⟩:=((tp.2 i v).mp iv).2
    exact (kpair_unique_l M Z.1 qp pair) ▸ qr

#print axioms eff_run_prefix
#print axioms eff_history_agrees
#print axioms eff_run_mem
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
