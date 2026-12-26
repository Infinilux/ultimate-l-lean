import UltimateL_WoodinGHTraceDCPath

/-! Replay a word sequence by a deterministic total map on ω × X.
The default a is used only to define the map off the chosen path.
The iterator invoked here is the ZF theorem, not dependent choice. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

set_predicate GhReplayValue / ghReplayValue_m (D a x s y) in N using W.1 :=
  ⟪GhControl(D,x,s,y) ∨ ((¬ ∃ z, GhControl(D,x,s,z)) ∧ y = a)⟫

set_predicate GhReplayStep / ghReplayStep_m (D a h p q) in N using W.1 :=
  ⟪∃ i x j y s, kpair0_sat_l(p,i,x) ∧ kpair0_sat_l(q,j,y) ∧ KP.succ0_sat_l(j,i) ∧
    rd_entry0_sat_l(i,s,h) ∧ GhReplayValue(D,a,x,s,y)⟫

variable {L D T a h P : N.Domain}
variable (hw : N.IsOmega w) (ax : N.mem a X) (control : GhControlled (N:=N) X T L D)
    (hf : Fn0_d w L h)

include hw ax control hf in
theorem gh_replay_operator (prod : N.IsCartesianProduct I P w X) :
    ∃ g, N.IsSetFunctionFromTo I g P P ∧
      ∀ p q, Rd_entry_d p q g → GhReplayStep (N:=N) D a h p q := by
  obtainₛ (point) g,gf,read := ⟪p ∈ P ↦ q ∈ P | GhReplayStep(D,a,h,p,q)⟫ using I
  case value =>
    intro p pp
    obtain ⟨i,iw,x,_,px⟩ := (prod p).mp pp
    obtain ⟨j,succ,jw⟩ := hw.1.2 i iw
    obtain ⟨s,_,is'⟩ := hf.2.1 i iw
    have ex : ∃ y, N.mem y X ∧ GhReplayValue (N:=N) D a x s y := by
      by_cases hit : ∃ y, GhControl (N:=N) D x s y
      · obtain ⟨y,act⟩ := hit
        exact ⟨y,(control.sound _ _ _ act).1,.inl act⟩
      · exact ⟨a,ax,.inr ⟨hit,fun _ => Iff.rfl⟩⟩
    obtain ⟨y,yx,act⟩ := ex
    obtain ⟨q,qy⟩ := I.total j y
    refine ⟨q,(prod q).mpr ⟨j,jw,y,yx,qy⟩,⟨i,x,j,y,s,px,qy,succ,is',act⟩,?_⟩
    rintro q' ⟨i',x',j',y',s',px',qy',succ',is'',act'⟩
    obtain ⟨rfl,rfl⟩ := I.injective px px'
    obtain rfl := Structure.SuccessorOf.eq W.1 succ succ'
    obtain rfl := (fn0_function_l k hf).1.2 _ _ _ is' is''
    have eq : y = y' := by
      rcases act with t | ⟨bad,eq⟩ <;> rcases act' with u | ⟨bad',eq'⟩
      · exact control.unique x s y y' t u
      · exact (bad' ⟨y,t⟩).elim
      · exact (bad ⟨y',u⟩).elim
      · exact (W.1.eq_of_same_members _ _ eq).trans (W.1.eq_of_same_members _ _ eq').symm
    subst y'
    exact I.unique qy qy'
  exact ⟨g,gf,fun p q pq => ((read p q).mp pq).2⟩

include W hw ax control hf in
set_option maxHeartbeats 1350000 in
theorem gh_replay_trace :
    ∃ f, Fn0_d w X f ∧ (∀ i, (∀ x, ¬ N.mem x i) → Rd_entry_d i a f) ∧
      ∀ i j x s y, N.SuccessorOf j i → Rd_entry_d i x f → Rd_entry_d i s h →
        GhControl (N:=N) D x s y → Rd_entry_d j y f := by
  obtainₛ P,prod := ⟪w × X⟫ using I
  obtain ⟨g,gf,read⟩ := gh_replay_operator W hw ax control hf prod
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨b,bo⟩ := I.total o a
  have bp := (prod b).mpr ⟨o,ow,a,ax,bo⟩
  obtain ⟨H,ff,first,step⟩ := ZFC.iterate_l I W hw gf bp
  have clock : ∀ i, N.mem i w → ∃ p x, Rd_entry_d i p H ∧ KPair_d N p i x ∧ N.mem x X := by
    apply hw.induction (fun i => ∃ p x, Rd_entry_d i p H ∧ KPair_d N p i x ∧ N.mem x X)
    · obtainₛ Y,law := ⟪i ∈ w | ∃ p x, rd_entry0_sat_l(i,p,H) ∧ kpair0_sat_l(p,i,x) ∧ x ∈ X⟫
      exact ⟨Y,law⟩
    · intro i zero
      have eq := W.1.eq_of_same_members i o fun j => iff_of_false (zero j) (empty j)
      exact ⟨b,a,first i zero,eq.symm ▸ bo,ax⟩
    · rintro i iw ⟨p,x,ip,px,_⟩ j suc
      obtain ⟨v,succ,vw⟩ := hw.1.2 i iw
      obtain rfl := Structure.SuccessorOf.eq W.1 suc succ
      obtain ⟨q,qp,jq⟩ := ff.2.2 j vw
      obtain ⟨l,_,m,y,_,pl,qy,s,_⟩ := read p q (step _ _ _ _ suc ip jq)
      obtain ⟨rfl,rfl⟩ := I.injective px pl
      obtain rfl := Structure.SuccessorOf.eq W.1 suc s
      obtain ⟨_,_,_,yx,qy'⟩ := (prod q).mp qp
      obtain ⟨rfl,rfl⟩ := I.injective qy qy'
      exact ⟨q,y,jq,qy,yx⟩
  obtainₛ (point) f,fn,law := ⟪i ∈ w ↦ x ∈ X |
    ∃ p, rd_entry0_sat_l(i,p,H) ∧ kpair0_sat_l(p,i,x)⟫ using I
  case value =>
    intro i iw
    obtain ⟨p,x,ip,px,xx⟩ := clock i iw
    refine ⟨x,xx,⟨p,ip,px⟩,?_⟩
    rintro y ⟨q,iq,qy⟩
    obtain rfl := ff.1.2 i p q ip iq
    exact (I.injective px qy).2
  refine ⟨f,fn0_of_function_l k fn,?_,?_⟩
  · intro i zero
    obtain rfl := W.1.eq_of_same_members o i fun j => iff_of_false (empty j) (zero j)
    exact (law o a).mpr ⟨ow,b,first o empty,bo⟩
  · intro i j x s y suc ix is' act
    obtain ⟨iw,p,ip,px⟩ := (law i x).mp ix
    obtain ⟨v,succ,vw⟩ := hw.1.2 i iw
    obtain rfl := Structure.SuccessorOf.eq W.1 suc succ
    obtain ⟨q,_,jq⟩ := ff.2.2 j vw
    obtain ⟨_,_,_,u,t,px',qu,suc',it,reply⟩ := read p q (step _ _ _ _ suc ip jq)
    obtain ⟨rfl,rfl⟩ := I.injective px px'
    obtain rfl := Structure.SuccessorOf.eq W.1 suc suc'
    obtain rfl := (fn0_function_l k hf).1.2 _ _ _ is' it
    have eq : u = y := reply.elim (control.unique _ _ _ _ · act) (fun bad => (bad.1 ⟨y,act⟩).elim)
    exact (law j y).mpr ⟨vw,q,jq,eq ▸ qu⟩

#print axioms gh_replay_trace
end UltimateL.Intro.RankMarker
