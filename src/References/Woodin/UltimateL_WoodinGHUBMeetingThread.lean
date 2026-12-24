import UltimateL_WoodinGHUBMeetingArena

/-! An internal response thread determines one internal ω-sequence
whose initial words are the state labels. No external standardness
of ω and no outside countable choice are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w d o f P i Y W s X T R A L r F E S U : M.Domain}
  (hw : M.IsOmega w) (zero : ∀ x, ¬ M.mem x o) (ow : M.mem o w)
  (cal : GhUBCalendar (M:=M) w d) (words : Fseq_space_d I w Y W)
  (ff : M.IsSetFunctionFromTo I f W Y) (pos : OpenPoset (M:=M) X T P U)
  (py : M.MemberSubset P Y)

variable {x g : M.Domain} (arena : GhUBMeetingArena Z w d o f P Y X T S F E r)
    (thread : Thread (M:=M) w S F E r x g)

set_predicate GhUBWritten / ghUBWritten_m (w Y g n z) in M using Z.1 :=
  ⟪∃ m ∈ w, ∃ b t q, KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(m,b,g) ∧
    kpair0_sat_l(b,t,q) ∧ Fn0_d(m,Y,t) ∧ rd_entry0_sat_l(n,z,t)⟫

include hw zero arena thread in
theorem gh_ub_meeting_data {n : M.Domain} (nw : M.mem n w) :
    ∃ a s p b t q z m, Rd_entry_d n a g ∧ I.Codes a s p ∧
      M.mem m w ∧ M.SuccessorOf m n ∧ Rd_entry_d m b g ∧ I.Codes b t q ∧
      Fn0_d n Y s ∧ Fn0_d m Y t ∧ M.MemberSubset s t ∧ Rd_entry_d n z t ∧
      GhUBResponse (M:=M) w d o f P n s z q ∧ M.mem x q := by
  have labels : ∀ j, M.mem j w → ∀ a s p, Rd_entry_d j a g → I.Codes a s p → Fn0_d j Y s := by
    apply hw.induction
    · obtainₛ D,dr := ⟪j ∈ w | ∀ a s p, rd_entry0_sat_l(j,a,g) → kpair0_sat_l(a,s,p) → Fn0_d(j,Y,s)⟫
      exact ⟨D,dr⟩
    · intro j empty a s p ja ap
      obtain ⟨e,ee,ew⟩ := hw.1.1
      have jw := (Z.1.eq_of_same_members e j (fun i => iff_of_false (ee i) (empty i))) ▸ ew
      obtain rfl := (fn0_function_l K thread.1).1.2 _ _ _ ja (thread.2.1 _ jw empty)
      have so := (I.injective ap arena.root).1; subst s
      have oj : o = j := Z.1.eq_of_same_members o j (fun i => iff_of_false (zero i) (empty i))
      subst j; exact gh_empty_word zero Y
    · intro i iw ih j succ a s p ja ap
      obtain ⟨b,_,ib⟩ := thread.1.2.1 _ iw
      have jw := ((hw.1.2 i iw).elim fun l h => show M.mem j w from
        (Z.1.eq_of_same_members _ _ fun x => (h.1 x).trans (succ x).symm) ▸ h.2)
      obtain ⟨v,_,_,_,_,k,_,l,_,bv,as',vf,tf,kl,_,_,_⟩ :=
        arena.edge b a (thread.2.2.2 i iw j jw succ b a ib ja).1
      obtain rfl := (ih b _ _ ib bv).domain_eq_l Z.1 vf
      obtain rfl := Z.1.eq_of_same_members l j (fun x => (kl x).trans (succ x).symm)
      exact (I.injective as' ap).1 ▸ tf
  obtain ⟨m,su,mw⟩ := hw.1.2 _ nw
  obtain ⟨a,_,na⟩ := thread.1.2.1 n nw
  obtain ⟨b,_,mb⟩ := thread.1.2.1 m mw
  obtain ⟨s,p,t,q,z,i,_,j,_,ap,bq,sf,tf,ij,st,iz,resp⟩ :=
    arena.edge a b (thread.2.2.2 n nw m mw su a b na mb).1
  obtain rfl := (labels n nw a _ _ na ap).domain_eq_l Z.1 sf
  obtain rfl := (labels m mw b _ _ mb bq).domain_eq_l Z.1 tf
  obtain ⟨_,_,br,xr⟩ := arena.site b x (thread.2.2.1 _ mw b mb)
  exact ⟨a,s,p,b,t,q,z,m,na,ap,mw,su,mb,bq,sf,tf,st,iz,resp,(I.injective br bq).2 ▸ xr⟩

include hw zero arena thread in
set_option maxHeartbeats 2400000 in
theorem gh_ub_meeting_thread :
    ∃ h, Fn0_d w Y h ∧ ∀ n, M.mem n w →
      ∃ s z q, Fn0_d n Y s ∧ M.MemberSubset s h ∧ Rd_entry_d n z h ∧
        GhUBResponse (M:=M) w d o f P n s z q ∧ M.mem x q := by
  have unique {n z z' : M.Domain}
      (a : GhUBWritten (M:=M) w Y g n z) (b : GhUBWritten (M:=M) w Y g n z') : z=z' := by
    obtain ⟨m,_,p,t,q,su,mp,pq,tf,nz⟩ := a
    obtain ⟨l,_,p',t',q',sl,lp,pq',_,nz'⟩ := b
    obtain rfl := Z.1.eq_of_same_members m l (fun x => (su x).trans (sl x).symm)
    obtain rfl := (fn0_function_l K thread.1).1.2 _ _ _ mp lp
    obtain rfl := (I.injective pq pq').1
    exact (fn0_function_l K tf).1.2 _ _ _ nz nz'
  obtainₛ h,hf,read := ⟪n ∈ w ↦ z ∈ Y | z ∈ Y ∧ GhUBWritten(w,Y,g,n,z)⟫ using I
  case total =>
    intro n nw
    obtain ⟨_,_,_,b,t,q,z,m,_,_,mw,su,mb,bq,_,tf,_,nz,_⟩ := gh_ub_meeting_data Z hw zero arena thread nw
    have val : GhUBWritten (M:=M) w Y g n z := ⟨m,mw,b,t,q,su,mb,bq,tf,nz⟩
    exact ⟨z,(tf.bound_l nz).2,val⟩
  have incl : ∀ n, M.mem n w → ∀ a s p, Rd_entry_d n a g → I.Codes a s p → M.MemberSubset s h := by
    apply hw.induction
    · obtainₛ D,dr := ⟪n ∈ w | ∀ a s p, rd_entry0_sat_l(n,a,g) → kpair0_sat_l(a,s,p) → s ⊆ h⟫
      exact ⟨D,dr⟩
    · intro n empty a s p na ap
      obtain ⟨_,_,_,_,_,_,_,_,na',ap',_,_,_,_,sf,_⟩ :=
        gh_ub_meeting_data Z hw zero arena thread (show M.mem n w from by
          obtain ⟨e,ee,ew⟩ := hw.1.1
          exact (Z.1.eq_of_same_members e n (fun i => iff_of_false (ee i) (empty i))) ▸ ew)
      obtain rfl := (fn0_function_l K thread.1).1.2 _ _ _ na na'
      obtain rfl := (I.injective ap ap').1
      intro u us
      obtain ⟨i,iw,_⟩ := sf.1 u us
      exact (empty i iw).elim
    intro n nw ih m su b t q mb bq
    obtain ⟨a,s,p,_,_,_,z,l,na,ap,lw,sl,lb,bq',sf,tf,st,nz,_⟩ := gh_ub_meeting_data Z hw zero arena thread nw
    obtain rfl := Z.1.eq_of_same_members m l (fun x => (su x).trans (sl x).symm)
    obtain rfl := (fn0_function_l K thread.1).1.2 _ _ _ mb lb
    obtain rfl := (I.injective bq bq').1
    intro u ut
    obtain ⟨i,im,y,_,uy⟩ := tf.1 u ut
    have iy : Rd_entry_d i y t := ⟨u,uy,ut⟩
    rcases (su i).mp im with ni|e
    · obtain ⟨x,_,v,vx,vs⟩ := sf.2.1 i ni
      obtain rfl := (fn0_function_l K tf).1.2 i y x iy ⟨v,vx,st v vs⟩
      exact I.unique vx uy ▸ ih a s p na ap v vs
    obtain rfl := Z.1.eq_of_same_members i n e
    obtain rfl := (fn0_function_l K tf).1.2 _ _ _ iy nz
    obtain ⟨v,vx,vh⟩ := (read i y).mpr ⟨nw,(tf.bound_l nz).2,m,lw,b,t,q,su,mb,bq,tf,nz⟩
    exact I.unique vx uy ▸ vh
  refine ⟨h,fn0_of_function_l K hf,?_⟩
  intro n nw
  obtain ⟨a,s,p,b,t,q,z,m,na,ap,mw,su,mb,bq,sf,tf,_,nz,resp,xq⟩ := gh_ub_meeting_data Z hw zero arena thread nw
  exact ⟨s,z,q,sf,incl n nw a s p na ap,(read n z).mpr ⟨nw,(tf.bound_l nz).2,m,mw,b,t,q,su,mb,bq,tf,nz⟩,resp,xq⟩

#print axioms gh_ub_meeting_thread
end UltimateL.Intro.RankMarker
