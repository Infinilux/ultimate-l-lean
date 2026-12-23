import UltimateL_WoodinGHMartinProfileShorten
import UltimateL_WoodinGHMartinActualChildNorm

/-! The two boundary cases in the reverse induction of Martin--Steel
Claim 3. Fresh children copy the opponent's entire evaluation. At an
outgoing child the old preimage digit is selected by the actual
bijection; the remaining input tail is unchanged. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q F π σ φ τ n m u s v a V δ A B : M.Domain}
    (real : Baire_d J w R) (data : GhMSNestedMap Z w R I e k l D D' Q F π)

include Z in
private theorem extends_paste {r x y z : M.Domain} (mf : Fn0_d m w r) (mw : M.mem m w)
    (hw : M.IsOmega w) (rs : M.MemberSubset r z) (p : GhMSPaste Z w m z x y) :
    M.MemberSubset r y := by
  intro q qr
  obtain ⟨i,im,d,_,qi⟩ := mf.1 q qr
  have iy := (p i (hw.transitive K m mw i im) d).mpr (.inl ⟨im,⟨q,qi,rs q qr⟩⟩)
  obtain ⟨q',qi',qy⟩ := iy
  exact J.unique qi' qi ▸ qy

include Z in
private theorem extends_child {r y i : M.Domain} (mn : M.SuccessorOf m n) (uf : Fn0_d n w u) (child : GhMSChild (M:=M) w n m u i r)
    (uy : M.MemberSubset u y) (ni : Rd_entry_d n i y) : M.MemberSubset r y := by
  intro q qr
  obtain ⟨j,jm,b,_,qj⟩ := child.1.1 q qr
  have rb : Rd_entry_d j b r := ⟨q,qj,qr⟩
  have yb : Rd_entry_d j b y := by
    rcases (mn j).mp jm with jn|eq
    · obtain ⟨b',_,q',qj',qv⟩ := uf.2.1 j jn
      have e : b'=b := (fn0_function_l K child.1).1.2 _ _ _ ⟨q',qj',child.2.1 q' qv⟩ rb
      exact e ▸ (show Rd_entry_d j b' y from ⟨q',qj',uy q' qv⟩)
    · obtain rfl := Z.1.eq_of_same_members j n eq
      exact (fn0_function_l K child.1).1.2 _ _ _ child.2.2 rb ▸ ni
  obtain ⟨q',qj',qy⟩ := yb
  exact J.unique qj' qj ▸ qy

include Z in
private theorem extends_base {r : M.Domain} (uf : Fn0_d n w u) (us : M.MemberSubset u s) (same : GhAgree (M:=M) n s r) : M.MemberSubset u r := by
  intro p pu
  obtain ⟨i,inn,a,_,pa⟩ := uf.1 p pu
  obtain ⟨p',pa',pr⟩ := (same i inn a).mp ⟨p,pa,us p pu⟩
  exact J.unique pa' pa ▸ pr

/-- If the child is newly fixed, all its continuations are off the
image. The actual child payoff of the splice is exactly the original
opponent's child payoff for the *same* source norm and child digit. -/
theorem gh_martin_fresh_child_payoff (real : Baire_d J w R) (data : GhMSNestedMap Z w R I e k l D D' Q F π)
    (mw : M.mem m w) (mn : M.SuccessorOf m n)
    (uf : Fn0_d n w u) (us : M.MemberSubset u s)
    (child : GhMSChild (M:=M) w n m u a v) (fresh : M.mem v D') (notOld : ¬ M.mem v D)
    (left : GhMSActualChildPayoff Z w R e n m s V δ τ a A) (right : GhMSActualChildPayoff Z w R e n m s V δ σ a B)
    (copy : ∀ q b c, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem b R → M.mem c R →
      GhMSEval (M:=M) w e σ q b → GhMSEval (M:=M) w e τ q c → b=c)
    (funV : M.IsSetFunction J V) : A=B := by
  obtain ⟨s',s'f,ag,ia,af,ar⟩ := left
  obtain ⟨s'',s''f,ag',ia',bf,br⟩ := right
  have base {r} (same : GhAgree (M:=M) n s r) (na : Rd_entry_d n a r) :=
    extends_child Z mn uf child (extends_base Z uf us same) na
  have s1 := base ag ia
  have s2 := base ag' ia'
  have stem : GhAgree (M:=M) m s' s'' := by
    intro i im b
    obtain ⟨c,_,p,pc,pv⟩ := child.1.2.1 i im
    have iq : Rd_entry_d i c s' := ⟨p,pc,s1 p pv⟩
    have iq' : Rd_entry_d i c s'' := ⟨p,pc,s2 p pv⟩
    exact ⟨fun ib => (fn0_function_l K s'f).1.2 _ _ _ iq ib ▸ iq',
      fun ib => (fn0_function_l K s''f).1.2 _ _ _ iq' ib ▸ iq⟩
  apply af.1.1.eq_of_pairMember_iff Z.1 bf.1.1
  intro t b
  by_cases tr : M.mem t R
  · obtain ⟨α,_,tα⟩ := af.2.2 t tr
    obtain ⟨β,_,tβ⟩ := bf.2.2 t tr
    obtain ⟨p,pr,y,yr,pp,py,yα⟩ := (ar t α tr).mp tα
    obtain ⟨q,qr,x,xr,qq,qx,xβ⟩ := (br t β tr).mp tβ
    have fn {t} (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
    obtain rfl := gh_martin_paste_unique Z (fn pr) (fn qr) ((gh_ms_paste_same_stem Z stem).mp pp) qq
    have vp := extends_paste Z child.1 mw real.1 s1 pp
    have out : ¬∃ t, Rd_entry_d t p π := fun h => (data.cylinder_iff p pr).mp h ⟨v,fresh,notOld,vp⟩
    obtain rfl := copy p x y pr out xr yr qx py
    obtain rfl := funV.2 _ _ _ yα xβ
    exact ⟨fun tb => af.1.2 _ _ _ tα tb ▸ tβ,fun tb => bf.1.2 _ _ _ tβ tb ▸ tα⟩
  · exact iff_of_false (fun e => tr (af.input_mem_of_pairMember e)) (fun e => tr (bf.input_mem_of_pairMember e))


include Z in
private theorem cut_at_child {U c i x : M.Domain} (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w)
    (mn : M.SuccessorOf m n) (uf : Fn0_d n w u) (ch : GhMSChild (M:=M) w n m u i c)
    (closed : ∀ p l v, M.mem p U → M.mem l w → Fn0_d l w v → M.MemberSubset v p → M.mem v U)
    (fixed : M.mem u U) (missing : ¬M.mem c U) (xf : Fn0_d w w x) (cx : M.MemberSubset c x) :
    GhMartinFirstExit (M:=M) w U x n m u c i := by
  have ux : M.MemberSubset u x := fun a au => cx a (ch.2.1 a au)
  refine ⟨nw,mw,mn,uf,ux,fixed,ch.1,cx,missing,ch.2.2,?_⟩
  intro j t jm tf tx
  have jn : M.MemberSubset j n := ((mn j).mp jm).elim
    (fun h => ((hw.isOrdinal K).mem nw).transitive.memberSubset h)
    (fun e => (Z.1.eq_of_same_members j n e) ▸ fun _ => id)
  exact closed u j t fixed (hw.transitive K m mw j jm) tf
    (ds_prefix_mono_l J (fn0_function_l K tf) (fn0_function_l K uf).1
      ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr tx)
      ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K xf).1).mpr ux) jn)

include Z in
private theorem change_child {i r r' x y q : M.Domain}
    (nw : M.mem n w) (mn : M.SuccessorOf m n)
    (uf : Fn0_d n w u) (xF : Fn0_d w w x) (yF : Fn0_d w w y) (ux : M.MemberSubset u x) (uy : M.MemberSubset u y)
    (ni : Rd_entry_d n i y) (first : GhMSPaste Z w m r q x) (second : GhMSPaste Z w m r' q y) :
    GhMartinChange (M:=M) w n i x y := by
  intro h d
  by_cases hw' : M.mem h w
  · by_cases eq : h=n
    · subst h
      refine ⟨fun b => ⟨nw,.inl ⟨rfl,(fn0_function_l K yF).1.2 _ _ _ b ni⟩⟩,?_⟩
      rintro ⟨_,⟨_,rfl⟩|⟨abs,_⟩⟩
      · exact ni
      · exact (abs rfl).elim
    · have iff : Rd_entry_d h d x ↔ Rd_entry_d h d y := by
        by_cases hm : M.mem h m
        · have hn := ((mn h).mp hm).resolve_right (fun e => eq (Z.1.eq_of_same_members h n e))
          obtain ⟨b,_,p,ph,pu⟩ := uf.2.1 h hn
          have hx : Rd_entry_d h b x := ⟨p,ph,ux p pu⟩
          have hy : Rd_entry_d h b y := ⟨p,ph,uy p pu⟩
          exact ⟨fun hd => (fn0_function_l K xF).1.2 _ _ _ hx hd ▸ hy,
            fun hd => (fn0_function_l K yF).1.2 _ _ _ hy hd ▸ hx⟩
        · exact (first h hw' d).trans ((or_congr (iff_of_false (fun h => hm h.1) (fun h => hm h.1)) Iff.rfl).trans (second h hw' d).symm)
      exact ⟨fun h => ⟨hw',.inr ⟨eq,iff.mpr h⟩⟩,fun h => iff.mp ((h.2.resolve_left (fun e => eq e.1)).2)⟩
  · exact iff_of_false (fun h' => hw' (yF.bound_l h').1) (fun h' => hw' h'.1)


set_option maxHeartbeats 2200000 in
/-- For a child beyond the larger domain, pick the old input digit from
the actual inverse child chart. Every continuation in the two subgames
then has the same evaluation and hence the same value in the given norm. -/
theorem gh_martin_outgoing_child_payoff
    (real : Baire_d J w R) (data : GhMSNestedMap Z w R I e k l D D' Q F π)
    (nw : M.mem n w) (mw : M.mem m w) (mn : M.SuccessorOf m n) (kl : M.MemberSubset k l)
    (uf : Fn0_d n w u) (us : M.MemberSubset u s) (ud : M.mem u D)
    (child : GhMSChild (M:=M) w n m u a v) (outside : ¬ M.mem v D')
    (embed : ∀ p q b c, Rd_entry_d p q π → M.mem b R → M.mem c R →
      GhMSEval (M:=M) w e φ p b → GhMSEval (M:=M) w e τ q c → b=c)
    (funV : M.IsSetFunction J V) :
    ∃ j, M.mem j w ∧ ∀ A B, GhMSActualChildPayoff Z w R e n m s V δ τ a A →
      GhMSActualChildPayoff Z w R e n m s V δ φ j B → A=B := by
  have hw := real.1
  have fn {p} (pr : M.mem p R) := fn0_of_function_l K ((real.2 p).mp pr)
  have uD' : M.mem u D' := by
    obtain ⟨uI,i,ik,ui⟩ := (data.old u).mp ud
    exact (data.new u).mpr ⟨uI,i,kl i ik,ui⟩
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨y,fill,yF⟩ := senv_fill_exists_l J Z (ω:=w) (fn0_function_l K child.1) zw
  have vy : M.MemberSubset v y := by
    intro p pv
    obtain ⟨i,im,b,_,pb⟩ := child.1.1 p pv
    have iy := (fill.2 i b).mpr ⟨hw.transitive K m mw i im,.inl ⟨im,⟨p,pb,pv⟩⟩⟩
    obtain ⟨p',pb',py⟩ := iy
    exact J.unique pb' pb ▸ py
  have ex := cut_at_child Z hw nw mw mn uf child data.newClosed uD' outside (fn0_of_function_l K yF) vy
  obtain ⟨h,_,uh⟩ := data.table.2.1 u ud
  obtain ⟨n',_,m',_,uf',mn',C,C',old,new,shift⟩ := data.rows u h uh
  obtain rfl := uf.domain_eq_l Z.1 uf'
  obtain rfl := mn.eq Z.1 mn'
  obtain ⟨j,jC,ja⟩ := shift.1.2 a (ex.allowed Z (fn0_of_function_l K yF) new)
  have jw := ((old j).mp jC).1
  obtain ⟨pad,padf,ucp,nj⟩ := ds_extend_l J Z hw nw (fn0_function_l K uf) jw
  obtain ⟨c,cf,cp,_⟩ := ds_prefix_l J Z hw padf mw
  have cc : GhMSChild (M:=M) w n m u j c := ⟨fn0_of_function_l K cf,
    ds_prefix_mono_l J (fn0_function_l K uf) cf.1 ucp cp (fun i hi => (mn i).mpr (.inl hi)),
    (cp.2 _ _).mpr ⟨mn.predecessor_mem,nj⟩⟩
  have miss : ¬ M.mem c D := fun cd => ((old j).mp jC).2 ⟨c,cd,cc⟩
  refine ⟨j,jw,?_⟩
  rintro A B ⟨s',s'f,ag,na,af,ar⟩ ⟨s'',s''f,ag',nj',bf,br⟩
  have vs' := extends_child Z mn uf child (extends_base Z uf us ag) na
  have cs'' := extends_child Z mn uf cc (extends_base Z uf us ag') nj'
  apply af.1.1.eq_of_pairMember_iff Z.1 bf.1.1
  intro t b
  by_cases tr : M.mem t R
  · obtain ⟨α,_,tα⟩ := af.2.2 t tr
    obtain ⟨β,_,tβ⟩ := bf.2.2 t tr
    obtain ⟨q,qr,y,yr,pq,qy,yα⟩ := (ar t α tr).mp tα
    obtain ⟨p,pr,x,xr,pp,px,xβ⟩ := (br t β tr).mp tβ
    have vq := extends_paste Z child.1 mw hw vs' pq
    have cp' := extends_paste Z cc.1 mw hw cs'' pp
    have o := cut_at_child Z hw nw mw mn uf cc data.oldClosed ud miss (fn pr) cp'
    have ne := cut_at_child Z hw nw mw mn uf child data.newClosed uD' outside (fn qr) vq
    obtain ⟨d',da,dv⟩ := child.2.2
    have nq : Rd_entry_d n a q := ⟨d',da,vq d' dv⟩
    have ch := change_child Z nw mn uf (fn pr) (fn qr) (fun b bu => cp' b (cc.2.1 b bu))
      (fun b bu => vq b (child.2.1 b bu)) nq pp pq
    have pπ := (data.read p q).mpr ⟨pr,qr,n,m,u,c,j,h,a,v,gh_martin_cut_code.mpr o,uh,ja,ch,gh_martin_cut_code.mpr ne⟩
    obtain rfl := embed p q x y pπ xr yr px qy
    obtain rfl := funV.2 _ _ _ yα xβ
    exact ⟨fun tb => af.1.2 _ _ _ tα tb ▸ tβ,fun tb => bf.1.2 _ _ _ tβ tb ▸ tα⟩
  · exact iff_of_false (fun h => tr (af.input_mem_of_pairMember h)) (fun h => tr (bf.input_mem_of_pairMember h))

#print axioms gh_martin_outgoing_child_payoff

#print axioms gh_martin_fresh_child_payoff
end UltimateL.Intro.RankMarker
