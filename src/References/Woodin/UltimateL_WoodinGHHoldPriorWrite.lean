import UltimateL_WoodinGHHoldTable

/-! A moved value cannot have come from the original parameter tape. Every
such value in a reachable assignment has an actual earlier existential write
to its coordinate. Both parts of the path are signed-slice reachable inside
the model, without induction on externally nonstandard program indices. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w V E F m k g r u n z B q x α X A : M.Domain}

private def ghWriteReach (p : Bool) (w V F k g r u : M.Domain) : Prop :=
  if p then GhPosReach Z w V F k g r u else GhNegReach Z w V F k g r u

private theorem gh_write_root : ghWriteReach Z true w V F k g k g :=
  fun _ _ _ start => start

private theorem gh_write_nor {d i j : M.Domain} (p : Bool) (h : ghWriteReach Z p w V F k g r u)
    (rd : Rd_entry_d r d F) (op : Sop_d J 2 d i j) (ir : M.mem i r) (jr : M.mem j r) :
    ghWriteReach Z (!p) w V F k g i u ∧ ghWriteReach Z (!p) w V F k g j u := by
  cases p with
  | false =>
    exact ⟨fun P N cls root => (((cls r u d i j rd).1 op ir jr).2 (h P N cls root)).1,
      fun P N cls root => (((cls r u d i j rd).1 op ir jr).2 (h P N cls root)).2⟩
  | true =>
    exact ⟨fun P N cls root => (((cls r u d i j rd).1 op ir jr).1 (h P N cls root)).1,
      fun P N cls root => (((cls r u d i j rd).1 op ir jr).1 (h P N cls root)).2⟩

private theorem gh_write_ex {d i j a b : M.Domain} (p : Bool) (h : ghWriteReach Z p w V F k g r u)
    (rd : Rd_entry_d r d F) (op : Sop_d J 3 d i j) (iw : M.mem i w) (jr : M.mem j r)
    (av : M.mem a V) (upd : Senv_update_d J u i a b) : ghWriteReach Z p w V F k g j b := by
  cases p with
  | false => exact fun P N cls root => (((cls r u d i j rd).2 op iw jr) a av b upd).2 (h P N cls root)
  | true => exact fun P N cls root => (((cls r u d i j rd).2 op iw jr) a av b upd).1 (h P N cls root)

set_option maxHeartbeats 3200000 in
set_predicate GhHoldWriteStep / ghHoldWriteStep_m (w V E F m k n z r s a c l b) in M using Z, Z.1, J :=
  ⟪r ∈ s ∧ s ∈ m ∧ a ∈ E ∧ (s ∈ k ∨ GhEqual(s,k)) ∧ rd_entry0_sat_l(s,c,F) ∧
    gh_ex_edge_read(c,n,l) ∧ l ∈ s ∧ n ∈ w ∧ z ∈ V ∧ Senv_update_d(a,n,z,b)⟫

set_option maxHeartbeats 4200000 in
set_predicate GhHoldPositiveWrite / ghHoldPositiveWrite_m (w V E F m k g n z r u) in M using Z, Z.1, J :=
  ⟪∃ s a c l b, GhHoldWriteStep(w,V,E,F,m,k,n,z,r,s,a,c,l,b) ∧
    ((ghPosReach_sat_l(w,V,F,k,g,s,a) ∧ ghPosReach_sat_l(w,V,F,l,b,r,u)) ∨
     (ghNegReach_sat_l(w,V,F,k,g,s,a) ∧ ghNegReach_sat_l(w,V,F,l,b,r,u)))⟫

set_option maxHeartbeats 4200000 in
set_predicate GhHoldPriorWrite / ghHoldPriorWrite_m (w V E F m k g n z r u) in M using Z, Z.1, J :=
  ⟪∃ s a c l b, GhHoldWriteStep(w,V,E,F,m,k,n,z,r,s,a,c,l,b) ∧
    ((ghPosReach_sat_l(w,V,F,k,g,s,a) ∧ ghNegReach_sat_l(w,V,F,l,b,r,u)) ∨
     (ghNegReach_sat_l(w,V,F,k,g,s,a) ∧ ghPosReach_sat_l(w,V,F,l,b,r,u)))⟫

private def GhWriteCert (p : Bool) (w V E F m k g n z r u : M.Domain) : Prop :=
  ∃ s a c l b, GhHoldWriteStep Z w V E F m k n z r s a c l b ∧ ∃ head : Bool,
    ghWriteReach Z head w V F k g s a ∧ ghWriteReach Z (p == head) w V F l b r u

private theorem gh_write_pos_view : GhHoldPositiveWrite Z w V E F m k g n z r u ↔
    GhWriteCert Z true w V E F m k g n z r u := by
  constructor
  · rintro ⟨s,a,c,l,b,edge,alt⟩
    rcases alt with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨s,a,c,l,b,edge,true,p,q⟩
    exact ⟨s,a,c,l,b,edge,false,p,q⟩
  rintro ⟨s,a,c,l,b,edge,head,p,q⟩
  cases head with
  | false => exact ⟨s,a,c,l,b,edge,.inr ⟨p,q⟩⟩
  | true => exact ⟨s,a,c,l,b,edge,.inl ⟨p,q⟩⟩

private theorem gh_write_neg_view : GhHoldPriorWrite Z w V E F m k g n z r u ↔
    GhWriteCert Z false w V E F m k g n z r u := by
  constructor
  · rintro ⟨s,a,c,l,b,edge,alt⟩
    rcases alt with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨s,a,c,l,b,edge,true,p,q⟩
    exact ⟨s,a,c,l,b,edge,false,p,q⟩
  rintro ⟨s,a,c,l,b,edge,head,p,q⟩
  cases head with
  | false => exact ⟨s,a,c,l,b,edge,.inr ⟨p,q⟩⟩
  | true => exact ⟨s,a,c,l,b,edge,.inl ⟨p,q⟩⟩

set_option maxHeartbeats 9200000 in
theorem gh_hold_reach_write (stable : GhStableSpace Z w V E) (pr : Sfm_d J w m F)
    (km : M.mem k m) (ge : M.mem g E) (start : ¬ Rd_entry_d n z g)
    (reach : GhNegReach Z w V F k g r u) (hit : Rd_entry_d n z u) :
    GhHoldPriorWrite Z w V E F m k g n z r u := by
  obtainₛ H,cup := ⟪m ∪ E⟫
  obtainₛ P,_relP,readP := ⟪j,h ∈ H | j ∈ m ∧ h ∈ E ∧ (j ∈ k ∨ GhEqual(j,k)) ∧
    ghPosReach_sat_l(w,V,F,k,g,j,h) ∧ (rd_entry0_sat_l(n,z,h) → GhHoldPositiveWrite(w,V,E,F,m,k,g,n,z,j,h))⟫ using J
  obtainₛ N,_relN,readN := ⟪j,h ∈ H | j ∈ m ∧ h ∈ E ∧ (j ∈ k ∨ GhEqual(j,k)) ∧
    ghNegReach_sat_l(w,V,F,k,g,j,h) ∧ (rd_entry0_sat_l(n,z,h) → GhHoldPriorWrite(w,V,E,F,m,k,g,n,z,j,h))⟫ using J
  let mask (p : Bool) := if p then P else N
  have row (p : Bool) j a : Rd_entry_d j a (mask p) ↔ M.mem j m ∧ M.mem a E ∧ (M.mem j k ∨ j = k) ∧
      ghWriteReach Z p w V F k g j a ∧ (Rd_entry_d n z a → GhWriteCert Z p w V E F m k g n z j a) := by
    cases p with
    | true =>
      constructor
      · intro hit
        obtain ⟨_,_,jm,ae,jk,walk,prev⟩ := (readP j a).mp hit
        exact ⟨jm,ae,jk,walk,fun nz => (gh_write_pos_view Z).mp (prev nz)⟩
      rintro ⟨jm,ae,jk,walk,prev⟩
      exact (readP j a).mpr ⟨(cup j).mpr (.inl jm),(cup a).mpr (.inr ae),jm,ae,jk,walk,
        fun nz => (gh_write_pos_view Z).mpr (prev nz)⟩
    | false =>
      constructor
      · intro hit
        obtain ⟨_,_,jm,ae,jk,walk,prev⟩ := (readN j a).mp hit
        exact ⟨jm,ae,jk,walk,fun nz => (gh_write_neg_view Z).mp (prev nz)⟩
      rintro ⟨jm,ae,jk,walk,prev⟩
      exact (readN j a).mpr ⟨(cup j).mpr (.inl jm),(cup a).mpr (.inr ae),jm,ae,jk,walk,
        fun nz => (gh_write_neg_view Z).mpr (prev nz)⟩
  have base := (row true k g).mpr ⟨km,ge,.inr rfl,gh_write_root Z,fun h => (start h).elim⟩
  have bound {j l : M.Domain} (jk : M.mem j k ∨ j = k) (lj : M.mem l j) : M.mem l k ∨ l = k :=
    .inl (jk.elim (fun lt => (pr.2.1.1.mem km).transitive j lt l lj) (fun e => e ▸ lj))
  have propagate (p q : Bool) {j a l b : M.Domain} (lj : M.mem l j)
      (step : ∀ head root init, ghWriteReach Z (p == head) w V F root init j a →
        ghWriteReach Z (q == head) w V F root init l b)
      (old : GhWriteCert Z p w V E F m k g n z j a) : GhWriteCert Z q w V E F m k g n z l b := by
    obtain ⟨s,v,c,d,b',edge,head,first,last⟩ := old
    exact ⟨s,v,c,d,b',⟨(pr.2.1.1.mem edge.2.1).transitive j edge.1 l lj,edge.2⟩,head,first,
      step head d b' last⟩
  have cls : GhSignedSlice Z w V F P N := by
    intro j a c i l rd
    constructor
    · intro op ij lj
      have nor (p : Bool) (ja : Rd_entry_d j a (mask p)) :
          Rd_entry_d i a (mask (!p)) ∧ Rd_entry_d l a (mask (!p)) := by
        obtain ⟨jm,ae,jk,walk,prev⟩ := (row p j a).mp ja
        have go := gh_write_nor Z p walk rd op ij lj
        have dir (head root init) (wc : ghWriteReach Z (p == head) w V F root init j a) :
            ghWriteReach Z ((!p) == head) w V F root init i a ∧ ghWriteReach Z ((!p) == head) w V F root init l a := by
          have h := gh_write_nor Z (p == head) wc rd op ij lj
          cases p <;> cases head <;> exact h
        exact ⟨(row (!p) i a).mpr ⟨pr.2.1.1.transitive j jm i ij,ae,bound jk ij,go.1,
            fun e => propagate p (!p) ij (fun hd ro it wc => (dir hd ro it wc).1) (prev e)⟩,
          (row (!p) l a).mpr ⟨pr.2.1.1.transitive j jm l lj,ae,bound jk lj,go.2,
            fun e => propagate p (!p) lj (fun hd ro it wc => (dir hd ro it wc).2) (prev e)⟩⟩
      exact ⟨nor true,nor false⟩
    intro op iw lj v vv b upd
    have ex (p : Bool) (ja : Rd_entry_d j a (mask p)) : Rd_entry_d l b (mask p) := by
      obtain ⟨jm,ae,jk,walk,prev⟩ := (row p j a).mp ja
      have step (sgn : Bool) root init (h : ghWriteReach Z sgn w V F root init j a) :=
        gh_write_ex Z sgn h rd op iw lj vv upd
      refine (row p l b).mpr ⟨pr.2.1.1.transitive j jm l lj,(stable a ae).2 i iw v vv b upd,
        bound jk lj,step p k g walk,?_⟩
      intro nb
      rcases (upd.2 n z).mp nb with ⟨rfl,rfl⟩|⟨_,na⟩
      · refine ⟨j,a,c,l,b,⟨lj,jm,ae,jk,rd,op,lj,iw,vv,upd⟩,p,walk,?_⟩
        cases p <;> exact gh_write_root Z
      exact propagate p p lj (fun head root init => step (p == head) root init) (prev na)
    exact ⟨ex true,ex false⟩
  exact (gh_write_neg_view Z).mpr (((row false r u).mp (reach P N cls base)).2.2.2.2 hit)

/- This is the actual decoder's root in the *old* fixed base, even when
its tape is read in another carrier at the same ordinal code. -/
set_option maxHeartbeats 3000000 in
theorem gh_hold_tape_start {U : M.Domain} (hw : M.IsOmega w) (tb : M.TransitiveSet B)
    (rb : Rd_closed_d B) (base : GhCutFrame Z B w q x α X A)
    (tape : GhExitTape Z w q x α U m F k g) : M.mem g B ∧ M.mem g A ∧ M.mem k m := by
  obtain ⟨z,p,t,e,a,s,o,f,pt,pq,sc,sq,ez,_,par,fill,up,program⟩ := tape
  obtain ⟨z',p',t',e',a',s',_,_,_,_,pt',pq',sc',sq',ez',_,_,loc,_⟩ := gh_move_trace Z tb rb base
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pq pq'
  obtain rfl := (oc_pair_injective_l J Z pt pt').2
  obtain rfl := sc_num_injective_l J Z hw sc sc'
  obtain rfl := oc_seq_injective_l J Z hw sq sq'
  obtain rfl := Z.1.eq_of_same_members e e' (fun i => iff_of_false (ez i) (ez' i))
  obtain ⟨c,S,o',f',g',m',F',k',H,Y,_,_,_,_,gb,_,_,_,_,_,_,_,_,par',fill',up',pr,tab,ky,gy⟩ := loc
  obtain rfl := Z.1.eq_of_same_members o o' (fun i => (par.2.1 i).trans (par'.2.1 i).symm)
  obtain rfl := senv_fill_unique_l J Z.1 fill fill'
  obtain rfl := senv_update_unique_l J Z.1 up up'
  obtain ⟨d,rd⟩ := (pr.2.1.2.1.2.2 k').mp pr.2.2
  exact ⟨gb,((seval_row_l J Z pr.2.1 tab rd ky _).mp gy).1,program.2.2⟩

set_option maxHeartbeats 3400000 in
theorem gh_hold_unfixed_origin {C : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (base : GhCutFrame Z B w q x α X A)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (first : GhCutFrame Z C w q x α V E)
    (tape : GhExitTape Z w q x α V m F k g) (reach : GhNegReach Z w V F k g r u)
    (hit : Rd_entry_d n z u) (outside : ¬ M.mem z B) :
    GhHoldPriorWrite Z w V E F m k g n z r u := by
  obtain ⟨gb,_,_⟩ := gh_hold_tape_start Z hw tb rb base tape
  obtain ⟨_,ge,km⟩ := gh_hold_tape_start Z hw tc rc first tape
  obtain ⟨c,S,H,table⟩ := gh_hold_table Z hw tc rc first tape
  obtain ⟨wc,vc,space,pr,_,_⟩ := gh_hold_contents Z table
  exact gh_hold_reach_write Z (gh_move_stable Z tc rc wc vc space) pr km ge
    (fun h => outside (rd_entry_transitive_l tb gb h).2) reach hit

/- With no intervening existential writer, the full original assignment
itself survives, not just its values at selected coordinates. -/
set_option maxHeartbeats 3200000 in
theorem gh_hold_start_of_unwritten (stable : GhStableSpace Z w V E) (pr : Sfm_d J w m F)
    (km : M.mem k m) (ge : M.mem g E) (ue : M.mem u E) (reach : GhNegReach Z w V F k g r u)
    (plain : ∀ s c n l, M.mem s m → M.mem r s → (M.mem s k ∨ s = k) →
      Rd_entry_d s c F → Sop_d J 3 c n l → False) : u = g := by
  classical
  have fu := (stable u ue).1
  have fg := (stable g ge).1
  have toRoot {n z} (nz : Rd_entry_d n z u) : Rd_entry_d n z g := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨s,a,c,l,b,⟨rs,sm,_,sk,sc,op,_⟩,_⟩ :=
      gh_hold_reach_write Z stable pr km ge miss reach nz
    exact plain s c n l sm rs sk sc op
  apply fu.1.1.eq_of_pairMember_iff Z.1 fg.1.1
  intro n z
  refine ⟨toRoot,?_⟩
  intro nz
  obtain ⟨t,_,nt⟩ := fu.2.2 n (fg.input_mem_of_pairMember nz)
  exact (fg.1.2 n t z (toRoot nt) nz) ▸ nt

/- Directly verify literal fixation by the original uncollapse in this
syntactic case. The caller supplies neither a fixed assignment nor an image. -/
set_option maxHeartbeats 3600000 in
theorem gh_hold_fixed_before_first_write {C T e : M.Domain} (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (base : GhCutFrame Z B w q x α X A)
    (orig : GhHullMap Z w T B C e) (rc : Rd_closed_d C) (first : GhCutFrame Z C w q x α V E)
    (tape : GhExitTape Z w q x α V m F k g) (ue : M.mem u E) (reach : GhNegReach Z w V F k g r u)
    (plain : ∀ s c n l, M.mem s m → M.mem r s → (M.mem s k ∨ s = k) →
      Rd_entry_d s c F → Sop_d J 3 c n l → False) : u = g ∧ M.mem u B ∧ Rd_entry_d u u e := by
  obtain ⟨gb,_,_⟩ := gh_hold_tape_start Z hw tb rb base tape
  obtain ⟨_,ge,km⟩ := gh_hold_tape_start Z hw orig.1 rc first tape
  obtain ⟨c,S,H,table⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨wc,vc,space,pr,_,_⟩ := gh_hold_contents Z table
  have eq := gh_hold_start_of_unwritten Z (gh_move_stable Z orig.1 rc wc vc space)
    pr km ge ue reach plain
  have ub : M.mem u B := eq.symm ▸ gb
  exact ⟨eq,ub,orig.2.2.2.1 u ub⟩

#print axioms gh_hold_start_of_unwritten
#print axioms gh_hold_fixed_before_first_write

#print axioms gh_hold_tape_start
#print axioms gh_hold_reach_write
#print axioms gh_hold_unfixed_origin
end UltimateL.Intro.RankMarker
