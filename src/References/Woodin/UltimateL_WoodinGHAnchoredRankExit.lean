import UltimateL_WoodinGHRankInstructionExit
import UltimateL_WoodinGHRichGrowth

/-! Localize a changed answer to a signed state reachable from the original real’s
actual decoder input. All reachability sets and truth tables are internal to the
ambient model; no external well-foundedness or standardness is assumed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {w U V D E R S a b F n k f G H P N : M.Domain}

theorem gh_nor_edge_read {d} (ρ : Env M d) (c i j : Term d) :
    Formula.satisfies ρ (sop_m (𝒞 := kpair_convention_l) 2 c i j) ↔
    Sop_d J 2 (c.eval ρ) (i.eval ρ) (j.eval ρ) := sop_sat_l J 2 ρ c i j

theorem gh_ex_edge_read {d} (ρ : Env M d) (c i j : Term d) :
    Formula.satisfies ρ (sop_m (𝒞 := kpair_convention_l) 3 c i j) ↔
    Sop_d J 3 (c.eval ρ) (i.eval ρ) (j.eval ρ) := sop_sat_l J 3 ρ c i j

/- NOR reverses the sign; an existential preserves it while updating the
current assignment at its quantified variable with an old-domain value. -/
set_option maxHeartbeats 3000000 in
set_predicate GhSignedSlice / ghSignedSlice_m (w U F P N) in M using J, Z, Z.1 :=
  ⟪∀ r h c i j, rd_entry0_sat_l(r,c,F) →
    (gh_nor_edge_read(c,i,j) → i ∈ r → j ∈ r →
      (rd_entry0_sat_l(r,h,P) → rd_entry0_sat_l(i,h,N) ∧ rd_entry0_sat_l(j,h,N)) ∧
      (rd_entry0_sat_l(r,h,N) → rd_entry0_sat_l(i,h,P) ∧ rd_entry0_sat_l(j,h,P))) ∧
    (gh_ex_edge_read(c,i,j) → i ∈ w → j ∈ r →
      ∀ z ∈ U, ∀ g, senv_update_sat_l(h,i,z,g) →
        (rd_entry0_sat_l(r,h,P) → rd_entry0_sat_l(j,g,P)) ∧
        (rd_entry0_sat_l(r,h,N) → rd_entry0_sat_l(j,g,N)))⟫

/-- A signed exit with a witness new in V at an assignment reached with
the large-true/small-false orientation. -/
def GhSignedExit (w U V S D E F n N : M.Domain) : Prop :=
  ∃ r c i j h t g, M.mem r n ∧ Rd_entry_d r h N ∧
    Rd_entry_d r c F ∧ Sop_d J 3 c i j ∧ M.mem i w ∧ M.mem j r ∧ M.mem h D ∧
    M.mem t V ∧ ¬M.mem t U ∧ Senv_update_d J h i t g ∧ Ssat_d J V S E F n j g ∧
    ∀ z, M.mem z U → ∀ a, Senv_update_d J h i z a → ¬Ssat_d J V S E F n j a

include Z in
set_option maxHeartbeats 3600000 in
theorem gh_signed_rank_exit
    (small : GhStableSpace Z w U D) (uv : M.MemberSubset U V) (de : M.MemberSubset D E)
    (old : Smem_d J a U R) (new : Smem_d J b V S) (pr : Sfm_d J w n F)
    (tab : Seval_d J U R D F n G) (tbl : Seval_d J V S E F n H)
    (mask : GhSignedSlice Z w U F P N) (kn : M.mem k n) (fd : M.mem f D)
    (start : Rd_entry_d k f P) (yes : Ssat_d J U R D F n k f)
    (no : ¬ Ssat_d J V S E F n k f) : GhSignedExit Z w U V S D E F n N := by
  classical
  obtainₛ Q,bad := ⟪r ∈ n | ∃ h ∈ D,
    (rd_entry0_sat_l(r,h,P) ∧ ssat_sat_l(U,R,D,F,n,r,h) ∧ ¬ ssat_sat_l(V,S,E,F,n,r,h)) ∨
    (rd_entry0_sat_l(r,h,N) ∧ ssat_sat_l(V,S,E,F,n,r,h) ∧ ¬ ssat_sat_l(U,R,D,F,n,r,h))⟫ using J
  obtain ⟨r,rq,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(bad k).mpr ⟨kn,f,fd,Or.inl ⟨start,yes,no⟩⟩⟩
  obtain ⟨rn,h,hd,fail⟩ := (bad r).mp rq
  have pos {l u} (lr : M.mem l r) (ud : M.mem u D) (marked : Rd_entry_d l u P)
      (hit : Ssat_d J U R D F n l u) : Ssat_d J V S E F n l u :=
    Classical.byContradiction fun miss => minimal l ((bad l).mpr
      ⟨pr.2.1.1.transitive r rn l lr,u,ud,Or.inl ⟨marked,hit,miss⟩⟩) lr
  have neg {l u} (lr : M.mem l r) (ud : M.mem u D) (marked : Rd_entry_d l u N)
      (hit : Ssat_d J V S E F n l u) : Ssat_d J U R D F n l u :=
    Classical.byContradiction fun miss => minimal l ((bad l).mpr
      ⟨pr.2.1.1.transitive r rn l lr,u,ud,Or.inr ⟨marked,hit,miss⟩⟩) lr
  obtain ⟨c,rc⟩ := (pr.2.1.2.2 r).mp rn
  have atomic (eq : Ssat_d J U R D F n r h ↔ Ssat_d J V S E F n r h) : False := by
    rcases fail with ⟨_,sm,big⟩|⟨_,big,sm⟩
    · exact big (eq.mp sm)
    · exact sm (eq.mpr big)
  rcases pr.2.2 r c rc with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,j,op,iw,jr⟩
  · exfalso
    apply atomic
    rw [ssat_op_l J Z pr tab rc 0 op h,ssat_op_l J Z pr tbl rc 0 op h,
        and_iff_right hd,and_iff_right (de h hd)]
    change (∃ u v, M.PairMember J i u h ∧ M.PairMember J j v h ∧ M.PairMember J u v R) ↔
      ∃ u v, M.PairMember J i u h ∧ M.PairMember J j v h ∧ M.PairMember J u v S
    apply exists_congr
    intro u
    apply exists_congr
    intro v
    apply and_congr_right
    intro ih
    apply and_congr_right
    intro jh
    have hu := (small h hd).1.output_mem_of_pairMember ih
    have hv := (small h hd).1.output_mem_of_pairMember jh
    exact ((old.2 u v).trans (and_iff_right hu)).trans
      ((and_iff_right hv).trans ((and_iff_right (uv v hv)).symm.trans
        ((and_iff_right (uv u hu)).symm.trans (new.2 u v).symm)))
  · exfalso
    apply atomic
    rw [ssat_op_l J Z pr tab rc 1 op h,ssat_op_l J Z pr tbl rc 1 op h,
      and_iff_right hd,and_iff_right (de h hd)]
    rfl
  · exfalso
    have step := (mask r h c i j rc).1 op ir jr
    rcases fail with ⟨m,ys,nv⟩|⟨m,yv,ns⟩
    · have noSmall := (ssat_nor_l J Z pr tab rc op hd).mp ys
      apply nv
      apply (ssat_nor_l J Z pr tbl rc op (de h hd)).mpr
      exact fun alt => noSmall (alt.imp (neg ir hd (step.1 m).1) (neg jr hd (step.1 m).2))
    have noBig := (ssat_nor_l J Z pr tbl rc op (de h hd)).mp yv
    apply ns
    apply (ssat_nor_l J Z pr tab rc op hd).mpr
    exact fun alt => noBig (alt.imp (pos ir hd (step.2 m).1) (pos jr hd (step.2 m).2))
  have step := (mask r h c i j rc).2 op iw jr
  rcases fail with ⟨m,ys,nv⟩|⟨m,yv,ns⟩
  · obtain ⟨z,g,zu,up,bdy⟩ := (ssat_exists_l J Z pr tab rc op hd).mp ys
    exact (nv ((ssat_exists_l J Z pr tbl rc op (de h hd)).mpr
      ⟨z,g,uv z zu,up,pos jr ((small h hd).2 i iw z zu g up) ((step z zu g up).1 m) bdy⟩)).elim
  obtain ⟨t,g,tv,up,hit⟩ := (ssat_exists_l J Z pr tbl rc op (de h hd)).mp yv
  have absent z (zu : M.mem z U) a' (upd : Senv_update_d J h i z a') :
      ¬ Ssat_d J V S E F n j a' := fun v =>
    ns ((ssat_exists_l J Z pr tab rc op hd).mpr
      ⟨z,a',zu,upd,neg jr ((small h hd).2 i iw z zu a' upd) ((step z zu a' upd).2 m) v⟩)
  exact ⟨r,c,i,j,h,t,g,rn,m,rc,op,iw,jr,hd,tv,fun tu => absent t tu g up hit,
    up,hit,absent⟩

/-- Internal reachability from the specified target state: the state lies in
every signed, edge-closed family containing the target. The two predicates
are first-order, including in externally ill-founded models. -/
set_predicate GhPosReach / ghPosReach_m (w U F k f r h) in M using J, Z, Z.1 :=
  ⟪∀ P N, ghSignedSlice_sat_l(w,U,F,P,N) → rd_entry0_sat_l(k,f,P) → rd_entry0_sat_l(r,h,P)⟫
set_predicate GhNegReach / ghNegReach_m (w U F k f r h) in M using J, Z, Z.1 :=
  ⟪∀ P N, ghSignedSlice_sat_l(w,U,F,P,N) → rd_entry0_sat_l(k,f,P) → rd_entry0_sat_l(r,h,N)⟫

set_option maxHeartbeats 3000000 in
theorem gh_least_signed_states (stable : GhStableSpace Z w U D) (pr : Sfm_d J w n F)
    (kn : M.mem k n) (fd : M.mem f D) :
    ∃ P N, GhSignedSlice Z w U F P N ∧ Rd_entry_d k f P ∧
      ∀ r h, Rd_entry_d r h N ↔ M.mem r n ∧ M.mem h D ∧ GhNegReach Z w U F k f r h := by
  obtain ⟨T,prod⟩ := KP.kprod_exists_l (ZF.modelsKP Z) n D
  obtainₛ P,ps := ⟪p ∈ T | ∀ r h, kpair0_sat_l(p,r,h) → ghPosReach_sat_l(w,U,F,k,f,r,h)⟫ using J
  obtainₛ N,ns := ⟪p ∈ T | ∀ r h, kpair0_sat_l(p,r,h) → ghNegReach_sat_l(w,U,F,k,f,r,h)⟫ using J
  have read {A : M.Domain} {r h : M.Domain} {R : M.Domain → M.Domain → Prop}
      (law : ∀ p, M.mem p A ↔ M.mem p T ∧ ∀ i j, KPair_d M p i j → R i j) :
      Rd_entry_d r h A ↔ M.mem r n ∧ M.mem h D ∧ R r h := by
    constructor
    · rintro ⟨u,pair,ua⟩
      obtain ⟨ut,cover⟩ := (law u).mp ua
      obtain ⟨r',rn,h',hd,du⟩ := (prod u).mp ut
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair du
      exact ⟨rn,hd,cover _ _ pair⟩
    rintro ⟨rn,hd,reachable⟩
    obtain ⟨u,pair⟩ := J.total r h
    refine ⟨u,pair,(law u).mpr ⟨(prod u).mpr ⟨r,rn,h,hd,pair⟩,?_⟩⟩
    intro i j du
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair du
    exact reachable
  have p r h := @read P r h _ ps
  have v r h := @read N r h _ ns
  refine ⟨P,N,?_,(p k f).mpr ⟨kn,fd,fun _ _ _ root => root⟩,v⟩
  intro r h c i j rc
  have sub {l} (rn : M.mem r n) (lr : M.mem l r) := pr.2.1.1.transitive r rn l lr
  constructor
  · intro op ir jr
    constructor
    · intro m
      obtain ⟨rn,hd,reach⟩ := (p _ _).mp m
      exact ⟨(v i h).mpr ⟨sub rn ir,hd,fun A B cls root =>
        (((cls r h c i j rc).1 op ir jr).1 (reach A B cls root)).1⟩,
        (v j h).mpr ⟨sub rn jr,hd,fun A B cls root =>
        (((cls r h c i j rc).1 op ir jr).1 (reach A B cls root)).2⟩⟩
    intro m
    obtain ⟨rn,hd,reach⟩ := (v _ _).mp m
    exact ⟨(p i h).mpr ⟨sub rn ir,hd,fun A B cls root =>
      (((cls r h c i j rc).1 op ir jr).2 (reach A B cls root)).1⟩,
      (p j h).mpr ⟨sub rn jr,hd,fun A B cls root =>
      (((cls r h c i j rc).1 op ir jr).2 (reach A B cls root)).2⟩⟩
  intro op iw jr z zu g up
  constructor
  · intro m
    obtain ⟨rn,hd,reach⟩ := (p _ _).mp m
    exact (p j g).mpr ⟨sub rn jr,(stable h hd).2 i iw z zu g up,fun A B cls root =>
      (((cls r h c i j rc).2 op iw jr) z zu g up).1 (reach A B cls root)⟩
  intro m
  obtain ⟨rn,hd,reach⟩ := (v _ _).mp m
  exact (v j g).mpr ⟨sub rn jr,(stable h hd).2 i iw z zu g up,fun A B cls root =>
    (((cls r h c i j rc).2 op iw jr) z zu g up).2 (reach A B cls root)⟩


variable {B C q x y α β : M.Domain}

/-- An exit of the actual compiled ordinal code at the initial assignment for
`x`. The negative-state reachability certificate starts at that exact
assignment: NOR steps reverse the sign, and old existential updates preserve it. -/
def GhAnchoredRankExit (w q x α U V D E : M.Domain) : Prop :=
  ∃ z p t e a s n f g m F k c c' R S G H,
    Oc_pair_d J α z t ∧ Oc_pair_d J t p q ∧ Sc_num_d J w a z ∧ Oc_seq_d J w s p ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem n w ∧ M.IsSetFunctionFromTo J s n U ∧
    Senv_fill_d J w e n s f ∧ Senv_update_d J f e x g ∧ Sformula_d J w a m F k ∧
    Smem_d J c U R ∧ Smem_d J c' V S ∧
    Seval_d J U R D F m G ∧ Seval_d J V S E F m H ∧
    Ssat_d J U R D F m k g ∧ ¬ Ssat_d J V S E F m k g ∧
    ∃ r d i j u v b, M.mem r m ∧ M.mem u D ∧ GhNegReach Z w U F k g r u ∧
      Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem i w ∧ M.mem j r ∧
      M.mem v V ∧ ¬M.mem v U ∧ Senv_update_d J u i v b ∧ Ssat_d J V S E F m j b ∧
      ∀ z, M.mem z U → ∀ b', Senv_update_d J u i z b' → ¬ Ssat_d J V S E F m j b'

set_option maxHeartbeats 3600000 in
theorem gh_anchored_rank_exit_of_subset (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y β V E)
    (uv : M.MemberSubset U V) (ne : y ≠ x) : GhAnchoredRankExit Z w q x α U V D E := by
  obtain rfl := gh_move_height Z first second
  obtain ⟨z,p,t,e,a,s,wb,xb,ub,_,h,k,code,seq,zero,_,ds,lc,_⟩ := gh_move_trace Z tb rb first
  obtain ⟨z',p',t',e',a',s',_,_,_,_,h',k',code',seq',zero',_,es,lc',only⟩ :=
    gh_move_trace Z tc rc second
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z k k'
  obtain rfl := (oc_pair_injective_l J Z h h').2
  obtain rfl := sc_num_injective_l J Z hw code code'
  obtain rfl := oc_seq_injective_l J Z hw seq seq'
  obtain rfl := Z.1.eq_of_same_members e e' fun i => iff_of_false (zero i) (zero' i)
  obtain ⟨c,R,n,f,g,m,F,l,G,X,_,_,nb,fb,gb,_,_,_,_,_,sm,xu,nw,par,fill,up,pr,tab,lx,gx⟩ := lc
  obtain ⟨c',S,_,_,_,m',F',l',H,Y,cc,sc,_,_,_,mc,Fc,lc,Hc,Yc,sm',_,_,_,_,_,
    pr',tbl,ly,_⟩ := lc'
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 pr pr'
  have stable := gh_move_stable Z tb rb wb ub ds
  have de : M.MemberSubset D E := fun f fd => (es.2 f (bc f (tb D ds.1 f fd))).mpr
    (((stable f fd).1).mono_target_l J uv)
  obtain ⟨instr,li⟩ := (pr.2.1.2.1.2.2 l).mp pr.2.2
  have gd := ((seval_row_l J Z pr.2.1 tab li lx g).mp gx).1
  have small := (ssat_value_l J Z tab lx g).mpr gx
  have diff : ¬ (Ssat_d J U R D F m l g ↔ Ssat_d J V S E F m l g) := by
    intro agree
    have pos := (ssat_value_l J Z tbl ly g).mp (agree.mp small)
    have localX : GhFixedLocal Z C w V e a s x E :=
      ⟨c',S,n,f,g,m,F,l,H,Y,cc,sc,bc _ nb,bc _ fb,bc _ gb,mc,Fc,lc,Hc,Yc,
        sm',uv _ xu,nw,par.mono_target_l J uv,fill,up,pr,tbl,ly,pos⟩
    exact ne (only x (bc x xb) localX).symm
  have no : ¬ Ssat_d J V S E F m l g := fun sat => diff ⟨fun _ => sat,fun _ => small⟩
  obtain ⟨P,N,cls,root,read⟩ := gh_least_signed_states Z stable pr.2.1 pr.2.2 gd
  obtain ⟨r,d,i,j,u,v,b,rm,neg,edge,op,iw,jr,ud,vv,vu,upd,yes,absent⟩ :=
    gh_signed_rank_exit Z stable uv de sm sm' pr.2.1 tab tbl cls pr.2.2 gd root small no
  exact ⟨z,p,t,e,a,s,n,f,g,m,F,l,c,c',R,S,G,H,h,k,code,seq,zero,nw,par,fill,up,
    pr,sm,sm',tab,tbl,small,no,r,d,i,j,u,v,b,rm,ud,((read r u).mp neg).2.2,
    edge,op,iw,jr,vv,vu,upd,yes,absent⟩

/-- For nested decoding frames the rank comparison supplies inclusion; the
new semantic witness is outside the entire old carrier, not just its cut. -/
theorem gh_rich_anchored_rank_exit (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y β V E)
    (ne : y ≠ x) :
    GhAnchoredRankExit Z w q x α U V D E ∧
      ∀ t, M.mem t V → ¬ M.mem t U → ¬ M.mem t B := by
  have growth := (gh_rich_change Z hw tb rb tc rc bc first second ne).2
  exact ⟨gh_anchored_rank_exit_of_subset Z hw tb rb tc rc bc first second
    (fun t tu => ((growth.1 t).mp tu).1) ne,
    fun t tv tu tb' => tu ((growth.1 t).mpr ⟨tv,tb'⟩)⟩

#print axioms gh_rich_anchored_rank_exit
#print axioms gh_signed_rank_exit
#print axioms gh_least_signed_states
#print axioms gh_anchored_rank_exit_of_subset
end UltimateL.Intro.RankMarker
