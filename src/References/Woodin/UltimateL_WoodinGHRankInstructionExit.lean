import UltimateL_WoodinGHMoveUnique

/-! A failed comparison of one internal decoding program has an existential
instruction on every dependency-closed slice containing its failed output.
Its body has a new witness in the larger rank, and no old witness even
when the body is evaluated in the larger rank. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
variable {w U V D E R S a b F n k f G H L : M.Domain}

/-- A mask of internal instructions, closed only under actual subformula
dependencies, not under all prior program indices. -/
def GhRankSlice (F L : M.Domain) : Prop :=
  (∀ r c i j, M.mem r L → Rd_entry_d r c F → Sop_d J 2 c i j → M.mem i r → M.mem j r → M.mem i L ∧ M.mem j L) ∧
  ∀ r c i j, M.mem r L → Rd_entry_d r c F → Sop_d J 3 c i j → M.mem j r → M.mem j L

theorem gh_rank_slice_all (pr : Sfm_d J w n F) : GhRankSlice Z F n :=
  ⟨fun r _ i j hr _ _ hi hj => ⟨pr.2.1.1.transitive r hr i hi,pr.2.1.1.transitive r hr j hj⟩,
    fun r _ _ j hr _ _ hj => pr.2.1.1.transitive r hr j hj⟩

def GhRankExit (w U V R S D E F n L : M.Domain) : Prop :=
  ∃ r c i j f t g, M.mem r L ∧ Rd_entry_d r c F ∧ Sop_d J 3 c i j ∧
    M.mem i w ∧ M.mem j r ∧ M.mem j L ∧ M.mem f D ∧
    M.mem t V ∧ ¬ M.mem t U ∧ Senv_update_d J f i t g ∧ Ssat_d J V S E F n j g ∧
    (∀ z, M.mem z U → ∀ h, Senv_update_d J f i z h → ¬ Ssat_d J V S E F n j h) ∧
    ∀ l, M.mem l L → M.mem l r → ∀ h, M.mem h D →
      (Ssat_d J U R D F n l h ↔ Ssat_d J V S E F n l h)

include Z in
set_option maxHeartbeats 2400000 in
theorem gh_rank_exit_of_disagreement
    (small : GhStableSpace Z w U D) (uv : M.MemberSubset U V) (de : M.MemberSubset D E)
    (old : Smem_d J a U R) (new : Smem_d J b V S) (pr : Sfm_d J w n F)
    (tab : Seval_d J U R D F n G) (tbl : Seval_d J V S E F n H)
    (ln : M.MemberSubset L n) (slice : GhRankSlice Z F L) (kl : M.mem k L) (fd : M.mem f D)
    (diff : ¬ (Ssat_d J U R D F n k f ↔ Ssat_d J V S E F n k f)) :
    GhRankExit Z w U V R S D E F n L := by
  classical
  obtainₛ Q,bad := ⟪r ∈ L | ¬ ∀ h ∈ D, ssat_sat_l(U,R,D,F,n,r,h) ↔ ssat_sat_l(V,S,E,F,n,r,h)⟫ using J
  obtain ⟨r,rq,minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(bad k).mpr ⟨kl,fun all => diff (all f fd)⟩⟩
  obtain ⟨rl,fail⟩ := (bad r).mp rq
  have prev l (ll : M.mem l L) (lr : M.mem l r) (h) (hd : M.mem h D) :
      Ssat_d J U R D F n l h ↔ Ssat_d J V S E F n l h :=
    Classical.byContradiction fun no => minimal l ((bad l).mpr ⟨ll,fun all => no (all h hd)⟩) lr
  obtain ⟨c,rc⟩ := (pr.2.1.2.2 r).mp (ln r rl)
  rcases pr.2.2 r c rc with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,j,op,iw,jr⟩
  · exfalso
    apply fail
    intro h hd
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
    apply fail
    intro h hd
    rw [ssat_op_l J Z pr tab rc 1 op h,ssat_op_l J Z pr tbl rc 1 op h,
      and_iff_right hd,and_iff_right (de h hd)]
    rfl
  · exfalso
    apply fail
    intro h hd
    have two := slice.1 r c i j rl rc op ir jr
    rw [ssat_nor_l J Z pr tab rc op hd,ssat_nor_l J Z pr tbl rc op (de h hd),
      prev i two.1 ir h hd,prev j two.2 jr h hd]
  have jl := slice.2 r c i j rl rc op jr
  apply Classical.byContradiction
  intro none
  apply fail
  intro h hd
  rw [ssat_exists_l J Z pr tab rc op hd,ssat_exists_l J Z pr tbl rc op (de h hd)]
  constructor
  · rintro ⟨z,g,zu,up,yes⟩
    exact ⟨z,g,uv z zu,up,(prev j jl jr g ((small h hd).2 i iw z zu g up)).mp yes⟩
  rintro ⟨t,g,tv,up,yes⟩
  apply Classical.byContradiction
  intro no
  have absent z (zu : M.mem z U) h' (upd : Senv_update_d J h i z h') :
      ¬ Ssat_d J V S E F n j h' := fun hit =>
    no ⟨z,h',zu,upd,(prev j jl jr h' ((small h hd).2 i iw z zu h' upd)).mpr hit⟩
  exact none ⟨r,c,i,j,h,t,g,rl,rc,op,iw,jr,jl,hd,tv,fun tu => absent t tu g up yes,
    up,yes,absent,prev⟩



/-! Apply the comparison to the real accepted by the old frame, using the
actual syntax tape and ordinal parameters of the common code. The rank
inclusion premise is the conclusion of the rank comparison for nested
carriers; it is kept explicit here to avoid a dependency on a later rank-comparison module. -/
variable {B C q x y α β : M.Domain}

def GhRankDecoderExit (w q α U V D E : M.Domain) : Prop :=
  ∃ z p t a m F k c c' R S,
    Oc_pair_d J α z t ∧ Oc_pair_d J t p q ∧ Sc_num_d J w a z ∧
    Sformula_d J w a m F k ∧ Smem_d J c U R ∧ Smem_d J c' V S ∧
    ∀ L, M.MemberSubset L m → M.mem k L → GhRankSlice Z F L →
      GhRankExit Z w U V R S D E F m L

set_option maxHeartbeats 3300000 in
theorem gh_rank_decoder_exit_of_subset (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y β V E)
    (uv : M.MemberSubset U V) (ne : y ≠ x) : GhRankDecoderExit Z w q α U V D E := by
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
  refine ⟨z,p,t,a,m,F,l,c,c',R,S,h,k,code,pr,sm,sm',?_⟩
  intro L lm ll slice
  exact gh_rank_exit_of_disagreement Z stable uv de sm sm' pr.2.1 tab tbl lm slice ll gd diff

#print axioms gh_rank_slice_all
#print axioms gh_rank_exit_of_disagreement
#print axioms gh_rank_decoder_exit_of_subset
end UltimateL.Intro.RankMarker
