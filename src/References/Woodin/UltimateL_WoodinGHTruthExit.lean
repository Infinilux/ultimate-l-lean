import UltimateL_WoodinGHTruthReach

/-! A truth-guided walk either continues strictly on an old assignment
or stops at the actual existential that needs a new value. We minimize
inside the model over reachable states, including their environments. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w U R D V S E m F k g r u l h v b c a G H : M.Domain}

set_option maxHeartbeats 3500000 in
/-- The new value and the updated assignment witness the body in V.
Every old update fails there, even if the old and new tables differ. -/
set_predicate GhTruthWitness / ghTruthWitness_m (w U V S E F m r u v b) in M using J, Z, Z.1 :=
  ⟪∃ d i j, rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
    v ∈ V ∧ ¬v ∈ U ∧ Senv_update_d(u,i,v,b) ∧ Ssat_d(V,S,E,F,m,j,b) ∧
    ∀ z ∈ U, ∀ t, Senv_update_d(u,i,z,t) → ¬Ssat_d(V,S,E,F,m,j,t)⟫

set_option maxHeartbeats 3600000 in
/-- Both the root and the terminal disagreement refer to the named
evaluators on the named tape. The last state is large-true/small-false. -/
set_predicate GhTruthExit / ghTruthExit_m (w U R D V S E F m k g r u v b) in M using J, Z, Z.1 :=
  ⟪GhTruthReach(w,U,R,D,V,S,E,F,m,k,g,r,u) ∧ GhRowSplit(V,S,E,U,R,D,F,m,r,u) ∧
    GhTruthWitness(w,U,V,S,E,F,m,r,u,v,b)⟫

variable (stable : GhStableSpace Z w U D) (uv : M.MemberSubset U V) (de : M.MemberSubset D E)
  (sm : Smem_d J c U R) (sn : Smem_d J a V S) (pr : Sfm_d J w m F)
  (ev : Seval_d J U R D F m G) (ev' : Seval_d J V S E F m H)

include stable uv de sm sn pr ev ev' in
set_option maxHeartbeats 4200000 in
theorem gh_truth_step (rm : M.mem r m) (ud : M.mem u D)
    (sign : GhRowSplit Z U R D V S E F m r u ∨ GhRowSplit Z V S E U R D F m r u) :
    (∃ l h, GhTruthEdge Z w U R D V S E F m r u l h) ∨
    (GhRowSplit Z V S E U R D F m r u ∧ ∃ v b, GhTruthWitness Z w U V S E F m r u v b) := by
  classical
  have ue := de u ud
  have sub l (lr : M.mem l r) := pr.2.1.1.transitive r rm l lr
  have atomic (eq : Ssat_d J U R D F m r u ↔ Ssat_d J V S E F m r u) : False :=
    sign.elim (fun p => p.2 (eq.mp p.1)) (fun n => n.2 (eq.mpr n.1))
  obtain ⟨d,rd⟩ := (pr.2.1.2.2 r).mp rm
  rcases pr.2.2 r d rd with ⟨i,j,op,_,_⟩|⟨i,j,op,_,_⟩|⟨i,j,op,ir,jr⟩|⟨i,j,op,iw,jr⟩
  · exfalso
    apply atomic
    rw [ssat_op_l J Z pr ev rd 0 op u,ssat_op_l J Z pr ev' rd 0 op u,
      and_iff_right ud,and_iff_right ue]
    have ff := (stable u ud).1
    constructor
    · rintro ⟨x,y,ix,jy,xy⟩
      exact ⟨x,y,ix,jy,(sn.2 x y).mpr ⟨uv x (ff.output_mem_of_pairMember ix),
        uv y (ff.output_mem_of_pairMember jy),((sm.2 x y).mp xy).2.2⟩⟩
    rintro ⟨x,y,ix,jy,xy⟩
    exact ⟨x,y,ix,jy,(sm.2 x y).mpr ⟨ff.output_mem_of_pairMember ix,
      ff.output_mem_of_pairMember jy,((sn.2 x y).mp xy).2.2⟩⟩
  · exfalso
    apply atomic
    rw [ssat_op_l J Z pr ev rd 1 op u,ssat_op_l J Z pr ev' rd 1 op u,
      and_iff_right ud,and_iff_right ue]
    rfl
  · left
    have old := ssat_nor_l J Z pr ev rd op ud
    have new := ssat_nor_l J Z pr ev' rd op ue
    rcases sign with p | n
    · have neither := old.mp p.1
      rcases Classical.byContradiction (fun no => p.2 (new.mpr no)) with hit | hit
      · exact ⟨i,u,rm,ud,sub i ir,ir,ud,d,i,j,rd,.inl ⟨op,ir,jr,.inl rfl,rfl,
          .inl ⟨p,hit,fun yes => neither (.inl yes)⟩⟩⟩
      exact ⟨j,u,rm,ud,sub j jr,jr,ud,d,i,j,rd,.inl ⟨op,ir,jr,.inr rfl,rfl,
        .inl ⟨p,hit,fun yes => neither (.inr yes)⟩⟩⟩
    have neither := new.mp n.1
    rcases Classical.byContradiction (fun no => n.2 (old.mpr no)) with hit | hit
    · exact ⟨i,u,rm,ud,sub i ir,ir,ud,d,i,j,rd,.inl ⟨op,ir,jr,.inl rfl,rfl,
        .inr ⟨n,hit,fun yes => neither (.inl yes)⟩⟩⟩
    exact ⟨j,u,rm,ud,sub j jr,jr,ud,d,i,j,rd,.inl ⟨op,ir,jr,.inr rfl,rfl,
      .inr ⟨n,hit,fun yes => neither (.inr yes)⟩⟩⟩
  have old := ssat_exists_l J Z pr ev rd op ud
  have new := ssat_exists_l J Z pr ev' rd op ue
  rcases sign with p | n
  · obtain ⟨z,h,zu,up,hit⟩ := old.mp p.1
    exact .inl ⟨j,h,rm,ud,sub j jr,jr,(stable u ud).2 i iw z zu h up,d,i,j,rd,
      .inr ⟨op,iw,rfl,⟨z,zu,up⟩,.inl ⟨p,hit,fun yes => p.2 (new.mpr ⟨z,h,uv z zu,up,yes⟩)⟩⟩⟩
  by_cases common : ∃ z h, M.mem z U ∧ Senv_update_d J u i z h ∧ Ssat_d J V S E F m j h
  · obtain ⟨z,h,zu,up,hit⟩ := common
    exact .inl ⟨j,h,rm,ud,sub j jr,jr,(stable u ud).2 i iw z zu h up,d,i,j,rd,
      .inr ⟨op,iw,rfl,⟨z,zu,up⟩,.inr ⟨n,hit,fun yes => n.2 (old.mpr ⟨z,h,zu,up,yes⟩)⟩⟩⟩
  obtain ⟨v,b,vv,up,hit⟩ := new.mp n.1
  exact .inr ⟨n,v,b,d,i,j,rd,op,iw,jr,vv,fun vu => common ⟨v,b,vu,up,hit⟩,up,hit,
    fun z zu t upd yes => common ⟨z,t,zu,upd,yes⟩⟩

include stable uv de sm sn pr ev ev' in
set_option maxHeartbeats 3500000 in
theorem gh_truth_rank_exit (km : M.mem k m) (gd : M.mem g D)
    (root : GhRowSplit Z U R D V S E F m k g) :
    ∃ r u v b, GhTruthExit Z w U R D V S E F m k g r u v b := by
  obtainₛ Q,read := ⟪r ∈ m | ∃ u ∈ D, ghTruthReach_sat_l(w,U,R,D,V,S,E,F,m,k,g,r,u)⟫ using J
  obtain ⟨r,rq,minimal⟩ := KP.mem_minimal_exists_d K
    ⟨k,(read k).mpr ⟨km,g,gd,gh_truth_start Z km gd root⟩⟩
  obtain ⟨rm,u,ud,reach⟩ := (read r).mp rq
  rcases gh_truth_step Z stable uv de sm sn pr ev ev' rm ud reach.2.2.2.2.2.1 with
    ⟨l,h,edge⟩ | ⟨neg,v,b,wit⟩
  · exact (minimal l ((read l).mpr ⟨edge.2.2.1,h,edge.2.2.2.2.1,
      gh_truth_follow Z reach edge⟩) edge.2.2.2.1).elim
  exact ⟨r,u,v,b,reach,neg,wit⟩

end UltimateL.Intro.RankMarker
