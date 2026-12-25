import UltimateL_WoodinSTTraceCells

/-! Uniformly select a fresh row at any smaller width, *inside* the
model. A candidate is certified by one downward-closed narrow zone
containing all the selected children. Select the least ordinal address
among candidates, then use the unique initial segment there. No choice
of supporting zone is made. If no candidate exists, retain the original
row up to the prescribed width. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {R δ S T E G N F q κ a h k : M.Domain}

set_predicate GhSTChildFront / ghSTChildFront_m (T G κ a h) in M using Z, Z.1, J :=
  ⟪a ∈ T ∧ Formula.satisfies_isInjectionFromTo_iff(h,κ,T) ∧
    (∃ U, GhNarrow(T,G,κ,U) ∧ ∀ i b, rd_entry0_sat_l(i,b,h) →
      b ∈ U ∧ rd_entry0_sat_l(b,a,G)) ∧
    ∀ i b, rd_entry0_sat_l(i,b,h) → ∀ c ∈ T, rd_entry0_sat_l(c,a,G) →
      (c ∈ b ↔ ∃ j ∈ i, rd_entry0_sat_l(j,c,h))⟫

set_predicate GhSTFront / ghSTFront_m (T G q κ h) in M using Z, Z.1, J :=
  ⟪(∃ a, GhSTChildFront(T,G,κ,a,h) ∧ ∀ b ∈ a, ¬∃ k, GhSTChildFront(T,G,κ,b,k)) ∨
    ((¬∃ a k, GhSTChildFront(T,G,κ,a,k)) ∧ Formula.satisfies_isFunctionFromTo_iff(h,κ,T) ∧
      ∀ i b, rd_entry0_sat_l(i,b,h) → rd_entry0_sat_l(i,b,q))⟫

theorem gh_st_child_front_unique (od : M.IsOrdinal δ) (sub : M.MemberSubset T δ)
    (ok : M.IsOrdinal κ) (p : GhSTChildFront Z T G κ a h) (s : GhSTChildFront Z T G κ a k) :
    h=k := by
  classical
  obtain ⟨_,ih,⟨_,_,eh⟩,lh⟩ := p
  obtain ⟨_,ik,⟨_,_,ek⟩,lk⟩ := s
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ih.1) (fn0_of_function_l K ik.1)
  intro d dk
  refine Classical.byContradiction fun bad => ?_
  obtainₛ X,cut := ⟪i ∈ κ | ¬∃ b, rd_entry0_sat_l(i,b,h) ∧ rd_entry0_sat_l(i,b,k)⟫
  obtain ⟨i,ix,min⟩ := KP.mem_minimal_exists_d K ⟨d,(cut d).mpr ⟨dk,bad⟩⟩
  obtain ⟨ι,no⟩ := (cut i).mp ix
  have before j (ji : M.mem j i) : ∃ c, Rd_entry_d j c h ∧ Rd_entry_d j c k :=
    Classical.byContradiction fun n => min j ((cut j).mpr ⟨ok.transitive i ι j ji,n⟩) ji
  obtain ⟨b,bt,ib⟩ := ih.1.2.2 i ι
  obtain ⟨c,ct,ic⟩ := ik.1.2.2 i ι
  rcases od.compare_eq_l Z.1 (sub _ bt) (sub _ ct) with rfl|bc|cb
  · exact no ⟨b,ib,ic⟩
  · obtain ⟨j,ji,jb⟩ := (lk i c ic b bt (eh i b ib).2).mp bc
    obtain ⟨u,jh,jk⟩ := before j ji
    obtain rfl := ik.1.1.2 j b u jb jk
    exact KP.mem_irrefl_d K i (ih.2 j i b jh ib ▸ ji)
  obtain ⟨j,ji,jc⟩ := (lh i b ib c ct (ek i c ic).2).mp cb
  obtain ⟨u,jh,jk⟩ := before j ji
  obtain rfl := ih.1.1.2 j c u jc jh
  exact KP.mem_irrefl_d K i (ik.2 j i c jk ic ▸ ji)

theorem gh_st_front_unique (od : M.IsOrdinal δ) (row : GhLocalBooleanRow (M:=M) δ S T E N F q)
    (ok : M.IsOrdinal κ) (p : GhSTFront Z T G q κ h) (s : GhSTFront Z T G q κ k) : h=k := by
  rcases p with ⟨a,pa,ma⟩|⟨na,fh,lh⟩ <;> rcases s with ⟨b,pb,mb⟩|⟨nb,fk,lk⟩
  · rcases od.compare_eq_l Z.1 (row.graph.nodes _ pa.1) (row.graph.nodes _ pb.1) with rfl|ab|ba
    · exact gh_st_child_front_unique Z od row.graph.nodes ok pa pb
    · exact (mb a ab ⟨h,pa⟩).elim
    exact (ma b ba ⟨k,pb⟩).elim
  · exact (nb ⟨a,h,pa⟩).elim
  · exact (na ⟨b,k,pb⟩).elim
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fh) (fn0_of_function_l K fk)
  intro i ik
  obtain ⟨b,_,ib⟩ := fh.2.2 i ik
  obtain ⟨c,_,ic⟩ := fk.2.2 i ik
  obtain rfl := row.single i b c (lh i b ib) (lk i c ic)
  exact ⟨b,ib,ic⟩

theorem gh_st_front_exists (od : M.IsOrdinal δ) (row : GhLocalBooleanRow (M:=M) δ S T E N F q)
    (G : M.Domain) (kd : M.MemberSubset κ δ) : ∃ h, GhSTFront Z T G q κ h := by
  classical
  by_cases yes : ∃ a h, GhSTChildFront Z T G κ a h
  · obtainₛ X,cut := ⟪a ∈ δ | ∃ h, GhSTChildFront(T,G,κ,a,h)⟫
    obtain ⟨a,h,p⟩ := yes
    obtain ⟨b,bx,min⟩ := KP.mem_minimal_exists_d K ⟨a,(cut a).mpr ⟨row.graph.nodes a p.1,h,p⟩⟩
    obtain ⟨bd,k,s⟩ := (cut b).mp bx
    exact ⟨k,.inl ⟨b,s,fun c cb e => min c ((cut c).mpr ⟨od.transitive b bd c cb,e⟩) cb⟩⟩
  obtainₛ (point) h,fh,lh := ⟪i ∈ κ ↦ b ∈ T | rd_entry0_sat_l(i,b,q)⟫ using J
  case value =>
    intro i ik
    obtain ⟨b,bt,ib⟩ := row.total i (kd i ik)
    exact ⟨b,bt,ib,fun c => row.single i b c ib⟩
  exact ⟨h,.inr ⟨yes,fh,fun i b ib => ((lh i b).mp ib).2⟩⟩

set_option maxHeartbeats 1900000 in
theorem gh_st_front_sound (od : M.IsOrdinal δ) (row : GhLocalBooleanRow (M:=M) δ S T E N F q)
    (hit : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z T E N F q x i)
    (wf : Wf_rel_d T G)
    (read : ∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x)
    (sem : ∀ x, M.mem x R → ∀ V, Bsem_d J T E N F x V ↔ Bsem_d J T G N F x V)
    (ok : M.IsOrdinal κ) (kd : M.MemberSubset κ δ) (p : GhSTFront Z T G q κ h) :
    M.IsSetFunctionFromTo J h κ T ∧
    (∃ U, GhNarrow Z T G κ U ∧ ∀ i b, Rd_entry_d i b h → M.mem b U) ∧
    ∀ i, M.mem i κ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z T G N F h x i := by
  rcases p with ⟨a,⟨_,ix,⟨U,nu,edges⟩,initial⟩,_⟩|⟨no,fh,lh⟩
  · refine ⟨ix.1,⟨U,nu,fun i b ib => (edges i b ib).1⟩,?_⟩
    intro i ik
    obtain ⟨b,_,ib⟩ := ix.1.2.2 _ ik
    obtain ⟨_,x,xr,_,_,V,ev,bv,first⟩ := (read b a).mp (edges i b ib).2
    have gv := (sem _ xr V).mp ev
    refine ⟨x,xr,⟨V,gv,b,bv,ib⟩,?_⟩
    intro j ji jy
    obtain ⟨c,ct,jc⟩ := ix.1.2.2 _ (ok.transitive i ik j ji)
    have ca := (edges _ c jc).2
    have cb := (initial _ b ib c ct ca).mpr ⟨_,ji,jc⟩
    obtain ⟨_,_,_,_,ce,_⟩ := (read c a).mp ca
    exact first c cb ct ce ((gh_infinitary_row_hit Z wf ix.1 jc gv).mp jy)
  have narrow : GhNarrow Z T G κ T := by
    refine ⟨fun _ => id,?_⟩
    intro a at' b bt ba
    obtain ⟨U,nu,cut⟩ := gh_infinitary_cut Z od row.graph.nodes wf ok at'
    rcases cut with au|⟨c,l,ct,ix,edges,initial⟩
    · exact ⟨bt,(nu.2 a au b bt ba).2⟩
    exact (no ⟨c,l,ct,ix,⟨U,nu,edges⟩,initial⟩).elim
  refine ⟨fh,⟨T,narrow,fun _ _ ib => fh.output_mem_of_pairMember ib⟩,?_⟩
  intro i ik
  obtain ⟨x,xr,⟨V,ev,b,bv,ib⟩,first⟩ := hit _ (kd _ ik)
  obtain ⟨c,_,ic⟩ := fh.2.2 i ik
  obtain rfl := row.single i b c ib (lh i c ic)
  refine ⟨x,xr,⟨V,(sem x xr V).mp ev,b,bv,ic⟩,?_⟩
  rintro j ji ⟨W,gw,d,dw,jd⟩
  exact first j ji ⟨W,(sem x xr W).mpr gw,d,dw,lh j d jd⟩

#print axioms gh_st_front_unique
#print axioms gh_st_front_exists
#print axioms gh_st_front_sound
end UltimateL.Intro.RankMarker
