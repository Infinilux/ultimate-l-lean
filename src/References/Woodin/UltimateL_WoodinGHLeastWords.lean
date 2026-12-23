import UltimateL_WoodinGHKleeneBrouwer

/-! # A non-well-ordered family of words determines an infinite branch

All minima, including the induction on the bound of comparison, are
internal to the ZF model. There is no choice of a decreasing sequence. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P A B u v i j R : M.Domain}
    (hw : M.IsOmega ω) (op : M.IsOrdinal P)
    (words : ∀ u, M.mem u B → ∃ n, M.mem n ω ∧ Fn0_d n P u)

set_predicate GhBest / ghBest_m (B i u) in M :=
  ⟪u ∈ B ∧ ∀ v ∈ B, ¬ GhBefore(i,v,u)⟫

include Z op words in
theorem gh_best_agree (oi : M.IsOrdinal i) (a : GhBest B i u) (b : GhBest B i v) :
    GhAgree i u v :=
  (gh_before_cases Z op words a.1 b.1 oi).resolve_right
    (fun h => h.elim (b.2 u a.1) (a.2 v b.1))

include Z hw words in
theorem gh_best_step (below : ∀ u, M.mem u B → ∃ v, M.mem v B ∧ GhBefore ω v u)
    (iw : M.mem i ω) (suc : M.SuccessorOf j i) (best : GhBest B i u) :
    ∃ v, GhBest B j v ∧ ∃ a, Rd_entry_d i a v := by
  have ow := hw.isOrdinal K
  have oi := ow.mem iw
  have transfer {p q} (pBest : GhBest B i p) (qb : M.mem q B) (agree : GhAgree i q p) :
      GhBest B i q := by
    refine ⟨qb,?_⟩
    rintro r rb ⟨k,ki,first,a,ka,lt⟩
    exact pBest.2 r rb ⟨k,ki,fun l lk x =>
      (first l lk x).trans (agree l (oi.transitive k ki l lk) x),a,ka,
      fun x kx => lt x ((agree k ki x).mpr kx)⟩
  obtain ⟨v,vb,k,kw,first,a,ka,lt⟩ := below u best.1
  obtain ⟨n,nw,vf⟩ := words v vb
  have kn := (vf.bound_l ka).1
  have pair : GhAgree i v u ∧ M.mem i n := by
    rcases KP.ordinal_trichotomy_l K oi (ow.mem kw) with rfl | ik | ki
    · exact ⟨first,kn⟩
    · exact ⟨fun l li => first l ((ow.mem kw).transitive i ik l li),
        (ow.mem nw).transitive k kn i ik⟩
    · exact (best.2 v vb ⟨k,ki,first,a,ka,lt⟩).elim
  obtain ⟨c,cp,ic⟩ := vf.2.1 i pair.2
  obtainₛ D,h := ⟪d ∈ P | ∃ r ∈ B, GhBest(B,i,r) ∧ rd_entry0_sat_l(i,d,r)⟫
  obtain ⟨d,dd,min⟩ := KP.mem_minimal_exists_d K
    ⟨c,(h c).mpr ⟨cp,v,vb,transfer best vb pair.1,ic⟩⟩
  obtain ⟨_,r,rb,br,id⟩ := (h d).mp dd
  refine ⟨r,⟨rb,?_⟩,d,id⟩
  rintro s sb ⟨l,lj,equal,b,lb,small⟩
  rcases (suc l).mp lj with li | same
  · exact br.2 s sb ⟨l,li,equal,b,lb,small⟩
  · obtain rfl := Z.1.eq_of_same_members l i same
    obtain ⟨_,_,sf⟩ := words s sb
    exact min b ((h b).mpr ⟨(sf.bound_l lb).2,s,sb,transfer br sb equal,lb⟩) (small d id)

include Z hw op words in
theorem gh_best_branch (ne : ∃ u, M.mem u B)
    (below : ∀ u, M.mem u B → ∃ v, M.mem v B ∧ GhBefore ω v u) :
    ∃ t, Fn0_d ω P t ∧ ∀ i, M.mem i ω → ∃ u, M.mem u B ∧ GhAgree i u t := by
  have all : ∀ i, M.mem i ω → ∃ u, GhBest B i u := by
    apply hw.induction (fun i => ∃ u, GhBest B i u)
    · obtainₛ D,h := ⟪i ∈ ω | ∃ u, GhBest(B,i,u)⟫
      exact ⟨D,h⟩
    · intro i empty
      obtain ⟨u,ub⟩ := ne
      exact ⟨u,ub,fun _ _ h => h.elim fun j a => empty j a.1⟩
    · rintro i iw ⟨u,hu⟩ j suc
      obtain ⟨v,hv,_⟩ := gh_best_step Z hw words below iw suc hu
      exact ⟨v,hv⟩
  have restrict {i j v} (ij : M.MemberSubset i j) (best : GhBest B j v) : GhBest B i v := by
    refine ⟨best.1,?_⟩
    rintro u ub ⟨k,ki,lt⟩
    exact best.2 u ub ⟨k,ij k ki,lt⟩
  obtainₛ (point) t,tf,read := ⟪i ∈ ω ↦ a ∈ P | ∃ j ∈ ω, Formula.satisfies_isSuccessor_iff(j,i) ∧
    ∃ u ∈ B, GhBest(B,j,u) ∧ rd_entry0_sat_l(i,a,u)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
    obtain ⟨u,hu⟩ := all i iw
    obtain ⟨v,hv,a,ia⟩ := gh_best_step Z hw words below iw suc hu
    obtain ⟨_,_,vf⟩ := words v hv.1
    refine ⟨a,(vf.bound_l ia).2,⟨j,jw,suc,v,hv.1,hv,ia⟩,?_⟩
    rintro c ⟨l,_,sl,r,_,hr,ic⟩
    obtain rfl := Z.1.eq_of_same_members j l (fun d => (suc d).trans (sl d).symm)
    have eq := gh_best_agree Z op words ((hw.isOrdinal K).mem jw) hr hv i suc.predecessor_mem c
    exact (fn0_function_l K vf).1.2 i _ _ ia (eq.mp ic)
  have ow := hw.isOrdinal K
  refine ⟨t,fn0_of_function_l K tf,?_⟩
  intro k kw
  obtain ⟨u,hu⟩ := all k kw
  refine ⟨u,hu.1,?_⟩
  intro i ik a
  have iw := ow.transitive k kw i ik
  have sub {j} (suc : M.SuccessorOf j i) : M.MemberSubset j k := by
    intro l lj
    rcases (suc l).mp lj with li | same
    · exact (ow.mem kw).transitive i ik l li
    · exact (Z.1.eq_of_same_members l i same).symm ▸ ik
  constructor
  · intro ia
    obtain ⟨j,suc,jw⟩ := hw.1.2 i iw
    exact (read i a).mpr ⟨iw,j,jw,suc,u,hu.1,restrict (sub suc) hu,ia⟩
  · intro ia
    obtain ⟨_,j,jw,suc,v,_,hv,iv⟩ := (read i a).mp ia
    exact (gh_best_agree Z op words (ow.mem jw) hv (restrict (sub suc) hu) i suc.predecessor_mem a).mp iv

include Z hw op in
theorem gh_kb_wellorder (finite : ∀ u, M.mem u A → ∃ n, M.mem n ω ∧ Fn0_d n P u)
    (kb : GhKB (M := M) ω A R)
    (stop : ∀ t, Fn0_d ω P t → (∀ i, M.mem i ω → ∃ u, M.mem u A ∧ GhAgree i u t) → False) :
    M.IsSetCodedWellOrder J R A := by
  have lin := gh_kb_linear Z hw op finite kb
  refine ⟨lin,?_⟩
  intro D da ne
  apply Classical.byContradiction
  intro none
  obtain ⟨t,tf,h⟩ := gh_best_branch Z hw op (fun u du => finite u (da u du)) ne (by
    intro u du
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨u,du,?_⟩
    intro v dv
    rcases lin.2.2 u (da u du) v (da v dv) with eq | uv | vu
    · exact .inl eq
    · exact .inr uv
    · exact (no ⟨v,dv,((gh_kb_read Z kb).mp vu).2.2⟩).elim)
  exact stop t tf fun i iw => by
    obtain ⟨u,du,eq⟩ := h i iw
    exact ⟨u,da u du,eq⟩

#print axioms gh_best_agree
#print axioms gh_best_step
#print axioms gh_best_branch
#print axioms gh_kb_wellorder
end UltimateL.Intro.RankMarker
