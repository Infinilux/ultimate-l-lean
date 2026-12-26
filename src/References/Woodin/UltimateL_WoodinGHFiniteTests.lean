import UltimateL_WoodinGHThinRows

/-! Joint tests are supported on the tree of words meeting every
earlier test. Induction is internal to the model, including for
nonstandard finite lengths. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q H N C A B : M.Domain}
  (hw : M.IsOmega ω) (nf : Fn0_d ω C N)
  (rows : ∀ n U, Rd_entry_d n U N →
    ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U)
  (coh : Td_coherent_tower_d P N) (af : Fn0_d ω B A)
  (large : ∀ n E, Rd_entry_d n E A → ∃ U, Rd_entry_d n U N ∧ M.mem E U)

set_predicate GhWordMeets / ghWordMeets_m (P A v) in M :=
  ⟪∀ i r E, Fn0_d(i,P,r) → r ⊆ v → rd_entry0_sat_l(i,E,A) → r ∈ E⟫

include Z in
theorem gh_word_cut {i n r v t : M.Domain} (rf : Fn0_d i P r) (vf : Fn0_d n P v)
    (tf : M.IsSetFunction J t) (rt : M.MemberSubset r t) (vt : M.MemberSubset v t)
    (sub : M.MemberSubset i n) : M.MemberSubset r v := by
  have cut := (ds_restrict_iff_l J (fn0_function_l K vf) tf).mpr vt
  intro d dr
  obtain ⟨j,ji,y,_,dy⟩ := rf.1 d dr
  obtain ⟨e,ey,ev⟩ := (cut.2 j y).mpr ⟨sub j ji,d,dy,rt d dr⟩
  exact kpair_unique_l M Z.1 ey dy ▸ ev

include Z hw rows coh af large in
set_option maxHeartbeats 600000 in
theorem gh_finite_tests :
    ∀ n, M.mem n ω → ∃ U D, Rd_entry_d n U N ∧ M.mem D U ∧
      ∀ v, M.mem v D → Fn0_d n P v ∧ GhWordMeets (M := M) P A v := by
  have top n (nw : M.mem n ω) :
      ∃ U E, Rd_entry_d n U N ∧ Rd_entry_d n E A ∧ M.mem E U ∧
        ∀ v, M.mem v E → Fn0_d n P v := by
    obtain ⟨E,_,ne⟩ := af.2.1 n nw
    obtain ⟨U,nu,eu⟩ := large n E ne
    obtain ⟨X,xs,u⟩ := rows n U nu
    exact ⟨U,E,nu,ne,eu,fun v ve => (xs v).mp (u.1 E eu v ve)⟩
  have eq {n i r v E D} (ne : Rd_entry_d n E A) (de : Rd_entry_d i D A)
      (rf : Fn0_d i P r) (vf : Fn0_d n P v) (rv : M.MemberSubset r v)
      (ve : M.mem v E) (ni : M.MemberSubset n i) : M.mem r D := by
    have sub := gh_word_cut Z vf rf (fn0_function_l K vf).1 (fun _ h => h) rv ni
    obtain rfl := Z.1.eq_of_same_members r v fun d => ⟨rv d,sub d⟩
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K vf).2.1 (fn0_function_l K rf).2.1
    exact (fn0_function_l K af).1.2 _ _ _ ne de ▸ ve
  apply hw.induction (fun n => ∃ U D, Rd_entry_d n U N ∧ M.mem D U ∧
      ∀ v, M.mem v D → Fn0_d n P v ∧ GhWordMeets (M := M) P A v)
  · obtainₛ L,h := ⟪n ∈ ω | ∃ U D, rd_entry0_sat_l(n,U,N) ∧ D ∈ U ∧
      ∀ v ∈ D, Fn0_d(n,P,v) ∧ GhWordMeets(P,A,v)⟫
    exact ⟨L,h⟩
  · intro n empty
    obtain ⟨U,E,nu,ne,eu,fn⟩ := top n (hw.1.1.elim fun o h => by
      exact (Z.1.eq_of_same_members o n fun d => ⟨fun a => (h.1 d a).elim,
        fun a => (empty d a).elim⟩) ▸ h.2)
    exact ⟨U,E,nu,eu,fun v ve => ⟨fn v ve,fun _ _ _ rf rv de =>
      eq ne de rf (fn v ve) rv ve (fun d a => (empty d a).elim)⟩⟩
  · rintro n nw ⟨U,D,nu,du,h⟩ m suc
    obtain ⟨m',suc',mw⟩ := hw.1.2 n nw
    obtain rfl := Z.1.eq_of_same_members m m' fun d => (suc d).trans (suc' d).symm
    obtain ⟨V,E,mv,me,ev,fn⟩ := top m mw
    obtain ⟨X,Y,xs,ys,pull⟩ := coh n m U V nu mv (fun j jn => (suc j).mpr (.inl jn))
    obtain ⟨S,law,hit⟩ := pull D (fun v vd => (xs v).mpr (h v vd).1)
    obtain ⟨_,_,filt⟩ := rows m V mv
    obtain ⟨L,lv,ls,le⟩ := filt.2.2.2 S E (hit.mp du) ev
    refine ⟨V,L,mv,lv,fun v vl => ⟨fn v (le v vl),?_⟩⟩
    intro i r F rf rv dep
    obtain ⟨_,u,ud,uv⟩ := (law v).mp (ls v vl)
    by_cases ni : M.mem n i
    · apply eq me dep rf (fn v (le v vl)) rv (le v vl)
      intro j jm
      rcases (suc j).mp jm with jn | same
      · exact ((hw.isOrdinal K).mem (af.bound_l dep).1).transitive n ni j jn
      · exact (Z.1.eq_of_same_members j n same).symm ▸ ni
    · apply (h u ud).2 i r F rf _ dep
      refine gh_word_cut Z rf (h u ud).1 (fn0_function_l K (fn v (le v vl))).1 rv uv ?_
      intro j ji
      obtain ⟨a,_,ja⟩ := rf.2.1 j ji
      obtain ⟨d,da,dr⟩ := ja
      rcases (suc j).mp ((fn v (le v vl)).bound_l ⟨d,da,rv d dr⟩).1 with jn | same
      · exact jn
      · exact (ni ((Z.1.eq_of_same_members j n same) ▸ ji)).elim


def GhJointThread (ω P N : M.Domain) : Prop :=
  ∀ C A, Fn0_d ω C A →
    (∀ n E, Rd_entry_d n E A → ∃ U, Rd_entry_d n U N ∧ M.mem E U) →
    ∃ b, Fn0_d ω P b ∧ ∀ n E, Rd_entry_d n E A →
      ∃ r, M.mem r E ∧ Fn0_d n P r ∧ M.MemberSubset r b

set_predicate GhTestNode / ghTestNode_m (ω P Q A q) in M :=
  ⟪∀ i s v r E, Fn0_d(i,ω,s) → Fn0_d(i,P,v) → Fn0_d(i,Q,r) → r ⊆ q →
    Td_zip_d(s,v,r) → rd_entry0_sat_l(i,E,A) → v ∈ E⟫

include hw nf rows coh in
set_option maxHeartbeats 700000 in
theorem gh_failed_tree {x F : M.Domain} (pair : M.IsCartesianProduct J Q ω P)
    (space : Fseq_space_d J ω Q H) (xf : Fn0_d ω ω x)
    (read : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F n U)
    (bad : ¬ GhJointThread (M := M) ω P N) :
    ∃ T, Tree_d H T ∧ GhAlong (M := M) ω P Q T F x ∧ ¬ Tp_projection_d J ω ω Q H T x := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro Y E ef big
  obtainₛ T,h := ⟪q ∈ H | GhTestNode(ω,P,Q,E,q)⟫
  have tree : Tree_d H T := by
    refine ⟨fun q qt => ((h q).mp qt).1,?_⟩
    intro q qt r rh rq
    exact (h r).mpr ⟨rh,fun i s v t D sf vf tf tr =>
      ((h q).mp qt).2 i s v t D sf vf tf (fun a ha => rq a (tr a ha))⟩
  have along : GhAlong (M := M) ω P Q T F x := by
    intro n s U nw sf sx su
    obtain ⟨V,D,nv,dv,meet⟩ := gh_finite_tests Z hw rows coh ef big n nw
    obtain rfl := (fn0_function_l K nf).1.2 n U V ((read n U).mpr ⟨nw,s,sf,sx,su⟩) nv
    refine ⟨D,dv,?_⟩
    intro v vd
    obtain ⟨vf,hit⟩ := meet v vd
    obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair sf vf
    refine ⟨vf,q,(h q).mpr ⟨(space q).mpr ⟨n,nw,fn0_function_l K qf⟩,?_⟩,qf,zip⟩
    intro i u t r L uf tf rf rq z
    exact hit i t L tf (((Td_zip_d.subset_l Z uf tf rf z zip).mp rq).2)
  have pos : Tp_projection_d J ω ω Q H T x :=
    Classical.byContradiction fun neg => no ⟨T,tree,along,neg⟩
  obtain ⟨b,q,bf,qf,zip,br⟩ := (tp_zip_branch_l Z pair xf).mp pos
  refine ⟨b,bf,?_⟩
  intro n D nd
  have nw := (ef.bound_l nd).1
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
  obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
  obtain ⟨r,rf,rc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K qf) nw
  have rt := br r ((space r).mpr ⟨n,nw,rf⟩)
    ((ds_restrict_iff_l J rf (fn0_function_l K qf).1).mp rc)
  exact ⟨v,((h r).mp rt).2 n s v r D (fn0_of_function_l K sf) (fn0_of_function_l K vf)
    (fn0_of_function_l K rf) (fun _ d => d) (zip.restrict_l Z sc vc rc) nd,
    fn0_of_function_l K vf,(ds_restrict_iff_l J vf (fn0_function_l K bf).1).mp vc⟩

#print axioms gh_word_cut
#print axioms gh_finite_tests
#print axioms gh_failed_tree
end UltimateL.Intro.RankMarker
