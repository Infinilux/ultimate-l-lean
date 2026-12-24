import UltimateL_WoodinGHSteelCertifiedProjection
import UltimateL_WoodinHCChartLeastStep

/-! Genuine finite-prefix kernel certificates. Nonextendibility of a
node is witnessed by an actual ordinal rank of the full section-cone,
not by absence of an extending branch in the coded chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSteelPrefixCone / ghSteelPrefixCone_m (T s C) in M :=
  ⟪C ⊆ T ∧ ∀ u ∈ T, u ∈ C ↔ (s ⊆ u ∨ u ⊆ s)⟫

theorem gh_steel_prefix_cone_delta {d} (T s C : Term d) : (ghSteelPrefixCone_m T s C).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.disj (.atom ..) (.atom ..))))

include Z in
theorem gh_steel_prefix_cone_exists {T s : M.Domain} :
    ∃ C, GhSteelPrefixCone (M:=M) T s C := by
  obtainₛ C,read := ⟪u ∈ T | s ⊆ u ∨ u ⊆ s⟫
  exact ⟨C,fun u h => ((read u).mp h).1,fun u ut => (read u).trans (and_iff_right ut)⟩

include Z in
theorem gh_steel_prefix_cone_tree {w Q F T s C : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w Q F) (tree : Tree_d F T)
    (sf : M.mem s F) (cone : GhSteelPrefixCone (M:=M) T s C) : Tree_d F C := by
  refine ⟨fun u uc => tree.1 u (cone.1 u uc),?_⟩
  intro u uc v vf vu
  have ut := cone.1 u uc
  have vt := tree.2 u ut v vf vu
  apply (cone.2 v vt).mpr
  rcases (cone.2 u ut).mp uc with su | us
  · obtain ⟨n,nw,sfn⟩ := (fs s).mp sf
    obtain ⟨m,mw,vfn⟩ := (fs v).mp vf
    obtain ⟨_,_,ufn⟩ := (fs u).mp (tree.1 u ut)
    exact ds_prefix_compare_l J Z.1 (hw.isOrdinal K) nw mw sfn vfn ufn.1 su vu
  · exact .inr (fun t tv => us t (vu t tv))

include Z in
/-- A full branch through the cone is exactly a branch through the
original tree extending the designated literal finite prefix. -/
theorem gh_steel_prefix_cone_branch {w Q F T s C b : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w Q F)
    (sf : M.mem s F) (cone : GhSteelPrefixCone (M:=M) T s C)
    (bf : M.IsSetFunctionFromTo J b w Q) :
    Branch_d F C b ↔ Branch_d F T b ∧ M.MemberSubset s b := by
  obtain ⟨n,nw,sfn⟩ := (fs s).mp sf
  constructor
  · intro path
    obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z hw bf nw
    have tb := (ds_restrict_iff_l J tf bf.1).mp cut
    have tc := path t ((fs t).mpr ⟨n,nw,tf⟩) tb
    refine ⟨fun u uf ub => cone.1 u (path u uf ub),?_⟩
    rcases (cone.2 t (cone.1 t tc)).mp tc with st|ts
    · exact fun u us => tb u (st u us)
    · have eq : t=s := by
        apply Fn0_d.ext_l Z.1 (fn0_of_function_l K tf) (fn0_of_function_l K sfn)
        intro i iw
        obtain ⟨a,_,p,pa,pt⟩ := tf.2.2 i iw
        exact ⟨a,⟨p,pa,pt⟩,p,pa,ts p pt⟩
      exact eq ▸ tb
  · rintro ⟨path,sb⟩ u uf ub
    obtain ⟨m,mw,ufn⟩ := (fs u).mp uf
    exact (cone.2 u (path u uf ub)).mpr
      (ds_prefix_compare_l J Z.1 (hw.isOrdinal K) nw mw sfn ufn bf.1 sb ub)

include Z in
/-- For an actual real y and finite prefix s of the original T, there
is an extending branch or an actual full-section cone with a rank. -/
theorem gh_steel_prefix_certificate {w R Q F T y s : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (yr : M.mem y R)
    (fs : Fseq_space_d J w Q F) (tree : Tree_d F T) (st : M.mem s T) :
    (∃ b, Mh_branch_d w Q T y b ∧ M.MemberSubset s b) ∨
      ∃ S C α h, Mh_section_d w Q T y S ∧ GhSteelPrefixCone (M:=M) S s C ∧ Cg_rank_d w Q C α h := by
  by_cases hit : ∃ b, Mh_branch_d w Q T y b ∧ M.MemberSubset s b
  · exact .inl hit
  · obtain ⟨S,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) w Q T y
    obtain ⟨C,cone⟩ := gh_steel_prefix_cone_exists Z (T:=S) (s:=s)
    have tc := gh_steel_prefix_cone_tree Z real.1 fs (Mh_section_d.tree_l Z fs tree sec) (tree.1 s st) cone
    have fy := fn0_of_function_l K ((real.2 y).mp yr)
    obtain ⟨α,h,rank,_⟩ := tree_rank_onto_l Z real.1 dc fs tc (fun q qf qb => by
      obtain ⟨path,sq⟩ := (gh_steel_prefix_cone_branch Z real.1 fs (tree.1 s st) cone qf).mp qb
      exact hit ⟨q,(Mh_section_d.branch_l Z real.1 fs sec qf fy).mp path,sq⟩)
    exact .inr ⟨S,C,α,h,sec,cone,rank⟩

include Z in
/-- A genuine negative prefix packet rules out every full branch
in the ambient model extending s. -/
theorem gh_steel_prefix_rank_excludes {w Q F T y s S C α h : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w Q F) (tree : Tree_d F T) (st : M.mem s T)
    (sec : Mh_section_d w Q T y S) (cone : GhSteelPrefixCone (M:=M) S s C)
    (rank : Cg_rank_d w Q C α h) :
    ¬ ∃ b, Mh_branch_d w Q T y b ∧ M.MemberSubset s b := by
  rintro ⟨b,bh,sb⟩
  have hp := (mh_branch_iff_l Z hw fs).mp bh
  have sp := (Mh_section_d.branch_l Z hw fs sec hp.1 bh.2.1).mpr bh
  have cp := (gh_steel_prefix_cone_branch Z hw fs (tree.1 s st) cone hp.1).mpr ⟨sp,sb⟩
  exact (Cg_rank_d.no_branch_l Z hw fs
    (gh_steel_prefix_cone_tree Z hw fs (Mh_section_d.tree_l Z fs tree sec) (tree.1 s st) cone) rank hp.1 cp)

-- A checked kernel names the positive and negative packets separately.
structure GhSteelActualKernel (w Q T y K D : M.Domain) : Prop where
  sub : M.MemberSubset K T
  positive : ∀ s, M.mem s K → ∃ b, M.mem b D ∧ Mh_branch_d w Q T y b ∧ M.MemberSubset s b
  negative : ∀ s, M.mem s T → ¬ M.mem s K → ∃ S C α h,
    M.mem S D ∧ M.mem C D ∧ M.mem α D ∧ M.mem h D ∧ Mh_section_d w Q T y S ∧
      GhSteelPrefixCone (M:=M) S s C ∧ Cg_rank_d w Q C α h

include Z in
/-- External, exact extendibility kernel: the chart may be missing
other branches, but it cannot misclassify any actual finite prefix. -/
theorem gh_steel_kernel_exact {w Q F T y K' D : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w Q F) (tree : Tree_d F T)
    (cert : GhSteelActualKernel (M:=M) w Q T y K' D) :
    GhChartExtendKernel Z w Q F T y K' := by
  intro s
  constructor
  · intro sk
    obtain ⟨b,_,bh,sb⟩ := cert.positive s sk
    exact ⟨tree.1 s (cert.sub s sk),b,(mh_branch_iff_l Z hw fs).mp bh,sb⟩
  · rintro ⟨sf,b,bh,sb⟩
    apply Classical.byContradiction
    intro miss
    have st := bh.2.1 s sf sb
    obtain ⟨S,C,α,h,_,_,_,_,sec,cone,rank⟩ := cert.negative s st miss
    exact gh_steel_prefix_rank_excludes Z hw fs tree st sec cone rank
      ⟨b,(mh_branch_iff_l Z hw fs).mpr bh,sb⟩

#print axioms gh_steel_prefix_certificate
#print axioms gh_steel_kernel_exact
set_predicate GhSteelKernelLeast / ghSteelKernelLeast_m (w Q κ T y b U) in M :=
  ⟪Mh_branch_d(w,Q,T,y,b) ∧
    (∀ n ∈ w, ∀ u ∈ Q, ∀ a ∈ w, ∀ α ∈ κ, rd_entry0_sat_l(n,u,b) → kpair0_sat_l(u,a,α) →
      ∀ s ∈ U, (∀ i ∈ n, ∀ v ∈ Q, rd_entry0_sat_l(i,v,b) → rd_entry0_sat_l(i,v,s)) →
      ∀ v ∈ Q, ∀ β ∈ α, rd_entry0_sat_l(n,v,s) → ¬ kpair0_sat_l(v,a,β))⟫

theorem gh_steel_kernel_least_delta {d} (w Q κ T y b U : Term d) :
    (ghSteelKernelLeast_m w Q κ T y b U).IsDelta0 := by
  exact .conj (mh_branch_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (kpair0_delta_l ..)
        (.forallMem _ (.imp (.forallMem _ (.forallMem _
          (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
          (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (kpair0_delta_l ..)))))))))))))

include Z in
set_option maxHeartbeats 1500000 in
theorem gh_steel_kernel_least_exact {w Q κ F T y b U : M.Domain}
    (hw : M.IsOmega w) (_oκ : M.IsOrdinal κ)
    (prod : M.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q F)
    (kernel : GhChartExtendKernel Z w Q F T y U) :
    GhSteelKernelLeast (M:=M) w Q κ T y b U ↔ GhChartLeftmost Z w Q F T y b := by
  constructor
  · rintro ⟨full,safe⟩
    have bf := (mh_branch_iff_l Z hw fs).mp full
    refine ⟨bf,?_⟩
    intro n nw a u α nu ua p hp agree v β nv va βα
    have uq := bf.1.output_mem_of_pairMember nu
    obtain ⟨a',aw,α',aκ,ua'⟩ := (prod u).mp uq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua ua'
    obtain ⟨m,step,mw⟩ := hw.1.2 n nw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw hp.1 mw
    have sp := (ds_restrict_iff_l J sf hp.1.1).mp cut
    have sk := (kernel s).mpr ⟨(fs s).mpr ⟨m,mw,sf⟩,p,hp,sp⟩
    have hs i (in' : M.mem i n) v (vq : M.mem v Q) iv :=
      (cut.2 i v).mpr ⟨(step i).mpr (.inl in'),agree i in' v iv⟩
    exact safe n nw u uq a aw α aκ nu ua s sk hs v (hp.1.output_mem_of_pairMember nv) β βα
      ((cut.2 n v).mpr ⟨step.predecessor_mem,nv⟩) va
  · intro h
    refine ⟨(mh_branch_iff_l Z hw fs).mpr h.1,?_⟩
    intro n nw u uq a aw α aκ nu ua s sk agree v vq β βα nv va
    obtain ⟨_,p,ph,sp⟩ := (kernel s).mp sk
    have past i (in' : M.mem i n) v (iv : Rd_entry_d i v b) : Rd_entry_d i v p := by
      obtain ⟨c,cv,cs⟩ := agree i in' v (h.1.1.output_mem_of_pairMember iv) iv
      exact ⟨c,cv,sp c cs⟩
    have nv' : Rd_entry_d n v p := by
      obtain ⟨c,cp,cs⟩ := nv
      exact ⟨c,cp,sp c cs⟩
    exact h.2 n nw a u α nu ua p ph past v β nv' va βα

#print axioms gh_steel_kernel_least_exact

/-- The unbounded certificate quantifiers will be replaced by real
names when this formula is interpreted in the selected actual chart. -/
noncomputable def ghSteelKernelChart_m : Formula 1 5 :=
  .conj (Formula.subset (.bound 4) (.bound 2))
    (.forallE (.imp (.mem .newest (.bound 3)) (.conj
      (.imp (.mem .newest (.bound 5))
        (.existsE (.conj (mh_branch_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
          (Formula.subset (.bound 1) .newest))))
      (.imp (.neg (.mem .newest (.bound 5)))
        (.existsE (.existsE (.existsE (.existsE
          (.conj (mh_section_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 3))
            (.conj (ghSteelPrefixCone_m (.bound 3) (.bound 4) (.bound 2))
              (cg_rank0_m (.bound 5) (.bound 6) (.bound 2) (.bound 1) .newest)))))))))))

theorem gh_steel_kernel_chart_closed : ghSteelKernelChart_m.FreeClosed := by
  exact ⟨(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨⟨rfl,rfl⟩,mh_branch_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩,
    ⟨⟨rfl,rfl⟩,mh_section_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      ghSteelPrefixCone_m_freeClosed _ _ _ rfl rfl rfl,
      cg_rank0_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩⟩

include Z in
set_option maxHeartbeats 2000000 in
theorem gh_steel_kernel_ambient_certificate {w R Q F T y : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (yr : M.mem y R)
    (fs : Fseq_space_d J w Q F) (tree : Tree_d F T) :
    ∃ U, Formula.satisfies (⟨fun i=>[w,Q,T,y,U].get i,fun _=>w⟩ : Env M 5) ghSteelKernelChart_m ∧
      GhChartExtendKernel Z w Q F T y U := by
  obtainₛ U,read := ⟪s ∈ F | ∃ b, mh_branch_sat_l(w,Q,T,y,b) ∧ s ⊆ b⟫ using J
  have kernel : GhChartExtendKernel Z w Q F T y U := by
    intro s
    refine (read s).trans (and_congr_right fun _ => exists_congr fun b => and_congr ?_ Iff.rfl)
    exact mh_branch_iff_l Z real.1 fs
  have ut : M.MemberSubset U T := fun s su => by
    obtain ⟨sf,b,bh,sb⟩ := (kernel s).mp su
    exact bh.2.1 s sf sb
  refine ⟨U,?_,kernel⟩
  simp only [ghSteelKernelChart_m,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_neg_iff,mh_branch_sat_l Z.1,
    mh_section_sat_l Z.1,ghSteelPrefixCone_sat_l,cg_rank0_sat_l K]
  refine ⟨ut,fun s st=>⟨?_,?_⟩⟩
  · intro su
    obtain ⟨sf,b,bh,sb⟩ := (kernel s).mp su
    exact ⟨b,(mh_branch_iff_l Z real.1 fs).mpr bh,sb⟩
  · intro no
    rcases gh_steel_prefix_certificate Z real dc yr fs tree st with ⟨b,bh,sb⟩|⟨S,C,α,r,sec,cone,rank⟩
    · exact (no ((kernel s).mpr ⟨tree.1 s st,b,(mh_branch_iff_l Z real.1 fs).mp bh,sb⟩)).elim
    · exact ⟨S,C,α,r,sec,cone,rank⟩

include Z in
set_option maxHeartbeats 3500000 in
theorem gh_steel_kernel_chart_read {D w Q T y U : M.Domain}
    (tr : M.TransitiveSet D) (ne : Nonempty {a // M.mem a D})
    (wd : M.mem w D) (qd : M.mem Q D) (td : M.mem T D) (yd : M.mem y D) (ud : M.mem U D) :
    St_d D ghSteelKernelChart_m (fun i => [w,Q,T,y,U].get i) ↔
      GhSteelActualKernel (M:=M) w Q T y U D := by
  let N := rt_model_l D ne
  let η : Env N 5 := ⟨fun i=>[(⟨w,wd⟩:N.Domain),(⟨Q,qd⟩:N.Domain),⟨T,td⟩,⟨y,yd⟩,⟨U,ud⟩].get i,fun _=>⟨w,wd⟩⟩
  have eqη : (fun i => (η.bound i).val) = fun i : Fin 5 => [w,Q,T,y,U].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
  have envRead : St_d D ghSteelKernelChart_m (fun i => [w,Q,T,y,U].get i) ↔ Formula.satisfies η ghSteelKernelChart_m := by
    constructor
    · rintro ⟨ne',η',same,h⟩
      have en : ne'=ne := Subsingleton.elim _ _
      subst ne'
      exact (Formula.closed_env_l ghSteelKernelChart_m gh_steel_kernel_chart_closed
        (funext fun i=> Subtype.ext ((same i).trans (congrFun eqη i).symm))).mp h
    · exact fun h=>⟨ne,η,congrFun eqη,h⟩
  refine envRead.trans ?_
  -- Separate the bounded actual tests from the chart's existential names.
  have subRead : Formula.satisfies η (Formula.subset (.bound 4) (.bound 2)) ↔ M.MemberSubset U T := by
    exact (rt_model_delta_l tr ne (.atom ..) η).trans Iff.rfl
  have posRead (s b : N.Domain) :
      Formula.satisfies ((η.push s).push b)
        (.conj (mh_branch_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
          (Formula.subset (.bound 1) .newest)) ↔
      Mh_branch_d w Q T y b.val ∧ M.MemberSubset s.val b.val := by
    refine (rt_model_delta_l tr ne (.conj (mh_branch_delta_l ..) (.atom ..)) _).trans ?_
    simp only [Formula.satisfies_conj_iff,mh_branch_sat_l Z.1]
    rfl
  have negRead (s S C α h : N.Domain) :
      Formula.satisfies (((((η.push s).push S).push C).push α).push h)
        (.conj (mh_section_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 3))
          (.conj (ghSteelPrefixCone_m (.bound 3) (.bound 4) (.bound 2))
            (cg_rank0_m (.bound 5) (.bound 6) (.bound 2) (.bound 1) .newest))) ↔
      Mh_section_d w Q T y S.val ∧ GhSteelPrefixCone (M:=M) S.val s.val C.val ∧
        Cg_rank_d w Q C.val α.val h.val := by
    refine (rt_model_delta_l tr ne (.conj (mh_section_delta_l ..)
      (.conj (gh_steel_prefix_cone_delta ..) (cg_rank0_delta_l ..))) _).trans ?_
    simp only [Formula.satisfies_conj_iff,mh_section_sat_l Z.1,ghSteelPrefixCone_sat_l,cg_rank0_sat_l K]
    rfl
  simp only [ghSteelKernelChart_m,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_neg_iff]
  constructor
  · rintro ⟨sub,all⟩
    have Usub := subRead.mp sub
    refine ⟨Usub,?_,?_⟩
    · intro s su
      have st := Usub s su
      let s' : N.Domain := ⟨s,tr T td s st⟩
      obtain ⟨b,bh⟩ := (all s' st).1 su
      exact ⟨b.val,b.property,(posRead s' b).mp bh⟩
    · intro s st miss
      let s' : N.Domain := ⟨s,tr T td s st⟩
      obtain ⟨S,C,α,h,hh⟩ := (all s' st).2 miss
      exact ⟨S.val,C.val,α.val,h.val,S.property,C.property,α.property,h.property,
        (negRead s' S C α h).mp hh⟩
  · intro h
    refine ⟨subRead.mpr h.sub,fun s st=>⟨?_,?_⟩⟩
    · intro su
      obtain ⟨b,bd,bh⟩ := h.positive s.val su
      exact ⟨⟨b,bd⟩,(posRead s ⟨b,bd⟩).mpr bh⟩
    · intro miss
      obtain ⟨S,C,α,r,sd,cd,ad,rd,nh⟩ := h.negative s.val st miss
      exact ⟨⟨S,sd⟩,⟨C,cd⟩,⟨α,ad⟩,⟨r,rd⟩,(negRead s ⟨S,sd⟩ ⟨C,cd⟩ ⟨α,ad⟩ ⟨r,rd⟩).mpr nh⟩

#print axioms gh_steel_kernel_ambient_certificate
#print axioms gh_steel_kernel_chart_read

end UltimateL.Intro.RankMarker
