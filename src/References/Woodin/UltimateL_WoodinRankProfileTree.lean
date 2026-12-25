import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! The ordinary rank-profile tree. A label identifies a row at the
current finite real prefix. Rows at successive prefixes need not have
coherent representatives in the source tree. On every surviving
negative real their ranks must strictly decrease. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The finite paired word `p` has length `n=i+1`, real prefix `s`,
and final label `a`. -/
set_predicate GhRankProfileEnd / ghRankProfileEnd_m (w Q p i n s a) in M using Z.1, J :=
  ⟪Formula.satisfies_isSuccessor_iff(n,i) ∧ Fn0_d(n,Q,p) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(s,p,n,w) ∧
    ∃ d u, rd_entry0_sat_l(i,u,p) ∧ kpair0_sat_l(u,d,a)⟫

/-- F is the rank table with key ((s,a),y). -/
set_predicate GhRankProfileValue / ghRankProfileValue_m (F s a y b) in M using Z.1 :=
  ⟪∃ p q, kpair0_sat_l(p,s,a) ∧ kpair0_sat_l(q,p,y) ∧ rd_entry0_sat_l(q,b,F)⟫

/-- Require valid rows at every nonempty prefix; compare just adjacent
rows, on all negative reals extending the longer real prefix.
No constraint is imposed by an empty negative cylinder. -/
set_predicate GhRankProfileTest / ghRankProfileTest_m (w Q R B C F η H h)
    in M using Z, Z.1, J :=
  ⟪(∀ p ∈ H, p ⊆ h → ∀ i n s a, GhRankProfileEnd(w,Q,p,i,n,s,a) →
      rd_entry0_sat_l(s,a,C)) ∧
    ∀ p ∈ H, p ⊆ h → ∀ q ∈ H, q ⊆ h →
      ∀ i n m s t a d,
        GhRankProfileEnd(w,Q,p,i,n,s,a) →
        GhRankProfileEnd(w,Q,q,n,m,t,d) →
        ∀ y ∈ R, y ∉ B → t ⊆ y →
        ∃ b ∈ η, ∃ c ∈ η, GhRankProfileValue(F,s,a,y,b) ∧
          GhRankProfileValue(F,t,d,y,c) ∧ c ∈ b⟫

theorem gh_rank_profile_test_down {w Q R B C F η H h k : M.Domain}
    (test : GhRankProfileTest Z w Q R B C F η H h) (sub : M.MemberSubset k h) :
    GhRankProfileTest Z w Q R B C F η H k := by
  exact ⟨fun p ph pk => test.1 p ph (fun a ha => sub a (pk a ha)),
    fun p ph pk q qh qk => test.2 p ph (fun a ha => sub a (pk a ha)) q qh
      (fun a ha => sub a (qk a ha))⟩

theorem gh_rank_profile_end_exists {w α Q H z x i n : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct J Q w α)
    (space : Fseq_space_d J w Q H) (zf : M.IsSetFunctionFromTo J z w Q)
    (left : M.IsLeftFunctionProjection J x z w w) (nw : M.mem n w)
    (ni : M.SuccessorOf n i) :
    ∃ p, M.mem p H ∧ M.MemberSubset p z ∧
      ∃ s a, M.MemberSubset s x ∧ GhRankProfileEnd Z w Q p i n s a := by
  obtain ⟨p,pf,pz,_⟩ := ds_prefix_l J Z hw zf nw
  obtain ⟨s,sf,sx,_⟩ := ds_prefix_l J Z hw left.1 nw
  have lp : M.IsLeftFunctionProjection J s p n w := by
    refine ⟨sf,fun j d => ⟨?_,?_⟩⟩
    · intro jd
      obtain ⟨jn,jx⟩ := (sx.2 j d).mp jd
      obtain ⟨u,a,ju,ud⟩ := (left.2 j d).mp jx
      exact ⟨u,a,(pz.2 j u).mpr ⟨jn,ju⟩,ud⟩
    · rintro ⟨u,a,ju,ud⟩
      obtain ⟨jn,jz⟩ := (pz.2 j u).mp ju
      exact (sx.2 j d).mpr ⟨jn,(left.2 j d).mpr ⟨u,a,jz,ud⟩⟩
  obtain ⟨u,uq,iu⟩ := pf.2.2 i ni.predecessor_mem
  obtain ⟨d,_,a,_,uda⟩ := (pair u).mp uq
  exact ⟨p,(space p).mpr ⟨n,nw,pf⟩,(ds_restrict_iff_l J pf zf.1).mp pz,
    s,a,(ds_restrict_iff_l J sf left.1.1).mp sx,
    ni,fn0_of_function_l K pf,lp,d,u,iu,uda⟩

theorem gh_rank_profile_end_real_sub {w Q p z x i n s a : M.Domain}
    (left : M.IsLeftFunctionProjection J x z w w)
    (endRead : GhRankProfileEnd Z w Q p i n s a)
    (sub : M.MemberSubset p z) : M.MemberSubset s x := by
  intro u us
  obtain ⟨j,k,ujk⟩ := endRead.2.2.1.1.1.1 u us
  obtain ⟨v,b, jv,vkb⟩ := (endRead.2.2.1.2 j k).mp ⟨u,ujk,us⟩
  obtain ⟨v',v'c,vp⟩ := jv
  obtain ⟨u',u'd,u'x⟩ := (left.2 j k).mpr ⟨v,b,⟨v',v'c,sub v' vp⟩,vkb⟩
  exact (J).unique ujk u'd ▸ u'x

/-- There is no full tested paired word over a negative real. The
range of the ranks read along its prefixes is an actual subset of η;
Foundation in the model, not an external standard-ω assumption,
rules out the pointwise descents. -/
theorem gh_rank_profile_sound {w α Q R B C F η H z x : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct J Q w α)
    (space : Fseq_space_d J w Q H) (zf : M.IsSetFunctionFromTo J z w Q)
    (left : M.IsLeftFunctionProjection J x z w w)
    (test : GhRankProfileTest Z w Q R B C F η H z)
    (one : ∀ s a y b c, GhRankProfileValue F s a y b → GhRankProfileValue F s a y c → b=c)
    (xr : M.mem x R) : M.mem x B := by
  apply Classical.byContradiction
  intro nx
  obtainₛ A, read := ⟪b ∈ η | ∃ p ∈ H, p ⊆ z ∧ ∃ i n s a,
    GhRankProfileEnd(w,Q,p,i,n,s,a) ∧ GhRankProfileValue(F,s,a,x,b)⟫ using J
  have next (i n p s a : M.Domain) (ph : M.mem p H) (pz : M.MemberSubset p z)
      (en : GhRankProfileEnd Z w Q p i n s a) :
      ∃ q, M.mem q H ∧ M.MemberSubset q z ∧ ∃ m t d,
        GhRankProfileEnd Z w Q q n m t d ∧ ∃ b, M.mem b η ∧ ∃ c, M.mem c η ∧
          GhRankProfileValue F s a x b ∧ GhRankProfileValue F t d x c ∧ M.mem c b := by
    obtain ⟨l,lw,pf⟩ := (space p).mp ph
    have el : n=l := by
      apply Z.1.eq_of_same_members
      intro j
      refine ⟨fun jn => ?_,fun jl => ?_⟩
      · obtain ⟨u,_,ju⟩ := en.2.1.2.1 j jn
        exact pf.input_mem_of_pairMember ju
      · obtain ⟨u,_,ju⟩ := pf.2.2 j jl
        exact (en.2.1.bound_l ju).1
    have nw : M.mem n w := el ▸ lw
    obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
    obtain ⟨q,qh,qz,t,d,tx,eq⟩ := gh_rank_profile_end_exists Z hw pair space zf left mw mn
    exact ⟨q,qh,qz,m,t,d,eq,test.2 p ph pz q qh qz i n m s t a d en eq x xr nx tx⟩
  obtain ⟨e,_,ew⟩ := hw.1.1
  obtain ⟨l,le,lw⟩ := hw.1.2 e ew
  obtain ⟨p,ph,pz,s,a,_,en⟩ := gh_rank_profile_end_exists Z hw pair space zf left lw le
  obtain ⟨_,_,_,_,_,_,_,b,bη,_,_,rb,_,_⟩ := next e l p s a ph pz en
  obtain ⟨least,la,min⟩ := KP.mem_minimal_exists_d K
    ⟨b,(read b).mpr ⟨bη,p,ph,pz,e,l,s,a,en,rb⟩⟩
  obtain ⟨_,p',p'h,p'z,i,n,s',a',ep,rl⟩ := (read least).mp la
  obtain ⟨q,qh,qz,m,t,d,eq,b',_,c,cη,rb',rc,cl⟩ := next i n p' s' a' p'h p'z ep
  exact min c ((read c).mpr ⟨cη,q,qh,qz,n,m,t,d,eq,rc⟩)
    ((one s' a' x b' least rb' rl) ▸ cl)

/-- Construct the actual ordinary tree on ω×α. The positive hypothesis
is a checked row-reading of one internal full paired word for each
positive x, not a premise that a Suslin tree already exists. -/
theorem gh_rank_profile_tree {w α Q R B C F η H : M.Domain}
    (real : Baire_d J w R) (pair : M.IsCartesianProduct J Q w α)
    (space : Fseq_space_d J w Q H)
    (one : ∀ s a y b c, GhRankProfileValue F s a y b → GhRankProfileValue F s a y c → b=c)
    (positive : ∀ x, M.mem x R → M.mem x B →
      ∃ z, M.IsSetFunctionFromTo J z w Q ∧ M.IsLeftFunctionProjection J x z w w ∧
        GhRankProfileTest Z w Q R B C F η H z) :
    ∃ T, Tree_d H T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B) := by
  obtainₛ T, nodes := ⟪h ∈ H | GhRankProfileTest(w,Q,R,B,C,F,η,H,h)⟫ using J
  refine ⟨T,⟨fun h ht => ((nodes h).mp ht).1,fun h ht k kh khh =>
    (nodes k).mpr ⟨kh,gh_rank_profile_test_down Z ((nodes h).mp ht).2 khh⟩⟩,?_⟩
  intro x xf
  have xr : M.mem x R := (real.2 x).mpr (fn0_function_l K xf)
  constructor
  · rintro ⟨z,zf,branch,left⟩
    have full : GhRankProfileTest Z w Q R B C F η H z := by
      refine ⟨fun p ph pz => ((nodes p).mp (branch p ph pz)).2.1 p ph (fun _ => id),
        fun p ph pz q qh qz i n m s t a d ep eq => ?_⟩
      have subset : M.MemberSubset p q := by
        have pof : M.IsSetFunctionFromTo J p n Q := fn0_function_l K ep.2.1
        have qof : M.IsSetFunctionFromTo J q m Q := fn0_function_l K eq.2.1
        exact ds_prefix_mono_l J pof qof.1 ((ds_restrict_iff_l J pof zf.1).mpr pz)
          ((ds_restrict_iff_l J qof zf.1).mpr qz) (fun j jn => (eq.1 j).mpr (.inl jn))
      exact ((nodes q).mp (branch q qh qz)).2.2 p ph subset q qh (fun _ => id)
        i n m s t a d ep eq
    exact gh_rank_profile_sound Z real.1 pair space zf left full one xr
  · intro xb
    obtain ⟨z,zf,left,test⟩ := positive x xr xb
    exact ⟨z,zf,fun p ph pz => (nodes p).mpr ⟨ph,gh_rank_profile_test_down Z test pz⟩,left⟩

#print axioms gh_rank_profile_sound
#print axioms gh_rank_profile_tree

/-- A graph of a function on the native keys gives the required
unique rank reads. -/
theorem gh_rank_profile_value_unique {F s a y b c : M.Domain}
    (fn : M.IsSetFunction J F) (h : GhRankProfileValue F s a y b)
    (k : GhRankProfileValue F s a y c) : b=c := by
  obtain ⟨p,q,psa,qpy,hb⟩ := h
  obtain ⟨p',q',ps'a,q'py,hc⟩ := k
  obtain rfl : p=p' := kpair_unique_l M Z.1 psa ps'a
  obtain rfl : q=q' := kpair_unique_l M Z.1 qpy q'py
  exact fn.2 q b c hb hc

theorem gh_rank_profile_zip_left {n U V x f z : M.Domain}
    (xf : Fn0_d n U x) (ff : Fn0_d n V f) (zip : Td_zip_d x f z) :
    M.IsLeftFunctionProjection J x z n U := by
  refine ⟨fn0_function_l K xf,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨c,_,ic⟩ := ff.2.1 i (xf.bound_l ia).1
    obtain ⟨u,pair⟩ := (J).total a c
    exact ⟨u,c,(zip i u).mpr ⟨a,c,ia,ic,pair⟩,pair⟩
  · rintro ⟨u,c,iu,ac⟩
    obtain ⟨a',c',ia,_,pa⟩ := (zip i u).mp iu
    exact (kpair_injective_l M pa ac).1 ▸ ia

/-- Read the exact real restriction and rank-row index directly from
any nonempty prefix of the zip of x and a native label run f. -/
theorem gh_rank_profile_end_zip {w α Q p z x f i n s a : M.Domain}
    (xf : Fn0_d w w x) (ff : Fn0_d w α f) (zip : Td_zip_d x f z)
    (sub : M.MemberSubset p z) (ep : GhRankProfileEnd Z w Q p i n s a) :
    M.IsRestrictionOf J s x n ∧ Rd_entry_d i a f := by
  have left := gh_rank_profile_zip_left Z xf ff zip
  have sx := gh_rank_profile_end_real_sub Z left ep sub
  obtain ⟨d,u,⟨j,ji,jp⟩,uda⟩ := ep.2.2.2
  obtain ⟨d',a',_,ia',ud'a'⟩ := (zip i u).mp ⟨j,ji,sub j jp⟩
  exact ⟨(ds_restrict_iff_l J ep.2.2.1.1 left.1.1).mpr sx,
    (kpair_injective_l M ud'a' uda).2 ▸ ia'⟩

/-- Source-level obligations on a native label run. Both clauses refer
only to the true real prefixes and explicit table, not to a pre-existing
target tree. -/
structure GhRankProfileRun {w α R B C F η : M.Domain} (x f : M.Domain) : Prop where
  labelFn : Fn0_d w α f
  row : ∀ i n s a, M.SuccessorOf n i → M.IsRestrictionOf J s x n →
    Rd_entry_d i a f → Rd_entry_d s a C
  drop : ∀ i n m s t a d, M.SuccessorOf n i → M.SuccessorOf m n →
    M.IsRestrictionOf J s x n → M.IsRestrictionOf J t x m →
    Rd_entry_d i a f → Rd_entry_d n d f → ∀ y, M.mem y R →
    ¬ M.mem y B → M.MemberSubset t y →
    ∃ b, M.mem b η ∧ ∃ c, M.mem c η ∧ GhRankProfileValue F s a y b ∧
      GhRankProfileValue F t d y c ∧ M.mem c b

/-- Route for a native ordinal label run: the positive real itself is
unchanged. A genuine label-run function yields the zipped witness
by ZF, even when the negative cylinder is empty. -/
theorem gh_rank_profile_tree_from_runs {w α Q R B C F η H : M.Domain}
    (real : Baire_d J w R) (pair : M.IsCartesianProduct J Q w α)
    (space : Fseq_space_d J w Q H) (fn : M.IsSetFunction J F)
    (positive : ∀ x, M.mem x R → M.mem x B →
      ∃ f, GhRankProfileRun Z (w:=w) (α:=α) (R:=R) (B:=B) (C:=C) (F:=F) (η:=η) x f) :
    ∃ T, Tree_d H T ∧
      ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x B) := by
  refine gh_rank_profile_tree Z (C:=C) (η:=η) real pair space
    (fun _ _ _ _ _ => gh_rank_profile_value_unique Z fn) ?_
  intro x xr xb
  obtain ⟨f,run⟩ := positive x xr xb
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨z,zf,zip⟩ := td_zip_exists_l Z pair xf run.labelFn
  refine ⟨z,fn0_function_l K zf,gh_rank_profile_zip_left Z xf run.labelFn zip,?_⟩
  refine ⟨fun p _ pz i n s a ep => ?_,fun p _ pz q _ qz i n m s t a d ep eq => ?_⟩
  · obtain ⟨sx,ia⟩ := gh_rank_profile_end_zip Z xf run.labelFn zip pz ep
    exact run.row i n s a ep.1 sx ia
  · obtain ⟨sx,ia⟩ := gh_rank_profile_end_zip Z xf run.labelFn zip pz ep
    obtain ⟨tx,nd⟩ := gh_rank_profile_end_zip Z xf run.labelFn zip qz eq
    exact run.drop i n m s t a d ep.1 eq.1 sx tx ia nd

#print axioms gh_rank_profile_tree_from_runs

end UltimateL.Intro.RankMarker
