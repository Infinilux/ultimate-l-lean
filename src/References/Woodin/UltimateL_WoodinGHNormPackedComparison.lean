import UltimateL_WoodinGHNormKeptLabels

/-! The whole family is used through its literal paired labels. A
discarded label reads the empty column. The output code compares two
ranks strictly, and the definition does not name a particular minimum. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNormPackedColumn / ghNormPackedColumn_m (w R f g D Good u B) in M :=
  ⟪∃ r ∈ R, ∃ s ∈ R, GhCodePair(w,f,g,r,s,u) ∧
    ((r ∈ Good ∧ ∃ E, GhNormFamilyRow(w,R,f,g,D,r,E) ∧ GhNormColumnSet(w,R,f,g,E,s,B)) ∨
      (¬ r ∈ Good ∧ ∀ t, ¬ t ∈ B))⟫

theorem gh_norm_packed_column_unique {w R f g D Good u B C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (p : GhNormPackedColumn (M:=M) w R f g D Good u B)
    (q : GhNormPackedColumn (M:=M) w R f g D Good u C) : B = C := by
  have rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨r,rr,s,sr,p,ps⟩ := p
  obtain ⟨r',rr',s',sr',q,qs⟩ := q
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf r rr) (rf s sr) (rf r' rr') (rf s' sr') p q
  rcases ps with ⟨rg,E,er,p⟩|⟨ng,p⟩ <;> rcases qs with ⟨rg',F,fr,q⟩|⟨ng',q⟩
  · obtain ⟨T,_,uni⟩ := gh_norm_family_row_exists_unique Z w R f g D r
    have ef := (uni E er).trans (uni F fr).symm
    subst F
    exact Z.1.eq_of_same_members B C (fun t => (p t).trans (q t).symm)
  · exact (ng' rg).elim
  · exact (ng rg').elim
  · exact Z.1.eq_of_same_members B C (fun t => iff_of_false (p t) (q t))

structure GhNormPackedRank (w R f g D Good ζ X C A W T : M.Domain) : Prop where
  ordinal : M.IsOrdinal ζ
  columns : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) C R X
  columnRead : ∀ u B, Rd_entry_d u B C ↔ M.mem u R ∧ GhNormPackedColumn (M:=M) w R f g D Good u B
  rank : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) A R ζ
  onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) A R ζ
  relation : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) W R
  compare : ∀ u v, M.mem u R → M.mem v R → (Rd_entry_d u v W ↔ GhRankLt (M:=M) ζ A u v)
  signed : ∀ u v B C', Rd_entry_d u B C → Rd_entry_d v C' C →
    (Rd_entry_d u v W ↔ EitherReduces (M:=M) w R B C' ∧ ¬ EitherReduces (M:=M) w R C' B)
  codeSub : M.MemberSubset T R
  code : ∀ u v c, M.mem u R → M.mem v R → GhCodePair w f g u v c →
    (M.mem c T ↔ Rd_entry_d u v W)

set_option maxHeartbeats 1700000 in
theorem gh_norm_family_packed_preorder
    {w R I x f g D r E A S U β ζ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (keep : GhNormKeep Z w R I x f g D r E)
    (start : GhSlidingMinimum Z w R I x f g E A S U β ζ) :
    ∃ Good X C N W T, (∀ s, M.mem s Good ↔ ∃ E', GhNormKeep Z w R I x f g D s E') ∧
      GhNormPackedRank Z w R f g D Good ζ X C N W T := by
  obtain ⟨Good,good⟩ := gh_norm_keep_label_set Z real ad finite (gh_norm_family_coinitial_of_keep Z keep)
  obtain ⟨U₀,P₀,F₀,X,α,H,native,rw,ez,cut⟩ :=
    gh_norm_native_of_sliding_minimum Z real ad dc idx finite xr mn start
  have rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨empty,eU,em⟩ := native.rud.exists_l K .diff native.reals native.reals native.reals
  have no t : ¬ M.mem t empty := fun ht => ((em t).mp ht).2 ((em t).mp ht).1
  have ep : M.mem empty X := (rw.1 empty).mpr (fun t ht => (no t ht).elim)
  have kept s B (kb : GhNormKeep Z w R I x f g D s B) :
      ∃ U' P F X' α' H', GhNormNativeRow (M:=M) w R f g B U' P F ∧
        RankedWadge (D:=M) w R X' α' H' ∧ Rd_entry_d B ζ H' ∧
        ∀ Y i, Rd_entry_d Y i H' → (M.mem Y U' ↔ M.mem i ζ) := by
    obtain ⟨U',P,F,X',α',H',η,m,row,be,ce⟩ := gh_norm_native_of_true_minimum Z real ad dc idx
      finite xr mn kb.2.1.1 kb.2.2.1 kb.2.2.2
    obtain ⟨i,_,bi⟩ := rw.2.2.1.2.1 B ((rw.1 B).mpr kb.2.1.1)
    have same := ranked_wadge_agrees Z row rw B η i be bi
    have eq := same.trans (gh_norm_kept_rows_same_rank Z real finite keep kb rw ez bi).symm
    have be' : Rd_entry_d B ζ H' := eq ▸ be
    exact ⟨U',P,F,X',α',H',m,row,be',fun Y k ky =>
      (ce Y k ky).trans (eq ▸ Iff.rfl)⟩
  have every u (ur : M.mem u R) : ∃ B, M.mem B X ∧ GhNormPackedColumn (M:=M) w R f g D Good u B ∧
      ∀ i, Rd_entry_d B i H → M.mem i ζ := by
    obtain ⟨r',s,r'f,sf,packed⟩ := gh_unpair_real Z idx (rf u ur)
    have rr := (real.2 r').mpr (fn0_function_l K r'f)
    have sr := (real.2 s).mpr (fn0_function_l K sf)
    by_cases rg : M.mem r' Good
    · obtain ⟨E',ke⟩ := (good r').mp rg
      obtain ⟨_,_,_,_,_,H',row,rw',_,cut'⟩ := kept r' E' ke
      obtain ⟨B,bu,bs,_⟩ := (gh_norm_native_columns Z real idx row).1 s sr
      have br : M.MemberSubset B R := fun t ht => ((bs t).mp ht).1
      refine ⟨B,(rw.1 B).mpr br,⟨r',rr,s,sr,packed,.inl ⟨rg,E',ke.2.1,bs⟩⟩,?_⟩
      intro i bi
      obtain ⟨j,_,bj⟩ := rw'.2.2.1.2.1 B ((rw'.1 B).mpr br)
      exact ranked_wadge_agrees Z rw' rw B j i bj bi ▸ (cut' B j bj).mp bu
    · exact ⟨empty,ep,⟨r',rr,s,sr,packed,.inr ⟨rg,no⟩⟩,fun i ei => (cut empty i ei).mp eU⟩
  obtainₛ Y,un := ⟪R ∪ X⟫
  obtainₛ C,raw,read := ⟪u,B ∈ Y | u ∈ R ∧ B ∈ X ∧ GhNormPackedColumn(w,R,f,g,D,Good,u,B)⟫ using J
  have disp u B : Rd_entry_d u B C ↔ M.mem u R ∧ M.mem B X ∧
      GhNormPackedColumn (M:=M) w R f g D Good u B :=
    (read u B).trans ⟨fun c => c.2.2,fun c => ⟨(un u).mpr (.inl c.1),(un B).mpr (.inr c.2.1),c⟩⟩
  have cf : M.IsSetFunctionFromTo J C R X := by
    refine ⟨⟨raw.1,fun u B B' h h' => gh_norm_packed_column_unique Z real idx
      ((disp u B).mp h).2.2 ((disp u B').mp h').2.2⟩,?_,?_⟩
    · intro u
      constructor
      · intro ur
        obtain ⟨B,bx,b,_⟩ := every u ur
        exact ⟨B,(disp u B).mpr ⟨ur,bx,b⟩⟩
      · rintro ⟨B,uB⟩
        exact ((disp u B).mp uB).1
    · intro u ur
      obtain ⟨B,bx,b,_⟩ := every u ur
      exact ⟨B,bx,(disp u B).mpr ⟨ur,bx,b⟩⟩
  have cols u B : Rd_entry_d u B C ↔ M.mem u R ∧ GhNormPackedColumn (M:=M) w R f g D Good u B := by
    refine (disp u B).trans ⟨fun p => ⟨p.1,p.2.2⟩,?_⟩
    rintro ⟨ur,b⟩
    obtain ⟨B',bx,b',_⟩ := every u ur
    exact ⟨ur,(gh_norm_packed_column_unique Z real idx b b').symm ▸ bx,b⟩
  have low u B i (uB : Rd_entry_d u B C) (bi : Rd_entry_d B i H) : M.mem i ζ := by
    obtain ⟨ur,p⟩ := (cols u B).mp uB
    obtain ⟨B',_,q,b⟩ := every u ur
    exact b i (gh_norm_packed_column_unique Z real idx p q ▸ bi)
  have covers i (iz : M.mem i ζ) : ∃ u B, M.mem u R ∧ Rd_entry_d u B C ∧ Rd_entry_d B i H := by
    have zα := (rw.2.2.1.bound_l ez).2
    obtain ⟨B,bp,bi⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ zα i iz)
    obtain ⟨s,sr,col⟩ := (gh_norm_native_columns Z real idx native).2 B
      ((cut B i bi).mpr iz) ((rw.1 B).mp bp)
    obtain ⟨u,packed⟩ := gh_codePair_exists Z real.1 idx (rf r keep.1) (rf s sr)
    have ur := (real.2 u).mpr (fn0_function_l K packed.1)
    exact ⟨u,B,ur,(cols u B).mpr ⟨ur,r,keep.1,s,sr,packed,
      .inl ⟨(good r).mpr ⟨E,keep⟩,E,keep.2.1,col⟩⟩,bi⟩
  obtain ⟨N,W,nf,no,rel,cmp,strict⟩ := gh_norm_ambient_rank_of_columns Z rw cf low covers
  obtainₛ T,readT := ⟪c ∈ R | ∃ u ∈ R, ∃ v ∈ R, GhCodePair(w,f,g,u,v,c) ∧ rd_entry0_sat_l(u,v,W)⟫
  refine ⟨Good,X,C,N,W,T,good,⟨rw.2.1.mem (rw.2.2.1.bound_l ez).2,cf,cols,nf,no,rel,cmp,
    ?_,fun c ct => ((readT c).mp ct).1,?_⟩⟩
  · intro u v B C' uB vC
    exact (strict u v B C' uB vC).trans
      (gh_norm_wadge_strict_signed Z real ad finite
        ((rw.1 B).mp (cf.output_mem_of_pairMember uB)) ((rw.1 C').mp (cf.output_mem_of_pairMember vC)))
  · intro u v c ur vr p
    constructor
    · intro ct
      obtain ⟨_,u',u'r,v',v'r,p',uv⟩ := (readT c).mp ct
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf u ur) (rf v vr) (rf u' u'r) (rf v' v'r) p p'
      exact uv
    · intro uv
      exact (readT c).mpr ⟨(real.2 c).mpr (fn0_function_l K p.1),u,ur,v,vr,p,uv⟩

/-- Neither the selected global minimum, the rank graph, nor the
actual relation package is an extra parameter of the packed real set. -/
theorem gh_norm_packed_comparison_unique
    {w R f g D Good G' ζ ζ' X C N W T X' C' N' W' T' : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (same : ∀ s, M.mem s Good ↔ M.mem s G')
    (p : GhNormPackedRank Z w R f g D Good ζ X C N W T)
    (q : GhNormPackedRank Z w R f g D G' ζ' X' C' N' W' T') : T = T' := by
  have eq : Good = G' := Z.1.eq_of_same_members Good G' same
  subst G'
  apply Z.1.eq_of_same_members
  intro c
  by_cases cr : M.mem c R
  · obtain ⟨u,v,fu,fv,pair⟩ := gh_unpair_real Z idx (fn0_of_function_l K ((real.2 c).mp cr))
    have ur := (real.2 u).mpr (fn0_function_l K fu)
    have vr := (real.2 v).mpr (fn0_function_l K fv)
    obtain ⟨B,_,b⟩ := p.columns.2.2 u ur
    obtain ⟨A,_,a⟩ := p.columns.2.2 v vr
    have b' := (q.columnRead u B).mpr ((p.columnRead u B).mp b)
    have a' := (q.columnRead v A).mpr ((p.columnRead v A).mp a)
    exact (p.code u v c ur vr pair).trans ((p.signed u v B A b a).trans
      ((q.signed u v B A b' a').symm.trans (q.code u v c ur vr pair).symm))
  · exact iff_of_false (fun ct => cr (p.codeSub c ct)) (fun ct => cr (q.codeSub c ct))

/-- Actual combined ①–② for the input family D: all keep labels
supply one unique packed strict prewellordering. There is no chosen
row parameter, but D and its explicit coinitiality are still inputs. -/
theorem gh_norm_family_common_packed_comparison
    {w R I x f g D : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R) (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R)
    (cover : GhNormFamilyCoinitial Z w R I x f g D) :
    ∃ ζ Good X C N W T,
      (∀ r, M.mem r Good ↔ ∃ E, GhNormKeep Z w R I x f g D r E) ∧
      GhNormPackedRank Z w R f g D Good ζ X C N W T ∧
      ∀ ζ' G' X' C' N' W' T',
        (∀ r, M.mem r G' ↔ ∃ E, GhNormKeep Z w R I x f g D r E) →
        GhNormPackedRank Z w R f g D G' ζ' X' C' N' W' T' → T'=T := by
  obtain ⟨r,E,A,S,U,β,ζ,keep,cut⟩ := gh_norm_family_minimum Z real ad dc idx finite xr mn start cover
  obtain ⟨Good,X,C,N,W,T,law,p⟩ :=
    gh_norm_family_packed_preorder Z real ad dc idx finite xr mn keep cut
  refine ⟨ζ,Good,X,C,N,W,T,law,p,?_⟩
  intro ζ' G' X' C' N' W' T' law' q
  exact gh_norm_packed_comparison_unique Z real idx (fun r => (law' r).trans (law r).symm) q p

theorem gh_norm_packed_rank_length {w R f g D Good ζ X C N W T : M.Domain}
    (p : GhNormPackedRank Z w R f g D Good ζ X C N W T) :
    GhAmbientSlideLength Z R ζ :=
  ⟨p.ordinal,N,W,p.rank,p.onto,p.compare⟩

#print axioms gh_norm_packed_column_unique
#print axioms gh_norm_family_packed_preorder
#print axioms gh_norm_packed_comparison_unique
#print axioms gh_norm_family_common_packed_comparison
#print axioms gh_norm_packed_rank_length
end UltimateL.Intro.RankMarker
