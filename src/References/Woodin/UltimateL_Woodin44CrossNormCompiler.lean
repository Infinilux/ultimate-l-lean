import UltimateL_Woodin44CrossNormImages

/-! The actual same-real trace norm compiler, exposing the old ambient
and new native anchor columns across the full inclusion. The rank
values used in the tree are exactly the values of gh_native_norm_ranks,
on the joined comparison from the selected original ambient scale. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private theorem cross_norm_triple_exists {w R i u v : N.Domain} (real : Baire_d I w R)
    (iw : N.mem i w) (ur : N.mem u R) (vr : N.mem v R) :
    ∃ z, N.mem z R ∧ GhNormTriple W w R i u v z := by
  obtain ⟨c,cf,cv⟩ := ZF.exists_constantFunction W I (source:=w) iw
  obtain ⟨d,dr,dv⟩ := gh_split_pair W real ur vr
  obtain ⟨z,zr,zv⟩ := gh_split_pair W real ((real.2 c).mpr cf) dr
  exact ⟨z,zr,c,(real.2 c).mpr cf,d,dr,fun n nw => (cv n i).mpr ⟨nw,rfl⟩,dv,zv⟩

/-- Expose the identical native rank and word compiler of
gh_native_suslin_of_joined_scale with exact same-column comparison
against a supplied real ambient anchor graph, whose right coordinates
are the actual ambient vectors. -/
theorem actual_cross_norm_compiler {w R B K : N.Domain}
    {κ S V Q₀ U₀ A₀ : M.Domain}
    (real : Baire_d I w R) (sub : N.MemberSubset B R)
    (ord : M.IsOrdinal κ) (space : M.IsFunctionSpace J S (e.map w) κ)
    (vec : M.IsSetFunctionFromTo J V (e.map B) S)
    (law : ScaleCoordinateLimit (e.map w) κ (e.map B) V)
    (code : GhJoinedScaleCode W e w R B K V)
    (old : AnchorWords Z (e.map w) (e.map R) (e.map B) Q₀ U₀ A₀)
    (zip : ∀ x q g, Rd_entry_d x q A₀ → Rd_entry_d x g V → Td_zip_d x g q) :
    ∃ θ P F T U A : N.Domain, N.IsOrdinal θ ∧ N.IsCartesianProduct I P w θ ∧
      Fseq_space_d I w P F ∧ AnchorWords W w R B P U A ∧ GhNormTree (M:=N) F A T ∧
      ColumnAgreement (N:=M) (e.map B) A₀ (e.map A) := by
  classical
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct W I w B
  have ep : M.IsCartesianProduct J (e.map X) (e.map w) (e.map B) :=
    image_product_l e.map e.inj e.full xp
  have hw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) real.1
  obtain ⟨H,fn,_limit,get⟩ := gh_external_scale_table Z hw ep space vec law
  obtainₛ L,_rel,edges := ⟪p,q ∈ X | ∃ i ∈ w, ∃ u ∈ B, ∃ v ∈ B,
    kpair0_sat_l(p,i,u) ∧ kpair0_sat_l(q,i,v) ∧ ∃ z ∈ R, GhNormTriple(w,R,i,v,u,z) ∧ z ∉ K⟫ using I
  let row (p : N.Domain) := if ex : ∃ i, ∃ u, KPair_d N p i u then ex.choose else w
  have tag k i u (ki : KPair_d N k i u) : row k = i := by
    have ex : ∃ j, ∃ v, KPair_d N k j v := ⟨i,u,ki⟩
    simpa only [row,dite_eq_left ex] using (I.injective ex.choose_spec.choose_spec ki).1
  have cmp : GhRowNormComparison e X L H row := by
    intro p q a b px qx pa qb
    obtain ⟨i,iw,u,ub,pu⟩ := (xp p).mp px
    obtain ⟨j,jw,v,vb,qv⟩ := (xp q).mp qx
    obtain ⟨g,gs,ug⟩ := vec.2.2 (e.map u) (e.mem.mpr ub)
    obtain ⟨h,hs,vh⟩ := vec.2.2 (e.map v) (e.mem.mpr vb)
    have ia := (get _ _ _ _ _ (image_kpair_l e.map e.full pu) (e.mem.mpr iw) ug).mp pa
    have jb := (get _ _ _ _ _ (image_kpair_l e.map e.full qv) (e.mem.mpr jw) vh).mp qb
    rw [tag p i u pu,tag q j v qv]
    constructor
    · intro pq
      obtain ⟨_,_,k,_,u',_,v',_,pu',qv',z,zr,trip,neg⟩ := (edges p q).mp pq
      obtain ⟨rfl,rfl⟩ := I.injective pu pu'
      obtain ⟨eq,vv⟩ := I.injective qv qv'
      subst j v'
      have ns := fun le => neg ((code i v u z h g b a iw vb ub zr trip vh ug jb ia).mpr le)
      rcases ord.compare_eq_l Z.1 (fn.output_mem_of_pairMember pa) (fn.output_mem_of_pairMember qb) with eq|lt|gt
      · exact (ns (.inl eq.symm)).elim
      · exact ⟨rfl,lt⟩
      · exact (ns (.inr gt)).elim
    · rintro ⟨rfl,ab⟩
      obtain ⟨z,zr,trip⟩ := cross_norm_triple_exists W real iw (sub _ vb) (sub _ ub)
      refine (edges p q).mpr ⟨px,qx,i,iw,u,ub,v,vb,pu,qv,z,zr,trip,?_⟩
      intro zk
      rcases (code i v u z h g b a iw vb ub zr trip vh ug jb ia).mp zk with eq|ba
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ab)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) b ((ord.mem (fn.output_mem_of_pairMember qb)).transitive a ab b ba)
  obtain ⟨θ,G,ot,gn,_,ordread⟩ := gh_native_norm_ranks W Z e ord fn cmp
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W I w θ
  obtain ⟨U,A,us,af,word,newleft⟩ := actual_compiler_words W real sub xp prod gn
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I W real.1 P
  obtain ⟨T,_,tree⟩ := gh_norm_tree W F A
  have new : AnchorWords W w R B P U A := ⟨af,fun _ _ h => (us _).mp (af.output_mem_of_pairMember h),newleft,sub⟩
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have key {i c d} (link : AnchorDigit (e.map B) A₀ (e.map A) i c d) :
      ∃ j r z a b k, i=e.map j ∧ KPair_d M c z a ∧ KPair_d M d z (e.map b) ∧
        KPair_d N k j r ∧ Rd_entry_d (e.map k) a H ∧ Rd_entry_d k b G := by
    obtain ⟨x,xB,q,q',xq,xq',ic,id⟩ := link
    obtain ⟨r,t,rt,rfl,rfl⟩ := (image_entries_l e.map e.full af.1.1 x q').mp xq'
    obtain ⟨j,h,jh,eqi,rfl⟩ := (image_entries_l e.map e.full (new.typ _ _ rt).1.1 i d).mp id
    subst i
    obtain ⟨g,_,rg⟩ := vec.2.2 (e.map r) xB
    obtain ⟨z,a,iz,ia,ca⟩ := (zip _ _ _ xq rg (e.map j) c).mp ic
    obtain ⟨jw,t',b,k,hp,jt,ki,kb⟩ := ((word r t j h rt).mp jh)
    have zr := (rd j t' r).mp jt
    have eqz := ((old.left _ _ xq).1.1.2 _ _ _ zr iz)
    exact ⟨j,r,z,a,b,k,rfl,ca,eqz ▸ image_kpair_l e.map e.full hp,ki,
      (get _ _ _ _ _ (image_kpair_l e.map e.full ki) (e.mem.mpr jw) rg).mpr ia,kb⟩
  refine ⟨θ,P,F,T,U,A,ot,prod,fs,new,tree,?_⟩
  intro i c d c' d' z a z' a' t b t' b' link link' ca ca' db db'
  obtain ⟨j,r,z₀,a₀,b₀,k,ei,ca₀,db₀,ki,ka,kb⟩ := key link
  obtain ⟨j',r',z₁,a₁,b₁,l,ei',ca₁,db₁,li,la,lb⟩ := key link'
  have jj := e.inj (ei.symm.trans ei')
  subst j'
  obtain ⟨rfl,rfl⟩ := J.injective ca₀ ca
  obtain ⟨rfl,rfl⟩ := J.injective ca₁ ca'
  obtain ⟨rfl,rfl⟩ := J.injective db₀ db
  obtain ⟨rfl,rfl⟩ := J.injective db₁ db'
  obtain ⟨eq,lt⟩ := ordread k l _ _ _ _ ((tag k j r ki).trans (tag l j r' li).symm) ka la kb lb
  exact ⟨rfl,rfl,eq.trans ⟨congrArg e.map,fun h => e.inj h⟩,lt.trans e.mem.symm⟩

/-- For the actual ambient source's least-anchor graph, the words
assigned by the native joined-scale compiler are exactly the native
least branches. The actual projection remains the same B. Neither
a new scale inequality nor a different choice of test is required:
every native competitor pulls back to a genuine ambient competitor
using the same-column rank-reflection chart. -/
theorem actual_cross_norm_leftmost {w R B K : N.Domain}
    {κ S V Q₀ F₀ T₀ U₀ A₀ : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    (sub : N.MemberSubset B R)
    (ord : M.IsOrdinal κ) (pair₀ : M.IsCartesianProduct J Q₀ (e.map w) κ)
    (fs₀ : Fseq_space_d J (e.map w) Q₀ F₀)
    (space : M.IsFunctionSpace J S (e.map w) κ)
    (vec : M.IsSetFunctionFromTo J V (e.map B) S)
    (law : ScaleCoordinateLimit (e.map w) κ (e.map B) V)
    (code : GhJoinedScaleCode W e w R B K V)
    (old : AnchorWords Z (e.map w) (e.map R) (e.map B) Q₀ U₀ A₀)
    (zip : ∀ x q g, Rd_entry_d x q A₀ → Rd_entry_d x g V → Td_zip_d x g q)
    (least : ∀ x q, Rd_entry_d x q A₀ → GhChartLeftmost Z (e.map w) Q₀ F₀ T₀ x q)
    (pos : ∀ x, M.mem x (e.map B) ↔ Tp_projection_d J (e.map w) (e.map w) Q₀ F₀ T₀ x) :
    ∃ θ P F T U A : N.Domain, N.IsOrdinal θ ∧ N.IsCartesianProduct I P w θ ∧
      Fseq_space_d I w P F ∧ AnchorWords W w R B P U A ∧ GhNormTree (M:=N) F A T ∧
      ColumnAgreement (N:=M) (e.map B) A₀ (e.map A) ∧
      (∀ x q, Rd_entry_d x q A → GhChartLeftmost W w P F T x q) ∧
      (∀ x, Tp_projection_d I w w P F T x ↔ N.mem x B) := by
  obtain ⟨θ,P,F,T,U,A,ot,pr,fs,new,tree,col⟩ :=
    actual_cross_norm_compiler W Z e real sub ord space vec law code old zip
  have new' := gh_compiler_anchors_image W Z e pr new
  have tree' := gh_compiler_normtree_image W Z e new tree
  have pr' : M.IsCartesianProduct J (e.map P) (e.map w) (e.map θ) :=
    image_product_l e.map e.inj e.full pr
  have fs' := image_fseq_l W Z e.map e.inj e.full real.1 upper.1 fs
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have least' x q (xq : Rd_entry_d x q A) : GhChartLeftmost W w P F T x q := by
    have lb := normalized_anchor_is_leftmost Z upper.1 pair₀ pr' fs₀ fs' old new' least tree' col
      ((rd x q A).mp xq)
    have nb : GhChartBranch W w P F T x q :=
      ⟨new.typ _ _ xq,fun t tf ts => (tree t).mpr ⟨tf,x,q,xq,ts⟩,new.left _ _ xq⟩
    exact gh_leftmost_image_reflect W Z e pr nb lb
  refine ⟨θ,P,F,T,U,A,ot,pr,fs,new,tree,col,least',fun x => ⟨?_,?_⟩⟩
  · rintro ⟨p,pf,path,pl⟩
    have pb : GhChartBranch W w P F T x p := ⟨pf,path,pl⟩
    have pM := gh_compiler_branch_image W Z e pr pb
    have eqv := fun {i c d a b} => @anchor_letters_agree _ Z (e.map w) (e.map R) (e.map B)
      κ (e.map θ) Q₀ (e.map P) U₀ (e.map U) A₀ (e.map A) i c d a b pair₀ pr' old new' col
    obtain ⟨q,qb,_⟩ := normalized_branch_pulls_back Z upper.1 fs₀ fs' old new' tree'
      (fun t b h => (least t b h).1.2.1) (fun _ _ _ _ g g' => (eqv g g').mpr rfl) pM
    exact e.mem.mp ((pos (e.map x)).mpr ⟨q,qb⟩)
  · intro xb
    obtain ⟨q,_,xq⟩ := new.fn.2.2 x xb
    exact ⟨q,(least' x q xq).1⟩

/-- Across the actual ambient/trace inclusion, equality of any two
native assigned finite prefixes is exactly equality of the ambient
old prefixes. This is the source-specific incidence equality that
remains to be transferred further down into the original principal N. -/
theorem actual_cross_prefix_equality {w R B θ P U A x y q' p' n s' t' : N.Domain}
    {κ Q₀ U₀ A₀ q p s t : M.Domain}
    (_real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R))
    (pr : N.IsCartesianProduct I P w θ) (pr₀ : M.IsCartesianProduct J Q₀ (e.map w) κ)
    (old : AnchorWords Z (e.map w) (e.map R) (e.map B) Q₀ U₀ A₀)
    (new : AnchorWords W w R B P U A)
    (col : ColumnAgreement (N:=M) (e.map B) A₀ (e.map A))
    (nw : N.mem n w)
    (xq : Rd_entry_d (e.map x) q A₀) (yp : Rd_entry_d (e.map y) p A₀)
    (xq' : Rd_entry_d x q' A) (yp' : Rd_entry_d y p' A)
    (sq : M.IsRestrictionOf J s q (e.map n)) (tp : M.IsRestrictionOf J t p (e.map n))
    (sq' : N.IsRestrictionOf I s' q' n) (tp' : N.IsRestrictionOf I t' p' n) :
    s=t ↔ s'=t' := by
  have new' := gh_compiler_anchors_image W Z e pr new
  have pr' : M.IsCartesianProduct J (e.map P) (e.map w) (e.map θ) :=
    image_product_l e.map e.inj e.full pr
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have S := image_restriction_l W Z e.map e.inj e.full (new.typ _ _ xq').1.1 sq'
  have T := image_restriction_l W Z e.map e.inj e.full (new.typ _ _ yp').1.1 tp'
  have eq := normalized_prefix_equality Z upper.1 pr₀ pr' old new' col
    (e.mem.mpr nw) xq ((rd x q' A).mp xq') yp ((rd y p' A).mp yp') sq tp S T
  exact eq.trans ⟨fun h => e.inj h,congrArg e.map⟩

#print axioms actual_cross_prefix_equality
#print axioms actual_cross_norm_leftmost
#print axioms actual_cross_norm_compiler
end UltimateL.Intro.RankMarker
