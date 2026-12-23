import UltimateL_WoodinGHLeastWords
import YesMetaZFC.SetTheory.Ord.OrderType
import UltimateL_WoodinLeftmostScaleNorms
import UltimateL_WoodinGHSuslinNarrow

/-! One common ordinal ranking of finite norm prefixes. The length
is ordered first, and words of every fixed length are compared by
the existing native lexicographic ordering. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSLengthLex / ghMSLengthLex_m (w P a b) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ m ∈ w, Fn0_d(n,P,a) ∧ Fn0_d(m,P,b) ∧
    (n ∈ m ∨ (Formula.satisfies_extensionalEq_iff_eq(n,m) ∧ GhBefore(w,a,b)))⟫

include Z in
private theorem ms_length_lex_iff {w P a b n m : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (af : Fn0_d n P a) (bf : Fn0_d m P b) :
    GhMSLengthLex (M := M) w P a b ↔ M.mem n m ∨ (n = m ∧ GhBefore (M := M) w a b) := by
  constructor
  · rintro ⟨i,_,j,_,af',bf',r⟩
    obtain rfl := af.domain_eq_l Z.1 af'
    obtain rfl := bf.domain_eq_l Z.1 bf'
    exact r
  · exact fun h => ⟨n,nw,m,mw,af,bf,h⟩

set_option maxHeartbeats 1600000 in
theorem gh_ms_length_lex_wellorder {w P W : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal P)
    (words : ∀ a, M.mem a W → ∃ n, M.mem n w ∧ Fn0_d n P a) :
    ∃ L, M.IsSetCodedWellOrder J L W ∧
      ∀ a b, Rd_entry_d a b L ↔ M.mem a W ∧ M.mem b W ∧ GhMSLengthLex (M := M) w P a b := by
  let o := hw.isOrdinal K
  obtainₛ L,lr,read := ⟪a,b ∈ W | GhMSLengthLex(w,P,a,b)⟫ using J
  refine ⟨L,⟨⟨lr.1,⟨?_,?_⟩,?_⟩,?_⟩,read⟩
  · intro a aw aa
    obtain ⟨n,nw,af⟩ := words a aw
    rcases (ms_length_lex_iff Z nw nw af af).mp ((read a a).mp aa).2.2 with h|⟨_,i,_,_,v,iv,no⟩
    · exact KP.mem_irrefl_d K n h
    · exact KP.mem_irrefl_d K v (no v iv)
  · intro a aw b bw c cw ab bc
    obtain ⟨n,nw,af⟩ := words a aw
    obtain ⟨m,mw,bf⟩ := words b bw
    obtain ⟨l,lw,cf⟩ := words c cw
    refine (read a c).mpr ⟨aw,cw,(ms_length_lex_iff Z nw lw af cf).mpr ?_⟩
    rcases (ms_length_lex_iff Z nw mw af bf).mp ((read a b).mp ab).2.2 with h|⟨eq,h⟩
    · rcases (ms_length_lex_iff Z mw lw bf cf).mp ((read b c).mp bc).2.2 with k|⟨eq,_⟩
      · exact .inl ((o.mem lw).transitive m k n h)
      · exact .inl (eq ▸ h)
    · rcases (ms_length_lex_iff Z mw lw bf cf).mp ((read b c).mp bc).2.2 with k|⟨eq',k⟩
      · exact .inl (eq.symm ▸ k)
      · exact .inr ⟨eq.trans eq',gh_before_trans Z hw ord words cw h k⟩
  · intro a aw b bw
    obtain ⟨n,nw,af⟩ := words a aw
    obtain ⟨m,mw,bf⟩ := words b bw
    have left := (ms_length_lex_iff Z nw mw af bf).mpr
    have right := (ms_length_lex_iff Z mw nw bf af).mpr
    rcases KP.ordinal_trichotomy_l K (o.mem nw) (o.mem mw) with eq|nm|mn
    · rcases gh_before_cases Z ord words aw bw o with same | ab | ba
      · have tf := fn0_function_l K af
        have uf := fn0_function_l K bf
        have same' := tf.1.1.eq_of_pairMember_iff Z.1 uf.1.1 (fun i d => ⟨fun v =>
          (same i (o.transitive n nw i (tf.input_mem_of_pairMember v)) d).mp v,
          fun v => (same i (o.transitive m mw i (uf.input_mem_of_pairMember v)) d).mpr v⟩)
        exact .inl (same' ▸ fun _ => Iff.rfl)
      · exact .inr (.inl ((read a b).mpr ⟨aw,bw,left (.inr ⟨eq,ab⟩)⟩))
      · exact .inr (.inr ((read b a).mpr ⟨bw,aw,right (.inr ⟨eq.symm,ba⟩)⟩))
    · exact .inr (.inl ((read a b).mpr ⟨aw,bw,left (.inl nm)⟩))
    · exact .inr (.inr ((read b a).mpr ⟨bw,aw,right (.inl mn)⟩))
  · rintro D sub ⟨a,aD⟩
    obtainₛ H,h := ⟪n ∈ w | ∃ u ∈ D, Fn0_d(n,P,u)⟫
    obtain ⟨m,mw,af⟩ := words a (sub a aD)
    obtain ⟨n,nh,min⟩ := KP.mem_minimal_exists_d K ⟨m,(h m).mpr ⟨mw,a,aD,af⟩⟩
    obtain ⟨nw,b,bD,bf⟩ := (h n).mp nh
    obtainₛ C,cr := ⟪u ∈ D | Fn0_d(n,P,u)⟫
    obtain ⟨R,kb⟩ := gh_kb_exists Z w C
    have car u (uc : M.mem u C) : ∃ k, M.mem k w ∧ Fn0_d k P u := ⟨n,nw,((cr u).mp uc).2⟩
    have order : M.IsSetCodedWellOrder J R C := by
      refine gh_kb_wellorder Z hw ord car kb (fun t tf lim => ?_)
      obtain ⟨q,nq,qw⟩ := hw.1.2 n nw
      obtain ⟨u,uc,same⟩ := lim q qw
      obtain ⟨v,_,nv⟩ := tf.2.1 n nw
      have un := ((cr u).mp uc).2
      exact KP.mem_irrefl_d K n (un.bound_l ((same n nq.predecessor_mem v).mpr nv)).1
    obtain ⟨u,uc,least⟩ := order.2 C (fun _ h => h) ⟨b,(cr b).mpr ⟨bD,bf⟩⟩
    obtain ⟨ud,uf⟩ := (cr u).mp uc
    refine ⟨u,ud,fun v vd => ?_⟩
    obtain ⟨j,jw,vf⟩ := words v (sub v vd)
    rcases KP.ordinal_trichotomy_l K (o.mem nw) (o.mem jw) with eq|nj|jn
    · obtain rfl := eq
      rcases least v ((cr v).mpr ⟨vd,vf⟩) with eq|lt
      · exact .inl eq
      · exact .inr ((read u v).mpr ⟨sub u ud,sub v vd,
          (ms_length_lex_iff Z nw nw uf vf).mpr (.inr ⟨rfl,((gh_kb_read Z kb).mp lt).2.2⟩)⟩)
    · exact .inr ((read u v).mpr ⟨sub u ud,sub v vd,(ms_length_lex_iff Z nw jw uf vf).mpr (.inl nj)⟩)
    · exact (min j ((h j).mpr ⟨jw,v,vd,vf⟩) jn).elim

set_option maxHeartbeats 1000000 in
theorem gh_ms_length_lex_rank {w P W : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal P)
    (words : ∀ a, M.mem a W → ∃ n, M.mem n w ∧ Fn0_d n P a) :
    ∃ η F, M.IsOrdinal η ∧ M.IsSetBijectionFromTo J F W η ∧
      ∀ a b i j, Rd_entry_d a i F → Rd_entry_d b j F → (GhMSLengthLex (M := M) w P a b ↔ M.mem i j) := by
  obtain ⟨L,order,read⟩ := gh_ms_length_lex_wellorder Z hw ord words
  obtain ⟨η,typ,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have oη := typ.isOrdinal Z J order
  obtain ⟨F,fc,fr⟩ := typ
  have fn : M.IsSetFunctionFromTo J F W η := by
    refine ⟨fc.1,fc.2.1,?_⟩
    intro a aw
    obtain ⟨i,ai⟩ := (fc.2.1 a).mp aw
    exact ⟨i,(fr i).mpr ⟨a,ai⟩,ai⟩
  refine ⟨η,F,oη,⟨⟨fn,?_⟩,?_⟩,?_⟩
  · intro a b i ai bi
    apply Classical.byContradiction
    intro ne
    rcases order.1.2.2 a (fn.input_mem_of_pairMember ai) b (fn.input_mem_of_pairMember bi) with eq|lt|lt
    · exact ne (Z.1.eq_of_same_members a b eq)
    · exact KP.mem_irrefl_d K i ((fc.relation_iff_mem Z J order ai bi).mp lt)
    · exact KP.mem_irrefl_d K i ((fc.relation_iff_mem Z J order bi ai).mp lt)
  · intro i iη
    obtain ⟨a,ai⟩ := (fr i).mp iη
    exact ⟨a,fn.input_mem_of_pairMember ai,ai⟩
  · intro a b i j ai bj
    exact ((read a b).trans ((and_iff_right (fn.input_mem_of_pairMember ai)).trans
      (and_iff_right (fn.input_mem_of_pairMember bj)))).symm.trans (fc.relation_iff_mem Z J order ai bj)


/- A lexical comparison of two longer prefixes either stays strict
or becomes equality when shortened. Both short words have exactly
the same internal length. -/
set_option maxHeartbeats 1500000 in
theorem gh_ms_lex_shortens {w P n x y u v : M.Domain} (hw : M.IsOmega w) (nw : M.mem n w)
    (xf : Fn0_d n P x) (yf : Fn0_d n P y) (uf : M.IsSetFunction J u) (vf : M.IsSetFunction J v)
    (xu : M.MemberSubset x u) (yv : M.MemberSubset y v) (lt : GhBefore (M := M) w u v) :
    x = y ∨ GhBefore (M := M) w x y := by
  have ord := hw.isOrdinal K
  have xcut := (ds_restrict_iff_l J (fn0_function_l K xf) uf).mpr xu
  have ycut := (ds_restrict_iff_l J (fn0_function_l K yf) vf).mpr yv
  obtain ⟨i,iw,agree,a,ia,lower⟩ := lt
  by_cases in' : M.mem i n
  · refine .inr ⟨i,iw,?_,a,(xcut.2 i a).mpr ⟨in',ia⟩,fun b ib => lower b ((ycut.2 i b).mp ib).2⟩
    intro k ki b
    have kn := (ord.mem nw).transitive i in' k ki
    exact ((xcut.2 k b).trans (and_iff_right kn)).trans ((agree k ki b).trans
      ((ycut.2 k b).trans (and_iff_right kn)).symm)
  · have below k (kn : M.mem k n) : M.mem k i := by
      rcases KP.ordinal_trichotomy_l K (ord.mem nw) (ord.mem iw) with eq|ni|h
      · exact eq ▸ kn
      · exact (ord.mem iw).transitive n ni k kn
      · exact (in' h).elim
    refine .inl ((fn0_function_l K xf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K yf).1.1
      (fun k b => ?_))
    constructor
    · intro kb
      have kn := (xf.bound_l kb).1
      exact (ycut.2 k b).mpr ⟨kn,(agree k (below k kn) b).mp ((xcut.2 k b).mp kb).2⟩
    · intro kb
      have kn := (yf.bound_l kb).1
      exact (xcut.2 k b).mpr ⟨kn,(agree k (below k kn) b).mpr ((ycut.2 k b).mp kb).2⟩

set_predicate GhMSSourcePrefixValue / ghMSSourcePrefixValue_m (P G J₀ d x a) in M using J, Z.1 :=
  ⟪∃ h p, rd_entry0_sat_l(x,h,G) ∧ Fn0_d(d,P,p) ∧ Formula.satisfies_isRestriction_iff(p,h,d) ∧
    rd_entry0_sat_l(p,a,J₀)⟫

private set_predicate GhMSSourceRow / ghMSSourceRow_m (E P G J₀ d V) in M using Z :=
  ⟪∀ x a, rd_entry0_sat_l(x,a,V) ↔ x ∈ E ∧ GhMSSourcePrefixValue(P,G,J₀,d,x,a)⟫

/- A uniformly selected ω-family of genuine source norms on E.
At level d the norm is the native ordinal rank of the d-prefix of the
selected ordinal witness; its underlying witness graph is unchanged. -/
set_option maxHeartbeats 1800000 in
theorem gh_ms_source_norm_table {w E P G T : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal P)
    (graph : M.IsSetFunctionFromTo J G E T) (paths : ∀ x h, Rd_entry_d x h G → Fn0_d w P h) :
    ∃ W δ J₀ Y N, Fseq_space_d J w P W ∧ M.IsOrdinal δ ∧ M.IsSetBijectionFromTo J J₀ W δ ∧
      (∀ p q a b, Rd_entry_d p a J₀ → Rd_entry_d q b J₀ → (GhMSLengthLex (M := M) w P p q ↔ M.mem a b)) ∧
      M.IsFunctionSpace J Y E δ ∧ M.IsSetFunctionFromTo J N w Y ∧
      ∀ d V x a, Rd_entry_d d V N → (Rd_entry_d x a V ↔ M.mem x E ∧ GhMSSourcePrefixValue Z P G J₀ d x a) := by
  obtain ⟨W,space⟩ := ZF.fseq_space_exists_l J Z hw P
  obtain ⟨δ,J₀,oδ,jf,rank⟩ := gh_ms_length_lex_rank Z hw ord (W := W) (fun a aw =>
    ((space a).mp aw).imp (fun n ⟨nw,af⟩ => ⟨nw,fn0_of_function_l K af⟩))
  obtain ⟨Y,ySpace⟩ := ZF.exists_functionSpace Z J E δ
  obtainₛ N,nf,read := ⟪d ∈ w ↦ V ∈ Y | V ∈ Y ∧ GhMSSourceRow(E,P,G,J₀,d,V)⟫ using J
  case total =>
    intro d dw
    obtainₛ (point) V,vf,vr := ⟪x ∈ E ↦ a ∈ δ | GhMSSourcePrefixValue(P,G,J₀,d,x,a)⟫ using J
    case value =>
      intro x xe
      obtain ⟨h,_,xh⟩ := graph.2.2 x xe
      obtain ⟨p,pf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K (paths x h xh)) dw
      obtain ⟨a,aδ,pa⟩ := jf.1.1.2.2 p ((space p).mpr ⟨d,dw,pf⟩)
      refine ⟨a,aδ,⟨h,p,xh,fn0_of_function_l K pf,cut,pa⟩,?_⟩
      rintro b ⟨h',q,xh',_,cut',qb⟩
      obtain rfl := graph.1.2 _ _ _ xh' xh
      obtain rfl := cut'.eq Z.1 cut
      exact jf.1.1.1.2 _ _ _ pa qb
    exact ⟨V,(ySpace V).mpr vf,vr⟩
  case unique =>
    rintro d _ V W' ⟨vy,vr⟩ ⟨wy,wr⟩
    exact ((ySpace V).mp vy).1.1.eq_of_pairMember_iff Z.1 ((ySpace W').mp wy).1.1
      (fun x a => (vr x a).trans (wr x a).symm)
  exact ⟨W,δ,J₀,Y,N,space,oδ,jf,rank,ySpace,nf,fun d V x a dv => ((read d V).mp dv).2.2 x a⟩


/- Going to a longer norm never reverses a strict comparison already
visible at a shorter prefix. This is exactly the implication needed
when a same-source comparison is reused at a lower norm index. -/
set_option maxHeartbeats 1600000 in
theorem gh_ms_source_value_shortens {w E P T G W δ J₀ n m x y a b c d : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w) (le : M.MemberSubset n m)
    (graph : M.IsSetFunctionFromTo J G E T)
    (code : M.IsSetBijectionFromTo J J₀ W δ)
    (rank : ∀ p q a b, Rd_entry_d p a J₀ → Rd_entry_d q b J₀ → (GhMSLengthLex (M := M) w P p q ↔ M.mem a b))
    (xn : GhMSSourcePrefixValue Z P G J₀ n x a) (yn : GhMSSourcePrefixValue Z P G J₀ n y b)
    (xm : GhMSSourcePrefixValue Z P G J₀ m x c) (ym : GhMSSourcePrefixValue Z P G J₀ m y d)
    (older : c = d ∨ M.mem c d) : a = b ∨ M.mem a b := by
  obtain ⟨h,p,xh,pf,pc,pa⟩ := xn
  obtain ⟨k,q,yk,qf,qc,qb⟩ := yn
  obtain ⟨h',u,xh',uf,uc,up⟩ := xm
  obtain ⟨k',v,yk',vf,vc,vp⟩ := ym
  obtain rfl := graph.1.2 _ _ _ xh' xh
  obtain rfl := graph.1.2 _ _ _ yk' yk
  have ps := ds_prefix_mono_l J (fn0_function_l K pf) (fn0_function_l K uf).1 pc uc le
  have qs := ds_prefix_mono_l J (fn0_function_l K qf) (fn0_function_l K vf).1 qc vc le
  rcases older with eq|older
  · obtain rfl := code.1.2 _ _ _ up (eq.symm ▸ vp)
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K pf) (fn0_function_l K uf).1).mpr ps).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K qf) (fn0_function_l K vf).1).mpr qs)
    exact .inl (code.1.1.1.2 _ _ _ pa qb)
  · have uv := ((ms_length_lex_iff Z mw mw uf vf).mp ((rank u v c d up vp).mpr older)).resolve_left
      (KP.mem_irrefl_d K m)
    rcases gh_ms_lex_shortens Z hw nw pf qf (fn0_function_l K uf).1 (fn0_function_l K vf).1 ps qs uv.2 with eq|small
    · obtain rfl := eq
      exact .inl (code.1.1.1.2 _ _ _ pa qb)
    · exact .inr ((rank p q a b pa qb).mp ((ms_length_lex_iff Z nw nw pf qf).mpr (.inr ⟨rfl,small⟩)))


/-- The original source scale data required by the common payoff chart.
Unlike an arbitrary collection of prewellorderings, the actual table
below reads the successive lexical prefixes of one canonical witness. -/
structure GhMSOriginalSource (w E P W δ J₀ Y N G H : M.Domain) : Prop where
  witness : M.IsSetFunctionFromTo J G E H
  paths : ∀ x h, Rd_entry_d x h G → Fn0_d w P h
  limit : ScaleCoordinateLimit w P E G
  alphabet : Fseq_space_d J w P W
  ordinal : M.IsOrdinal δ
  code : M.IsSetBijectionFromTo J J₀ W δ
  lex : ∀ p q a b, Rd_entry_d p a J₀ → Rd_entry_d q b J₀ → (GhMSLengthLex (M := M) w P p q ↔ M.mem a b)
  space : M.IsFunctionSpace J Y E δ
  table : M.IsSetFunctionFromTo J N w Y
  read : ∀ d V x a, Rd_entry_d d V N → (Rd_entry_d x a V ↔ M.mem x E ∧ GhMSSourcePrefixValue Z P G J₀ d x a)

/- From the given ordinary positive Suslin tree, actually construct
the uniform φ_d family. No OD assumption, scale, or source ranking
is supplied, and no other Suslin tree is selected. -/
set_option maxHeartbeats 1300000 in
theorem gh_ms_original_source_of_suslin {w R E P : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal P) (sub : M.MemberSubset E R)
    (proj : GhOrdinaryProjection Z w P E) :
    ∃ W δ J₀ Y N G H, GhMSOriginalSource Z w E P W δ J₀ Y N G H := by
  obtain ⟨Q,Fs,T,pair,fs,_,read⟩ := proj
  obtain ⟨U,G,H,space,gf,ru,lim⟩ := leftmost_norm_vector_function Z real.1 ord pair fs
  have eq : U = E := by
    refine Z.1.eq_of_same_members U E (fun x => ?_)
    constructor
    · intro xu
      have hp := (ru x).mp xu
      have xf : M.IsSetFunctionFromTo J x w w := hp.elim (fun _ h => h.2.2.1)
      exact (read x (fn0_of_function_l K xf)).mp hp
    · intro xe
      exact (ru x).mpr ((read x (fn0_of_function_l K ((real.2 x).mp (sub x xe)))).mpr xe)
  subst U
  have path x h (xh : Rd_entry_d x h G) := fn0_of_function_l K ((space h).mp (gf.output_mem_of_pairMember xh))
  obtain ⟨W,δ,J₀,Y,N,words,oδ,jf,lex,ys,nf,rf⟩ := gh_ms_source_norm_table Z real.1 ord gf path
  exact ⟨W,δ,J₀,Y,N,G,H,gf,path,lim,words,oδ,jf,lex,ys,nf,rf⟩

/- This native field is the comparison monotonicity used by the
fixed-source-norm child recursion and the scale limit argument. -/
set_option maxHeartbeats 1100000 in
theorem gh_ms_original_source_compare {w E P W δ J₀ Y N G H n m V V' x y a b c d : M.Domain}
    (hw : M.IsOmega w) (source : GhMSOriginalSource Z w E P W δ J₀ Y N G H)
    (le : M.MemberSubset n m) (nv : Rd_entry_d n V N) (mv' : Rd_entry_d m V' N)
    (xa : Rd_entry_d x a V) (yb : Rd_entry_d y b V) (xc : Rd_entry_d x c V') (yd : Rd_entry_d y d V')
    (older : c = d ∨ M.mem c d) : a = b ∨ M.mem a b :=
  gh_ms_source_value_shortens Z hw (source.table.input_mem_of_pairMember nv)
    (source.table.input_mem_of_pairMember mv') le source.witness source.code source.lex
    ((source.read n V x a nv).mp xa).2 ((source.read n V y b nv).mp yb).2
    ((source.read m V' x c mv').mp xc).2 ((source.read m V' y d mv').mp yd).2 older

#print axioms gh_ms_length_lex_wellorder
#print axioms gh_ms_length_lex_rank
#print axioms gh_ms_lex_shortens
#print axioms gh_ms_source_norm_table
#print axioms gh_ms_source_value_shortens
#print axioms gh_ms_original_source_of_suslin
#print axioms gh_ms_original_source_compare
end UltimateL.Intro.RankMarker
