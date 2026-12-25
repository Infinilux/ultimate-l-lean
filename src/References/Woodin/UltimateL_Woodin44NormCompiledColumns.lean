import UltimateL_Woodin44NormAnchorBranch
import UltimateL_WoodinLeftmostScaleNorms

/-! Rebuild the source compiler with the actual order-reflecting column
map exposed, for the semiscale of the given tree's least branches. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K

private set_predicate ActualAllWordRanks / actualAllWordRanks_m (w G u t) in N :=
  ⟪∀ i p, rd_entry0_sat_l(i,p,t) ↔ i ∈ w ∧ GhWordRank(G,u,i,p)⟫

theorem actual_compiler_words {w R B X θ P G : N.Domain}
    (real : Baire_d I w R) (sub : N.MemberSubset B R)
    (xp : N.IsCartesianProduct I X w B) (prod : N.IsCartesianProduct I P w θ)
    (fn : N.IsSetFunctionFromTo I G X θ) :
    ∃ T D, N.IsFunctionSpace I T w P ∧ N.IsSetFunctionFromTo I D B T ∧
      (∀ u t i p, Rd_entry_d u t D → (Rd_entry_d i p t ↔ N.mem i w ∧ GhWordRank (N:=N) G u i p)) ∧
      (∀ u t, Rd_entry_d u t D → N.IsLeftFunctionProjection I u t w w) := by
  obtain ⟨T,space⟩ := ZF.exists_functionSpace W I w P
  have uv {u i} (ub : N.mem u B) (iw : N.mem i w) :
      ∃ p, N.mem p P ∧ GhWordRank (N:=N) G u i p ∧ ∀ q, GhWordRank (N:=N) G u i q → p = q := by
    have uf := (real.2 u).mp (sub u ub)
    obtain ⟨d,dw,id⟩ := uf.2.2 i iw
    obtain ⟨k,ku⟩ := I.total i u
    obtain ⟨r,rt,kr⟩ := fn.2.2 k ((xp k).mpr ⟨i,iw,u,ub,ku⟩)
    obtain ⟨p,pd⟩ := I.total d r
    refine ⟨p,(prod p).mpr ⟨d,dw,r,rt,pd⟩,⟨d,r,k,pd,id,ku,kr⟩,?_⟩
    rintro q ⟨d',r',k',qd,id',ku',kr'⟩
    obtain rfl := uf.1.2 _ _ _ id id'
    obtain rfl := I.unique ku ku'
    obtain rfl := fn.1.2 _ _ _ kr kr'
    exact I.unique pd qd
  obtainₛ D,df,read := ⟪u ∈ B ↦ t ∈ T | t ∈ T ∧ ActualAllWordRanks(w,G,u,t)⟫ using I
  case total =>
    intro u ub
    obtainₛ (point) t,tf,rd := ⟪i ∈ w ↦ p ∈ P | GhWordRank(G,u,i,p)⟫ using I
    case value =>
      intro i iw
      obtain ⟨p,pp,good,unique⟩ := uv ub iw
      exact ⟨p,pp,good,fun q g => unique q g⟩
    exact ⟨t,(space t).mpr tf,rd⟩
  case unique =>
    rintro u _ t v ⟨tt,rd⟩ ⟨vt,rd'⟩
    exact ((space t).mp tt).1.1.eq_of_pairMember_iff W.1 ((space v).mp vt).1.1
      (fun i p => (rd i p).trans (rd' i p).symm)
  have word u t i p (ut : Rd_entry_d u t D) := ((read u t).mp ut).2.2 i p
  refine ⟨T,D,space,df,word,?_⟩
  intro u t ut
  have uf := (real.2 u).mp (sub u (df.input_mem_of_pairMember ut))
  refine ⟨uf,fun i d => ⟨?_,?_⟩⟩
  · intro id
    obtain ⟨p,_,g,_⟩ := uv (df.input_mem_of_pairMember ut) (uf.input_mem_of_pairMember id)
    obtain ⟨d',r,k,pd,id',ku,kr⟩ := g
    obtain rfl := uf.1.2 _ _ _ id id'
    exact ⟨p,r,(word u t i p ut).mpr ⟨uf.input_mem_of_pairMember id,d,r,k,pd,id,ku,kr⟩,pd⟩
  · rintro ⟨p,r,ip,pd⟩
    obtain ⟨_,d',_,_,p',id',_,_⟩ := (word u t i p ut).mp ip
    exact (I.injective p' pd).1 ▸ id'


/-- Every old anchor is a literal canonical paired branch. The vectors
are precisely its right coordinates, not an arbitrary limit witness. -/
theorem actual_least_anchor_words {w R κ Q F T E : N.Domain}
    (real : Baire_d I w R) (oκ : N.IsOrdinal κ)
    (pair : N.IsCartesianProduct I Q w κ) (fs : Fseq_space_d I w Q F)
    (pos : ∀ x, N.mem x E ↔ Tp_projection_d I w w Q F T x) :
    ∃ S V U B, N.IsFunctionSpace I S w κ ∧ N.IsSetFunctionFromTo I V E S ∧
      ScaleCoordinateLimit w κ E V ∧ AnchorWords W w R E Q U B ∧
      (∀ x q, Rd_entry_d x q B → GhChartLeftmost W w Q F T x q) ∧
      (∀ x q g, Rd_entry_d x q B → Rd_entry_d x g V → Td_zip_d x g q) := by
  obtain ⟨E',V,S,sp,vf,dom,lim,rd⟩ :=
    leftmost_norm_vector_function_with_read W (T:=T) real.1 oκ pair fs
  have eq : E'=E := W.1.eq_of_same_members _ _ fun x => (dom x).trans (pos x).symm
  subst E'
  obtain ⟨U,us⟩ := ZF.exists_functionSpace W I w Q
  obtainₛ B,bf,read := ⟪x ∈ E ↦ q ∈ U | GhChartLeftmost(w,Q,F,T,x,q)⟫ using I
  case total =>
    intro x xE
    exact gh_chart_leftmost_exists W real.1 oκ pair fs ((pos x).mp xE)
  case unique =>
    intro x _ q q' h h'
    exact gh_chart_leftmost_unique W real.1 oκ pair h h'
  case bound =>
    intro x q _ l
    exact (us q).mpr l.1.1
  have left x q (xq : Rd_entry_d x q B) : GhChartLeftmost W w Q F T x q := ((read _ _).mp xq).2
  refine ⟨S,V,U,B,sp,vf,lim,⟨bf,fun _ _ h => (left _ _ h).1.1,
    fun _ _ h => (left _ _ h).1.2.2,fun x hx => ?_⟩,left,?_⟩
  · obtain ⟨q,l⟩ := gh_chart_leftmost_exists W real.1 oκ pair fs ((pos x).mp hx)
    exact (real.2 x).mpr l.1.2.2.1
  · intro x q g xq xg
    obtain ⟨_,b,bl,bz⟩ := (rd _ _).mp xg
    exact (gh_chart_leftmost_unique W real.1 oκ pair bl (left _ _ xq)) ▸ bz

/-- Partial change-of-alphabet diagram. It is defined on precisely the
realized pairs of letters; no codes for unused ordinal labels are needed. -/
def ColumnAgreement (E B B' : N.Domain) : Prop :=
  ∀ i c d c' d' z a z' a' t b t' b', AnchorDigit E B B' i c d →
    AnchorDigit E B B' i c' d' → KPair_d N c z a → KPair_d N c' z' a' →
    KPair_d N d t b → KPair_d N d' t' b' →
    z=t ∧ z'=t' ∧ (a=a' ↔ b=b') ∧ (N.mem a a' ↔ N.mem b b')

/-- The actual same-column comparison normalization. We keep the very
witnesses used by gh_native_norm_ranks, gh_make_norm_words and
gh_norm_tree, not an unrelated tree with the same projection. -/
theorem actual_norm_compiler_columns {w R κ Q F T E : N.Domain}
    (real : Baire_d I w R) (oκ : N.IsOrdinal κ)
    (pair : N.IsCartesianProduct I Q w κ) (fs : Fseq_space_d I w Q F)
    (pos : ∀ x, N.mem x E ↔ Tp_projection_d I w w Q F T x) :
    ∃ S V U B θ Q' F' T' U' B', N.IsFunctionSpace I S w κ ∧
      N.IsSetFunctionFromTo I V E S ∧ ScaleCoordinateLimit w κ E V ∧
      AnchorWords W w R E Q U B ∧ (∀ x q, Rd_entry_d x q B → GhChartLeftmost W w Q F T x q) ∧
      N.IsOrdinal θ ∧ N.IsCartesianProduct I Q' w θ ∧ Fseq_space_d I w Q' F' ∧
      AnchorWords W w R E Q' U' B' ∧ GhNormTree (M:=N) F' B' T' ∧
      ColumnAgreement (N:=N) E B B' := by
  classical
  obtain ⟨S,V,U,B,sp,vf,lim,old,least,zip⟩ := actual_least_anchor_words W real oκ pair fs pos
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct W I w E
  obtain ⟨H,hf,_law,get⟩ := gh_external_scale_table W real.1 xp sp vf lim
  obtainₛ L,_lr,edges := ⟪p,q ∈ X | ∃ i ∈ w, ∃ x ∈ E, ∃ y ∈ E,
    kpair0_sat_l(p,i,x) ∧ kpair0_sat_l(q,i,y) ∧ ∃ a b,
    rd_entry0_sat_l(p,a,H) ∧ rd_entry0_sat_l(q,b,H) ∧ a ∈ b⟫ using I
  let row (p : N.Domain) := if h : ∃ i x, KPair_d N p i x then h.choose else w
  have tag {p i x} (px : KPair_d N p i x) : row p = i := by
    have ex : ∃ j v, KPair_d N p j v := ⟨i,x,px⟩
    simpa only [row,dite_eq_left ex] using (I.injective ex.choose_spec.choose_spec px).1
  let e : FullMap N N := ⟨id,Function.injective_id,fun _ _ => ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨_,hx,rfl⟩ => hx⟩⟩
  have cmp : GhRowNormComparison e X L H row := by
    intro p q a b px qx pa qb
    change Rd_entry_d p a H at pa
    change Rd_entry_d q b H at qb
    obtain ⟨i,iw,x,xE,pix⟩ := (xp p).mp px
    obtain ⟨j,jw,y,yE,qjy⟩ := (xp q).mp qx
    rw [tag pix, tag qjy]
    constructor
    · intro pq
      obtain ⟨_,_,k,_,t,_,t',_,p',q',a',b',pa',qb',h⟩ := (edges p q).mp pq
      exact ⟨(I.injective pix p').1.trans (I.injective qjy q').1.symm,
        hf.1.2 _ _ _ pa' pa ▸ hf.1.2 _ _ _ qb' qb ▸ h⟩
    · rintro ⟨rfl,h⟩
      exact (edges _ _).mpr ⟨px,qx,i,iw,x,xE,y,yE,pix,qjy,a,b,pa,qb,h⟩
  obtain ⟨θ,G,ot,gf,_,ordread⟩ := gh_native_norm_ranks W W e oκ hf cmp
  obtain ⟨Q',pr⟩ := ZF.exists_cartesianProduct W I w θ
  obtain ⟨U',B',space,newfn,wd,newleft⟩ := actual_compiler_words W real old.real xp pr gf
  obtain ⟨F',fs'⟩ := ZF.fseq_space_exists_l I W real.1 Q'
  obtain ⟨T',_,nodes⟩ := gh_norm_tree W F' B'
  have new : AnchorWords W w R E Q' U' B' := ⟨newfn,fun _ _ h =>
    (space _).mp (newfn.output_mem_of_pairMember h),newleft,old.real⟩
  have key {i c d} (link : AnchorDigit E B B' i c d) :
      ∃ x z a b k, KPair_d N c z a ∧ KPair_d N d z b ∧ KPair_d N k i x ∧
        Rd_entry_d k a H ∧ Rd_entry_d k b G := by
    obtain ⟨x,xE,q,q',xq,xq',ic,id⟩ := link
    obtain ⟨g,_,xg⟩ := vf.2.2 x xE
    obtain ⟨z,a,iz,ia,ca⟩ := (zip _ _ _ xq xg i c).mp ic
    obtain ⟨iw,t,b,k,db,it,ki,kb⟩ := ((wd x q' i d xq').mp id)
    have eq := ((real.2 x).mp (old.real x xE)).1.2 i t z it iz
    exact ⟨x,z,a,b,k,ca,eq ▸ db,ki,(get _ _ _ _ _ ki iw xg).mpr ia,kb⟩
  refine ⟨S,V,U,B,θ,Q',F',T',U',B',sp,vf,lim,old,least,ot,pr,fs',new,nodes,?_⟩
  intro i c d c' d' z a z' a' t b t' b' link link' ca ca' db db'
  obtain ⟨x,z₀,a₀,b₀,k,ca₀,db₀,ki,ka,kb⟩ := key link
  obtain ⟨y,z₁,a₁,b₁,l,ca₁,db₁,li,la,lb⟩ := key link'
  obtain ⟨rfl,rfl⟩ := I.injective ca₀ ca
  obtain ⟨rfl,rfl⟩ := I.injective ca₁ ca'
  obtain ⟨rfl,rfl⟩ := I.injective db₀ db
  obtain ⟨rfl,rfl⟩ := I.injective db₁ db'
  exact ⟨rfl,rfl,ordread k l _ _ _ _ ((tag ki).trans (tag li).symm) ka la kb lb⟩

#print axioms actual_least_anchor_words
#print axioms actual_norm_compiler_columns
end UltimateL.Intro.RankMarker
