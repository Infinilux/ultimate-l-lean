import UltimateL_WoodinGHNativeNormRanks
import UltimateL_WoodinGHRealSplit
import UltimateL_WoodinGHSemiscale
import UltimateL_WoodinScaleSameRealsLimit

/-! Descent of the *projection* of an external semiscale to an inner
ZF model with countable choice for reals. The incoming labels need not
be internal; only their strict comparison relation is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhWordRank / ghWordRank_m (G u i p) in N :=
  ⟪∃ d r k, kpair0_sat_l(p,d,r) ∧ rd_entry0_sat_l(i,d,u) ∧ kpair0_sat_l(k,i,u) ∧ rd_entry0_sat_l(k,r,G)⟫

private set_predicate GhAllWordRanks / ghAllWordRanks_m (w G u t) in N :=
  ⟪∀ i p, rd_entry0_sat_l(i,p,t) ↔ i ∈ w ∧ GhWordRank(G,u,i,p)⟫

private theorem gh_make_norm_words {w R B X θ P G : N.Domain}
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
  obtainₛ D,df,read := ⟪u ∈ B ↦ t ∈ T | t ∈ T ∧ GhAllWordRanks(w,G,u,t)⟫ using I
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


variable (e : FullMap N M)

/-- Membership part of the scale limit law in the ambient model,
with the (i,y)-entry of its norm table read directly. No sequence of
candidate limit ordinals is quantified over. -/
def GhFlatScaleLimit (w B H : M.Domain) : Prop :=
  ∀ x a, Fn0_d w w x → Fn0_d w B a →
    (∀ i, M.mem i w → ∃ d r m, Rd_entry_d i d x ∧ M.mem m w ∧
      ∀ n, M.mem n w → M.mem m n → ∀ y, Rd_entry_d n y a →
        Rd_entry_d i d y ∧ ∃ s, KPair_d M s i y ∧ Rd_entry_d s r H) → M.mem x B

/-- Starting with an ordinary bundled semiscale and its standard
coordinate-limit law, flatten its external norm vectors into one graph.
Thus the flat limit law adds no strength to the usual scale hypothesis. -/
theorem gh_external_scale_table {w B S C κ X : M.Domain}
    (hw : M.IsOmega w) (prod : M.IsCartesianProduct J X w B)
    (space : M.IsFunctionSpace J S w κ) (vec : M.IsSetFunctionFromTo J C B S)
    (law : ScaleCoordinateLimit w κ B C) :
    ∃ H, M.IsSetFunctionFromTo J H X κ ∧ GhFlatScaleLimit w B H ∧
      ∀ s i u g r, KPair_d M s i u → M.mem i w → Rd_entry_d u g C →
        (Rd_entry_d s r H ↔ Rd_entry_d i r g) := by
  obtainₛ (point) H,fn,read := ⟪s ∈ X ↦ r ∈ κ | ∃ i u g, kpair0_sat_l(s,i,u) ∧
    rd_entry0_sat_l(u,g,C) ∧ rd_entry0_sat_l(i,r,g)⟫ using J
  case value =>
    intro s sx
    obtain ⟨i,iw,u,ub,su⟩ := (prod s).mp sx
    obtain ⟨g,gs,ug⟩ := vec.2.2 u ub
    obtain ⟨r,rk,ir⟩ := ((space g).mp gs).2.2 i iw
    refine ⟨r,rk,⟨i,u,g,su,ug,ir⟩,?_⟩
    rintro r' ⟨j,v,g',sv,vg,jr⟩
    obtain ⟨rfl,rfl⟩ := J.injective su sv
    obtain rfl := vec.1.2 _ _ _ ug vg
    exact ((space g).mp gs).1.2 _ _ _ ir jr
  have get {s i u g r} (su : KPair_d M s i u) (iw : M.mem i w) (ug : Rd_entry_d u g C) :
      Rd_entry_d s r H ↔ Rd_entry_d i r g := by
    refine ⟨?_,fun ir => (read s r).mpr ⟨(prod s).mpr ⟨i,iw,u,vec.input_mem_of_pairMember ug,su⟩,
      i,u,g,su,ug,ir⟩⟩
    intro sr
    obtain ⟨_,j,v,g',sv,vg,jr⟩ := (read s r).mp sr
    obtain ⟨rfl,rfl⟩ := J.injective su sv
    obtain rfl := vec.1.2 _ _ _ vg ug
    exact jr
  refine ⟨H,fn,?_,fun _ _ _ _ _ => get⟩
  intro x a fx fa conv
  apply law x a fx fa
  intro i iw
  obtain ⟨d,r,m,id,mw,tail⟩ := conv i iw
  obtain ⟨m',succ,m'w⟩ := hw.1.2 m mw
  obtain ⟨u,_,mu⟩ := fa.2.1 m' m'w
  obtain ⟨_,s,_,sr⟩ := tail m' m'w succ.predecessor_mem u mu
  refine ⟨d,r,m',id,fn.output_mem_of_pairMember sr,m'w,?_⟩
  intro n nw sub y ny
  obtain ⟨iy,t,ty,tr⟩ := tail n nw (sub m succ.predecessor_mem) y ny
  obtain ⟨g,_,yg⟩ := vec.2.2 y (fa.bound_l ny).2
  exact ⟨g,yg,iy,(get ty iw yg).mp tr⟩

/-- Descent of an external semiscale to a genuine projection tree in the
smaller model. One ranks its native joined comparison, packages those
ranks as digit/norm words, and transfers eventual constancy by selecting
one *sample at each coordinate*. No external ordinal vector has to be
an element of the smaller model. Countable choice for reals is used
only for the actual native projection-tree compiler. -/
theorem gh_native_suslin_of_comparison {w R B X L : N.Domain} {H κ : M.Domain}
    (real : Baire_d I w R) (choice : Rcc_d I w R) (sub : N.MemberSubset B R)
    (xp : N.IsCartesianProduct I X w B) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo J H (e.map X) κ)
    (row : N.Domain → N.Domain)
    (tag : ∀ k i u, N.mem i w → N.mem u B → KPair_d N k i u → row k = i)
    (cmp : GhRowNormComparison e X L H row)
    (law : GhFlatScaleLimit (e.map w) (e.map B) H) :
    ∃ θ P F T, N.IsOrdinal θ ∧ N.IsCartesianProduct I P w θ ∧ Fseq_space_d I w P F ∧
      Tree_d F T ∧ ∀ x, Tp_projection_d I w w P F T x ↔ N.mem x B := by
  obtain ⟨θ,G,ot,gn,_,ordread⟩ := gh_native_norm_ranks W Z e ord fn cmp
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W I w θ
  obtain ⟨S,D,space,df,word,left⟩ := gh_make_norm_words W real sub xp prod gn
  have entry (i d a : N.Domain) : Rd_entry_d i d a ↔ Rd_entry_d (e.map i) (e.map d) (e.map a) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i d a
  have dom u : N.mem u B ↔ ∃ t, Rd_entry_d u t D :=
    ⟨fun ub => (df.2.2 u ub).imp fun _ h => h.2,fun ⟨_,ut⟩ => df.input_mem_of_pairMember ut⟩
  have scale : GhSemiscale W w R P D (fun u => N.mem u B) := by
    refine ⟨dom,df.1.2,fun u t ut => ⟨(space t).mp (df.output_mem_of_pairMember ut),left u t ut⟩,?_⟩
    intro h q x hf qf proj each tail
    have hB : Fn0_d w B h := (fn0_of_function_l (ZF.modelsKP W) hf).retarget_l (fun i u iu => each i u iu)
    have hE := (rq_fn_image_l W Z e.map e.inj e.full w B h).mp hB
    have xE := (rq_fn_image_l W Z e.map e.inj e.full w w x).mp (fn0_of_function_l (ZF.modelsKP W) proj.1)
    apply e.mem.mp
    apply law (e.map x) (e.map h) xE hE
    intro i iw
    obtain ⟨j,jw,rfl⟩ := (e.full w i).mp iw
    obtain ⟨p,pp,jp⟩ := qf.2.2 j jw
    obtain ⟨d,_,l,_,pd⟩ := (prod p).mp pp
    have jd := (proj.2 j d).mpr ⟨p,l,jp,pd⟩
    obtain ⟨m,mw,later⟩ := tail j p jp
    obtain ⟨m',suc,m'w⟩ := real.1.1.2 m mw
    obtain ⟨u,_,mu⟩ := hf.2.2 m' m'w
    obtain ⟨t,ut⟩ := (dom u).mp (each m' u mu)
    obtain ⟨_,d₀,r₀,k,pd₀,_,ku,kl⟩ := (word u t j p ut).mp (later m' u t suc.predecessor_mem mu ut)
    obtain ⟨rfl,rfl⟩ := I.injective pd₀ pd
    have kx := (xp k).mpr ⟨j,jw,u,each m' u mu,ku⟩
    obtain ⟨r,_,kr⟩ := fn.2.2 (e.map k) (e.mem.mpr kx)
    refine ⟨e.map d₀,r,e.map m,(entry j d₀ x).mp jd,e.mem.mpr mw,?_⟩
    intro n nw mn y ny
    obtain ⟨n',n'w,rfl⟩ := (e.full w n).mp nw
    obtain ⟨v,_,nv⟩ := hf.2.2 n' n'w
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) hE).1.2 _ _ _ ny ((entry n' v h).mp nv)
    obtain ⟨t',vt⟩ := (dom v).mp (each n' v nv)
    obtain ⟨_,d',r',s,pp',jv,sv,sl⟩ := (word v t' j p vt).mp (later n' v t' (e.mem.mp mn) nv vt)
    obtain ⟨rfl,rfl⟩ := I.injective pp' pd₀
    have sx := (xp s).mpr ⟨j,jw,v,each n' v nv,sv⟩
    obtain ⟨a,_,sa⟩ := fn.2.2 (e.map s) (e.mem.mpr sx)
    have samerow := (tag s j v jw (each n' v nv) sv).trans (tag k j u jw (each m' u mu) ku).symm
    obtain rfl := (ordread s k a r r' r' samerow sa kr sl kl).1.mpr rfl
    exact ⟨(entry j d' v).mp jv,e.map s,image_kpair_l e.map e.full sv,sa⟩
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I W real.1 P
  obtain ⟨T,tr,read⟩ := gh_norm_tree W F D
  exact ⟨θ,P,F,T,ot,prod,fs,tr,gh_norm_tree_projection W real choice fs scale read⟩

#print axioms gh_external_scale_table
#print axioms gh_native_suslin_of_comparison


/-- Real coding of (i,u,v). The first real is constantly i; the second
interleaves the two arguments, using the ordinary even/odd split. -/
set_predicate GhNormTriple / ghNormTriple_m (w R i u v z) in N using W, W.1, I :=
  ⟪∃ c ∈ R, ∃ d ∈ R, (∀ n ∈ w, rd_entry0_sat_l(n,i,c)) ∧ GhSplit(w,d,u,v) ∧ GhSplit(w,z,c,d)⟫

private theorem gh_norm_triple_exists {w R i u v : N.Domain} (real : Baire_d I w R)
    (iw : N.mem i w) (ur : N.mem u R) (vr : N.mem v R) :
    ∃ z, N.mem z R ∧ GhNormTriple W w R i u v z := by
  obtain ⟨c,cf,cv⟩ := ZF.exists_constantFunction W I (source:=w) iw
  obtain ⟨d,dr,dv⟩ := gh_split_pair W real ur vr
  obtain ⟨z,zr,zv⟩ := gh_split_pair W real ((real.2 c).mpr cf) dr
  exact ⟨z,zr,c,(real.2 c).mpr cf,d,dr,fun n nw => (cv n i).mpr ⟨nw,rfl⟩,dv,zv⟩

/-- The sole descriptive-set-theoretic input to the native construction:
a **single set of reals in the smaller model** representing the joined
nonstrict norm comparisons of the given outer scale. No ordinal-valued
norms are assumed internal. -/
def GhJoinedScaleCode (w R B K : N.Domain) (C : M.Domain) : Prop :=
  ∀ i u v z g h a b, N.mem i w → N.mem u B → N.mem v B → N.mem z R →
    GhNormTriple W w R i u v z → Rd_entry_d (e.map u) g C → Rd_entry_d (e.map v) h C →
    Rd_entry_d (e.map i) a g → Rd_entry_d (e.map i) b h →
    (N.mem z K ↔ a = b ∨ M.mem a b)

/-- Direct public version: one actual native real-set code for all
comparisons of an ordinary external scale produces a native Suslin
tree. No flattened table, comparison relation or row labels are input. -/
theorem gh_native_suslin_of_joined_scale {w R B K : N.Domain} {κ S C : M.Domain}
    (real : Baire_d I w R) (choice : Rcc_d I w R) (sub : N.MemberSubset B R)
    (ord : M.IsOrdinal κ) (space : M.IsFunctionSpace J S (e.map w) κ)
    (vec : M.IsSetFunctionFromTo J C (e.map B) S)
    (law : ScaleCoordinateLimit (e.map w) κ (e.map B) C) (code : GhJoinedScaleCode W e w R B K C) :
    ∃ θ P F T, N.IsOrdinal θ ∧ N.IsCartesianProduct I P w θ ∧ Fseq_space_d I w P F ∧
      Tree_d F T ∧ ∀ x, Tp_projection_d I w w P F T x ↔ N.mem x B := by
  classical
  obtain ⟨X,xp⟩ := ZF.exists_cartesianProduct W I w B
  have ep : M.IsCartesianProduct J (e.map X) (e.map w) (e.map B) :=
    image_product_l e.map e.inj e.full xp
  have hw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) real.1
  obtain ⟨H,fn,limit,get⟩ := gh_external_scale_table Z hw ep space vec law
  obtainₛ L,_rel,edges := ⟪p,q ∈ X | ∃ i ∈ w, ∃ u ∈ B, ∃ v ∈ B,
    kpair0_sat_l(p,i,u) ∧ kpair0_sat_l(q,i,v) ∧ ∃ z ∈ R, GhNormTriple(w,R,i,v,u,z) ∧ z ∉ K⟫ using I
  let row (p : N.Domain) := if ex : ∃ i, ∃ u, KPair_d N p i u then ex.choose else w
  have tag k i u (_iw : N.mem i w) (_ub : N.mem u B) (ki : KPair_d N k i u) : row k = i := by
    have ex : ∃ j, ∃ v, KPair_d N k j v := ⟨i,u,ki⟩
    simpa only [row,dite_eq_left ex] using (I.injective ex.choose_spec.choose_spec ki).1
  apply gh_native_suslin_of_comparison W Z e real choice sub xp ord fn row tag (L:=L) (law:=limit)
  intro p q a b px qx pa qb
  obtain ⟨i,iw,u,ub,pu⟩ := (xp p).mp px
  obtain ⟨j,jw,v,vb,qv⟩ := (xp q).mp qx
  obtain ⟨g,gs,ug⟩ := vec.2.2 (e.map u) (e.mem.mpr ub)
  obtain ⟨h,hs,vh⟩ := vec.2.2 (e.map v) (e.mem.mpr vb)
  have ia := (get _ _ _ _ _ (image_kpair_l e.map e.full pu) (e.mem.mpr iw) ug).mp pa
  have jb := (get _ _ _ _ _ (image_kpair_l e.map e.full qv) (e.mem.mpr jw) vh).mp qb
  rw [tag p i u iw ub pu,tag q j v jw vb qv]
  constructor
  · intro pq
    obtain ⟨_,_,k,_,u',_,v',_,pu',qv',z,zr,trip,neg⟩ := (edges p q).mp pq
    obtain ⟨rfl,rfl⟩ := I.injective pu pu'
    obtain ⟨eq,vv⟩ := I.injective qv qv'
    subst j v'
    have ns := fun le => neg ((code i v u z h g b a iw vb ub zr trip vh ug jb ia).mpr le)
    rcases ord.compare_eq_l Z.1 (fn.output_mem_of_pairMember pa) (fn.output_mem_of_pairMember qb)
        with eq | lt | gt
    · exact (ns (.inl eq.symm)).elim
    · exact ⟨rfl,lt⟩
    · exact (ns (.inr gt)).elim
  · rintro ⟨rfl,ab⟩
    obtain ⟨z,zr,trip⟩ := gh_norm_triple_exists W real iw (sub _ vb) (sub _ ub)
    refine (edges p q).mpr ⟨px,qx,i,iw,u,ub,v,vb,pu,qv,z,zr,trip,?_⟩
    intro zk
    rcases (code i v u z h g b a iw vb ub zr trip vh ug jb ia).mp zk with eq | ba
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ab)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) b ((ord.mem (fn.output_mem_of_pairMember qb)).transitive a ab b ba)

#print axioms gh_native_suslin_of_joined_scale

end UltimateL.Intro.RankMarker
