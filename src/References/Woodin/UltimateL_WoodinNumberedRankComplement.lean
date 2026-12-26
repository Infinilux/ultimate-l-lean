import UltimateL_WoodinCofinalQueryRejection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementTree
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! # Fixed complements for numbered positive trees
When the positive nodes admit one old numbering by ω, a branch through
the negative tree can enumerate bounded rank labels. Finite tests wait
until both the real prefix and the numbered rank labels have appeared. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Sq_rank_ready_d / sq_rank_ready_m (ω Q e k x s i) in M :=
  ⟪i ∈ k ∧ rd_entry0_sat_l(s,i,e) ∧ ∃ l ∈ k, Fn0_d(l,Q,s) ∧ Mh_match_d(l,ω,Q,x,s)⟫

set_predicate Sq_rank_checks_d / sq_rank_checks_m (ω Q T e κ k x f) in M :=
  ⟪∀ s ∈ T, ∀ t ∈ T, ∀ i ∈ k, ∀ j ∈ k,
      Sq_rank_ready_d(ω,Q,e,k,x,s,i) → Sq_rank_ready_d(ω,Q,e,k,x,t,j) →
      s ⊆ t → ¬ Formula.satisfies_extensionalEq_iff_eq(s,t) →
      ∀ a ∈ κ, ∀ b ∈ κ, rd_entry0_sat_l(i,a,f) → rd_entry0_sat_l(j,b,f) → b ∈ a⟫

set_predicate Sq_rank_node_d / sq_rank_node_m (ω Q T e κ U V p) in M :=
  ⟪∃ k ∈ ω, ∃ x ∈ U, ∃ f ∈ V, Fn0_d(k,ω,x) ∧ Fn0_d(k,κ,f) ∧ Td_zip_d(x,f,p) ∧
      Sq_rank_checks_d(ω,Q,T,e,κ,k,x,f)⟫

private theorem sq_rank_ready_delta {n} (ω Q e k x s i : Term n) :
    (sq_rank_ready_m ω Q e k x s i).IsDelta0 :=
  .conj (.mem ..) (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.conj (fn0_delta_l ..) (mh_match_delta_l ..))))

private theorem sq_rank_checks_delta {n} (ω Q T e κ k x f : Term n) :
    (sq_rank_checks_m ω Q T e κ k x f).IsDelta0 :=
  by
    refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
    refine .imp (sq_rank_ready_delta ..) (.imp (sq_rank_ready_delta ..) ?_)
    refine .imp (.atom ..) (.imp (.neg (.atom ..)) (.forallMem _ (.forallMem _ ?_)))
    exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))

private theorem sq_match_cut {ω Q k l x y s : M.Domain}
    (lk : M.MemberSubset l k) (r : M.IsRestrictionOf I y x k) :
    Mh_match_d l ω Q x s ↔ Mh_match_d l ω Q y s := by
  constructor
  · intro h i il a aw ia
    exact h i il a aw ((r.2 i a).mp ia).2
  · intro h i il a aw ia
    exact h i il a aw ((r.2 i a).mpr ⟨lk i il,ia⟩)

private theorem sq_ready_cut {ω Q e k x y s i : M.Domain}
    (ok : M.IsOrdinal k)
   
    (cut : M.IsRestrictionOf I y x k) :
    Sq_rank_ready_d ω Q e k y s i ↔ Sq_rank_ready_d ω Q e k x s i := by
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun h =>
    and_congr_right fun hk => and_congr_right fun _ => ?_
  exact (sq_match_cut Z (ok.transitive.memberSubset hk) cut).symm

private theorem sq_checks_restrict {ω Q T e κ k l x y f g : M.Domain}
    (ol : M.IsOrdinal l) (lk : M.MemberSubset l k)
    (cut : M.IsRestrictionOf I y x l) (tags : M.IsRestrictionOf I g f l)
    (h : Sq_rank_checks_d ω Q T e κ k x f) :
    Sq_rank_checks_d ω Q T e κ l y g := by
  intro s st t tt i il j jl rs rt sub neq a aκ b bκ ia jb
  have ready {z p} (r : Sq_rank_ready_d ω Q e l y z p) :
      Sq_rank_ready_d ω Q e k x z p := by
    obtain ⟨pl,zp,d,dl,ft,mt⟩ := r
    have dx : Mh_match_d d ω Q x z :=
      (sq_match_cut Z (ol.transitive.memberSubset dl) cut).mpr mt
    exact ⟨lk p pl,zp,d,lk d dl,ft,dx⟩
  exact h s st t tt i (lk i il) j (lk j jl) (ready rs) (ready rt) sub neq a aκ b bκ
    ((tags.2 i a).mp ia).2 ((tags.2 j b).mp jb).2

include Z in
private theoremₛ sq_stage_l {ω a b} (hw : M.IsOmega ω)
    (aw : M.mem a ω) (bw : M.mem b ω) : ∃ k, M.mem k ω ∧ M.mem a k ∧ M.mem b k := by
  rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare a aw b bw with e | ab | ba
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,(Z.1.eq_of_same_members a b e).symm ▸ s.predecessor_mem,s.predecessor_mem⟩
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 b bw
    exact ⟨k,kw,(s a).mpr (.inl ab),s.predecessor_mem⟩
  · obtain_dep ⟨k,s,kw⟩ := hw.1.2 a aw
    exact ⟨k,kw,s.predecessor_mem,(s b).mpr (.inl ba)⟩

include Z in
private theoremₛ sq_zip_left_l {k X Y t v b} (zip : Td_zip_d t v b)
    (ft : Fn0_d k X t) (fv : Fn0_d k Y v) : M.IsLeftFunctionProjection I t b k X := by
  refine ⟨by balance [fn0_function_l] ,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain_dep ⟨u,_,iu⟩ := fv.2.1 i (ft.bound_l ia).1
    obtain_dep ⟨p,pr⟩ := (I).total a u
    exact ⟨p,u,(zip i p).mpr ⟨a,u,ia,iu,pr⟩,pr⟩
  · rintro ⟨p,u,ip,pr⟩
    obtain_dep ⟨a',u',ia,_,pr'⟩ := (zip i p).mp ip
    exact (kpair_injective_l M pr' pr).1 ▸ ia


/-- Semantic interpretation of the finite tests, including new branches through
the actual same set of nodes after taking a checked image. -/
theorem sq_tree_l {ω Q T e Λ Y H U V R : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y ω Λ)
    (space : Fseq_space_d I ω Y H) (us : Fseq_space_d I ω ω U) (vs : Fseq_space_d I ω Λ V)
    (val : ∀ b, M.mem b R ↔ M.mem b H ∧ Sq_rank_node_d ω Q T e Λ U V b) :
    Tree_d H R ∧ ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Y H R x ↔
        ∃ f, Fn0_d ω Λ f ∧ Sq_rank_checks_d ω Q T e Λ ω x f) := by
  let kp := ZF.modelsKP Z
  have ow := hw.isOrdinal kp
  have tree : Tree_d H R := by
    refine ⟨fun b hb => ((val b).mp hb).1,fun b hb a ah ab => ?_⟩
    obtain ⟨bh,k,kw,x,_,f,_,fx,ff,zip,checks⟩ := (val b).mp hb
    obtain_dep ⟨j,_,bf⟩ := (space b).mp bh
    obtain_dep ⟨l,lw,af⟩ := (space a).mp ah
    have eq := zip.length_l Z fx ff (fn0_of_function_l kp bf)
    subst j
    have cut := (ds_restrict_iff_l I af bf.1).mpr ab
    have lk : M.MemberSubset l k := fun i il => by
      obtain_dep ⟨p,_,ip⟩ := af.2.2 i il
      exact bf.input_mem_of_pairMember ((cut.2 i p).mp ip).2
    obtainₛ s, sc := ⟪x ↾ l⟫ using I
    obtainₛ g, gc := ⟪f ↾ l⟫ using I
    have xf := fn0_function_l kp fx
    have sf := sc.isSetFunctionFromTo xf lk
    have gf := gc.isSetFunctionFromTo (fn0_function_l kp ff) lk
    exact (val a).mpr ⟨ah,l,lw,s,(us s).mpr ⟨l,lw,sf⟩,g,(vs g).mpr ⟨l,lw,gf⟩,fn0_of_function_l kp sf,fn0_of_function_l kp gf,
      zip.restrict_l Z sc gc cut,sq_checks_restrict Z (ow.mem lw) lk sc gc checks⟩
  refine ⟨tree,fun x fx => ⟨?_,?_⟩⟩
  · rintro ⟨b,bf,br,proj⟩
    obtain_dep ⟨i,j,fi,fj,read⟩ := cl_pair_maps_l Z pair
    obtain_dep ⟨y,yf,ry⟩ := ZF.fseq_compose_l I Z fi bf
    obtain_dep ⟨f,ff,rf⟩ := ZF.fseq_compose_l I Z fj bf
    have fy := fn0_of_function_l kp yf
    have fg := fn0_of_function_l kp ff
    have zip := td_zip_of_recode_l Z pair fi fj read bf ry rf
    have yp := sq_zip_left_l Z zip fy fg
    have e := yf.1.1.eq_of_pairMember_iff Z.1 proj.1.1.1 (fun i a => (yp.2 i a).trans (proj.2 i a).symm)
    subst y
    have stage k (kw : M.mem k ω) : ∃ s g, M.IsSetFunctionFromTo I s k ω ∧
        M.IsRestrictionOf I s x k ∧ M.IsRestrictionOf I g f k ∧
        Sq_rank_checks_d ω Q T e Λ k s g := by
      obtain_dep ⟨p,pr,cut⟩ := (tree_branch_l I Z hw space bf).mp br k kw
      obtain ⟨_,l,lw,s,_,g,_,fs,fs',pair',checks⟩ := (val p).mp pr
      have pf := cut.isSetFunctionFromTo bf (ow.transitive.memberSubset kw)
      have eq := pair'.length_l Z fs fs' (fn0_of_function_l kp pf)
      subst l
      have ⟨sx,gf⟩ := (pair'.subset_l Z fs fs' (fn0_of_function_l kp pf) zip).mp
        ((ds_restrict_iff_l I pf bf.1).mp cut)
      have sf := fn0_function_l kp fs
      exact_pack ⟨s,g,sf,(ds_restrict_iff_l I sf (fn0_function_l kp fx).1).mpr sx,
        (ds_restrict_iff_l I (fn0_function_l kp fs') ff.1).mpr gf,checks⟩
    have lower {k s z i} (kw : M.mem k ω)
        (cut : M.IsRestrictionOf I s x k) (r : Sq_rank_ready_d ω Q e ω x z i)
        (ik : M.mem i k) (length : ∀ l, Fn0_d l Q z → M.mem l k) :
        Sq_rank_ready_d ω Q e k s z i := by
      obtain ⟨_,zi,l,_,fz,mt⟩ := r
      exact (sq_ready_cut Z (ow.mem kw) cut).mpr ⟨ik,zi,l,length l fz,fz,mt⟩
    refine ⟨f,fg,?_⟩
    intro s st t tt i iw j jw rs rt sub neq a aΛ b bΛ ia jb
    have rs' := rs
    obtain ⟨_,_,l,lw,fl,_⟩ := rs'
    have rt' := rt
    obtain ⟨_,_,m,mw,fm,_⟩ := rt'
    obtain ⟨k,kw,ik,lk⟩ := sq_stage_l Z hw iw lw
    obtain ⟨k',kw',jk',mk'⟩ := sq_stage_l Z hw jw mw
    obtain ⟨h,hw',kh,k'h⟩ := sq_stage_l Z hw kw kw'
    have aSub := (ow.mem hw').transitive.memberSubset kh
    have bSub := (ow.mem hw').transitive.memberSubset k'h
    obtain ⟨x',f',_,xc,fc,ok⟩ := stage h hw'
    have sl q (fq : Fn0_d q Q s) :=
      (fn0_function_l kp fl).2.1.eq Z.1 (fn0_function_l kp fq).2.1 ▸ aSub l lk
    have tl q (fq : Fn0_d q Q t) :=
      (fn0_function_l kp fm).2.1.eq Z.1 (fn0_function_l kp fq).2.1 ▸ bSub m mk'
    exact ok s st t tt i (aSub i ik) j (bSub j jk')
      (lower hw' xc rs (aSub i ik) sl) (lower hw' xc rt (bSub j jk') tl) sub neq a aΛ b bΛ
      ((fc.2 i a).mpr ⟨aSub i ik,ia⟩) ((fc.2 j b).mpr ⟨bSub j jk',jb⟩)
  · rintro ⟨f,ff,checks⟩
    obtain_dep ⟨b,fb,zip⟩ := td_zip_exists_l Z pair fx ff
    have bf := fn0_function_l kp fb
    refine ⟨b,bf,(tree_branch_l I Z hw space bf).mpr ?_,sq_zip_left_l Z zip fx ff⟩
    intro k kw
    have sub := ow.transitive.memberSubset kw
    obtainₛ p, pc := ⟪b ↾ k⟫ using I
    obtainₛ s, sc := ⟪x ↾ k⟫ using I
    obtainₛ g, gc := ⟪f ↾ k⟫ using I
    have xf := fn0_function_l kp fx
    have sf := sc.isSetFunctionFromTo xf sub
    have gf := gc.isSetFunctionFromTo (fn0_function_l kp ff) sub
    exact ⟨p,(val p).mpr ⟨(space p).mpr ⟨k,kw,pc.isSetFunctionFromTo bf sub⟩,
      k,kw,s,(us s).mpr ⟨k,kw,sf⟩,g,(vs g).mpr ⟨k,kw,gf⟩,fn0_of_function_l kp sf,fn0_of_function_l kp gf,zip.restrict_l Z sc gc pc,
      sq_checks_restrict Z (ow.mem kw) sub sc gc checks⟩,pc⟩


private set_predicate Sq_rank_lookup_d / sq_rank_lookup_m (e L f s a) in M :=
  ⟪s ∈ L ∧ ∃ i, rd_entry0_sat_l(s,i,e) ∧ rd_entry0_sat_l(i,a,f)⟫

private set_predicate Sq_rank_row_d / sq_rank_row_m (e A i a) in M :=
  ⟪∃ t, rd_entry0_sat_l(t,i,e) ∧ rd_entry0_sat_l(t,a,A)⟫

private set_predicate Sq_rank_fill_d / sq_rank_fill_m (e A z i a) in M using Z.1 :=
  ⟪Sq_rank_row_d(e,A,i,a) ∨ (Formula.satisfies_extensionalEq_iff_eq(a,z) ∧
    ¬ ∃ b, Sq_rank_row_d(e,A,i,b))⟫

/-- A total ordinal labeling satisfies the finite tests exactly when it
ranks the selected section below the common cap. No soundness of a supplied
pair of trees is used. -/
theorem sq_numbered_rank_iff {ω Q T e κ x : M.Domain}
    (oκ : M.IsOrdinal κ) (nz : ∃ z, M.mem z κ)
    (ei : M.IsSetInjectionFromTo I e T ω) :
    (∃ f, Fn0_d ω κ f ∧ Sq_rank_checks_d ω Q T e κ ω x f) ↔
      ∃ L A, Mh_section_d ω Q T x L ∧ Cg_rank_d ω Q L κ A := by
  classical
  let kp := ZF.modelsKP Z
  constructor
  · rintro ⟨f,ff,checks⟩
    obtain ⟨L,sec⟩ := mh_section_exists_l Z.1 (ZF.separates_l Z) ω Q T x
    have find {s i a} (si : Rd_entry_d s i e) (ia : Rd_entry_d i a f) (sL : M.mem s L) :
        Sq_rank_lookup_d e L f s a := ⟨sL,i,si,ia⟩
    obtainₛ A, af, read := ⟪s ∈ L ↦ a ∈ κ | Sq_rank_lookup_d(e,L,f,s,a)⟫ using I
    case total =>
      intro s hs
      obtain ⟨i,iw,si⟩ := ei.1.2.2 s (sec.1 s hs)
      obtain ⟨a,_,ia⟩ := ff.2.1 i iw
      exact ⟨a,find si ia hs⟩
    case unique =>
      rintro s _ a b ⟨_,i,si,ia⟩ ⟨_,j,sj,jb⟩
      have eq := ei.1.1.2 s i j si sj
      exact (fn0_function_l kp ff).1.2 i a b ia (eq.symm ▸ jb)
    case bound =>
      rintro s a _ ⟨_,i,si,ia⟩
      exact (ff.bound_l ia).2
    have proper s t a b (sa : Rd_entry_d s a A) (tb : Rd_entry_d t b A)
        (sub : M.MemberSubset s t) (neq : s ≠ t) : M.mem b a := by
      obtain ⟨sL,i,si,ia⟩ := ((read s a).mp sa).2
      obtain ⟨tL,j,tj,jb⟩ := ((read t b).mp tb).2
      have st := sec.1 s sL
      have tt := sec.1 t tL
      obtain ⟨n,nw,fs,sm⟩ := (sec.2 s st).mp sL
      obtain ⟨m,mw,ft,tm⟩ := (sec.2 t tt).mp tL
      have iw := ei.1.output_mem_of_pairMember si
      have jw := ei.1.output_mem_of_pairMember tj
      exact checks s st t tt i iw j jw ⟨iw,si,n,nw,fs,sm⟩ ⟨jw,tj,m,mw,ft,tm⟩
        sub neq a (ff.bound_l ia).2 b (ff.bound_l jb).2 ia jb
    refine ⟨L,A,sec,oκ,fn0_of_function_l kp af,?_,proper⟩
    rintro s t a b sa tb ⟨n,_,m,_,fs,ft,succ,sub⟩
    apply proper s t a b sa tb sub
    intro eq
    have em : n = m :=
      (fn0_function_l kp (eq ▸ fs : Fn0_d n Q t)).2.1.eq Z.1 (fn0_function_l kp ft).2.1
    exact KP.mem_irrefl_d kp n (em.symm ▸ succ.predecessor_mem)
  · rintro ⟨L,A,sec,rank⟩
    obtain ⟨z,zκ⟩ := nz
    have uniq {i a b} (ha : Sq_rank_row_d e A i a) (hb : Sq_rank_row_d e A i b) : a = b := by
      obtain ⟨s,si,sa⟩ := ha
      obtain ⟨t,ti,tb⟩ := hb
      have same := ei.2 s t i si ti
      exact (fn0_function_l kp rank.function).1.2 s a b sa (same.symm ▸ tb)
    obtainₛ f, ff, read := ⟪i ∈ ω ↦ a ∈ κ | Sq_rank_fill_d(e,A,z,i,a)⟫ using I
    case total =>
      intro i iw
      by_cases yes : ∃ a, Sq_rank_row_d e A i a
      · obtain ⟨a,ha⟩ := yes
        exact ⟨a,.inl ha⟩
      · exact ⟨z,.inr ⟨rfl,yes⟩⟩
    case unique =>
      intro i _ a b ia ib
      rcases ia with ra | ⟨rfl,na⟩
      · exact ib.elim (uniq ra) (fun h => (h.2 ⟨a,ra⟩).elim)
      · exact ib.elim (fun rb => (na ⟨b,rb⟩).elim) (fun h => h.1.symm)
    case bound =>
      intro i a _ h
      exact h.elim (fun ⟨s,_,sa⟩ => (rank.function.bound_l sa).2) (fun eq => eq.1.symm ▸ zκ)
    have label {s i a} (st : M.mem s T) (r : Sq_rank_ready_d ω Q e ω x s i)
        (ia : Rd_entry_d i a f) : Rd_entry_d s a A := by
      obtain ⟨_,si,n,nw,fs,sm⟩ := r
      have hs := (sec.2 s st).mpr ⟨n,nw,fs,sm⟩
      obtain ⟨b,_,sb⟩ := rank.function.2.1 s hs
      have hb : Sq_rank_row_d e A i b := ⟨s,si,sb⟩
      exact ((read i a).mp ia).2.elim (fun ha => uniq hb ha ▸ sb)
        (fun h => (h.2 ⟨b,hb⟩).elim)
    refine ⟨f,fn0_of_function_l kp ff,?_⟩
    intro s st t tt i _ j _ rs rt sub neq a _ b _ ia jb
    exact rank.proper s t a b (label st rs ia) (label tt rt jb) sub neq


section Image
variable {E : Structure.{u}} (ZE : E.Models ZF) (j : FullMap M E)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include Z ZE in
private theorem sq_checks_image {ω Q T e κ k x f : M.Domain} :
    Sq_rank_checks_d ω Q T e κ k x f ↔
      Sq_rank_checks_d (j.map ω) (j.map Q) (j.map T) (j.map e) (j.map κ)
        (j.map k) (j.map x) (j.map f) := by
  let ρ : Env M 8 := ⟨fun i => [ω,Q,T,e,κ,k,x,f].get i,fun _ => ω⟩
  exact
    (sq_rank_checks_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l j.map j.inj j.full
      (sq_rank_checks_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7)) ρ).trans
      (sq_rank_checks_sat_l ZE.1 (image_env_l j.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7)))

include ZE in
private theorem sq_node_image {ω Q T e κ U V p : M.Domain}
    (hw : M.IsOmega ω) (pf : M.IsSetRelation I p) :
    Sq_rank_node_d ω Q T e κ U V p ↔
      Sq_rank_node_d (j.map ω) (j.map Q) (j.map T) (j.map e) (j.map κ) (j.map U) (j.map V) (j.map p) := by
  let K := ZF.modelsKP Z
  let KE := ZF.modelsKP ZE
  have he := image_omega_kp_l j.map j.inj j.full Z KE hw
  have mem {a b : M.Domain} : M.mem a b ↔ E.mem (j.map a) (j.map b) := j.mem.symm
  constructor
  · rintro ⟨k,kw,s,su,f,fv,fs,ff,zip,checks⟩
    exact ⟨j.map k,mem.mp kw,j.map s,mem.mp su,j.map f,mem.mp fv,
      (rq_fn_image_l Z ZE j.map j.inj j.full _ _ _).mp fs,
      (rq_fn_image_l Z ZE j.map j.inj j.full _ _ _).mp ff,
      (rq_zip_image_l Z ZE j.map j.inj j.full (fn0_function_l K fs).1.1 (fn0_function_l K ff).1.1 pf).mp zip,
      (sq_checks_image Z ZE j).mp checks⟩
  · rintro ⟨k,kw,s,su,f,fv,fs,ff,zip,checks⟩
    obtain ⟨n,s₀,nw,sf,rfl,rfl⟩ :=
      image_finite_function_pull_l Z ZE j.map j.inj j.full hw he kw (fn0_function_l KE fs)
    obtain ⟨m,f₀,_,fg,mn,rfl⟩ :=
      image_finite_function_pull_l Z ZE j.map j.inj j.full hw he kw (fn0_function_l KE ff)
    have eq := j.inj mn
    subst m
    exact ⟨n,nw,s₀,mem.mpr su,f₀,mem.mpr fv,fn0_of_function_l K sf,fn0_of_function_l K fg,
      (rq_zip_image_l Z ZE j.map j.inj j.full sf.1.1 fg.1.1 pf).mpr zip,
      (sq_checks_image Z ZE j).mpr checks⟩

end Image

private theorem sq_countable_ranks {ω Q F T e κ x : M.Domain}
    (CM : M.Models ZFC) (hw : M.IsOmega ω) (fst : Fseq_space_d I ω Q F)
    (tr : Tree_d F T) (ei : M.IsSetInjectionFromTo I e T ω)
    (card : M.IsUncountableCardinal I ω κ) (fx : Fn0_d ω ω x) :
    (∃ L A, Mh_section_d ω Q T x L ∧ Cg_rank_d ω Q L κ A) ↔
      ¬ Tp_projection_d I ω ω Q F T x := by
  let W := ZFC.models_zf_l CM
  let K := ZF.modelsKP Z
  constructor
  · rintro ⟨L,A,sec,rank⟩ ⟨q,proj⟩
    have b := (mh_branch_iff_l Z hw fst).mpr proj
    exact rank.no_branch_l Z hw fst (sec.tree_l Z fst tr) proj.1 ((sec.branch_l Z hw fst proj.1 fx).mpr b)
  · intro no
    obtain ⟨L,α,A,sec,rank,onto⟩ := (ranked_query_section_iff CM hw fst tr fx).mpr no
    obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I sec.1
    have bound := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K)
      (ZF.exists_compositionInjection Z I ji ei) (fn0_function_l K rank.function) onto
    have αk : M.mem α κ := by
      rcases KP.ordinal_trichotomy_l K rank.ordinal card.1.1 with eq | lt | gt
      · exact (ZF.cardinal_not_le_member_l I Z card.1 card.2 (eq ▸ bound)).elim
      · exact lt
      · obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I (rank.ordinal.transitive.memberSubset gt)
        obtain ⟨g,gi⟩ := bound
        exact (ZF.cardinal_not_le_member_l I Z card.1 card.2
          (ZF.exists_compositionInjection Z I fi gi)).elim
    exact ⟨L,A,sec,card.1.1,
      rank.function.retarget_l (fun i a ia => card.1.1.transitive α αk a (rank.function.bound_l ia).2),
      rank.decrease,rank.proper⟩

/-- For an internally numbered positive tree, construct a single
negative tree. Its checked image reads the true complement on all reals
of an upper ZFC model where the checked bound remains an uncountable
cardinal. The numbering may come from an earlier collapse; there is no
assumption that the upper real tested comes from that collapse. -/
theorem fixed_negative_tree_of_numbered_positive {ω Q F T e κ : M.Domain}
    (hw : M.IsOmega ω)
    (fst : Fseq_space_d I ω Q F) (tr : Tree_d F T)
    (ei : M.IsSetInjectionFromTo I e T ω) :
    ∃ Y H R, M.IsCartesianProduct I Y ω κ ∧ Fseq_space_d I ω Y H ∧ Tree_d H R ∧
      ∀ (E : Structure.{u}) (CE : E.Models ZFC) (j : FullMap M E),
        let ZE := ZFC.models_zf_l CE
        let J := kp_pair_l (ZF.modelsKP ZE)
        E.IsUncountableCardinal J (j.map ω) (j.map κ) →
        ∀ x, Fn0_d (j.map ω) (j.map ω) x →
          (Tp_projection_d J (j.map ω) (j.map ω) (j.map Y) (j.map H) (j.map R) x ↔
            ¬ Tp_projection_d J (j.map ω) (j.map ω) (j.map Q) (j.map F) (j.map T) x) := by
  obtain ⟨Y,pair⟩ := ZF.exists_cartesianProduct Z I ω κ
  obtain ⟨H,fs⟩ := ZF.fseq_space_exists_l I Z hw Y
  obtain ⟨U,us⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtain ⟨V,vs⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtainₛ R, val := ⟪p ∈ H | Sq_rank_node_d(ω,Q,T,e,κ,U,V,p)⟫
  refine ⟨Y,H,R,pair,fs,(sq_tree_l Z hw pair fs us vs val).1,?_⟩
  intro E CE j ZE J card x fx
  have he := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZE) hw
  have fe := image_fseq_l Z ZE j.map j.inj j.full hw he fs
  have ue := image_fseq_l Z ZE j.map j.inj j.full hw he us
  have ve := image_fseq_l Z ZE j.map j.inj j.full hw he vs
  have pe := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j.map j.inj j.full pair
  have vals p : E.mem p (j.map R) ↔
      E.mem p (j.map H) ∧ Sq_rank_node_d (j.map ω) (j.map Q) (j.map T) (j.map e)
        (j.map κ) (j.map U) (j.map V) p := by
    have node q (qh : M.mem q H) :=
      sq_node_image Z ZE j (Q := Q) (T := T) (e := e) (κ := κ) (U := U) (V := V) hw (by
        obtain ⟨_,_,fq⟩ := (fs q).mp qh
        exact fq.1.1)
    constructor
    · intro rp
      obtain ⟨q,hq,rfl⟩ := (j.full R p).mp rp
      obtain ⟨qh,ok⟩ := (val q).mp hq
      exact ⟨j.mem.mpr qh,(node q qh).mp ok⟩
    · rintro ⟨hp,hc⟩
      obtain ⟨q,qh,rfl⟩ := (j.full H p).mp hp
      exact j.mem.mpr ((val q).mpr ⟨qh,(node q qh).mpr hc⟩)
  have positive := image_fseq_l Z ZE j.map j.inj j.full hw he fst
  have te := image_tree_l j.map j.inj j.full tr
  have ei' := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) j.map j.inj j.full ei
  exact ((sq_tree_l ZE he pe fe ue ve vals).2 x fx).trans
    ((sq_numbered_rank_iff ZE card.1.1 ⟨j.map ω,card.2⟩ ei').trans
      (sq_countable_ranks ZE CE he positive te ei' card fx))

#print axioms fixed_negative_tree_of_numbered_positive
end UltimateL.Intro.WeakCollapse
