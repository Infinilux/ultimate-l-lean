import UltimateL_WoodinGHMartinRealRouting

/-! The two first-exit real routes induce actual disjoint lanes of *finite
code addresses* outside the fixed neighborhood. Pad a finite word by the
same digit forever; the only changed coordinate is already inside the word.
Thus real injectivity/disjointness descend to finite words, a fact which is
not true for arbitrary injections with disjoint images on infinite reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D F Q I z o o' G H : M.Domain} (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (tab : Fn0_d D Q F) (rows : ∀ s c, Rd_entry_d s c F → GhMartinRouteRow (M:=M) w D s c)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D)
    (zw : M.mem z w)

include Z real closed in
private theorem ms_cut_inside {x k t p c a n s : M.Domain} (xf : Fn0_d w w x)
    (exit : GhMartinFirstExit (M:=M) w D x k t p c a) (nw : M.mem n w) (sf : Fn0_d n w s)
    (sx : M.MemberSubset s x) : M.mem k n ↔ ¬ M.mem s D := by
  have xf' := fn0_function_l K xf
  constructor
  · intro kn sd
    have tn : M.MemberSubset t n := fun j jt => ((exit.successor j).mp jt).elim
      (fun jk => ((real.1.isOrdinal K).mem nw).transitive k kn j jk)
      (fun eq => (Z.1.eq_of_same_members j k eq).symm ▸ kn)
    have cs := (ds_restrict_iff_l J (fn0_function_l K exit.child) xf'.1).mpr exit.child_prefix
    have ss := (ds_restrict_iff_l J (fn0_function_l K sf) xf'.1).mpr sx
    exact exit.child_missing (closed s t c sd exit.tw exit.child
      (ds_prefix_mono_l J (fn0_function_l K exit.child) (fn0_function_l K sf).1 cs ss tn))
  · intro miss
    rcases (real.1.isOrdinal K).compare_eq_l Z.1 exit.kw nw with eq|kn|nk
    · exact (miss (exit.earlier n s (eq ▸ exit.successor.predecessor_mem) sf sx)).elim
    · exact kn
    · exact (miss (exit.earlier n s ((exit.successor n).mpr (.inl nk)) sf sx)).elim

include Z real in
private theorem ms_filled_rest {x n s : M.Domain} (fill : Senv_fill_d J w z n s x) (nw : M.mem n w)
    (sf : Fn0_d n w s) (xf : Fn0_d w w x) : M.MemberSubset s x := by
  refine (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mp ⟨(fn0_function_l K sf).1.1,?_⟩
  intro j d
  exact ⟨fun jd => ⟨(sf.bound_l jd).1,(fill.2 j d).mpr ⟨real.1.transitive K n nw j (sf.bound_l jd).1,
    .inl ⟨(sf.bound_l jd).1,jd⟩⟩⟩,fun ⟨jn,jd⟩ => ((((fill.2 j d).mp jd).2).resolve_right (fun h => h.1 jn)).2⟩

include Z in
private theorem ms_fill_by_tail {x n s : M.Domain} (xf : Fn0_d w w x) (sf : Fn0_d n w s)
    (sx : M.MemberSubset s x) (pad : ∀ i, M.mem i w → ¬ M.mem i n → Rd_entry_d i z x) :
    Senv_fill_d J w z n s x := by
  have f := fn0_function_l K xf
  have g := fn0_function_l K sf
  have cut := (ds_restrict_iff_l J g f.1).mpr sx
  refine ⟨f.1.1,fun i b => ?_⟩
  constructor
  · intro ib
    have iw := (xf.bound_l ib).1
    refine ⟨iw,?_⟩
    by_cases h : M.mem i n
    · exact .inl ⟨h,(cut.2 i b).mpr ⟨h,ib⟩⟩
    · exact .inr ⟨h,f.1.2 _ _ _ ib (pad i iw h)⟩
  · rintro ⟨iw,⟨_,ib⟩|⟨ni,rfl⟩⟩
    · exact ((cut.2 i b).mp ib).2
    · exact pad i iw ni

set_predicate GhMSWordRoute / ghMSWordRoute_m (w R z G s t) in M using J :=
  ⟪∃ n ∈ w, Fn0_d(n,w,s) ∧ Fn0_d(n,w,t) ∧ ∃ x ∈ R, ∃ y ∈ R,
    senv_fill_sat_l(w,z,n,s,x) ∧ senv_fill_sat_l(w,z,n,t,y) ∧ rd_entry0_sat_l(x,y,G)⟫

variable (gfn : M.IsSetInjectionFromTo J G R R)
  (route : ∀ x y, Rd_entry_d x y G → GhMartinTransport (M:=M) w D F o x y)

include Z real fs closed zw gfn route in
private theorem ms_forward_word {s n : M.Domain} (nw : M.mem n w) (sf : Fn0_d n w s) (miss : ¬ M.mem s D) :
    ∃ t, M.mem t I ∧ ¬ M.mem t D ∧ GhMSWordRoute Z w R z G s t := by
  obtain ⟨x,fill,xf⟩ := senv_fill_exists_l J Z (ω:=w) (fn0_function_l K sf) zw
  have xr := (real.2 x).mpr xf
  have sx := ms_filled_rest Z real fill nw sf (fn0_of_function_l K xf)
  obtain ⟨y,yr,xy⟩ := gfn.1.2.2 x xr
  have yf := (real.2 y).mp yr
  obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z real.1 yf nw
  have ty := (ds_restrict_iff_l J tf yf.1).mp cut
  have tf' := fn0_of_function_l K tf
  obtain ⟨k,_,_,_,_,_,_,_,_,d,_,ex,_,_,_,_,g,ey⟩ := route x y xy
  have kn := (ms_cut_inside Z real closed (fn0_of_function_l K xf) (gh_martin_cut_code.mp ex) nw sf sx).mpr miss
  refine ⟨t,(fs t).mpr ⟨n,nw,tf⟩,
    (ms_cut_inside Z real closed (fn0_of_function_l K yf) (gh_martin_cut_code.mp ey) nw tf' ty).mp kn,
    n,nw,sf,tf',x,xr,y,yr,fill,?_,xy⟩
  exact ms_fill_by_tail Z (fn0_of_function_l K yf) tf' ty (fun i iw ni =>
    (g i z).mpr ⟨iw,.inr ⟨fun eq => ni (eq.symm ▸ kn),(fill.2 i z).mpr ⟨iw,.inr ⟨ni,rfl⟩⟩⟩⟩)

include Z real fs closed in
private theorem ms_inverse_word {t n x y : M.Domain} (nw : M.mem n w) (tf : Fn0_d n w t)
    (miss : ¬ M.mem t D) (xr : M.mem x R) (yr : M.mem y R) (fill : Senv_fill_d J w z n t y)
    (xy : Rd_entry_d x y G) (transport : GhMartinTransport (M:=M) w D F o x y) :
    ∃ s, M.mem s I ∧ ¬ M.mem s D ∧ GhMSWordRoute Z w R z G s t := by
  have xf := (real.2 x).mp xr
  have yf := (real.2 y).mp yr
  have ty := ms_filled_rest Z real fill nw tf (fn0_of_function_l K yf)
  obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z real.1 xf nw
  have sx := (ds_restrict_iff_l J sf xf.1).mp cut
  have sf' := fn0_of_function_l K sf
  obtain ⟨k,_,_,_,_,_,_,_,_,_,_,ex,_,_,_,_,g,ey⟩ := transport
  have kn := (ms_cut_inside Z real closed (fn0_of_function_l K yf) (gh_martin_cut_code.mp ey) nw tf ty).mpr miss
  refine ⟨s,(fs s).mpr ⟨n,nw,sf⟩,
    (ms_cut_inside Z real closed (fn0_of_function_l K xf) (gh_martin_cut_code.mp ex) nw sf' sx).mp kn,
    n,nw,sf',tf,x,xr,y,yr,?_,fill,xy⟩
  refine ms_fill_by_tail Z (fn0_of_function_l K xf) sf' sx (fun i iw ni => ?_)
  have yz := (fill.2 i z).mpr ⟨iw,.inr ⟨ni,rfl⟩⟩
  exact ((((g i z).mp yz).2).resolve_left (fun h => ni (h.1.symm ▸ kn))).2

include Z real in
private theorem ms_unique_padword {s t x y n : M.Domain}
    (nw : M.mem n w) (xf : Fn0_d w w x) (sf : Fn0_d n w s) (tf : Fn0_d n w t)
    (u : Senv_fill_d J w z n s x) (v : Senv_fill_d J w z n t y) (eq : x=y) : s=t := by
  subst y
  exact ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr
    (ms_filled_rest Z real u nw sf xf)).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr (ms_filled_rest Z real v nw tf xf))

include Z real gfn in
private theorem ms_word_injective {s s' t : M.Domain}
    (a : GhMSWordRoute Z w R z G s t) (b : GhMSWordRoute Z w R z G s' t) : s=s' := by
  obtain ⟨n,nw,sf,tf,x,xr,y,_,sx,ty,xy⟩ := a
  obtain ⟨m,_,sf',tf',x',_,y',_,sx',ty',xy'⟩ := b
  obtain rfl := tf.domain_eq_l Z.1 tf'
  obtain rfl := senv_fill_unique_l J Z.1 ty ty'
  exact ms_unique_padword Z real nw (fn0_of_function_l K ((real.2 x).mp xr)) sf sf' sx sx' (gfn.2 x x' y xy xy')

include Z real gfn in
private theorem ms_word_unique {s t t' : M.Domain}
    (a : GhMSWordRoute Z w R z G s t) (b : GhMSWordRoute Z w R z G s t') : t=t' := by
  obtain ⟨n,nw,sf,tf,x,_,y,yr,sx,ty,xy⟩ := a
  obtain ⟨m,_,sf',tf',x',_,y',_,sx',ty',xy'⟩ := b
  obtain rfl := sf.domain_eq_l Z.1 sf'
  obtain rfl := senv_fill_unique_l J Z.1 sx sx'
  exact ms_unique_padword Z real nw (fn0_of_function_l K ((real.2 y).mp yr)) tf tf' ty ty' (gfn.1.1.2 x y y' xy xy')

include Z real fs closed zw in
theorem gh_martin_finite_word_lanes {U : M.Domain}
    (outside : ∀ s, M.mem s U ↔ M.mem s I ∧ ¬ M.mem s D)
    (left : M.IsSetInjectionFromTo J G R R) (right : M.IsSetInjectionFromTo J H R R)
    (lraw : ∀ x y, Rd_entry_d x y G → GhMartinTransport (M:=M) w D F o x y)
    (rraw : ∀ x y, Rd_entry_d x y H → GhMartinTransport (M:=M) w D F o' x y)
    (disj : ∀ x x' y, Rd_entry_d x y G → ¬ Rd_entry_d x' y H)
    (cover : ∀ y, M.mem y R → ∃ x, M.mem x R ∧ (Rd_entry_d x y G ∨ Rd_entry_d x y H)) :
    ∃ L P, M.IsSetInjectionFromTo J L U U ∧ M.IsSetInjectionFromTo J P U U ∧
      (∀ s t, Rd_entry_d s t L ↔ M.mem s U ∧ GhMSWordRoute Z w R z G s t) ∧
      (∀ s t, Rd_entry_d s t P ↔ M.mem s U ∧ GhMSWordRoute Z w R z H s t) ∧
      (∀ s u t, Rd_entry_d s t L → ¬ Rd_entry_d u t P) ∧
      ∀ t, M.mem t U → ∃ s, M.mem s U ∧ (Rd_entry_d s t L ∨ Rd_entry_d s t P) := by
  have mk {G o} (gf : M.IsSetInjectionFromTo J G R R) (gr : ∀ x y, Rd_entry_d x y G →
      GhMartinTransport (M:=M) w D F o x y) :
      ∃ L, M.IsSetInjectionFromTo J L U U ∧ ∀ s t, Rd_entry_d s t L ↔ M.mem s U ∧ GhMSWordRoute Z w R z G s t := by
    obtainₛ (point) L,lf,lr := ⟪s ∈ U ↦ t ∈ U | GhMSWordRoute(w,R,z,G,s,t)⟫ using J
    case value =>
      intro s su
      obtain ⟨sI,miss⟩ := (outside s).mp su
      obtain ⟨n,nw,sf⟩ := (fs s).mp sI
      obtain ⟨t,tI,tm,wr⟩ := ms_forward_word Z real fs closed zw gf gr nw (fn0_of_function_l K sf) miss
      exact ⟨t,(outside t).mpr ⟨tI,tm⟩,wr,fun _ wr' => ms_word_unique Z real gf wr wr'⟩
    exact ⟨L,⟨lf,fun s s' t st s't => ms_word_injective Z real gf ((lr _ _).mp st).2 ((lr _ _).mp s't).2⟩,lr⟩
  obtain ⟨L,lf,lr⟩ := mk left lraw
  obtain ⟨P,pf,pr⟩ := mk right rraw
  refine ⟨L,P,lf,pf,lr,pr,?_,?_⟩
  · intro s u t st ut
    obtain ⟨_,n,_,_,tf,x,_,y,_,_,ty,xy⟩ := (lr _ _).mp st
    obtain ⟨_,m,_,_,tf',x',_,y',_,_,ty',xy'⟩ := (pr _ _).mp ut
    obtain rfl := tf.domain_eq_l Z.1 tf'
    obtain rfl := senv_fill_unique_l J Z.1 ty ty'
    exact disj x x' y xy xy'
  · intro t tu
    obtain ⟨tI,miss⟩ := (outside t).mp tu
    obtain ⟨n,nw,tf⟩ := (fs t).mp tI
    obtain ⟨y,fill,yf⟩ := senv_fill_exists_l J Z (ω:=w) tf zw
    have yr := (real.2 y).mpr yf
    obtain ⟨x,xr,xy|xy⟩ := cover y yr
    · obtain ⟨s,sI,sm,wr⟩ := ms_inverse_word Z real fs closed nw (fn0_of_function_l K tf) miss xr yr fill xy (lraw x y xy)
      have su := (outside s).mpr ⟨sI,sm⟩
      exact ⟨s,su,.inl ((lr _ _).mpr ⟨su,wr⟩)⟩
    · obtain ⟨s,sI,sm,wr⟩ := ms_inverse_word Z real fs closed nw (fn0_of_function_l K tf) miss xr yr fill xy (rraw x y xy)
      have su := (outside s).mpr ⟨sI,sm⟩
      exact ⟨s,su,.inr ((pr _ _).mpr ⟨su,wr⟩)⟩

include Z real tab rows closed zw gfn route in
theorem gh_martin_word_route_on_run {x y n s t : M.Domain} (nw : M.mem n w)
    (sf : Fn0_d n w s) (tf : Fn0_d n w t) (xy : Rd_entry_d x y G)
    (sx : M.MemberSubset s x) (ty : M.MemberSubset t y) (miss : ¬ M.mem s D) :
    GhMSWordRoute Z w R z G s t := by
  obtain ⟨p,fill,pf⟩ := senv_fill_exists_l J Z (ω:=w) (fn0_function_l K sf) zw
  have pf' := fn0_of_function_l K pf
  have xf := (real.2 x).mp (gfn.1.input_mem_of_pairMember xy)
  have yf := (real.2 y).mp (gfn.1.output_mem_of_pairMember xy)
  have sp := ms_filled_rest Z real fill nw sf pf'
  have qr1 := (ds_restrict_iff_l J (fn0_function_l K sf) pf.1).mpr sp
  have qr2 := (ds_restrict_iff_l J (fn0_function_l K sf) xf.1).mpr sx
  have same : GhMartinAgree (M:=M) n p x := fun i hi b =>
    ((qr1.2 i b).trans (and_iff_right hi)).symm.trans ((qr2.2 i b).trans (and_iff_right hi))
  obtain ⟨q,qr,pq⟩ := gfn.1.2.2 p ((real.2 p).mpr pf)
  have close := gh_martin_route_lipschitz Z real.1 tab rows nw pf' (fn0_of_function_l K xf) same (route _ _ pq) (route _ _ xy)
  have qf := (real.2 q).mp qr
  have yt := (ds_restrict_iff_l J (fn0_function_l K tf) yf.1).mpr ty
  have tq := (ds_restrict_iff_l J (fn0_function_l K tf) qf.1).mp
    ⟨yt.1,fun i b => (yt.2 i b).trans (and_congr_right fun hi => (close i hi b).symm)⟩
  obtain ⟨k,_,_,_,_,_,_,_,_,_,_,ex,_,_,_,_,g,_⟩ := route _ _ pq
  have kn := (ms_cut_inside Z real closed pf' (gh_martin_cut_code.mp ex) nw sf sp).mpr miss
  exact ⟨n,nw,sf,tf,p,(real.2 p).mpr pf,q,qr,fill,ms_fill_by_tail Z (fn0_of_function_l K qf) tf tq
    (fun i iw ni => (g i z).mpr ⟨iw,.inr ⟨fun eq => ni (eq.symm ▸ kn),(fill.2 i z).mpr ⟨iw,.inr ⟨ni,rfl⟩⟩⟩⟩),pq⟩

/- The addresses on lane zero never move earlier under a coordinatewise
monotone numbering; on the strong lane the image word is genuinely distinct. -/
include Z real rows route in
theorem gh_martin_word_route_safe {s t : M.Domain} (miss : ¬ M.mem s D)
    (wr : GhMSWordRoute Z w R z G s t) :
    ∃ n, M.mem n w ∧ Fn0_d n w s ∧ Fn0_d n w t ∧
      (∀ i a b, Rd_entry_d i a s → Rd_entry_d i b t → a=b ∨ M.mem a b) ∧
      ((∃ d, M.mem d o) → s ≠ t) := by
  obtain ⟨n,nw,sf,tf,x,xr,y,yr,sp,tp,xy⟩ := wr
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  have sx := ms_filled_rest Z real sp nw sf xf
  have ty := ms_filled_rest Z real tp nw tf yf
  obtain ⟨k,a,d,kw,ka,kd,g,nondec,strict,pos⟩ := gh_martin_route_safe Z real.1 rows (route x y xy)
  have kn := pos n s nw sf sx miss
  have sr := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx
  have tr := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr ty
  refine ⟨n,nw,sf,tf,?_,?_⟩
  · intro i p q ip iq
    have ip' := ((sr.2 i p).mp ip).2
    have iq' := ((tr.2 i q).mp iq).2
    by_cases same : i=k
    · subst i
      exact (fn0_function_l K xf).1.2 k a p ka ip' ▸ (fn0_function_l K yf).1.2 k d q kd iq' ▸ nondec
    · exact .inl ((fn0_function_l K xf).1.2 i p q ip'
        (((((g i q).mp iq').2).resolve_left (fun h => same h.1)).2))
  · rintro ne eq
    have ad := (fn0_function_l K tf).1.2 k a d (eq ▸ (sr.2 k a).mpr ⟨kn,ka⟩) ((tr.2 k d).mpr ⟨kn,kd⟩)
    exact KP.mem_irrefl_d K d (ad ▸ strict ne)

#print axioms gh_martin_word_route_safe
#print axioms gh_martin_word_route_on_run
#print axioms gh_martin_finite_word_lanes
end UltimateL.Intro.RankMarker
