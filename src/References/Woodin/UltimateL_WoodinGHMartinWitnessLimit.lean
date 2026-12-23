import UltimateL_WoodinGHKleeneBrouwer
import UltimateL_WoodinGHFiniteModulus
import UltimateL_WoodinGHFiniteTests
import UltimateL_WoodinGHTreeFiber
import UltimateL_WoodinHCChartLeastStep

/-! Martin--Steel, Theorem 1.1 Claim 4: the bad-payoff case.
The compared finite words are cut at the exits from the CURRENT finite
domain. Their lengths are not assumed to tend to infinity. Eventual
inclusion of each fixed prefix and the actual exit comparisons imply
stabilization of the internal infinite witnesses. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem ms_sub_entry {r b i d : M.Domain} (rb : M.MemberSubset r b)
    (ir : Rd_entry_d i d r) : Rd_entry_d i d b :=
  ir.elim fun a h => ⟨a,h.1,rb a h.2⟩

/-- Outside words need not be the *least* exits; the least exits in the
published comparison game in particular meet this condition. -/
set_predicate GhMSOutside / ghMSOutside_m (w P G k x e) in M :=
  ⟪∃ l ∈ w, Fn0_d(l,P,e) ∧ e ⊆ x ∧ ¬ rd_entry0_sat_l(k,e,G)⟫

set_predicate GhMSPast / ghMSPast_m (w F m v i) in M :=
  ⟪∀ k ∈ w, m ⊆ k → ∀ x, rd_entry0_sat_l(k,x,F) → GhAgree(i,v,x)⟫

private set_predicate MSFixed / msFixed_m (w F i a m) in M :=
  ⟪∀ k ∈ w, m ⊆ k → ∀ x, rd_entry0_sat_l(k,x,F) → rd_entry0_sat_l(i,a,x)⟫

variable {w P D F G q : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal P)
    (rows : Fn0_d w D F) (typed : ∀ k x, Rd_entry_d k x F → Fn0_d w P x)
    (qw : M.mem q w)
    (exhaust : ∀ i r, M.mem i w → Fn0_d i P r →
      ∃ t, M.mem t w ∧ ∀ k, M.mem k w → M.MemberSubset t k → Rd_entry_d k r G)
    (down : ∀ k i j r e, M.mem k w → M.mem i w → M.mem j w → Fn0_d i P r →
      Fn0_d j P e → M.MemberSubset e r → Rd_entry_d k r G → Rd_entry_d k e G)
    (steps : ∀ k l x y, M.mem k w → M.SuccessorOf l k → M.MemberSubset q k →
      Rd_entry_d k x F → Rd_entry_d l y F → ∃ u v,
      GhMSOutside (M:=M) w P G k y u ∧ GhMSOutside (M:=M) w P G k x v ∧
      (u = v ∨ GhBefore (M:=M) w u v))

include Z hw ord in
private theorem ms_exit_digit {i k r x y a b u v : M.Domain}
    (iw : M.mem i w) (_kw : M.mem k w) (rf : Fn0_d i P r)
    (xf : Fn0_d w P x) (yf : Fn0_d w P y)
    (rx : M.MemberSubset r x) (ry : M.MemberSubset r y)
    (safe : ∀ j e, M.mem j w → Fn0_d j P e → M.MemberSubset e r → Rd_entry_d k e G)
    (left : GhMSOutside (M:=M) w P G k y u) (right : GhMSOutside (M:=M) w P G k x v)
    (order : u = v ∨ GhBefore (M:=M) w u v)
    (ia : Rd_entry_d i a x) (ib : Rd_entry_d i b y) : M.MemberSubset b a := by
  let ow := hw.isOrdinal K
  have inside {v x : M.Domain} (xf : Fn0_d w P x) (rx : M.MemberSubset r x)
      (out : GhMSOutside (M:=M) w P G k x v) :
      ∃ l, M.mem l w ∧ M.mem i l ∧ Fn0_d l P v ∧ M.MemberSubset v x := by
    obtain ⟨l,lw,vf,vx,fail⟩ := out
    have no (le : M.MemberSubset l i) : False :=
      fail (safe l v lw vf (gh_word_cut Z vf rf (fn0_function_l K xf).1 vx rx le))
    rcases ow.compare_eq_l Z.1 iw lw with rfl | il | li
    · exact (no (fun _ => id)).elim
    · exact ⟨l,lw,il,vf,vx⟩
    · exact (no ((ow.mem iw).transitive.memberSubset li)).elim
  obtain ⟨l,lw,il,uf,uy⟩ := inside yf ry left
  obtain ⟨m,mw,im,vf,vx⟩ := inside xf rx right
  have atU {j d : M.Domain} (jl : M.mem j l) (jd : Rd_entry_d j d y) : Rd_entry_d j d u := by
    obtain ⟨c,_,jc⟩ := uf.2.1 j jl
    exact (fn0_function_l K yf).1.2 _ _ _ (ms_sub_entry uy jc) jd ▸ jc
  have atV {j d : M.Domain} (jm : M.mem j m) (jd : Rd_entry_d j d x) : Rd_entry_d j d v := by
    obtain ⟨c,_,jc⟩ := vf.2.1 j jm
    exact (fn0_function_l K xf).1.2 _ _ _ (ms_sub_entry vx jc) jd ▸ jc
  rcases order with rfl | ⟨j,jw,agree,c,jc,lt⟩
  · exact (fn0_function_l K uf).1.2 _ _ _ (atU il ib) (atV im ia) ▸ fun _ => id
  · rcases ow.compare_eq_l Z.1 iw jw with rfl | ij | ji
    · obtain rfl := (fn0_function_l K uf).1.2 _ _ _ jc (atU il ib)
      exact (ord.mem (xf.bound_l ia).2).transitive.memberSubset (lt a (atV im ia))
    · exact (fn0_function_l K vf).1.2 _ _ _ ((agree i ij b).mp (atU il ib)) (atV im ia) ▸ fun _ => id
    · obtain ⟨d,_,jd⟩ := rf.2.1 j ji
      have ja := atU ((ow.mem lw).transitive i il j ji) (ms_sub_entry ry jd)
      have jb := atV ((ow.mem mw).transitive i im j ji) (ms_sub_entry rx jd)
      obtain rfl := (fn0_function_l K uf).1.2 _ _ _ jc ja
      exact (KP.mem_irrefl_d K c (lt c jb)).elim

include Z hw ord rows typed in
private theorem ms_tail_fixed {i t : M.Domain} (iw : M.mem i w) (tw : M.mem t w)
    (dec : ∀ k l x y a b, M.mem k w → M.SuccessorOf l k → M.MemberSubset t k →
      Rd_entry_d k x F → Rd_entry_d l y F → Rd_entry_d i a x → Rd_entry_d i b y →
      M.MemberSubset b a) :
    ∃ m a, M.mem m w ∧ M.MemberSubset t m ∧ M.mem a P ∧ MSFixed (M:=M) w F i a m := by
  let ow := hw.isOrdinal K
  obtainₛ V,rd := ⟪a ∈ P | ∃ k ∈ w, t ⊆ k ∧ ∃ x, rd_entry0_sat_l(k,x,F) ∧ rd_entry0_sat_l(i,a,x)⟫
  obtain ⟨x,_,tx⟩ := rows.2.1 t tw
  obtain ⟨b,bp,ib⟩ := (typed t x tx).2.1 i iw
  obtain ⟨a,av,min⟩ := KP.mem_minimal_exists_d K ⟨b,(rd b).mpr ⟨bp,t,tw,(fun _ => id),x,tx,ib⟩⟩
  obtain ⟨ap,m,mw,tm,v,mv,iv⟩ := (rd a).mp av
  refine ⟨m,a,mw,tm,ap,?_⟩
  intro k kw mk z kz
  apply Classical.byContradiction
  intro nope
  obtainₛ B,br := ⟪l ∈ w | m ⊆ l ∧ ∃ y, rd_entry0_sat_l(l,y,F) ∧ ¬ rd_entry0_sat_l(i,a,y)⟫
  obtain ⟨l,lb,first⟩ := KP.mem_minimal_exists_d K ⟨k,(br k).mpr ⟨kw,mk,z,kz,nope⟩⟩
  obtain ⟨lw,ml,y,ly,bad⟩ := (br l).mp lb
  have my : M.mem m l := by
    rcases ow.compare_eq_l Z.1 mw lw with rfl | e | e
    · exact (bad ((fn0_function_l K rows).1.2 _ _ _ mv ly ▸ iv)).elim
    · exact e
    · exact (KP.mem_irrefl_d K l (ml l e)).elim
  obtain ⟨n,nw,sl⟩ := hw.exists_predecessor_of_mem_of_nonempty Z lw ⟨m,my⟩
  have mn : M.MemberSubset m n := by
    rcases (sl m).mp my with e|e
    · exact (ow.mem nw).transitive.memberSubset e
    · exact (Z.1.eq_of_same_members m n e) ▸ fun _ => id
  obtain ⟨u,_,nu⟩ := rows.2.1 n nw
  have iu : Rd_entry_d i a u := Classical.byContradiction fun no =>
    first n ((br n).mpr ⟨nw,mn,u,nu,no⟩) sl.predecessor_mem
  obtain ⟨c,cp,ic⟩ := (typed l y ly).2.1 i iw
  have ca := dec n l u y a c nw sl (fun j h => mn j (tm j h)) nu ly iu ic
  rcases ord.compare_eq_l Z.1 ap cp with rfl | ac | cc
  · exact bad ic
  · exact KP.mem_irrefl_d K a (ca a ac)
  · exact min c ((rd c).mpr ⟨cp,l,lw,(fun j h => ml j (tm j h)),y,ly,ic⟩) cc

include Z hw ord rows typed qw exhaust down steps in
set_option maxHeartbeats 1800000 in
theorem gh_martin_exit_witness_limit :
    ∃ h, Fn0_d w P h ∧ ∀ i, M.mem i w → ∃ m, M.mem m w ∧
      ∀ k, M.mem k w → M.MemberSubset m k → ∀ x, Rd_entry_d k x F → GhAgree i h x := by
  let ow := hw.isOrdinal K
  have max' := fun {a b : M.Domain} (aw : M.mem a w) (bw : M.mem b w) => gh_max_nat Z ow aw bw
  have past : ∀ i, M.mem i w → ∃ m v, M.mem m w ∧ Rd_entry_d m v F ∧ GhMSPast (M:=M) w F m v i := by
    apply hw.induction (fun i => ∃ m v, M.mem m w ∧ Rd_entry_d m v F ∧ GhMSPast (M:=M) w F m v i)
    · obtainₛ V,rd := ⟪i ∈ w | ∃ m ∈ w, ∃ v, rd_entry0_sat_l(m,v,F) ∧ GhMSPast(w,F,m,v,i)⟫
      refine ⟨V,fun i => (rd i).trans ⟨?_,?_⟩⟩
      · rintro ⟨iw,m,mw,v,mv,p⟩; exact ⟨iw,m,v,mw,mv,p⟩
      · rintro ⟨iw,m,v,mw,mv,p⟩; exact ⟨iw,m,mw,v,mv,p⟩
    · intro i empty
      obtain ⟨v,_,qv⟩ := rows.2.1 q qw
      exact ⟨q,v,qw,qv,fun _ _ _ _ _ j ji => (empty j ji).elim⟩
    · rintro i iw ⟨m,v,mw,mv,prior⟩ l sl
      obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K (typed m v mv)) iw
      have rv := (ds_restrict_iff_l J rf (fn0_function_l K (typed m v mv)).1).mp cut
      obtain ⟨t,tw,enter⟩ := exhaust i r iw (fn0_of_function_l K rf)
      obtain ⟨t',tw',qt',mt'⟩ := max' qw mw
      obtain ⟨s,sw,ts,ts'⟩ := max' tw tw'
      have rx {k x} (kw : M.mem k w) (sk : M.MemberSubset s k) (kx : Rd_entry_d k x F) :
          M.MemberSubset r x := by
        intro d dr
        obtain ⟨j,ji,a,_,ja⟩ := (fn0_of_function_l K rf).1 d dr
        obtain ⟨e,ea,ex⟩ := (prior k kw (fun j h => sk j (ts' j (mt' j h))) x kx j ji a).mp ⟨d,ja,rv d dr⟩
        exact kpair_unique_l M Z.1 ea ja ▸ ex
      have dec k j x y a b (kw : M.mem k w) (sj : M.SuccessorOf j k) (sk : M.MemberSubset s k)
          (kx : Rd_entry_d k x F) (jy : Rd_entry_d j y F) (ia : Rd_entry_d i a x)
          (ib : Rd_entry_d i b y) : M.MemberSubset b a := by
        have qk : M.MemberSubset q k := fun o h => sk o (ts' o (qt' o h))
        obtain ⟨u,v',out,out',comp⟩ := steps k j x y kw sj qk kx jy
        have jw := (rows.bound_l jy).1
        have sj' : M.MemberSubset s j := fun o h => (sj o).mpr (.inl (sk o h))
        have safe := enter k kw (fun o h => sk o (ts o h))
        exact ms_exit_digit Z hw ord iw kw (fn0_of_function_l K rf) (typed k x kx) (typed j y jy)
          (rx kw sk kx) (rx jw sj' jy) (fun n e nw ef er => down k i n r e kw iw nw
            (fn0_of_function_l K rf) ef er safe) out out' comp ia ib
      obtain ⟨h,a,hw',sh,_,fixed⟩ := ms_tail_fixed Z hw ord rows typed iw sw dec
      obtain ⟨v',_,hv⟩ := rows.2.1 h hw'
      have mh : M.MemberSubset m h := fun j hj => sh j (ts' j (mt' j hj))
      refine ⟨h,v',hw',hv,?_⟩
      intro k kw hk x kx j jl c
      rcases (sl j).mp jl with ji|eq
      · exact (prior h hw' mh v' hv j ji c).symm.trans (prior k kw (fun j h => hk j (mh j h)) x kx j ji c)
      · obtain rfl := Z.1.eq_of_same_members j i eq
        have a1 := fixed h hw' (fun _ => id) v' hv
        have a2 := fixed k kw hk x kx
        exact ⟨fun ic => (fn0_function_l K (typed h v' hv)).1.2 _ _ _ a1 ic ▸ a2,
          fun ic => (fn0_function_l K (typed k x kx)).1.2 _ _ _ a2 ic ▸ a1⟩
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ a ∈ P | ∃ m ∈ w, MSFixed(w,F,i,a,m)⟫ using J
  case value =>
    intro i iw
    obtain ⟨l,sl,lw⟩ := hw.1.2 i iw
    obtain ⟨m,v,mw,mv,prior⟩ := past l lw
    obtain ⟨a,ap,ia⟩ := (typed m v mv).2.1 i iw
    refine ⟨a,ap,⟨m,mw,fun k kw mk x kx => (prior k kw mk x kx i sl.predecessor_mem a).mp ia⟩,?_⟩
    rintro b ⟨m',mw',fixed⟩
    obtain ⟨k,kw,mk,mk'⟩ := max' mw mw'
    obtain ⟨x,_,kx⟩ := rows.2.1 k kw
    exact (fn0_function_l K (typed k x kx)).1.2 _ _ _ ((prior k kw mk x kx i sl.predecessor_mem a).mp ia)
      (fixed k kw mk' x kx)
  refine ⟨h,fn0_of_function_l K hf,?_⟩
  intro i iw
  obtain ⟨m,v,mw,mv,prior⟩ := past i iw
  refine ⟨m,mw,?_⟩
  intro k kw mk x kx j ji a
  have jw := ow.transitive i iw j ji
  refine Iff.trans ?_ (prior k kw mk x kx j ji a)
  constructor
  · intro ja
    obtain ⟨_,m',mw',fixed⟩ := (read j a).mp ja
    obtain ⟨u,uw,mu,mu'⟩ := max' mw mw'
    obtain ⟨z,_,uz⟩ := rows.2.1 u uw
    exact (prior u uw mu z uz j ji a).mpr (fixed u uw mu' z uz)
  · intro ja
    exact (read j a).mpr ⟨jw,m,mw,fun l lw ml y ly => (prior l lw ml y ly j ji a).mp ja⟩


include Z hw ord rows typed qw exhaust down steps in
/-- If the bad comparison-payoff persists on an actual tail of plays, the
dual tree has a branch over the limiting strategy code.  Thus a strategy
code outside its projection has no such bad tail.  Unlike mere separate
nonemptiness, the adjacent comparisons concern the very witnesses carried
by this internal sequence. -/
theorem gh_martin_bad_tail_projects {R H T Q a σ : M.Domain}
    (codes : Fn0_d w R a) (sf : Fn0_d w w σ)
    (base : ∀ k x, Rd_entry_d k x a → GhAgree k σ x)
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (bad : ∀ k x y, M.mem k w → M.MemberSubset q k → Rd_entry_d k x a →
      Rd_entry_d k y F → GhPlayBranch (M:=M) w P Q T x y) :
    Tp_projection_d J w w Q H T σ := by
  obtain ⟨h,hf,lim⟩ := gh_martin_exit_witness_limit Z hw ord rows typed qw exhaust down steps
  apply gh_play_projects_real Z hw pair space (y := h)
  refine ⟨sf,hf,?_⟩
  intro n nw r v rf rσ vf vh
  obtain ⟨m,mw,tail⟩ := lim n nw
  obtain ⟨j,jw,nj,qj⟩ := gh_max_nat Z (hw.isOrdinal K) nw qw
  obtain ⟨k,kw,jk,mk⟩ := gh_max_nat Z (hw.isOrdinal K) jw mw
  obtain ⟨x,_,kx⟩ := codes.2.1 k kw
  obtain ⟨y,_,ky⟩ := rows.2.1 k kw
  apply (bad k x y kw (fun d e => jk d (qj d e)) kx ky).2.2 n nw r v rf
  · intro d dr
    obtain ⟨i,in',b,_,db⟩ := rf.1 d dr
    obtain ⟨e,eb,ex⟩ := (base k x kx i (jk i (nj i in')) b).mp ⟨d,db,rσ d dr⟩
    exact kpair_unique_l M Z.1 eb db ▸ ex
  · exact vf
  · intro d dv
    obtain ⟨i,in',b,_,db⟩ := vf.1 d dv
    obtain ⟨e,eb,ey⟩ := (tail k kw mk y ky i in' b).mp ⟨d,db,vh d dv⟩
    exact kpair_unique_l M Z.1 eb db ▸ ey


open UltimateL.Intro.WeakCollapse

/-- The second projection of the actual lexicographically least branch
over the given play in the dual tree; it is not a freely chosen witness. -/
set_predicate GhMSLeftWitness / ghMSLeftWitness_m (w P Q H T x y) in M using Z, J, Z.1 :=
  ⟪∃ b, GhChartLeftmost(w,Q,H,T,x,b) ∧ Formula.satisfies_isRightFunctionProjection_iff(y,b,w,P)⟫

include Z hw ord in
private theorem ms_chosen_exists {Q H T x : M.Domain}
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (hit : Tp_projection_d J w w Q H T x) : ∃ y, GhMSLeftWitness Z w P Q H T x y := by
  obtain ⟨b,bl⟩ := gh_chart_leftmost_exists Z hw ord pair space hit
  obtain ⟨y,by'⟩ := tp_right_l J Z pair bl.1.1
  exact ⟨y,b,bl,by'⟩

include Z hw ord in
private theorem ms_chosen_unique {Q H T x y z : M.Domain}
    (pair : M.IsCartesianProduct J Q w P) (l : GhMSLeftWitness Z w P Q H T x y)
    (r : GhMSLeftWitness Z w P Q H T x z) : y=z := by
  obtain ⟨b,bl,by'⟩ := l
  obtain ⟨c,cl,cz⟩ := r
  obtain rfl := gh_chart_leftmost_unique Z hw ord pair bl cl
  exact by'.1.1.1.eq_of_pairMember_iff Z.1 cz.1.1.1 fun i a => (by'.2 i a).trans (cz.2 i a).symm

include Z in
private theorem ms_chosen_branch {Q H T x y : M.Domain}
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (l : GhMSLeftWitness Z w P Q H T x y) : GhPlayBranch (M:=M) w P Q T x y := by
  obtain ⟨b,bl,right⟩ := l
  have zip : Td_zip_d x y b := by
    intro i p
    constructor
    · intro ip
      obtain ⟨a,_,v,_,av⟩ := (pair p).mp (bl.1.1.output_mem_of_pairMember ip)
      exact ⟨a,v,(bl.1.2.2.2 i a).mpr ⟨p,v,ip,av⟩,(right.2 i v).mpr ⟨p,a,ip,av⟩,av⟩
    · rintro ⟨a,v,ia,iv,av⟩
      obtain ⟨p',v',ip',av'⟩ := (bl.1.2.2.2 i a).mp ia
      obtain ⟨p'',a',ip'',av''⟩ := (right.2 i v).mp iv
      obtain rfl := bl.1.1.1.2 i p'' p' ip'' ip'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M av'' av'
      exact kpair_unique_l M Z.1 av av' ▸ ip'
  refine ⟨fn0_of_function_l K bl.1.2.2.1,fn0_of_function_l K right.1,?_⟩
  intro n nw s v sf sx vf vy
  obtain ⟨r,rf,z⟩ := td_zip_exists_l Z pair sf vf
  have sub := (Td_zip_d.subset_l Z sf vf rf z zip).mpr ⟨sx,vy⟩
  exact ⟨r,bl.1.2.1 r ((space r).mpr ⟨n,nw,fn0_function_l K rf⟩) sub,rf,z⟩

include Z hw ord qw exhaust down in
set_option maxHeartbeats 1800000 in
/-- Collect all the actual least witnesses along an alleged bad tail by
unique Replacement, compare their exits at successive plays, and recover
a branch over the limit code. There is no initial witness matrix, branch
choice function, or uniform lower bound on exit times in the hypotheses. -/
theorem gh_martin_leftmost_bad_tail_projects {R H T Q a σ : M.Domain}
    (codes : Fn0_d w R a) (sf : Fn0_d w w σ)
    (base : ∀ k x, Rd_entry_d k x a → GhAgree k σ x)
    (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (bad : ∀ k x, M.mem k w → M.MemberSubset q k → Rd_entry_d k x a →
      Tp_projection_d J w w Q H T x)
    (wins : ∀ k l x y b c, M.mem k w → M.SuccessorOf l k → M.MemberSubset q k →
      Rd_entry_d k x a → Rd_entry_d l y a → GhMSLeftWitness Z w P Q H T x b →
      GhMSLeftWitness Z w P Q H T y c → ∃ u v,
      GhMSOutside (M:=M) w P G k c u ∧ GhMSOutside (M:=M) w P G k b v ∧
      (u = v ∨ GhBefore (M:=M) w u v)) : Tp_projection_d J w w Q H T σ := by
  obtain ⟨x₀,_,qx⟩ := codes.2.1 q qw
  obtain ⟨y₀,least₀⟩ := ms_chosen_exists Z hw ord pair space (bad q x₀ qw (fun _ => id) qx)
  obtain ⟨V,sp⟩ := ZF.exists_functionSpace Z J w P
  obtainₛ (point) F,ff,read := ⟪k ∈ w ↦ y ∈ V |
    (q ⊆ k ∧ ∃ x, rd_entry0_sat_l(k,x,a) ∧ GhMSLeftWitness(w,P,Q,H,T,x,y)) ∨
    (¬ q ⊆ k ∧ y = y₀)⟫ using J
  case value =>
    intro k kw
    by_cases qk : M.MemberSubset q k
    · obtain ⟨x,_,kx⟩ := codes.2.1 k kw
      obtain ⟨y,least⟩ := ms_chosen_exists Z hw ord pair space (bad k x kw qk kx)
      refine ⟨y,(sp y).mpr (fn0_function_l K (ms_chosen_branch Z pair space least).2.1),.inl ⟨qk,x,kx,least⟩,?_⟩
      rintro z (⟨_,x',kx',lz⟩|no)
      · obtain rfl := (fn0_function_l K codes).1.2 _ _ _ kx' kx
        exact ms_chosen_unique Z hw ord pair least lz
      · exact (no.1 qk).elim
    · refine ⟨y₀,(sp y₀).mpr (fn0_function_l K (ms_chosen_branch Z pair space least₀).2.1),.inr ⟨qk,rfl⟩,?_⟩
      rintro z (yes|no)
      · exact (qk yes.1).elim
      · exact no.2.symm
  have least {k x b} (qk : M.MemberSubset q k) (kx : Rd_entry_d k x a) (kb : Rd_entry_d k b F) :
      GhMSLeftWitness Z w P Q H T x b := by
    rcases ((read k b).mp kb).2 with ⟨_,y,ky,by'⟩|no
    · exact (fn0_function_l K codes).1.2 _ _ _ ky kx ▸ by'
    · exact (no.1 qk).elim
  apply gh_martin_bad_tail_projects Z hw ord (fn0_of_function_l K ff)
    (fun _ b kb => fn0_of_function_l K ((sp b).mp (ff.output_mem_of_pairMember kb))) qw exhaust down
    (codes := codes) (sf := sf) (base := base) (pair := pair) (space := space)
  case steps =>
    intro k l b c kw sl qk kb lc
    have ql : M.MemberSubset q l := fun j hj => (sl j).mpr (.inl (qk j hj))
    obtain ⟨x,_,kx⟩ := codes.2.1 k kw
    obtain ⟨y,_,ly⟩ := codes.2.1 l (ff.input_mem_of_pairMember lc)
    exact wins k l x y b c kw sl qk kx ly (least qk kx kb) (least ql ly lc)
  case bad =>
    intro k x y _ qk kx ky
    exact ms_chosen_branch Z pair space (least qk kx ky)

#print axioms gh_martin_leftmost_bad_tail_projects
#print axioms gh_martin_exit_witness_limit
#print axioms gh_martin_bad_tail_projects
end UltimateL.Intro.RankMarker
