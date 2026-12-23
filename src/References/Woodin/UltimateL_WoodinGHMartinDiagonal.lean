import UltimateL_WoodinGHFiniteTests
import YesMetaZFC.SetTheory.Ord.FirstCrossing

/-! The final diagonal calculation in Martin--Steel, Theorem 1.1, Claim 4.
The rows come from adjacent successful comparison games, not from a
previously supplied branch.  An internal triangular matrix of ordinal
norms weakly falling between successive rows stabilizes below every
internally finite cutoff.  No ambient choice or standardness of omega
is used in this argument. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w P F D : M.Domain} (hw : M.IsOmega w) (ord : M.IsOrdinal P)
    (matrix : Fn0_d w D F) (typed : ∀ k u, Rd_entry_d k u F → Fn0_d k P u)

set_predicate GhMSTriangle / ghMSTriangle_m (F) in M :=
  ⟪∀ k l u v i a b, Formula.satisfies_isSuccessor_iff(l,k) →
    rd_entry0_sat_l(k,u,F) → rd_entry0_sat_l(l,v,F) → i ∈ k →
    rd_entry0_sat_l(i,a,u) → rd_entry0_sat_l(i,b,v) → b ⊆ a⟫

private set_predicate MSBelow / msBelow_m (F n i a) in M :=
  ⟪∀ u b, rd_entry0_sat_l(n,u,F) → rd_entry0_sat_l(i,b,u) → b ⊆ a⟫

variable (fall : GhMSTriangle (M:=M) F)

include Z hw matrix typed fall in
private theorem ms_later_below {m i u a : M.Domain}
    (mu : Rd_entry_d m u F) (ia : Rd_entry_d i a u) :
    ∀ n, M.mem n w → M.MemberSubset m n → MSBelow (M:=M) F n i a := by
  let ow := hw.isOrdinal K
  have mw := (matrix.bound_l mu).1
  have im := ((typed m u mu).bound_l ia).1
  have same : MSBelow (M:=M) F m i a := by
    intro v b mv ib
    obtain rfl := (fn0_function_l K matrix).1.2 _ _ _ mv mu
    obtain rfl := (fn0_function_l K (typed m v mv)).1.2 _ _ _ ib ia
    exact fun _ => id
  apply hw.induction (fun n => M.MemberSubset m n → MSBelow (M:=M) F n i a)
  · obtainₛ S,rd := ⟪n ∈ w | m ⊆ n → MSBelow(F,n,i,a)⟫
    exact ⟨S,rd⟩
  · intro n empty sub
    exact (empty i (sub i im)).elim
  · intro n nw ih l sl ml
    obtain ⟨l',sl',lw⟩ := hw.1.2 n nw
    obtain rfl := Z.1.eq_of_same_members l l' fun d => (sl d).trans (sl' d).symm
    rcases ow.compare_eq_l Z.1 mw lw with eq | lt | gt
    · exact eq ▸ same
    · have mn : M.MemberSubset m n := by
        rcases (sl m).mp lt with lt | eq
        · exact (ow.mem nw).transitive.memberSubset lt
        · exact (Z.1.eq_of_same_members m n eq) ▸ fun _ => id
      intro v b lv ib
      obtain ⟨t,_,nt⟩ := matrix.2.1 n nw
      obtain ⟨c,_,ic⟩ := (typed n t nt).2.1 i (mn i im)
      have bc := fall n l t v i c b sl nt lv (mn i im) ic ib
      exact fun d db => ih mn t c nt ic d (bc d db)
    · exact (KP.mem_irrefl_d K l (ml l gt)).elim

private set_predicate MSOccurs / msOccurs_m (w F i a) in M :=
  ⟪∃ k ∈ w, ∃ u, i ∈ k ∧ rd_entry0_sat_l(k,u,F) ∧ rd_entry0_sat_l(i,a,u)⟫

private set_predicate MSMinimum / msMinimum_m (w F i a) in M :=
  ⟪MSOccurs(w,F,i,a) ∧ ∀ b ∈ a, ¬ MSOccurs(w,F,i,b)⟫

private set_predicate MSAgree / msAgree_m (w F h n m) in M :=
  ⟪∀ k ∈ w, m ⊆ k → ∀ u, rd_entry0_sat_l(k,u,F) →
    ∀ i ∈ n, ∀ a, rd_entry0_sat_l(i,a,h) → rd_entry0_sat_l(i,a,u)⟫

include Z hw ord matrix typed fall in
set_option maxHeartbeats 1200000 in
theorem gh_martin_triangle_stabilizes :
    ∃ h, Fn0_d w P h ∧ ∀ n, M.mem n w → ∃ m, M.mem m w ∧ M.MemberSubset n m ∧
      ∀ k, M.mem k w → M.MemberSubset m k → ∀ u, Rd_entry_d k u F →
        ∀ i, M.mem i n → ∀ a, Rd_entry_d i a h → Rd_entry_d i a u := by
  let ow := hw.isOrdinal K
  obtainₛ h,hf,read := ⟪i ∈ w ↦ a ∈ P | a ∈ P ∧ MSMinimum(w,F,i,a)⟫ using J
  case total =>
    intro i iw
    obtain ⟨k,sk,kw⟩ := hw.1.2 i iw
    obtain ⟨u,_,ku⟩ := matrix.2.1 k kw
    obtain ⟨a,ap,ia⟩ := (typed k u ku).2.1 i sk.predecessor_mem
    obtainₛ V,rd := ⟪b ∈ P | MSOccurs(w,F,i,b)⟫
    obtain ⟨b,bv,min⟩ := KP.mem_minimal_exists_d K ⟨a,(rd a).mpr ⟨ap,k,kw,u,sk.predecessor_mem,ku,ia⟩⟩
    obtain ⟨bp,occ⟩ := (rd b).mp bv
    exact ⟨b,bp,occ,fun c cb oc => min c ((rd c).mpr ⟨ord.transitive b bp c cb,oc⟩) cb⟩
  case unique =>
    intro i _ a b ha hb
    rcases ord.compare_eq_l Z.1 ha.1 hb.1 with eq | lt | gt
    · exact eq
    · exact (hb.2.2 a lt ha.2.1).elim
    · exact (ha.2.2 b gt hb.2.1).elim
  refine ⟨h,fn0_of_function_l K hf,?_⟩
  have stable {i a : M.Domain} (ia : Rd_entry_d i a h) :
      ∃ m, M.mem m w ∧ M.mem i m ∧ ∀ k, M.mem k w → M.MemberSubset m k →
        ∀ u, Rd_entry_d k u F → Rd_entry_d i a u := by
    obtain ⟨_,ap,⟨m,mw,t,im,mt,it'⟩,min⟩ := (read i a).mp ia
    refine ⟨m,mw,im,?_⟩
    intro k kw mk u ku
    obtain ⟨b,bp,ib⟩ := (typed k u ku).2.1 i (mk i im)
    have ba := ms_later_below Z hw matrix typed fall mt it' k kw mk u b ku ib
    rcases ord.compare_eq_l Z.1 ap bp with eq | ab | ba'
    · exact eq ▸ ib
    · exact (KP.mem_irrefl_d K a (ba a ab)).elim
    · exact (min b ba' ⟨k,kw,u,mk i im,ku,ib⟩).elim
  apply hw.induction (fun n => ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ MSAgree (M:=M) w F h n m)
  · obtainₛ S,rd := ⟪n ∈ w | ∃ m ∈ w, n ⊆ m ∧ MSAgree(w,F,h,n,m)⟫
    exact ⟨S,rd⟩
  · intro n empty
    obtain ⟨z,_,zw⟩ := hw.1.1
    exact ⟨z,zw,fun i hi => (empty i hi).elim,fun _ _ _ _ _ i hi => (empty i hi).elim⟩
  · rintro n nw ⟨m,mw,_,agree⟩ l sl
    obtain ⟨a,_,ia⟩ := hf.2.2 n nw
    obtain ⟨t,tw,nt,at'⟩ := stable ia
    have extend (d : M.Domain) (dw : M.mem d w) (md : M.MemberSubset m d) (td : M.MemberSubset t d) :
        M.MemberSubset l d ∧ MSAgree (M:=M) w F h l d := by
      have nd := td n nt
      refine ⟨?_,?_⟩
      · intro i il
        rcases (sl i).mp il with j|eq
        · exact (ow.mem dw).transitive n nd i j
        · exact (Z.1.eq_of_same_members i n eq) ▸ nd
      · intro k kw dk u ku i il b ib
        rcases (sl i).mp il with j|eq
        · exact agree k kw (fun j jm => dk j (md j jm)) u ku i j b ib
        · obtain rfl := Z.1.eq_of_same_members i n eq
          exact (hf.1.2 _ _ _ ia ib) ▸ at' k kw (fun j jt => dk j (td j jt)) u ku
    rcases ow.compare_eq_l Z.1 mw tw with eq | mt | tm
    · obtain rfl := eq
      exact ⟨m,mw,extend m mw (fun _ => id) (fun _ => id)⟩
    · exact ⟨t,tw,extend t tw ((ow.mem tw).transitive.memberSubset mt) (fun _ => id)⟩
    · exact ⟨m,mw,extend m mw (fun _ => id) ((ow.mem mw).transitive.memberSubset tm)⟩


include Z hw ord matrix typed fall in
/-- A matrix point whose every real prefix meets the original tests
is a statement about the actual internally coded words, not an external
sequence of finite tuples. -/
theorem gh_martin_triangle_thread {A : M.Domain}
    (meets : ∀ k u, Rd_entry_d k u F → GhWordMeets (M:=M) P A u) :
    ∃ b, Fn0_d w P b ∧ ∀ n E, M.mem n w → Rd_entry_d n E A →
      ∃ v, M.mem v E ∧ Fn0_d n P v ∧ M.MemberSubset v b := by
  obtain ⟨b,bf,stable⟩ := gh_martin_triangle_stabilizes Z hw ord matrix typed fall
  refine ⟨b,bf,?_⟩
  intro n E nw nE
  obtain ⟨m,mw,_,agree⟩ := stable n nw
  obtain ⟨v,vf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
  have vb := (ds_restrict_iff_l J vf (fn0_function_l K bf).1).mp cut
  obtain ⟨u,_,mu⟩ := matrix.2.1 m mw
  refine ⟨v,meets m u mu n v E (fn0_of_function_l K vf) ?_ nE,fn0_of_function_l K vf,vb⟩
  intro d dv
  obtain ⟨i,in',a,_,da⟩ := (fn0_of_function_l K vf).1 d dv
  obtain ⟨p,pa,pu⟩ := agree m mw (fun _ => id) u mu i in' a ⟨d,da,vb d dv⟩
  exact kpair_unique_l M Z.1 pa da ▸ pu

variable {N A C B : M.Domain} (nf : Fn0_d w C N)
    (rows : ∀ n U, Rd_entry_d n U N → ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ:=M) X U)
    (coh : Td_coherent_tower_d P N) (af : Fn0_d w B A)
    (large : ∀ n E, Rd_entry_d n E A → ∃ U, Rd_entry_d n U N ∧ M.mem E U)

include Z hw rows coh af large in
/-- Canonical simultaneous tightening of an arbitrary sequence of
genuine large tests. No sequence of arbitrary choices is required.
At level k all prefixes, including the level k prefix, pass their tests. -/
theorem gh_martin_refine_tests :
    ∃ H L, Fn0_d w H L ∧
      (∀ k V, Rd_entry_d k V L → ∃ U, Rd_entry_d k U N ∧ M.mem V U) ∧
      ∀ k V, Rd_entry_d k V L → ∀ u, M.mem u V ↔ Fn0_d k P u ∧ GhWordMeets (M:=M) P A u := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z hw P
  obtainₛ H,pow := ⟪𝒫(I)⟫
  obtainₛ (point) L,lf,read := ⟪k ∈ w ↦ V ∈ H | ∀ u,
    u ∈ V ↔ Fn0_d(k,P,u) ∧ GhWordMeets(P,A,u)⟫ using J
  case value =>
    intro k kw
    obtainₛ V,cut := ⟪u ∈ I | Fn0_d(k,P,u) ∧ GhWordMeets(P,A,u)⟫
    have val u : M.mem u V ↔ Fn0_d k P u ∧ GhWordMeets (M:=M) P A u :=
      (cut u).trans ⟨And.right,fun hu => ⟨(idx u).mpr ⟨k,kw,fn0_function_l K hu.1⟩,hu⟩⟩
    exact ⟨V,(pow V).mpr (fun u uv => ((cut u).mp uv).1),val,
      fun W hw' => Z.1.eq_of_same_members V W (fun u => (val u).trans (hw' u).symm)⟩
  refine ⟨H,L,fn0_of_function_l K lf,?_,fun k V kV => ((read k V).mp kV).2⟩
  intro k V kV
  obtain ⟨kw,cut⟩ := (read k V).mp kV
  obtain ⟨U,D,kU,dU,good⟩ := gh_finite_tests Z hw rows coh af large k kw
  obtain ⟨X,xs,filt⟩ := rows k U kU
  exact ⟨U,kU,filt.2.2.1 D V dU (fun u ud => (cut u).mpr (good u ud))
    (fun u uv => (xs u).mpr ((cut u).mp uv).1)⟩

include Z hw ord in
/-- Adjacent successful comparison games supply (i) the same good-play norm
graph, (ii) weak decrease of its common coordinates, and (iii) membership
of the second player's actual finite norm vector in the refined large test.
Taking restrictions in the model turns these three facts into one genuine
thread through all the original tests. The games and their winning
strategies are not assumed to have been constructed by this lemma. -/
theorem gh_martin_thread_of_adjacent_plays {H L Y V G a : M.Domain}
    (tests : Fn0_d w H L)
    (refined : ∀ k D, Rd_entry_d k D L →
      ∀ u, M.mem u D → GhWordMeets (M:=M) P A u)
    (plays : Fn0_d w Y a) (norm : Fn0_d Y V G)
    (ht : ∀ x v, Rd_entry_d x v G → Fn0_d w P v)
    (compare : ∀ k l x y u v i b c, M.SuccessorOf l k →
      Rd_entry_d k x a → Rd_entry_d l y a → Rd_entry_d x u G → Rd_entry_d y v G →
      M.mem i k → Rd_entry_d i b u → Rd_entry_d i c v → M.MemberSubset c b)
    (wins : ∀ k x v D, Rd_entry_d k x a → Rd_entry_d x v G → Rd_entry_d k D L →
      ∃ r, M.mem r D ∧ Fn0_d k P r ∧ M.MemberSubset r v) :
    ∃ b, Fn0_d w P b ∧ ∀ n E, M.mem n w → Rd_entry_d n E A →
      ∃ r, M.mem r E ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z hw P
  obtainₛ (point) F,ff,read := ⟪k ∈ w ↦ r ∈ I | Fn0_d(k,P,r) ∧
    ∃ x v, rd_entry0_sat_l(k,x,a) ∧ rd_entry0_sat_l(x,v,G) ∧ r ⊆ v⟫ using J
  case value =>
    intro k kw
    obtain ⟨x,xy,kx⟩ := plays.2.1 k kw
    obtain ⟨v,_,xv⟩ := norm.2.1 x xy
    obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K (ht x v xv)) kw
    refine ⟨r,(idx r).mpr ⟨k,kw,rf⟩,⟨fn0_of_function_l K rf,x,v,kx,xv,
      (ds_restrict_iff_l J rf (fn0_function_l K (ht x v xv)).1).mp cut⟩,?_⟩
    rintro t ⟨tf,y,g,ky,yg,tg⟩
    obtain rfl := (fn0_function_l K plays).1.2 _ _ _ ky kx
    obtain rfl := (fn0_function_l K norm).1.2 _ _ _ yg xv
    exact cut.eq Z.1 ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K (ht y g yg)).1).mpr tg)
  have ff' := fn0_of_function_l K ff
  have ty k r (kr : Rd_entry_d k r F) := ((read k r).mp kr).2.1
  have subentry {p t i b : M.Domain} (pt : M.MemberSubset p t) (ib : Rd_entry_d i b p) :
      Rd_entry_d i b t := ib.elim fun d h => ⟨d,h.1,pt d h.2⟩
  apply gh_martin_triangle_thread Z hw ord ff' ty
  · intro k l r s i b c sl kr ls ik ib ic
    obtain ⟨x,u,kx,xu,ru⟩ := ((read k r).mp kr).2.2
    obtain ⟨y,v,ly,yv,sv⟩ := ((read l s).mp ls).2.2
    exact compare k l x y u v i b c sl kx ly xu yv ik (subentry ru ib) (subentry sv ic)
  · intro k r kr
    obtain ⟨kw,rf,x,v,kx,xv,rv⟩ := (read k r).mp kr
    obtain ⟨D,_,kD⟩ := tests.2.1 k kw
    obtain ⟨t,tD,tf,tv⟩ := wins k x v D kx xv kD
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K (ht x v xv)).1).mpr tv).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K (ht x v xv)).1).mpr rv)
    exact refined k D kD t tD

#print axioms gh_martin_triangle_stabilizes
#print axioms gh_martin_triangle_thread
#print axioms gh_martin_refine_tests
#print axioms gh_martin_thread_of_adjacent_plays
end UltimateL.Intro.RankMarker
