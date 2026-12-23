import UltimateL_WoodinGHLeastWords
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # Compatible small well-orders on sections of a tree

For a word x of length l the carrier includes exactly the nodes at
levels strictly below l. The same definition is used at l = ω. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q H T x l A R i n s v κ : M.Domain}
  (hw : M.IsOmega ω) (op : M.IsOrdinal P)
  (pair : M.IsCartesianProduct J Q ω P) (space : Fseq_space_d J ω Q H)
  (tree : Tree_d H T) (lw : M.MemberSubset l ω)

set_predicate GhCarrier / ghCarrier_m (ω P Q T l x A) in M :=
  ⟪∀ v, v ∈ A ↔ ∃ i ∈ l, Fn0_d(i,P,v) ∧ ∃ s, Fn0_d(i,ω,s) ∧ s ⊆ x ∧
    ∃ q ∈ T, Fn0_d(i,Q,q) ∧ Td_zip_d(s,v,q)⟫

variable (car : GhCarrier (M := M) ω P Q T l x A)

include Z hw lw in
theorem gh_carrier_exists (P Q T x : M.Domain) : ∃ A, GhCarrier (M := M) ω P Q T l x A := by
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw P
  obtainₛ A,h := ⟪v ∈ G | ∃ i ∈ l, Fn0_d(i,P,v) ∧ ∃ s, Fn0_d(i,ω,s) ∧ s ⊆ x ∧
    ∃ q ∈ T, Fn0_d(i,Q,q) ∧ Td_zip_d(s,v,q)⟫
  refine ⟨A,fun v => (h v).trans ⟨And.right,?_⟩⟩
  intro r
  refine ⟨?_,r⟩
  obtain ⟨j,jl,vf,_⟩ := r
  exact (gs v).mpr ⟨j,lw j jl,fn0_function_l K vf⟩

include lw car in
theorem gh_carrier_words : ∀ v, M.mem v A → ∃ n, M.mem n ω ∧ Fn0_d n P v := by
  intro v va
  obtain ⟨n,nl,vf,_⟩ := (car v).mp va
  exact ⟨n,lw n nl,vf⟩

include hw lw car in
theorem gh_carrier_small (ok : M.IsOrdinal κ) (wk : M.mem ω κ) (pk : M.mem P κ) :
    ∃ ν, M.mem ν κ ∧ M.CardinalLessOrEqual J A ν := by
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw P
  obtain ⟨ν,vk,inf,pv,_⟩ := ZF.common_cardinal_l J Z ok wk pk wk
  obtain ⟨e,ef⟩ := ZF.fseq_bound_l J Z hw inf pv gs
  have sub : M.MemberSubset A G := by
    intro u ua
    obtain ⟨j,jw,uf⟩ := gh_carrier_words lw car u ua
    exact (gs u).mpr ⟨j,jw,fn0_function_l K uf⟩
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z J sub
  exact ⟨ν,vk,ZF.exists_compositionInjection Z J ff ef⟩

include Z hw op car in
theorem gh_carrier_finite_order (nl : M.mem l ω) (kb : GhKB (M := M) ω A R) :
    M.IsSetCodedWellOrder J R A := by
  have ow := hw.isOrdinal K
  refine gh_kb_wellorder Z hw op (gh_carrier_words (ow.transitive l nl) car) kb ?_
  intro t tf lim
  obtain ⟨u,ua,h⟩ := lim l nl
  obtain ⟨j,jl,uf,_⟩ := (car u).mp ua
  obtain ⟨a,_,ja⟩ := tf.2.1 j (ow.transitive l nl j jl)
  exact KP.mem_irrefl_d K j (uf.bound_l ((h j jl a).mpr ja)).1

include Z hw op pair space tree in
theorem gh_carrier_branch_order (xf : Fn0_d ω ω x) (no : ¬ Tp_projection_d J ω ω Q H T x)
    (full : GhCarrier (M := M) ω P Q T ω x A) (kb : GhKB (M := M) ω A R) :
    M.IsSetCodedWellOrder J R A := by
  refine gh_kb_wellorder Z hw op (gh_carrier_words (fun _ h => h) full) kb ?_
  intro t tf lim
  obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair xf tf
  apply no
  refine (tp_zip_branch_l Z pair xf).mpr ⟨t,b,tf,bf,zip,?_⟩
  have fb := fn0_function_l K bf
  refine (tree_branch_l J Z hw space fb).mpr ?_
  intro i iw
  obtain ⟨u,ua,h⟩ := lim i iw
  obtain ⟨j,jw,uf,s,sf,sx,q,qt,qf,zip'⟩ := (full u).mp ua
  obtain ⟨r,rf,rc,_⟩ := ds_prefix_l J Z hw fb iw
  refine ⟨r,tree.2 q qt r ((space r).mpr ⟨i,iw,rf⟩) ?_,rc⟩
  intro d dr
  obtain ⟨k,ki,e,_,de⟩ := (fn0_of_function_l K rf).1 d dr
  obtain ⟨a,c,ka,kc,ac⟩ := (zip k e).mp (((rc.2 k e).mp ⟨d,de,dr⟩).2)
  have ku := (h k ki c).mpr kc
  obtain ⟨a',_,ka'⟩ := sf.2.1 k (uf.bound_l ku).1
  have ka'' : Rd_entry_d k a' x := ka'.elim fun p y => ⟨p,y.1,sx p y.2⟩
  obtain rfl := (fn0_function_l K xf).1.2 k a a' ka ka''
  obtain ⟨d',de',dq⟩ := (zip' k e).mpr ⟨a,c,ka',ku,ac⟩
  exact kpair_unique_l M Z.1 de' de ▸ dq

include Z car in
theorem gh_carrier_cut {B : M.Domain} (ol : M.IsOrdinal n) (nl : M.MemberSubset n l)
    (xf : Fn0_d l ω x) (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (short : GhCarrier (M := M) ω P Q T n s B) :
    M.MemberSubset B A ∧ ∀ i, M.mem i n → ∀ u, Fn0_d i P u → (M.mem u A ↔ M.mem u B) := by
  have sub : M.MemberSubset B A := by
    intro u ub
    obtain ⟨j,jn,f,t,tf,ts,h⟩ := (short u).mp ub
    exact (car u).mpr ⟨j,nl j jn,f,t,tf,fun d hd => sx d (ts d hd),h⟩
  refine ⟨sub,fun i hi u uf => ⟨?_,sub u⟩⟩
  intro ua
  obtain ⟨j,_,g,t,tf,tx,h⟩ := (car u).mp ua
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K uf).2.1 (fn0_function_l K g).2.1
  have cut := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx
  refine (short u).mpr ⟨i,hi,uf,t,tf,?_,h⟩
  intro d dt
  obtain ⟨k,ki,e,_,de⟩ := tf.1 d dt
  obtain ⟨p,pe,ps⟩ := (cut.2 k e).mpr ⟨ol.transitive i hi k ki,d,de,tx d dt⟩
  exact kpair_unique_l M Z.1 pe de ▸ ps


include Z hw space tree car in
theorem gh_carrier_edge {m u q : M.Domain} (kb : GhKB (M := M) ω A R)
    (mw : M.mem m ω) (ml : M.mem m l) (ol : M.IsOrdinal l) (suc : M.SuccessorOf m n)
    (uf : Fn0_d m ω u) (ux : M.MemberSubset u x) (vf : Fn0_d m P v)
    (qt : M.mem q T) (qf : Fn0_d m Q q) (zip : Td_zip_d u v q) :
    ∃ r, Fn0_d n P r ∧ M.MemberSubset r v ∧ Rd_entry_d v r R := by
  have nm := suc.predecessor_mem
  have sub := ((hw.isOrdinal K).mem mw).transitive n nm
  obtainₛ s,sc := ⟪u ↾ n⟫ using J
  obtainₛ r,rc := ⟪v ↾ n⟫ using J
  obtainₛ z,zc := ⟪q ↾ n⟫ using J
  have sf := sc.isSetFunctionFromTo (fn0_function_l K uf) sub
  have rf := rc.isSetFunctionFromTo (fn0_function_l K vf) sub
  have zf := zc.isSetFunctionFromTo (fn0_function_l K qf) sub
  have nw := (hw.isOrdinal K).transitive m mw n nm
  have zt := tree.2 q qt z ((space z).mpr ⟨n,nw,zf⟩)
    ((ds_restrict_iff_l J zf (fn0_function_l K qf).1).mp zc)
  have su := (ds_restrict_iff_l J sf (fn0_function_l K uf).1).mp sc
  have ra := (car r).mpr ⟨n,ol.transitive m ml n nm,fn0_of_function_l K rf,s,fn0_of_function_l K sf,
    fun d h => ux d (su d h),z,zt,fn0_of_function_l K zf,zip.restrict_l Z sc rc zc⟩
  have va := (car v).mpr ⟨m,ml,vf,u,uf,ux,q,qt,qf,zip⟩
  obtain ⟨a,_,na⟩ := vf.2.1 n nm
  exact ⟨r,fn0_of_function_l K rf,(ds_restrict_iff_l J rf (fn0_function_l K vf).1).mp rc,
    (gh_kb_read Z kb).mpr ⟨va,ra,n,nw,fun j jn b =>
      ⟨fun h => (rc.2 j b).mpr ⟨jn,h⟩,fun h => ((rc.2 j b).mp h).2⟩,a,na,
      fun b nb => (KP.mem_irrefl_d K n (rf.input_mem_of_pairMember nb)).elim⟩⟩
#print axioms gh_carrier_exists
#print axioms gh_carrier_words
#print axioms gh_carrier_small
#print axioms gh_carrier_finite_order
#print axioms gh_carrier_branch_order
#print axioms gh_carrier_cut
#print axioms gh_carrier_edge
end UltimateL.Intro.RankMarker
