import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! The finite-check part of Larson 9.4. A row of an actual table says
which finite prefixes certify one requirement. A separate natural-number
track gives a deadline (an accepted prefix length) for every requirement.
The original play and filter tracks need not by themselves form a closed set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The set V contains the tuples (requirement, accepted finite word). -/
set_predicate GhLarsonAccepted / ghLarsonAccepted_m (X B V i m z) in M :=
  ⟪∃ t ∈ B, Fn0_d(m,X,t) ∧ t ⊆ z ∧ rd_entry0_sat_l(i,t,V)⟫

set_predicate GhLarsonAllChecks / ghLarsonAllChecks_m (w X B V z) in M :=
  ⟪∀ i ∈ w, ∃ m ∈ w, GhLarsonAccepted(X,B,V,i,m,z)⟫

private set_predicate GhLarsonDeadline / ghLarsonDeadline_m (w X B V i m z) in M :=
  ⟪m ∈ w ∧ GhLarsonAccepted(X,B,V,i,m,z) ∧
    ∀ j ∈ m, ¬ GhLarsonAccepted(X,B,V,i,j,z)⟫

/-- The original word t is exactly the prefix of the first projection of q.
It only inspects positions below the announced length m. -/
set_predicate GhLarsonReadPrefix / ghLarsonReadPrefix_m (m X q t) in M :=
  ⟪∀ j ∈ m, ∀ a ∈ X, rd_entry0_sat_l(j,a,t) ↔
    ∃ b k, rd_entry0_sat_l(j,b,q) ∧ kpair0_sat_l(b,a,k)⟫

/-- On a length-k word, check requirements announced before k whenever
the announced length is at most k. These are genuine internal finite lengths. -/
set_predicate GhLarsonPending / ghLarsonPending_m (w X C B V k q) in M :=
  ⟪∀ i ∈ k, ∀ b ∈ C, rd_entry0_sat_l(i,b,q) →
    ∀ a ∈ X, ∀ m ∈ w, kpair0_sat_l(b,a,m) → m ⊆ k →
      ∃ t ∈ B, Fn0_d(m,X,t) ∧ GhLarsonReadPrefix(m,X,q,t) ∧ rd_entry0_sat_l(i,t,V)⟫

private theorem larson_entry_sub {i a s t : M.Domain} (sub : M.MemberSubset s t) :
    Rd_entry_d i a s → Rd_entry_d i a t := by
  rintro ⟨p,pa,ps⟩
  exact ⟨p,pa,sub p ps⟩

include Z in
private theorem larson_word_entries {n k C s q : M.Domain}
    (sf : Fn0_d n C s) (qf : Fn0_d k C q) (sq : M.MemberSubset s q)
    {i : M.Domain} (in' : M.mem i n) (a : M.Domain) :
    Rd_entry_d i a s ↔ Rd_entry_d i a q := by
  refine ⟨larson_entry_sub sq,?_⟩
  intro ia
  obtain ⟨u,_,iu⟩ := sf.2.1 i in'
  have eq := (fn0_function_l K qf).1.2 i u a (larson_entry_sub sq iu) ia
  exact eq ▸ iu

include Z in
private theorem larson_read_stable {n k C s q X m t : M.Domain}
    (sf : Fn0_d n C s) (qf : Fn0_d k C q) (sq : M.MemberSubset s q)
    (mn : M.MemberSubset m n) :
    GhLarsonReadPrefix m X s t ↔ GhLarsonReadPrefix m X q t := by
  have same j (jm : M.mem j m) a : (∃ b l, Rd_entry_d j b s ∧ KPair_d M b a l) ↔
      (∃ b l, Rd_entry_d j b q ∧ KPair_d M b a l) :=
    exists_congr fun b => exists_congr fun _ => and_congr (larson_word_entries Z sf qf sq (mn j jm) b) Iff.rfl
  exact ⟨fun h j jm a ax => (h j jm a ax).trans (same j jm a),
    fun h j jm a ax => (h j jm a ax).trans (same j jm a).symm⟩

include Z in
private theorem larson_pending_down {w X C B V n k s q : M.Domain}
    (sf : Fn0_d n C s) (qf : Fn0_d k C q) (sq : M.MemberSubset s q)
    (ok : GhLarsonPending w X C B V k q) :
    GhLarsonPending w X C B V n s := by
  have nk : M.MemberSubset n k := by
    intro j jn
    obtain ⟨u,_,ju⟩ := sf.2.1 j jn
    exact (qf.bound_l (larson_entry_sub sq ju)).1
  intro i in' b bc ib a ax m mw pair mn
  obtain ⟨t,tb,tf,read,mark⟩ := ok i (nk i in') b bc (larson_entry_sub sq ib)
    a ax m mw pair (fun j jm => nk j (mn j jm))
  exact ⟨t,tb,tf,(larson_read_stable Z sf qf sq mn).mpr read,mark⟩

include Z in
private theorem larson_cut_at {w i m : M.Domain} (hw : M.IsOmega w)
    (iw : M.mem i w) (mw : M.mem m w) :
    ∃ k, M.mem k w ∧ M.mem i k ∧ M.MemberSubset m k := by
  obtain ⟨j,hs,jw⟩ := hw.1.2 i iw
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem jw) (ow.mem mw) with e|lt|gt
  · subst m
    exact ⟨j,jw,hs.predecessor_mem,fun _ => id⟩
  · exact ⟨m,mw,(ow.mem mw).transitive j lt i hs.predecessor_mem,fun _ => id⟩
  · exact ⟨j,jw,hs.predecessor_mem,(ow.mem jw).transitive.memberSubset gt⟩

include Z in
/-- This is an actual tree in the ambient ZF model, not a collection of
external finite tests and not an assertion about the closure of a raw filter. -/
theorem gh_larson_deadline_tree {w X C B V H : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w C H) :
    ∃ T, Tree_d H T ∧ ∀ q, Fn0_d w C q →
      (Branch_d H T q ↔ GhLarsonPending w X C B V w q) := by
  obtainₛ T,nodes := ⟪s ∈ H | ∀ k ∈ w, Fn0_d(k,C,s) → GhLarsonPending(w,X,C,B,V,k,s)⟫
  have tree : Tree_d H T := by
    refine ⟨fun s st => ((nodes s).mp st).1,?_⟩
    intro s st t th ts
    obtain ⟨k,kw,sf⟩ := (words s).mp ((nodes s).mp st).1
    exact (nodes t).mpr ⟨th,fun n _ tf =>
      larson_pending_down Z tf (fn0_of_function_l K sf) ts (((nodes s).mp st).2 k kw (fn0_of_function_l K sf))⟩
  refine ⟨T,tree,fun q qf => ?_⟩
  constructor
  · intro branch i iw b bc ib a ax m mw pair _
    obtain ⟨k,kw,ik,mk⟩ := larson_cut_at Z hw iw mw
    obtain ⟨s,sf,restr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K qf) kw
    have sw := (words s).mpr ⟨k,kw,sf⟩
    have sq := (ds_restrict_iff_l J sf (fn0_function_l K qf).1).mp restr
    have ok := ((nodes s).mp (branch s sw sq)).2 k kw (fn0_of_function_l K sf)
    have ib' := (restr.2 i b).mpr ⟨ik,ib⟩
    obtain ⟨t,tb,tf,read,mark⟩ := ok i ik b bc ib' a ax m mw pair mk
    exact ⟨t,tb,tf,(larson_read_stable Z (fn0_of_function_l K sf) qf sq mk).mp read,mark⟩
  · intro ok s sh sq
    exact (nodes s).mpr ⟨sh,fun _ _ sf => larson_pending_down Z sf qf sq ok⟩

include Z in
private theorem larson_read_left {w X m t z q : M.Domain}
    (tf : Fn0_d m X t)
    (left : M.IsLeftFunctionProjection J z q w X) :
    GhLarsonReadPrefix m X q t ↔ M.MemberSubset t z := by
  constructor
  · intro r
    intro p pt
    obtain ⟨i,im,a,ax,pa⟩ := tf.1 p pt
    obtain ⟨v,va,vz⟩ := (left.2 i a).mpr ((r i im a ax).mp ⟨p,pa,pt⟩)
    exact J.unique va pa ▸ vz
  · intro tz
    intro i im a _
    exact (larson_word_entries Z tf (fn0_of_function_l K left.1) tz im a).trans (left.2 i a)

include Z in
private theorem larson_choose_deadlines {w X B V z : M.Domain}
    (hw : M.IsOmega w) (all : GhLarsonAllChecks w X B V z) :
    ∃ d, Fn0_d w w d ∧ ∀ i m, Rd_entry_d i m d → GhLarsonAccepted X B V i m z := by
  have ow := hw.isOrdinal K
  obtainₛ (point) d,df,read := ⟪i ∈ w ↦ m ∈ w | GhLarsonDeadline(w,X,B,V,i,m,z)⟫ using J
  case value =>
    intro i iw
    obtainₛ S,cut := ⟪m ∈ w | GhLarsonAccepted(X,B,V,i,m,z)⟫
    obtain ⟨m,mw,ok⟩ := all i iw
    obtain ⟨n,ns,least⟩ := KP.mem_minimal_exists_d K ⟨m,(cut m).mpr ⟨mw,ok⟩⟩
    obtain ⟨nw,yes⟩ := (cut n).mp ns
    have f : GhLarsonDeadline w X B V i n z := ⟨nw,yes,fun k kn kn' =>
      least k ((cut k).mpr ⟨ow.transitive n nw k kn,kn'⟩) kn⟩
    refine ⟨n,nw,f,fun k g => ?_⟩
    rcases ow.compare_eq_l Z.1 nw g.1 with e|lt|gt
    · exact e
    · exact (g.2.2 n lt yes).elim
    · exact (f.2.2 k gt g.2.1).elim
  exact ⟨d,fn0_of_function_l K df,fun i m h => ((read i m).mp h).2.2.1⟩

include Z in
private theorem larson_zip_left {w X Y z d q : M.Domain}
    (zf : Fn0_d w X z) (df : Fn0_d w Y d) (zip : Td_zip_d z d q) :
    M.IsLeftFunctionProjection J z q w X := by
  refine ⟨fn0_function_l K zf,fun i a => ?_⟩
  constructor
  · intro ia
    obtain ⟨m,_,im⟩ := df.2.1 i (zf.bound_l ia).1
    obtain ⟨b,bp⟩ := J.total a m
    exact ⟨b,m,(zip i b).mpr ⟨a,m,ia,im,bp⟩,bp⟩
  · rintro ⟨b,m,ib,bp⟩
    obtain ⟨u,n,iu,_,bu⟩ := (zip i b).mp ib
    exact (kpair_injective_l M bu bp).1 ▸ iu

include Z in
/-- Existentially dropping a natural-number track recovers exactly the
original countable family of finite-check obligations. The backwards
direction chooses the least internal natural deadline at each position. -/
theorem gh_larson_closed_deadline_projection {w X C B V H : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct J C X w) (words : Fseq_space_d J w C H) :
    ∃ T, Tree_d H T ∧ ∀ z, Fn0_d w X z →
      (Tp_projection_d J w X C H T z ↔ GhLarsonAllChecks w X B V z) := by
  obtain ⟨T,tree,branch⟩ := gh_larson_deadline_tree Z (X:=X) (B:=B) (V:=V) hw words
  have ow := hw.isOrdinal K
  refine ⟨T,tree,fun z zf => ?_⟩
  constructor
  · rintro ⟨q,qf,bq,left⟩ i iw
    have ok := (branch q (fn0_of_function_l K qf)).mp bq
    obtain ⟨b,bc,ib⟩ := qf.2.2 i iw
    obtain ⟨a,ax,m,mw,bp⟩ := (pair b).mp bc
    have sub := ow.transitive.memberSubset mw
    obtain ⟨t,tb,tf,read,mark⟩ := ok i iw b bc ib a ax m mw bp sub
    exact ⟨m,mw,t,tb,tf,(larson_read_left Z tf left).mp read,mark⟩
  · intro checks
    obtain ⟨d,df,cert⟩ := larson_choose_deadlines Z hw checks
    obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair zf df
    have left := larson_zip_left Z zf df zip
    refine ⟨q,fn0_function_l K qf,(branch q qf).mpr ?_,left⟩
    intro i iw b bc ib a ax m mw bp sub
    obtain ⟨a',m',_,im',bp'⟩ := (zip i b).mp ib
    have im : Rd_entry_d i m d := (kpair_injective_l M bp bp').2.symm ▸ im'
    obtain ⟨t,tb,tf,tz,mark⟩ := cert i m im
    exact ⟨t,tb,tf,(larson_read_left Z tf left).mpr tz,mark⟩

#print axioms gh_larson_deadline_tree
#print axioms gh_larson_closed_deadline_projection
end UltimateL.Intro.RankMarker
