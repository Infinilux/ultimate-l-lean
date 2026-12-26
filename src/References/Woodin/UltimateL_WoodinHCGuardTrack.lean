import UltimateL_WoodinHODQueryWitness
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! Certificates for the basic code-validity tree. Extensionality is not
checked by an absence of conflicts in the current prefix: a separate
witness track records an actual distinguishing predecessor for each
pair of unequal nodes of the coded domain. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate HCSeparatesPair / hcSeparatesPair_m (f g D R k u) in M using Z.1 :=
  ⟪∀ i ∈ D, ∀ j ∈ D, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) →
    u ∈ D ∧ ¬ (rd_entry0_sat_l(u,i,R) ↔ rd_entry0_sat_l(u,j,R))⟫

/-- There is one internal real selecting distinguishing predecessors for
all pairs, not a different external choice made at each prefix. Indices
outside the domain, and the diagonal, impose no restrictions. -/
theorem kc_extensionality_witness_track {w f g D R : M.Domain}
    (hw : M.IsOmega w) (index : Kc_index_d I w f g) (sub : M.MemberSubset D w) :
    Wc_ext_d D R ↔ ∃ s, Fn0_d (M := M) w w s ∧
      ∀ k i j u, Rd_entry_d k i f → Rd_entry_d k j g → Rd_entry_d k u s →
        M.mem i D → M.mem j D → i ≠ j →
        M.mem u D ∧ ¬ (Rd_entry_d u i R ↔ Rd_entry_d u j R) := by
  classical
  constructor
  · intro ext
    have ex (k) (kw : M.mem k w) : ∃ u, M.mem u w ∧ HCSeparatesPair f g D R k u := by
      obtain ⟨i,_,ki⟩ := index.fst.2.1 k kw
      obtain ⟨j,_,kj⟩ := index.snd.2.1 k kw
      by_cases h : M.mem i D ∧ M.mem j D ∧ i ≠ j
      · obtain ⟨u,ud,diff⟩ : ∃ u, M.mem u D ∧ ¬ (Rd_entry_d u i R ↔ Rd_entry_d u j R) := by
          apply Classical.byContradiction
          intro hn
          exact h.2.2 (ext i h.1 j h.2.1 (fun u ud => Classical.byContradiction fun hd => hn ⟨u,ud,hd⟩))
        refine ⟨u,sub u ud,fun a ha b hb cond => ?_⟩
        obtain rfl : i = a := (fn0_function_l K index.fst).1.2 k i a ki cond.1
        obtain rfl : j = b := (fn0_function_l K index.snd).1.2 k j b kj cond.2.1
        exact ⟨ud,diff⟩
      · refine ⟨k,kw,fun a ha b hb cond => ?_⟩
        obtain rfl : i = a := (fn0_function_l K index.fst).1.2 k i a ki cond.1
        obtain rfl : j = b := (fn0_function_l K index.snd).1.2 k j b kj cond.2.1
        exact (h ⟨ha,hb,cond.2.2⟩).elim
    have ord := hw.isOrdinal K
    obtainₛ (point) s, sf, read := ⟪k ∈ w ↦ u ∈ w |
      u ∈ w ∧ HCSeparatesPair(f,g,D,R,k,u) ∧ ∀ a ∈ u, ¬ HCSeparatesPair(f,g,D,R,k,a)⟫ using I
    case total =>
      intro k kw
      obtainₛ U, uu := ⟪u ∈ w | HCSeparatesPair(f,g,D,R,k,u)⟫
      obtain ⟨a,aw,ha⟩ := ex k kw
      obtain ⟨u,uU,least⟩ := ord.least_eq_l Z.1 (fun u h => ((uu u).mp h).1) ⟨a,(uu a).mpr ⟨aw,ha⟩⟩
      obtain ⟨uw,hu⟩ := (uu u).mp uU
      exact ⟨u, ⟨uw,hu,fun a au good => by
        rcases least a ((uu a).mpr ⟨ord.transitive u uw a au,good⟩) with eq | ua
        · exact (KP.mem_irrefl_d K u (eq ▸ au)).elim
        · exact (KP.mem_irrefl_d K u ((ord.mem uw).transitive a au u ua)).elim⟩⟩
    case unique =>
      intro k kw u v hu hv
      rcases ord.compare_eq_l Z.1 hu.1 hv.1 with eq | uv | vu
      · exact eq
      · exact (hv.2.2 u uv hu.2.1).elim
      · exact (hu.2.2 v vu hv.2.1).elim
    refine ⟨s,fn0_of_function_l K sf,fun k i j u ki kj ku id jd ne => ?_⟩
    exact ((read k u).mp ku).2.2.1 i id j jd ⟨ki,kj,ne⟩
  · rintro ⟨s,ss,sep⟩ i id j jd same
    have ord := hw.isOrdinal K
    obtain ⟨k,code⟩ := oc_pair_exists_l I Z (ord.mem (sub i id)) (ord.mem (sub j jd))
    obtain ⟨ki,kj⟩ := (index.read k i j).mpr ⟨sub i id,sub j jd,code⟩
    obtain ⟨u,_,ku⟩ := ss.2.1 k ((index.fst.bound_l ki).1)
    apply Classical.byContradiction
    intro ne
    have q := sep k i j u ki kj ku id jd ne
    exact q.2 (same u q.1)

#print axioms kc_extensionality_witness_track

/-- A finite set of specified reads of an actual branch lies in one
actual node, independent of the alphabet.  Supports in different
tracks must be combined before invoking this lemma. -/
theorem branch_prefix_contains_reads {w Q F T q : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F)
    (fq : M.IsSetFunctionFromTo I q w Q) (br : Branch_d (M := M) F T q)
    (reads : List (M.Domain × M.Domain))
    (h : ∀ r ∈ reads, Rd_entry_d r.1 r.2 q) :
    ∃ s, M.mem s T ∧ M.MemberSubset s q ∧ ∀ r ∈ reads, Rd_entry_d r.1 r.2 s := by
  have ord := hw.isOrdinal K
  have bnd : ∃ n, M.mem n w ∧ ∀ r ∈ reads, M.mem r.1 n := by
    induction reads with
    | nil =>
      obtain ⟨z,_,zw⟩ := hw.1.1
      exact ⟨z,zw,fun _ h => (List.not_mem_nil h).elim⟩
    | cons r reads ih =>
      obtain ⟨n,nw,low⟩ := ih (fun s hs => h s (.tail _ hs))
      have rw := fq.input_mem_of_pairMember (h r (.head _))
      by_cases rn : M.mem r.1 n
      · exact ⟨n,nw,fun t ht => (List.mem_cons.mp ht).elim (fun eq => eq.symm ▸ rn) (low t)⟩
      · obtain ⟨k,step,kw⟩ := hw.1.2 r.1 rw
        have sub : M.MemberSubset n r.1 := by
          rcases ord.compare_eq_l Z.1 rw nw with eq | before | after
          · exact eq.symm ▸ fun _ hh => hh
          · exact (rn before).elim
          · exact (ord.mem rw).transitive.memberSubset after
        exact ⟨k,kw,fun t ht => (List.mem_cons.mp ht).elim
          (fun eq => eq.symm ▸ step.predecessor_mem)
          (fun hs => (step t.1).mpr (.inl (sub _ (low t hs))))⟩
  obtain ⟨n,nw,hn⟩ := bnd
  obtain ⟨s,st,rs⟩ := (tree_branch_l I Z hw fs fq).mp br n nw
  have sf := rs.isSetFunctionFromTo fq (ord.transitive.memberSubset nw)
  refine ⟨s,st,(ds_restrict_iff_l I sf fq.1).mp rs,fun r hr => ?_⟩
  exact (rs.2 r.1 r.2).mpr ⟨hn r hr,h r hr⟩

#print axioms branch_prefix_contains_reads


/-- Unlike a negated edge in a finite prefix, a negative bit is checked
only after its actual digit has been read. -/
set_predicate HCGuardDigit / hcGuardDigit_m (f g p i j k d) in M :=
  ⟪rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ rd_entry0_sat_l(k,d,p)⟫

set_predicate HCGuardPositive / hcGuardPositive_m (k d) in M :=
  ⟪KP.succ0_sat_l(d,k)⟫

/-- The local checks for a fixed rank and distinguishing-witness track.
Every conditional guard is monotone with respect to extending the read
digit graph. In particular, absence of an unread edge is never used
as a negative bit. -/
set_predicate HCGuardOK / hcGuardOK_m (z f g h s p) in M using Z.1 :=
  ⟪(∀ k d, HCGuardDigit(f,g,p,z,z,k,d) → HCGuardPositive(k,d)) ∧
    (∀ i j a b, Kc_edge_d(f,g,p,i,j) ∧ rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(j,b,h) → a ∈ b) ∧
    (∀ k i j u,
      rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ rd_entry0_sat_l(k,u,s) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Kc_bit_d(f,g,p,i,i) ∧ Kc_bit_d(f,g,p,j,j) →
      (∀ a d, HCGuardDigit(f,g,p,u,u,a,d) → HCGuardPositive(a,d)) ∧
      (∀ a d b e, HCGuardDigit(f,g,p,u,i,a,d) ∧ HCGuardDigit(f,g,p,u,j,b,e) →
        ¬ ((¬ Formula.satisfies_extensionalEq_iff_eq(u,i) ∧ HCGuardPositive(a,d)) ↔
          (¬ Formula.satisfies_extensionalEq_iff_eq(u,j) ∧ HCGuardPositive(b,e)))))⟫

theorem hc_guard_prefix_mono {z f g h s p p' : M.Domain}
    (sub : M.MemberSubset p p') (pass : HCGuardOK z f g h s p') : HCGuardOK z f g h s p := by
  have entry {i d} (hd : Rd_entry_d i d p) : Rd_entry_d i d p' :=
    hd.elim fun q hq => ⟨q,hq.1,sub q hq.2⟩
  have digit {i j k d} (hd : HCGuardDigit f g p i j k d) : HCGuardDigit f g p' i j k d :=
    ⟨hd.1,hd.2.1,entry hd.2.2⟩
  have bit {i j} (hb : Kc_bit_d f g p i j) : Kc_bit_d f g p' i j := by
    obtain ⟨k,ki,kj,v,step,kv⟩ := kc_bit_rows_l.mp hb
    exact kc_bit_rows_l.mpr ⟨k,ki,kj,v,step,entry kv⟩
  refine ⟨fun k d hd => pass.1 k d (digit hd),?_,?_⟩
  · rintro i j a b ⟨ij,ia,jb⟩
    exact pass.2.1 i j a b ⟨⟨bit ij.1,bit ij.2.1,ij.2.2.1,bit ij.2.2.2⟩,ia,jb⟩
  · rintro k i j u ⟨ki,kj,ku,ne,ii,jj⟩
    obtain ⟨hu,hx⟩ := pass.2.2 k i j u ⟨ki,kj,ku,ne,bit ii,bit jj⟩
    exact ⟨fun a d hd => hu a d (digit hd),fun a d b e h => hx a d b e ⟨digit h.1,digit h.2⟩⟩

/-- An actual tree of digit prefixes for fixed rank and witness tracks.
A branch passes the full checks: each violation would already be
witnessed in one of its finite prefixes. This is the literal word tree
(`Tree_d`), but it does not yet combine the two existential tracks
into one ordinal-tree projection. -/
theorem hc_guard_fixed_track_tree {w z f g h s F : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w w F) :
    ∃ T, Tree_d (M := M) F T ∧ ∀ q, M.IsSetFunctionFromTo I q w w →
      (Branch_d (M := M) F T q ↔ HCGuardOK z f g h s q) := by
  obtainₛ T, read := ⟪p ∈ F | HCGuardOK(z,f,g,h,s,p)⟫
  refine ⟨T,⟨fun p pt => ((read p).mp pt).1,fun p pt d df sub =>
    (read d).mpr ⟨df,hc_guard_prefix_mono sub ((read p).mp pt).2⟩⟩,?_⟩
  intro q fq
  refine ⟨?_,fun pass p pf sub => (read p).mpr ⟨pf,hc_guard_prefix_mono sub pass⟩⟩
  intro br
  have lock (reads : List (M.Domain × M.Domain))
      (hr : ∀ a ∈ reads, Rd_entry_d a.1 a.2 q) :
      ∃ p, HCGuardOK z f g h s p ∧ ∀ a ∈ reads, Rd_entry_d a.1 a.2 p := by
    obtain ⟨p,pt,_,hp⟩ := branch_prefix_contains_reads Z hw fs fq br reads hr
    exact ⟨p,((read p).mp pt).2,hp⟩
  have bitData {i j} (a : Kc_bit_d f g q i j) :
      ∃ k d, HCGuardDigit f g q i j k d ∧ HCGuardPositive k d := by
    obtain ⟨k,ki,kj,d,suc,kd⟩ := kc_bit_rows_l.mp a
    exact ⟨k,d,⟨ki,kj,kd⟩,suc⟩
  have bitPut {p i j k d : M.Domain} (a : HCGuardDigit f g q i j k d)
      (b : Rd_entry_d k d p) (c : HCGuardPositive k d) : Kc_bit_d f g p i j :=
    kc_bit_rows_l.mpr ⟨k,a.1,a.2.1,d,c,b⟩
  have readList (L : List (M.Domain × M.Domain)) (a : ∀ r ∈ L, Rd_entry_d r.1 r.2 q) :=
    lock L a
  refine ⟨?_,?_,?_⟩
  · intro k d hd
    obtain ⟨p,hp,atRead⟩ := lock [(k,d)] (by simpa using hd.2.2)
    exact hp.1 k d ⟨hd.1,hd.2.1,atRead (k,d) (by simp)⟩
  · rintro i j a b ⟨ij,ia,jb⟩
    obtain ⟨k₁,d₁,x₁,e₁⟩ := bitData ij.1
    obtain ⟨k₂,d₂,x₂,e₂⟩ := bitData ij.2.1
    obtain ⟨k₃,d₃,x₃,e₃⟩ := bitData ij.2.2.2
    obtain ⟨p,hp,atRead⟩ := readList [(k₁,d₁),(k₂,d₂),(k₃,d₃)] (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact x₁.2.2
      · exact x₂.2.2
      · exact x₃.2.2)
    exact hp.2.1 i j a b ⟨⟨bitPut x₁ (atRead (k₁,d₁) (by simp)) e₁,bitPut x₂ (atRead (k₂,d₂) (by simp)) e₂,
      ij.2.2.1,bitPut x₃ (atRead (k₃,d₃) (by simp)) e₃⟩,ia,jb⟩
  · rintro k i j u ⟨ki,kj,ku,ne,ii,jj⟩
    obtain ⟨k₁,d₁,x₁,e₁⟩ := bitData ii
    obtain ⟨k₂,d₂,x₂,e₂⟩ := bitData jj
    refine ⟨?_,?_⟩
    · intro a d ad
      obtain ⟨p,hp,atRead⟩ := lock [(k₁,d₁),(k₂,d₂),(a,d)] (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact x₁.2.2
        · exact x₂.2.2
        · exact ad.2.2)
      exact (hp.2.2 k i j u ⟨ki,kj,ku,ne,bitPut x₁ (atRead (k₁,d₁) (by simp)) e₁,
        bitPut x₂ (atRead (k₂,d₂) (by simp)) e₂⟩).1 a d ⟨ad.1,ad.2.1,atRead (a,d) (by simp)⟩
    · rintro a d b e ⟨ad,be⟩
      obtain ⟨p,hp,atRead⟩ := lock [(k₁,d₁),(k₂,d₂),(a,d),(b,e)] (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact x₁.2.2
        · exact x₂.2.2
        · exact ad.2.2
        · exact be.2.2)
      exact (hp.2.2 k i j u ⟨ki,kj,ku,ne,bitPut x₁ (atRead (k₁,d₁) (by simp)) e₁,
        bitPut x₂ (atRead (k₂,d₂) (by simp)) e₂⟩).2 a d b e
        ⟨⟨ad.1,ad.2.1,atRead (a,d) (by simp)⟩,⟨be.1,be.2.1,atRead (b,e) (by simp)⟩⟩

#print axioms hc_guard_fixed_track_tree


/-- Every internally well-founded relation on an actual subset of ω
admits a rank into the single Hartogs ordinal of ω. The converse does
not assume that the background membership relation is well-founded. -/
theorem wf_on_naturals_iff_bounded_ranking {w Ω D R : M.Domain}
    (hw : M.IsOmega w) (oh : M.IsHartogsNumber I Ω w) (sub : M.MemberSubset D w) :
    Wf_rel_d D R ↔ ∃ rank, M.IsSetFunctionFromTo I rank D Ω ∧
      ∀ i j α β, Rd_entry_d i j R → Rd_entry_d i α rank → Rd_entry_d j β rank → M.mem α β := by
  constructor
  · intro well
    obtain ⟨κ,F,ok,fn,onto,rk⟩ := wr_exists_l I Z well
    obtainₛ g, ig := ⟪D ↪ w⟫ using I via sub
    have small := ZF.ordinal_image_bound_l I Z (hw.isOrdinal K) ⟨g,ig⟩ fn onto
    have bound : M.mem κ Ω := (oh.2 κ ok).mpr small
    refine ⟨F,fn.mono_target_l I (oh.1.transitive.memberSubset bound),?_⟩
    intro i j α β ij ia jb
    exact ((rk.2.2 j β jb).2 α).mpr ⟨i,α,fn.input_mem_of_pairMember ia,ij,ia,.inl rfl⟩
  · rintro ⟨rank,fn,less⟩
    obtain ⟨E,wf,edge⟩ := wf_membership_l Z Ω
    exact wf_of_map_l Z wf (fn0_of_function_l K fn)
      (fun i j α β ij ia jb =>
        (edge α β).mpr ⟨fn.output_mem_of_pairMember ia,fn.output_mem_of_pairMember jb,less i j α β ij ia jb⟩)

/-- The exact guard of an HC code has a bounded-rank presentation,
uniform in the code b. The fixed syntax for shape and the original
relation decoded from b are unchanged. -/
theorem hc_guard_iff_bounded_ranking {w z Ω A B f g b : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x)
    (index : Kc_index_d I w f g) (real : Fn0_d w w b) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) ↔
      ∃ D R h, M.MemberSubset D w ∧ Kc_rel_d f g b D R ∧ M.mem z D ∧ Wc_ext_d D R ∧
        M.IsSetFunctionFromTo I h D Ω ∧
        ∀ i j α β, Rd_entry_d i j R → Rd_entry_d i α h → Rd_entry_d j β h → M.mem α β := by
  constructor
  · intro valid
    obtain ⟨D,R,_,sub,read⟩ := kc_relation_decode_l Z hw index real
    have h := (kc_valid_truth_l Z hw dc hz zw realB index.fst sub read).mp valid
    obtain ⟨rank,hr,less⟩ := (wf_on_naturals_iff_bounded_ranking Z hw oh sub).mp h.wf
    exact ⟨D,R,rank,sub,read,h.root,h.ext,hr,less⟩
  · rintro ⟨D,R,rank,sub,read,root,ext,hr,less⟩
    have well := (wf_on_naturals_iff_bounded_ranking Z hw oh sub).mpr ⟨rank,hr,less⟩
    exact (kc_valid_truth_l Z hw dc hz zw realB index.fst sub read).mpr ⟨root,ext,well⟩

#print axioms wf_on_naturals_iff_bounded_ranking
#print axioms hc_guard_iff_bounded_ranking

include Z in
private theorem hc_digit_exists {w f g p i j : M.Domain} (hw : M.IsOmega w)
    (idx : Kc_index_d I w f g) (fp : Fn0_d w w p) (hi : M.mem i w) (hj : M.mem j w) :
    ∃ k d, HCGuardDigit f g p i j k d := by
  obtain ⟨k,code⟩ := oc_pair_exists_l I Z ((hw.isOrdinal K).mem hi) ((hw.isOrdinal K).mem hj)
  obtain ⟨ki,kj⟩ := (idx.read k i j).mpr ⟨hi,hj,code⟩
  obtain ⟨d,_,kd⟩ := fp.2.1 k (idx.fst.bound_l ki).1
  exact ⟨k,d,ki,kj,kd⟩

include Z in
private theorem hc_digit_bit_iff {w f g p i j k d : M.Domain}
    (idx : Kc_index_d I w f g) (fp : Fn0_d w w p) (read : HCGuardDigit f g p i j k d) :
    Kc_bit_d f g p i j ↔ HCGuardPositive k d := by
  constructor
  · intro bit
    obtain ⟨l,li,lj,v,sv,lv⟩ := kc_bit_rows_l.mp bit
    obtain rfl : l = k := oc_pair_unique_l I Z ((idx.read l i j).mp ⟨li,lj⟩).2.2
      ((idx.read k i j).mp ⟨read.1,read.2.1⟩).2.2
    obtain rfl : v = d := (fn0_function_l K fp).1.2 l v d lv read.2.2
    exact sv
  · intro ok
    exact kc_bit_rows_l.mpr ⟨k,read.1,read.2.1,d,ok,read.2.2⟩

/-- Full-length branch tests recover the actual guard witnesses of the
decoded relation. A distinguishing predecessor always must be a
member of the carrier; only then can its two edges be compared. -/
theorem hc_guard_full_tracks_iff {w z f g D R p h s : M.Domain}
    (hw : M.IsOmega w) (zw : M.mem z w)
    (idx : Kc_index_d I w f g) (fp : Fn0_d w w p)
    (read : Kc_rel_d f g p D R) (sub : M.MemberSubset D w)
    (hs : Fn0_d w w s) :
    HCGuardOK z f g h s p ↔ M.mem z D ∧
      (∀ i j a b, Rd_entry_d i j R → Rd_entry_d i a h → Rd_entry_d j b h → M.mem a b) ∧
      (∀ k i j u, Rd_entry_d k i f → Rd_entry_d k j g → Rd_entry_d k u s →
        M.mem i D → M.mem j D → i ≠ j →
        M.mem u D ∧ ¬ (Rd_entry_d u i R ↔ Rd_entry_d u j R)) := by
  have digits {i j} := hc_digit_exists Z hw idx fp (i := i) (j := j)
  have test {i j k d} (b : HCGuardDigit f g p i j k d) := hc_digit_bit_iff Z idx fp b
  have edge {i j k d} (hi : M.mem i D) (hj : M.mem j D)
      (b : HCGuardDigit f g p i j k d) : Rd_entry_d i j R ↔ i ≠ j ∧ HCGuardPositive k d :=
    (read.edges i j).trans ⟨fun x => ⟨x.2.2.1,(test b).mp x.2.2.2⟩,
      fun v => ⟨(read.carrier i).mp hi,(read.carrier j).mp hj,v.1,(test b).mpr v.2⟩⟩
  constructor
  · intro pass
    obtain ⟨k,d,zd⟩ := digits zw zw
    refine ⟨(read.carrier z).mpr ((test zd).mpr (pass.1 k d zd)),
      fun i j a b ij ia jb => pass.2.1 i j a b ⟨(read.edges i j).mp ij,ia,jb⟩,?_⟩
    intro k i j u ki kj ku hi hj ne
    obtain ⟨mark,dist⟩ := pass.2.2 k i j u
      ⟨ki,kj,ku,ne,(read.carrier i).mp hi,(read.carrier j).mp hj⟩
    have uw := (hs.bound_l ku).2
    obtain ⟨a,d,ud⟩ := digits uw uw
    have hu := (read.carrier u).mpr ((test ud).mpr (mark a d ud))
    obtain ⟨c,e,ui⟩ := digits uw (sub i hi)
    obtain ⟨v,t,uj⟩ := digits uw (sub j hj)
    refine ⟨hu,fun same => dist c e v t ⟨ui,uj⟩ ?_⟩
    exact (edge hu hi ui).symm.trans (same.trans (edge hu hj uj))
  · rintro ⟨root,rank,sep⟩
    refine ⟨fun k d rd => (test rd).mp ((read.carrier z).mp root),
      fun i j a b ⟨ij,ia,jb⟩ => rank i j a b ((read.edges i j).mpr ij) ia jb,?_⟩
    rintro k i j u ⟨ki,kj,ku,ne,ii,jj⟩
    have hi := (read.carrier i).mpr ii
    have hj := (read.carrier j).mpr jj
    obtain ⟨hu,diff⟩ := sep k i j u ki kj ku hi hj ne
    refine ⟨fun a d ud => (test ud).mp ((read.carrier u).mp hu),?_⟩
    rintro a d b e ⟨ui,uj⟩ eq
    exact diff ((edge hu hi ui).trans (eq.trans (edge hu hj uj).symm))

#print axioms hc_guard_full_tracks_iff


/-- The exact basic HC validity guard holds iff there are actual total
certificate tracks and the code is a branch of the corresponding
fixed-track digit tree. The next step is to pack the two tracks into
the alphabet of one tree, not to assume validity at each prefix. -/
theorem kc_valid_iff_fixed_track_tree {w z Ω A B f g p F : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x)
    (idx : Kc_index_d I w f g) (fp : Fn0_d w w p)
    (fs : Fseq_space_d I w w F) :
    Rt_truth_d A B kc_valid_t (fun i => [f,g,p].get i) ↔
      ∃ h s T, M.IsSetFunctionFromTo I h w Ω ∧ Fn0_d w w s ∧
        Tree_d (M := M) F T ∧
        (∀ q, M.IsSetFunctionFromTo I q w w →
          (Branch_d (M := M) F T q ↔ HCGuardOK z f g h s q)) ∧
        Branch_d (M := M) F T p := by
  constructor
  · intro valid
    obtain ⟨D,R,r,sub,read,root,ext,rf,less⟩ :=
      (hc_guard_iff_bounded_ranking Z hw dc oh hz zw realB idx fp).mp valid
    obtain ⟨s,sf,sep⟩ := (kc_extensionality_witness_track Z hw idx sub).mp ext
    obtainₛ e, ie := ⟪idₛ(w)⟫ using I
    have wΩ : M.mem w Ω := (oh.2 w (hw.isOrdinal K)).mpr ⟨e,ie.1⟩
    have zw' : M.mem z Ω := oh.1.transitive w wΩ z zw
    obtainₛ (point) h, hf, hh := ⟪i ∈ w ↦ a ∈ Ω |
      (i ∈ D ∧ rd_entry0_sat_l(i,a,r)) ∨ (i ∉ D ∧ a = z)⟫ using I
    case value =>
      intro i iw
      by_cases id : M.mem i D
      · obtain ⟨a,aw,ia⟩ := rf.2.2 i id
        exact ⟨a,aw,Or.inl ⟨id,ia⟩,fun b q =>
          q.elim (fun q => rf.1.2 i a b ia q.2) (fun q => (q.1 id).elim)⟩
      · exact ⟨z,zw',Or.inr ⟨id,rfl⟩,fun b q =>
          q.elim (fun q => (id q.1).elim) (fun q => q.2.symm)⟩
    have rk i j a b (ij : Rd_entry_d i j R) (ia : Rd_entry_d i a h) (jb : Rd_entry_d j b h) : M.mem a b := by
      have e := (read.edges i j).mp ij
      have id := (read.carrier i).mpr e.1
      have jd := (read.carrier j).mpr e.2.1
      have ri := ((hh i a).mp ia).2.elim (fun q => q.2) (fun q => (q.1 id).elim)
      have rj := ((hh j b).mp jb).2.elim (fun q => q.2) (fun q => (q.1 jd).elim)
      exact less i j a b ij ri rj
    obtain ⟨T,tree,law⟩ := hc_guard_fixed_track_tree Z (z := z) (f := f) (g := g) (h := h) (s := s) hw fs
    have guard := (hc_guard_full_tracks_iff Z (h := h) hw zw idx fp read sub sf).mpr ⟨root,rk,sep⟩
    exact ⟨h,s,T,hf,sf,tree,law,(law p (fn0_function_l K fp)).mpr guard⟩
  · rintro ⟨h,s,T,hf,sf,tree,law,br⟩
    obtain ⟨D,R,_,sub,read⟩ := kc_relation_decode_l Z hw idx fp
    obtain ⟨root,less,sep⟩ := (hc_guard_full_tracks_iff Z hw zw idx fp read sub sf).mp
      ((law p (fn0_function_l K fp)).mp br)
    have ext := (kc_extensionality_witness_track Z hw idx sub).mpr ⟨s,sf,sep⟩
    obtainₛ r, cut := ⟪h ↾ D⟫ using I
    have rf := cut.isSetFunctionFromTo hf sub
    have transfer i j a b (ij : Rd_entry_d i j R) (ia : Rd_entry_d i a r) (jb : Rd_entry_d j b r) :=
      less i j a b ij ((cut.2 i a).mp ia).2 ((cut.2 j b).mp jb).2
    exact (hc_guard_iff_bounded_ranking Z hw dc oh hz zw realB idx fp).mpr ⟨D,R,r,sub,read,root,ext,rf,transfer⟩

#print axioms kc_valid_iff_fixed_track_tree


/-- Each symbol is `(digit,(rank,witness))`. All four coordinate
graphs are formed inside the model at the same internal length n. -/
set_predicate HCGuardTracks / hcGuardTracks_m (n w Ω U q p t h s) in M using I, Z.1 :=
  ⟪Formula.satisfies_isLeftFunctionProjection_iff(p,q,n,w) ∧
    Formula.satisfies_isRightFunctionProjection_iff(t,q,n,U) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(h,t,n,Ω) ∧
    Formula.satisfies_isRightFunctionProjection_iff(s,t,n,w)⟫

theorem hc_guard_tracks_exists {n w Ω U Q q : M.Domain}
    (prod : M.IsCartesianProduct I U Ω w)
    (outer : M.IsCartesianProduct I Q w U)
    (fn : M.IsSetFunctionFromTo I q n Q) :
    ∃ p t h s, HCGuardTracks Z n w Ω U q p t h s := by
  obtain ⟨d,left⟩ := tp_left_l I Z outer
  obtain ⟨p,_,hp⟩ := ZF.fseq_compose_l I Z left.1 fn
  obtain ⟨t,ht⟩ := tp_right_l I Z outer fn
  obtain ⟨l,rleft⟩ := tp_left_l I Z prod
  obtain ⟨h,_,hh⟩ := ZF.fseq_compose_l I Z rleft.1 ht.1
  obtain ⟨s,ss⟩ := tp_right_l I Z prod ht.1
  exact ⟨p,t,h,s,(left.projection_l I Z fn).mp hp,ht,(rleft.projection_l I Z ht.1).mp hh,ss⟩

theorem hc_guard_tracks_prefix {m n w Ω U q q' p t h s p' t' h' s' : M.Domain}
    (sub : M.MemberSubset q q')
    (small : HCGuardTracks Z m w Ω U q p t h s)
    (large : HCGuardTracks Z n w Ω U q' p' t' h' s') :
    M.MemberSubset p p' ∧ M.MemberSubset t t' ∧ M.MemberSubset h h' ∧ M.MemberSubset s s' := by
  have copy {q q' p p' u : M.Domain} (sub : M.MemberSubset q q')
      (a : M.IsLeftFunctionProjection I p q m u) (b : M.IsLeftFunctionProjection I p' q' n u) :
      M.MemberSubset p p' := by
    intro d hd
    obtain ⟨i,v,hp⟩ := a.1.1.1 d hd
    obtain ⟨x,y,ix,xy⟩ := (a.2 i v).mp ⟨d,hp,hd⟩
    have iv := (b.2 i v).mpr ⟨x,y,ix.elim (fun k h => ⟨k,h.1,sub k h.2⟩),xy⟩
    obtain ⟨d',hd',mem⟩ := iv
    exact (kpair_unique_l M Z.1 hd' hp) ▸ mem
  have copyR {q q' p p' u : M.Domain} (sub : M.MemberSubset q q')
      (a : M.IsRightFunctionProjection I p q m u) (b : M.IsRightFunctionProjection I p' q' n u) :
      M.MemberSubset p p' := by
    intro d hd
    obtain ⟨i,v,hp⟩ := a.1.1.1 d hd
    obtain ⟨x,y,ix,xy⟩ := (a.2 i v).mp ⟨d,hp,hd⟩
    have iv := (b.2 i v).mpr ⟨x,y,ix.elim (fun k h => ⟨k,h.1,sub k h.2⟩),xy⟩
    obtain ⟨d',hd',mem⟩ := iv
    exact (kpair_unique_l M Z.1 hd' hp) ▸ mem
  have ts := copyR sub small.2.1 large.2.1
  exact ⟨copy sub small.1 large.1,ts,copy ts small.2.2.1 large.2.2.1,copyR ts small.2.2.2 large.2.2.2⟩

theorem hc_guard_mono_three {z f g h s p h' s' p' : M.Domain}
    (ph : M.MemberSubset h h') (ps : M.MemberSubset s s') (pp : M.MemberSubset p p')
    (pass : HCGuardOK z f g h' s' p') : HCGuardOK z f g h s p := by
  have small := hc_guard_prefix_mono pp pass
  have move {a b x y : M.Domain} (inc : M.MemberSubset x y) (r : Rd_entry_d a b x) : Rd_entry_d a b y :=
    r.elim (fun k h => ⟨k,h.1,inc k h.2⟩)
  exact ⟨small.1,
    fun i j a b ⟨ij,ia,jb⟩ => small.2.1 i j a b ⟨ij,move ph ia,move ph jb⟩,
    fun k i j u ⟨ki,kj,ku,rest⟩ => small.2.2 k i j u ⟨ki,kj,move ps ku,rest⟩⟩

/-- The actual synchronized tree with both certificate tracks included
in its letters. This theorem constructs the set and checks downward
closure. Its projection equivalence is a separate theorem. -/
theorem hc_guard_synchronized_tree {w Ω U Q F z f g : M.Domain}
    (prod : M.IsCartesianProduct I U Ω w)
    (outer : M.IsCartesianProduct I Q w U)
    (fs : Fseq_space_d I w Q F) :
    ∃ T, Tree_d (M := M) F T ∧ ∀ q, M.mem q T ↔ M.mem q F ∧
      ∃ n, M.mem n w ∧ M.IsSetFunctionFromTo I q n Q ∧
        ∃ p t h s, HCGuardTracks Z n w Ω U q p t h s ∧ HCGuardOK z f g h s p := by
  obtainₛ T, read := ⟪q ∈ F | ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
    ∃ p t h s, hcGuardTracks_sat_l(n,w,Ω,U,q,p,t,h,s) ∧ HCGuardOK(z,f,g,h,s,p)⟫ using I
  refine ⟨T,⟨fun q h => ((read q).mp h).1,?_⟩,read⟩
  intro q qt q' qf sub
  obtain ⟨_,n,nw,fn,p,t,h,s,tr,good⟩ := (read q).mp qt
  obtain ⟨m,mw,fm⟩ := (fs q').mp qf
  obtain ⟨p',t',h',s',tr'⟩ := hc_guard_tracks_exists Z prod outer fm
  obtain ⟨pp,_,ph,ps⟩ := hc_guard_tracks_prefix Z sub tr' tr
  exact (read q').mpr ⟨qf,m,mw,fm,p',t',h',s',tr',hc_guard_mono_three ph ps pp good⟩

#print axioms hc_guard_synchronized_tree


/-- An actual synchronized branch passes all tests on its full decoded
tracks. In the extensionality clause the witness and both cross-digit
reads are recovered in one node, not in incompatible extensions. -/
theorem hc_guard_synchronized_branch {w Ω U Q F z f g T q p t h s : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w Q F)
    (fq : M.IsSetFunctionFromTo I q w Q)
    (tracks : HCGuardTracks Z w w Ω U q p t h s)
    (nodes : ∀ r, M.mem r T ↔ M.mem r F ∧
      ∃ n, M.mem n w ∧ M.IsSetFunctionFromTo I r n Q ∧
        ∃ p t h s, HCGuardTracks Z n w Ω U r p t h s ∧ HCGuardOK z f g h s p)
    (br : Branch_d (M := M) F T q) :
    HCGuardOK z f g h s p := by
  have lock (L : List M.Domain) (lw : ∀ i ∈ L, M.mem i w) :
      ∃ p₀ h₀ s₀, HCGuardOK z f g h₀ s₀ p₀ ∧
        (∀ i ∈ L, ∀ a, Rd_entry_d i a p → Rd_entry_d i a p₀) ∧
        (∀ i ∈ L, ∀ a, Rd_entry_d i a h → Rd_entry_d i a h₀) ∧
        (∀ i ∈ L, ∀ a, Rd_entry_d i a s → Rd_entry_d i a s₀) := by
    classical
    let v (i : M.Domain) : M.Domain := if hi : M.mem i w then
      Classical.choose (fq.2.2 i hi) else i
    have vv (i) (hi : M.mem i w) : Rd_entry_d i (v i) q := by
      have hd : Rd_entry_d i (Classical.choose (fq.2.2 i hi)) q := (Classical.choose_spec (fq.2.2 i hi)).2
      simpa [v,hi] using hd
    let reads := L.map (fun i => (i,v i))
    have hr : ∀ a ∈ reads, Rd_entry_d a.1 a.2 q := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact vv i (lw i hi)
    obtain ⟨r,rt,rq,atR⟩ := branch_prefix_contains_reads Z hw fs fq br reads hr
    obtain ⟨_,n,nw,fr,p₀,t₀,h₀,s₀,small,ok⟩ := (nodes r).mp rt
    obtain ⟨pp,_,ph,ps⟩ := hc_guard_tracks_prefix Z rq small tracks
    have within (i) (hi : i ∈ L) : M.mem i n :=
      fr.input_mem_of_pairMember (atR (i,v i) (List.mem_map.mpr ⟨i,hi,rfl⟩))
    have lift {a a₀ A} (fa : M.IsSetFunctionFromTo I a w A)
        (fa₀ : M.IsSetFunctionFromTo I a₀ n A) (sub : M.MemberSubset a₀ a)
        (i) (hi : i ∈ L) (x) (ix : Rd_entry_d i x a) : Rd_entry_d i x a₀ := by
      obtain ⟨y,_,iy⟩ := fa₀.2.2 i (within i hi)
      have ey := fa.1.2 i y x (iy.elim (fun d hd => ⟨d,hd.1,sub d hd.2⟩)) ix
      exact ey ▸ iy
    exact ⟨p₀,h₀,s₀,ok,lift tracks.1.1 small.1.1 pp,
      lift tracks.2.2.1.1 small.2.2.1.1 ph,lift tracks.2.2.2.1 small.2.2.2.1 ps⟩
  let q := p
  have bitData {i j} (a : Kc_bit_d f g q i j) :
      ∃ k d, HCGuardDigit f g q i j k d ∧ HCGuardPositive k d := by
    obtain ⟨k,ki,kj,d,suc,kd⟩ := kc_bit_rows_l.mp a
    exact ⟨k,d,⟨ki,kj,kd⟩,suc⟩
  have bitPut {p i j k d : M.Domain} (a : HCGuardDigit f g q i j k d)
      (b : Rd_entry_d k d p) (c : HCGuardPositive k d) : Kc_bit_d f g p i j :=
    kc_bit_rows_l.mpr ⟨k,a.1,a.2.1,d,c,b⟩
  refine ⟨?_,?_,?_⟩
  · intro k d hd
    obtain ⟨p₀,h₀,s₀,ok,pAt,_,_⟩ := lock [k] (by
      intro j jj
      obtain rfl : j = k := by simpa using jj
      exact (tracks.1.1.input_mem_of_pairMember hd.2.2))
    exact ok.1 k d ⟨hd.1,hd.2.1,pAt k (by simp) d hd.2.2⟩
  · rintro i j a b ⟨ij,ia,jb⟩
    obtain ⟨k₁,d₁,x₁,e₁⟩ := bitData ij.1
    obtain ⟨k₂,d₂,x₂,e₂⟩ := bitData ij.2.1
    obtain ⟨k₃,d₃,x₃,e₃⟩ := bitData ij.2.2.2
    obtain ⟨p₀,h₀,s₀,ok,pAt,hAt,_⟩ := lock [k₁,k₂,k₃,i,j] (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact tracks.1.1.input_mem_of_pairMember x₁.2.2
      · exact tracks.1.1.input_mem_of_pairMember x₂.2.2
      · exact tracks.1.1.input_mem_of_pairMember x₃.2.2
      · exact tracks.2.2.1.1.input_mem_of_pairMember ia
      · exact tracks.2.2.1.1.input_mem_of_pairMember jb)
    exact ok.2.1 i j a b ⟨⟨bitPut x₁ (pAt k₁ (by simp) d₁ x₁.2.2) e₁,
      bitPut x₂ (pAt k₂ (by simp) d₂ x₂.2.2) e₂, ij.2.2.1,
      bitPut x₃ (pAt k₃ (by simp) d₃ x₃.2.2) e₃⟩,
      hAt i (by simp) a ia,hAt j (by simp) b jb⟩
  · rintro k i j u ⟨ki,kj,ku,ne,ii,jj⟩
    obtain ⟨k₁,d₁,x₁,e₁⟩ := bitData ii
    obtain ⟨k₂,d₂,x₂,e₂⟩ := bitData jj
    refine ⟨?_,?_⟩
    · intro a d ad
      obtain ⟨p₀,h₀,s₀,ok,pAt,_,sAt⟩ := lock [k₁,k₂,a,k] (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact tracks.1.1.input_mem_of_pairMember x₁.2.2
        · exact tracks.1.1.input_mem_of_pairMember x₂.2.2
        · exact tracks.1.1.input_mem_of_pairMember ad.2.2
        · exact tracks.2.2.2.1.input_mem_of_pairMember ku)
      exact (ok.2.2 k i j u ⟨ki,kj,sAt k (by simp) u ku,ne,bitPut x₁ (pAt k₁ (by simp) d₁ x₁.2.2) e₁,
        bitPut x₂ (pAt k₂ (by simp) d₂ x₂.2.2) e₂⟩).1 a d ⟨ad.1,ad.2.1,pAt a (by simp) d ad.2.2⟩
    · rintro a d b e ⟨ad,be⟩
      obtain ⟨p₀,h₀,s₀,ok,pAt,_,sAt⟩ := lock [k₁,k₂,a,b,k] (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact tracks.1.1.input_mem_of_pairMember x₁.2.2
        · exact tracks.1.1.input_mem_of_pairMember x₂.2.2
        · exact tracks.1.1.input_mem_of_pairMember ad.2.2
        · exact tracks.1.1.input_mem_of_pairMember be.2.2
        · exact tracks.2.2.2.1.input_mem_of_pairMember ku)
      exact (ok.2.2 k i j u ⟨ki,kj,sAt k (by simp) u ku,ne,bitPut x₁ (pAt k₁ (by simp) d₁ x₁.2.2) e₁,
        bitPut x₂ (pAt k₂ (by simp) d₂ x₂.2.2) e₂⟩).2 a d b e
        ⟨⟨ad.1,ad.2.1,pAt a (by simp) d ad.2.2⟩,⟨be.1,be.2.1,pAt b (by simp) e be.2.2⟩⟩

#print axioms hc_guard_synchronized_branch


include Z in
private theorem zip_guard_tracks {n d r X Y C : M.Domain}
    (prod : M.IsCartesianProduct I C X Y)
    (fd : M.IsSetFunctionFromTo I d n X) (fr : M.IsSetFunctionFromTo I r n Y) :
    ∃ p, M.IsSetFunctionFromTo I p n C ∧
      M.IsLeftFunctionProjection I d p n X ∧ M.IsRightFunctionProjection I r p n Y := by
  obtainₛ (point) p, fp, law := ⟪i ∈ n ↦ v ∈ C |
    ∃ a ∈ X, ∃ b ∈ Y, rd_entry0_sat_l(i,a,d) ∧ rd_entry0_sat_l(i,b,r) ∧ kpair0_sat_l(v,a,b)⟫ using I
  case value =>
    intro i ni
    obtain ⟨a,ax,ia⟩ := fd.2.2 i ni
    obtain ⟨b,by',ib⟩ := fr.2.2 i ni
    obtain ⟨v,ab⟩ := I.total a b
    refine ⟨v,(prod v).mpr ⟨a,ax,b,by',ab⟩,⟨a,ax,b,by',ia,ib,ab⟩,?_⟩
    rintro x ⟨a',_,b',_,ia',ib',ab'⟩
    obtain rfl : a = a' := fd.1.2 i a a' ia ia'
    obtain rfl : b = b' := fr.1.2 i b b' ib ib'
    exact kpair_unique_l M Z.1 ab ab'
  refine ⟨p,fp,⟨fd,?_⟩,⟨fr,?_⟩⟩
  · intro i a
    constructor
    · intro ia
      obtain ⟨b,by',ib⟩ := fr.2.2 i (fd.input_mem_of_pairMember ia)
      obtain ⟨v,ab⟩ := I.total a b
      exact ⟨v,b,(law i v).mpr ⟨fd.input_mem_of_pairMember ia,a,fd.output_mem_of_pairMember ia,b,by',ia,ib,ab⟩,ab⟩
    · rintro ⟨v,b,iv,ab⟩
      obtain ⟨_,a',_,b',_,ia',_,ab'⟩ := (law i v).mp iv
      exact (kpair_injective_l M ab' ab).1 ▸ ia'
  · intro i b
    constructor
    · intro ib
      obtain ⟨a,ax,ia⟩ := fd.2.2 i (fr.input_mem_of_pairMember ib)
      obtain ⟨v,ab⟩ := I.total a b
      exact ⟨v,a,(law i v).mpr ⟨fr.input_mem_of_pairMember ib,a,ax,b,fr.output_mem_of_pairMember ib,ia,ib,ab⟩,ab⟩
    · rintro ⟨v,a,iv,ab⟩
      obtain ⟨_,a',_,b',_,_,ib',ab'⟩ := (law i v).mp iv
      exact (kpair_injective_l M ab' ab).2 ▸ ib'

/-- One actual tree projects onto exactly the valid HC codes. Its
alphabet is the product `ω × (Ω × ω)`, with `Ω=Hartogs(ω)`. The
tree is not a family indexed by arbitrary fixed witnesses. No OD or
ordinal-alphabet recoding is claimed by this theorem. -/
theorem kc_validity_projected_tree
    {w z Ω A B f g U Q F : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x)
    (idx : Kc_index_d I w f g)
    (prod : M.IsCartesianProduct I U Ω w) (outer : M.IsCartesianProduct I Q w U)
    (fs : Fseq_space_d I w Q F) :
    ∃ T, Tree_d (M := M) F T ∧
      (∀ q, M.mem q T ↔ M.mem q F ∧
        ∃ n, M.mem n w ∧ M.IsSetFunctionFromTo I q n Q ∧
          ∃ p t h s, HCGuardTracks Z n w Ω U q p t h s ∧ HCGuardOK z f g h s p) ∧
      ∀ p, Tp_projection_d I w w Q F T p ↔
      M.mem p B ∧ Rt_truth_d A B kc_valid_t (fun i => [f,g,p].get i) := by
  obtain ⟨T,tree,nodes⟩ := hc_guard_synchronized_tree Z (z := z) (f := f) (g := g) prod outer fs
  obtain ⟨F₀,fs₀⟩ := ZF.fseq_space_exists_l I Z hw w
  refine ⟨T,tree,nodes,fun p => ?_⟩
  constructor
  · rintro ⟨q,fq,qb,lp⟩
    have fp := fn0_of_function_l K lp.1
    obtain ⟨p',t,h,s,ts⟩ := hc_guard_tracks_exists Z prod outer fq
    have eq : p' = p := by
      apply (ts.1.1.1.1).eq_of_pairMember_iff Z.1 lp.1.1.1
      exact fun i a => (ts.1.2 i a).trans (lp.2 i a).symm
    subst p'
    have ok := hc_guard_synchronized_branch Z hw fs fq ts nodes qb
    obtain ⟨T₀,tr₀,law⟩ := hc_guard_fixed_track_tree Z (z := z) (f := f) (g := g) (h := h) (s := s) hw fs₀
    exact ⟨(realB p).mpr fp,(kc_valid_iff_fixed_track_tree Z hw dc oh hz zw realB idx fp fs₀).mpr
      ⟨h,s,T₀,ts.2.2.1.1,fn0_of_function_l K ts.2.2.2.1,tr₀,law,(law p lp.1).mpr ok⟩⟩
  · rintro ⟨pb,valid⟩
    have fp := (realB p).mp pb
    obtain ⟨h,s,T₀,fh,ss,_,law,pb⟩ := (kc_valid_iff_fixed_track_tree Z hw dc oh hz zw realB idx fp fs₀).mp valid
    have fpf := fn0_function_l K fp
    obtain ⟨t,ft,lh,rs⟩ := zip_guard_tracks Z prod fh (fn0_function_l K ss)
    obtain ⟨q,fq,lp,rt⟩ := zip_guard_tracks Z outer fpf ft
    have full : HCGuardTracks Z w w Ω U q p t h s := ⟨lp,rt,lh,rs⟩
    have ok := (law p fpf).mp pb
    refine ⟨q,fq,fun n nf sub => ?_,lp⟩
    obtain ⟨l,lw,fl⟩ := (fs n).mp nf
    obtain ⟨p',t',h',s',ts⟩ := hc_guard_tracks_exists Z prod outer fl
    obtain ⟨pp,_,ph,ps⟩ := hc_guard_tracks_prefix Z sub ts full
    exact (nodes n).mpr ⟨nf,l,lw,fl,p',t',h',s',ts,hc_guard_mono_three ph ps pp ok⟩

#print axioms kc_validity_projected_tree


/-- Enumerate a bounded product of ordinals by a genuine ordinal.
Restrict the canonical square enumeration to the bounded product and
collapse its literal range in membership order. -/
private theorem hc_bounded_ordinal_product_chart {a b Ω U : M.Domain}
    (oo : M.IsOrdinal Ω) (aΩ : M.MemberSubset a Ω) (bΩ : M.MemberSubset b Ω)
    (prod : M.IsCartesianProduct I U a b) :
    ∃ δ c, M.IsOrdinal δ ∧ M.IsSetBijectionFromTo I c U δ := by
  obtain ⟨P,pP⟩ := ZF.exists_cartesianProduct Z I Ω Ω
  obtain ⟨η,F,sq⟩ := oc_square_exists_l Z oo pP
  have sf := fn0_function_l K sq.2.2.2.1
  have up : M.MemberSubset U P := fun x hx => by
    obtain ⟨i,hi,j,hj,px⟩ := (prod x).mp hx
    exact (pP x).mpr ⟨i,aΩ i hi,j,bΩ j hj,px⟩
  obtainₛ D,cut := ⟪F ↾ U⟫ using I
  have df := cut.isSetFunctionFromTo sf up
  obtainₛ S,ran := ⟪ranₛ(D)⟫ using I
  have sη : M.MemberSubset S η := fun y hy =>
    ((ran y).mp hy).elim fun _ hd => df.output_mem_of_pairMember hd
  have en : M.IsSetFunctionFromTo I D U S :=
    ⟨df.1,df.2.1,fun x hx => (df.2.2 x hx).imp fun y hy => ⟨(ran y).mpr ⟨x,hy.2⟩,hy.2⟩⟩
  have einj : M.IsSetInjectionFromTo I D U S := ⟨en,fun x y d xd yd => by
    have xd' := ((cut.2 x d).mp xd).2
    have yd' := ((cut.2 y d).mp yd).2
    have xP := sf.input_mem_of_pairMember xd'
    have yP := sf.input_mem_of_pairMember yd'
    obtain ⟨i,_,j,_,xij⟩ := (pP x).mp xP
    obtain ⟨k,_,l,_,ykl⟩ := (pP y).mp yP
    obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z ((sq.codes_l Z i j d).mpr ⟨x,xP,xij,xd'⟩).1
      ((sq.codes_l Z k l d).mpr ⟨y,yP,ykl,yd'⟩).1
    exact kpair_unique_l M Z.1 xij ykl⟩
  have onto : M.IsSetSurjectiveOnto I D U S := fun y hy =>
    ((ran y).mp hy).imp fun x h => ⟨en.input_mem_of_pairMember h,h⟩
  obtain ⟨_,δ,_,order,tp⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal Z I sq.2.2.1 sη
  have od := tp.isOrdinal Z I order
  obtain ⟨C,cf,cr⟩ := tp
  have cFn : M.IsSetFunctionFromTo I C S δ :=
    ⟨cf.1,cf.2.1,fun x hx => ((cf.2.1 x).mp hx).imp
      (fun y hy => ⟨(cr y).mpr ⟨x,hy⟩,hy⟩)⟩
  have cinj : M.IsSetInjectionFromTo I C S δ := ⟨cFn,cf.isSetInjective Z I order⟩
  obtain ⟨j,jf,read⟩ := ZF.exists_compositionFunction Z I en cFn
  refine ⟨δ,j,od,⟨jf,?_⟩,?_⟩
  · intro a b y ay by'
    obtain ⟨_,u,au,uy⟩ := (read a y).mp ay
    obtain ⟨_,v,bv,vy⟩ := (read b y).mp by'
    obtain rfl : u = v := cinj.2 u v y uy vy
    exact einj.2 a b u au bv
  intro y hy
  obtain ⟨x,xy⟩ := (cr y).mp hy
  obtain ⟨a,au,ax⟩ := onto x (cFn.input_mem_of_pairMember xy)
  exact ⟨a,au,(read a y).mpr ⟨au,x,ax,xy⟩⟩

theorem hc_ordinal_product_chart {a b U : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (prod : M.IsCartesianProduct I U a b) :
    ∃ δ c, M.IsOrdinal δ ∧ M.IsSetBijectionFromTo I c U δ := by
  rcases KP.ordinal_trichotomy_l K oa ob with rfl | ab | ba
  · exact hc_bounded_ordinal_product_chart Z oa (fun _ h => h) (fun _ h => h) prod
  · exact hc_bounded_ordinal_product_chart Z ob (ob.transitive a ab) (fun _ h => h) prod
  · exact hc_bounded_ordinal_product_chart Z oa (fun _ h => h) (oa.transitive b ba) prod

private theorem hc_ordinal_witness_alphabet_general {w Ω U : M.Domain}
    (oo : M.IsOrdinal Ω) (wΩ : M.mem w Ω)
    (prod : M.IsCartesianProduct I U Ω w) :
    ∃ δ c, M.IsOrdinal δ ∧ M.IsSetBijectionFromTo I c U δ :=
  hc_bounded_ordinal_product_chart Z oo (fun _ h => h) (oo.transitive w wΩ) prod

theorem hc_ordinal_witness_alphabet {w Ω U : M.Domain}
    (hw : M.IsOmega w) (oh : M.IsHartogsNumber I Ω w)
    (prod : M.IsCartesianProduct I U Ω w) :
    ∃ δ c, M.IsOrdinal δ ∧ M.IsSetBijectionFromTo I c U δ := by
  obtainₛ e, ie := ⟪idₛ(w)⟫ using I
  exact hc_ordinal_witness_alphabet_general Z oh.1 ((oh.2 w (hw.isOrdinal K)).mpr ⟨e,ie.1⟩) prod

#print axioms hc_ordinal_witness_alphabet


include Z in
private theorem ordinal_guard_decode {w U δ Q Q' c : M.Domain}
    (old : M.IsCartesianProduct I Q w U) (new : M.IsCartesianProduct I Q' w δ)
    (cc : M.IsSetBijectionFromTo I c U δ) :
    ∃ d, M.IsSetBijectionFromTo I d Q' Q ∧
      ∀ x y, Rd_entry_d x y d ↔ M.mem x Q' ∧ ∃ a u k,
        KPair_d M x a k ∧ KPair_d M y a u ∧ Rd_entry_d u k c := by
  obtain ⟨r,rr,read⟩ := ZF.exists_inverseBijectionWithPairs Z I cc
  obtainₛ (point) d, df, law := ⟪x ∈ Q' ↦ y ∈ Q |
    ∃ a u k, kpair0_sat_l(x,a,k) ∧ kpair0_sat_l(y,a,u) ∧ rd_entry0_sat_l(u,k,c)⟫ using I
  case value =>
    intro x xn
    obtain ⟨a,aw,k,kδ,ak⟩ := (new x).mp xn
    obtain ⟨u,uU,ku⟩ := rr.1.1.2.2 k kδ
    obtain ⟨y,ay⟩ := I.total a u
    refine ⟨y,(old y).mpr ⟨a,aw,u,uU,ay⟩,⟨a,u,k,ak,ay,(read k u).mp ku⟩,?_⟩
    rintro b ⟨a',u',k',ax,bx,ud⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ak ax
    obtain rfl : u = u' := cc.1.2 u u' k ((read k u).mp ku) ud
    exact kpair_unique_l M Z.1 ay bx
  refine ⟨d,⟨⟨df,?_⟩,?_⟩,law⟩
  · intro x y z xz yz
    obtain ⟨_,a,u,k,ax,az,uk⟩ := (law x z).mp xz
    obtain ⟨_,b,v,l,by',bz,vl⟩ := (law y z).mp yz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M az bz
    obtain rfl : k = l := cc.1.1.1.2 u k l uk vl
    exact kpair_unique_l M Z.1 ax by'
  · intro y yy
    obtain ⟨a,aw,u,uu,ay⟩ := (old y).mp yy
    obtain ⟨k,kk,uk⟩ := cc.1.1.2.2 u uu
    obtain ⟨x,ax⟩ := I.total a k
    have xx := (new x).mpr ⟨a,aw,k,kk,ax⟩
    exact ⟨x,xx,(law x y).mpr ⟨xx,a,u,k,ax,ay,uk⟩⟩

include Z in
private theorem hc_ordinal_guard_projection {w U δ Q Q' F G T c : M.Domain}
    (hw : M.IsOmega w)
    (old : M.IsCartesianProduct I Q w U) (new : M.IsCartesianProduct I Q' w δ)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d I w Q' G)
    (tree : Tree_d (M := M) F T) (cc : M.IsSetBijectionFromTo I c U δ) :
    ∃ d S, (M.IsSetBijectionFromTo I d Q' Q ∧
      (∀ x y, Rd_entry_d x y d ↔ M.mem x Q' ∧ ∃ a u k,
        KPair_d M x a k ∧ KPair_d M y a u ∧ Rd_entry_d u k c)) ∧
      Tr_pull_d I d G T S ∧ Tree_d (M := M) G S ∧ ∀ p,
      Tp_projection_d I w w Q' G S p ↔ Tp_projection_d I w w Q F T p := by
  obtain ⟨d,dd,read⟩ := ordinal_guard_decode Z old new cc
  obtain ⟨S,pull⟩ := tr_pull_exists_l I Z d G T
  refine ⟨d,S,⟨dd,read⟩,pull,pull.tree_l I Z dd.1.1 gs fs tree,?_⟩
  have same {q q' p : M.Domain} (fn : M.IsSetFunctionFromTo I p w w)
      (fq : M.IsSetFunctionFromTo I q' w Q') (rc : Fseq_recode_d I d q' q) :
      M.IsLeftFunctionProjection I p q' w w ↔ M.IsLeftFunctionProjection I p q w w := by
    have eq (i a : M.Domain) :
        (∃ x b, Rd_entry_d i x q' ∧ KPair_d M x a b) ↔
        (∃ y b, Rd_entry_d i y q ∧ KPair_d M y a b) := by
      constructor
      · rintro ⟨x,b,ix,xb⟩
        obtain ⟨y,_,xy⟩ := dd.1.1.2.2 x (fq.output_mem_of_pairMember ix)
        obtain ⟨_,a',u,k,xd,yd,_⟩ := (read x y).mp xy
        obtain ⟨rfl,_⟩ := kpair_injective_l M xb xd
        exact ⟨y,u,(rc.2 i y).mpr ⟨x,ix,xy⟩,yd⟩
      · rintro ⟨y,b,iy,yb⟩
        obtain ⟨x,ix,xy⟩ := (rc.2 i y).mp iy
        obtain ⟨_,a',u,k,xd,yd,_⟩ := (read x y).mp xy
        obtain ⟨rfl,_⟩ := kpair_injective_l M yb yd
        exact ⟨x,k,ix,xd⟩
    exact ⟨fun h => ⟨fn,fun i a => (h.2 i a).trans (eq i a)⟩,
      fun h => ⟨fn,fun i a => (h.2 i a).trans (eq i a).symm⟩⟩
  intro p
  constructor
  · rintro ⟨q',fq',qb,pr⟩
    obtain ⟨q,fq,rc⟩ := ZF.fseq_compose_l I Z dd.1.1 fq'
    exact ⟨q,fq,(pull.branch_l I Z hw dd.1.1 gs fs fq' rc).mp qb,
      (same pr.1 fq' rc).mp pr⟩
  · rintro ⟨q,fq,qb,pr⟩
    obtain ⟨b,bb,readB⟩ := ZF.exists_inverseBijectionWithPairs Z I dd
    obtain ⟨q',fq',rc⟩ := ZF.fseq_compose_l I Z bb.1.1 fq
    have forth : Fseq_recode_d I d q' q := by
      refine ⟨fq.1.1,fun i y => ⟨?_,?_⟩⟩
      · intro iy
        obtain ⟨x,_,yx⟩ := bb.1.1.2.2 y (fq.output_mem_of_pairMember iy)
        exact ⟨x,(rc.2 i x).mpr ⟨y,iy,yx⟩,(readB y x).mp yx⟩
      · rintro ⟨x,ix,xy⟩
        obtain ⟨y',iy',y'x⟩ := (rc.2 i x).mp ix
        obtain rfl : y' = y := dd.1.1.1.2 x y' y ((readB y' x).mp y'x) xy
        exact iy'
    exact ⟨q',fq',(pull.branch_l I Z hw dd.1.1 gs fs fq' forth).mpr qb,
      (same pr.1 fq' forth).mpr pr⟩

/-- The basic guard is the projection of one tree on ω times an actual
ordinal. This is the code-validity guard, not the general projective
query section with an arbitrary set predicate. -/
theorem kc_validity_ordinal_projected_tree {w z Ω A B f g : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x) (idx : Kc_index_d I w f g) :
    ∃ δ Q F T, M.IsOrdinal δ ∧ M.IsCartesianProduct I Q w δ ∧
      Fseq_space_d I w Q F ∧ Tree_d (M := M) F T ∧
      ∀ p, Tp_projection_d I w w Q F T p ↔
        M.mem p B ∧ Rt_truth_d A B kc_valid_t (fun i => [f,g,p].get i) := by
  obtain ⟨U,prod⟩ := ZF.exists_cartesianProduct Z I Ω w
  obtain ⟨δ,c,od,bij⟩ := hc_ordinal_witness_alphabet Z hw oh prod
  obtain ⟨Q,old⟩ := ZF.exists_cartesianProduct Z I w U
  obtain ⟨Q',new⟩ := ZF.exists_cartesianProduct Z I w δ
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z hw Q'
  obtain ⟨T,tree,_,valid⟩ := kc_validity_projected_tree Z hw dc oh hz zw realB idx prod old fs
  obtain ⟨_,S,_,_,st,eq⟩ := hc_ordinal_guard_projection Z hw old new fs gs tree bij
  exact ⟨δ,Q',G,S,od,new,gs,st,fun p => (eq p).trans (valid p)⟩

#print axioms kc_validity_ordinal_projected_tree


/- The following predicates are exact defining equations for the
native objects in the proof, not for a metatheoretic chosen branch. -/
set_predicate HCGuardUniqueTree / hcGuardUniqueTree_m (T w Ω U Q F z f g) in M using I, Z, Z.1 :=
  ⟪∀ q, q ∈ T ↔ q ∈ F ∧ ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
    ∃ p t h s, hcGuardTracks_sat_l(n,w,Ω,U,q,p,t,h,s) ∧ HCGuardOK(z,f,g,h,s,p)⟫

set_predicate HCGuardUniqueDecode / hcGuardUniqueDecode_m (d Q' c) in M using I, Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(d) ∧
    ∀ x y, rd_entry0_sat_l(x,y,d) ↔ x ∈ Q' ∧
      ∃ a u k, kpair0_sat_l(x,a,k) ∧ kpair0_sat_l(y,a,u) ∧ rd_entry0_sat_l(u,k,c)⟫

include Z in
private theorem od_from_od_arguments {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {x : M.Domain} (args : ∀ i, Od_d (M := M) (ρ.bound i))
    (law : ∀ y, φ.denote ρ y ↔ y = x) : Od_d (M := M) x := by
  obtain ⟨w, hw⟩ := ZF.exists_omega Z
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_closed_l Z w φ ρ (fun i => ob_of_od_l Z w (args i)) law)

include Z in
theorem od_hc_guard_tree {T w Ω U Q F z f g : M.Domain}
    (defn : HCGuardUniqueTree Z T w Ω U Q F z f g)
    (ow : Od_d (M := M) w) (oo : Od_d (M := M) Ω) (ou : Od_d (M := M) U)
    (oq : Od_d (M := M) Q) (of' : Od_d (M := M) F) (oz : Od_d (M := M) z)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) : Od_d (M := M) T := by
  let φ : UnarySchema 8 := ⟨closedₛ hcGuardUniqueTree_m .newest (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)⟩
  let ρ : Env M 8 := ⟨fun i => [w,Ω,U,Q,F,z,f,g].get i,fun _ => w⟩
  refine od_from_od_arguments Z φ ρ (Fin.cases ow (Fin.cases oo (Fin.cases ou
    (Fin.cases oq (Fin.cases of' (Fin.cases oz (Fin.cases of (Fin.cases og (fun i => i.elim0))))))))) ?_
  intro y
  have sat : φ.denote ρ y ↔ HCGuardUniqueTree Z y w Ω U Q F z f g := by
    simp only [φ,schema_read,hcGuardUniqueTree_sat_l Z]
    rfl
  refine sat.trans ⟨?_,fun eq => eq.symm ▸ defn⟩
  intro other
  exact Z.1.eq_of_same_members y T (fun q => (other q).trans (defn q).symm)

theorem od_hc_guard_decode {d Q' c : M.Domain}
    (defn : HCGuardUniqueDecode Z d Q' c)
    (oq : Od_d (M := M) Q') (oc : Od_d (M := M) c) :
    Od_d (M := M) d := by
  let φ : UnarySchema 2 := ⟨closedₛ hcGuardUniqueDecode_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [Q',c].get i,fun _ => Q'⟩
  refine od_from_od_arguments Z φ ρ (Fin.cases oq (Fin.cases oc (fun i => i.elim0))) ?_
  intro y
  have sat : φ.denote ρ y ↔ HCGuardUniqueDecode Z y Q' c := by
    simp only [φ,schema_read,hcGuardUniqueDecode_sat_l Z]
    rfl
  refine sat.trans ⟨?_,fun eq => eq.symm ▸ defn⟩
  intro other
  exact other.1.eq_of_pairMember_iff Z.1 defn.1
    (fun a b => (other.2 a b).trans (defn.2 a b).symm)

theorem od_hc_guard_pull {d G T S : M.Domain}
    (defn : Tr_pull_d I d G T S) (od : Od_d (M := M) d)
    (og : Od_d (M := M) G) (ot : Od_d (M := M) T) : Od_d (M := M) S := by
  let φ : UnarySchema 3 := ⟨closedₛ tr_pull_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [d,G,T].get i,fun _ => T⟩
  refine od_from_od_arguments Z φ ρ (Fin.cases od (Fin.cases og (Fin.cases ot (fun i => i.elim0)))) ?_
  intro y
  have sat : φ.denote ρ y ↔ Tr_pull_d I d G T y := by
    simp only [φ,schema_read,tr_pull_sat_l I]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members y S (fun p => (h p).trans (defn p).symm),
    fun eq => eq.symm ▸ defn⟩

/-- Relabel a tree by an actual OD bijection, preserving its real
digit and exactly the projection in both directions. -/
theorem od_hc_ordinal_relabel {w U δ Q Q' F G T c : M.Domain}
    (hw : M.IsOmega w)
    (old : M.IsCartesianProduct I Q w U) (new : M.IsCartesianProduct I Q' w δ)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d I w Q' G)
    (tree : Tree_d (M := M) F T) (cc : M.IsSetBijectionFromTo I c U δ)
    (oc : Od_d (M := M) c) (oq' : Od_d (M := M) Q') (og : Od_d (M := M) G)
    (ot : Od_d (M := M) T) :
    ∃ S, Tree_d (M := M) G S ∧ Od_d (M := M) S ∧ ∀ p,
      Tp_projection_d I w w Q' G S p ↔ Tp_projection_d I w w Q F T p := by
  obtain ⟨d,S,⟨bij,read⟩,pull,st,proj⟩ := hc_ordinal_guard_projection Z hw old new fs gs tree cc
  have od := od_hc_guard_decode Z ⟨bij.1.1.1.1,read⟩ oq' oc
  exact ⟨S,st,od_hc_guard_pull Z pull od og ot,proj⟩

#print axioms hc_ordinal_product_chart
#print axioms od_hc_ordinal_relabel

#print axioms od_hc_guard_tree
#print axioms od_hc_guard_decode
#print axioms od_hc_guard_pull


/-- Construct the chart and the two finite spaces in the actual HOD,
then transfer those same sets. The ordinal Ω is the outer Hartogs
ordinal; it is not recalculated as Hartogs of ω in HOD. -/
private theorem hod_hc_ordinal_charts {w Ω : M.Domain}
    (hw : M.IsOmega w) (oΩ : M.IsOrdinal Ω) (wΩ : M.mem w Ω) :
    ∃ U δ c Q Q' F G, M.IsOrdinal δ ∧ M.IsCartesianProduct I U Ω w ∧
      M.IsSetBijectionFromTo I c U δ ∧ M.IsCartesianProduct I Q w U ∧
      M.IsCartesianProduct I Q' w δ ∧ Fseq_space_d I w Q F ∧ Fseq_space_d I w Q' G ∧
      Od_d (M := M) U ∧ Od_d (M := M) c ∧ Od_d (M := M) Q ∧
      Od_d (M := M) Q' ∧ Od_d (M := M) F ∧ Od_d (M := M) G := by
  let H := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw₀
  obtain rfl : e.map w₀ = w := hw'.eq_l Z.1 hw
  let a : H.Domain := ⟨Ω,hod_ordinal_l Z oΩ⟩
  have oa : H.IsOrdinal a := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oΩ
  obtain ⟨U,up⟩ := ZF.exists_cartesianProduct W J a w₀
  obtain ⟨δ,C,oδ,bc⟩ := hc_ordinal_witness_alphabet_general W oa (show H.mem w₀ a from wΩ) up
  obtain ⟨Q,old⟩ := ZF.exists_cartesianProduct W J w₀ U
  obtain ⟨Q',new⟩ := ZF.exists_cartesianProduct W J w₀ δ
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J W hw₀ Q
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J W hw₀ Q'
  exact ⟨U.val,δ.val,C.val,Q.val,Q'.val,F.val,G.val,
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp oδ,
    image_product_l e.map e.inj e.full up,
    KP.kp_bijection_image_l (ZF.modelsKP W) K e.map e.inj e.full bc,
    image_product_l e.map e.inj e.full old,image_product_l e.map e.inj e.full new,
    image_fseq_l W Z e.map e.inj e.full hw₀ hw' fs,
    image_fseq_l W Z e.map e.inj e.full hw₀ hw' gs,
    hod_od_l U.property,hod_od_l C.property,hod_od_l Q.property,hod_od_l Q'.property,
    hod_od_l F.property,hod_od_l G.property⟩

/-- In particular the canonical HC validity guard has an OD ordinal
tree when its two fixed index columns are OD. The proof builds rank
witnesses internally, transports a real through synchronized prefixes,
and proves OD by unique definitions of the node test, decoder and
tree pullback. No OD hypothesis is imposed on the payoff parameter A. -/
theorem kc_validity_od_ordinal_projected_tree {w z Ω A B f g : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x) (idx : Kc_index_d I w f g)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) :
    ∃ δ Q F T, M.IsOrdinal δ ∧ M.IsCartesianProduct I Q w δ ∧
      Fseq_space_d I w Q F ∧ Tree_d (M := M) F T ∧ Od_d (M := M) T ∧
      ∀ p, Tp_projection_d I w w Q F T p ↔
        M.mem p B ∧ Rt_truth_d A B kc_valid_t (fun i => [f,g,p].get i) := by
  obtainₛ e, ie := ⟪idₛ(w)⟫ using I
  have wΩ := (oh.2 w (hw.isOrdinal K)).mpr ⟨e,ie.1⟩
  obtain ⟨U,δ,c,Q,Q',F,G,oδ,prod,bc,old,new,fs,gs,oU,oc,oQ,oQ',oF,oG⟩ :=
    hod_hc_ordinal_charts Z hw oh.1 wΩ
  obtain ⟨T,tree,nodes,coverage⟩ := kc_validity_projected_tree Z hw dc oh hz zw realB idx prod old fs
  have ot := od_hc_guard_tree Z (show HCGuardUniqueTree Z T w Ω U Q F z f g from nodes)
    (od_ordinal_l Z (hw.isOrdinal K)) (od_ordinal_l Z oh.1) oU oQ oF
    (od_ordinal_l Z ((hw.isOrdinal K).mem zw)) of og
  obtain ⟨d,S,⟨dd,decode⟩,pull,tree',eq⟩ := hc_ordinal_guard_projection Z hw old new fs gs tree bc
  have od := od_hc_guard_decode Z ⟨dd.1.1.1.1,decode⟩ oQ' oc
  exact ⟨δ,Q',G,S,oδ,new,gs,tree',od_hc_guard_pull Z pull od oG ot,
    fun p => (eq p).trans (coverage p)⟩

#print axioms kc_validity_od_ordinal_projected_tree


/-- All coding data required by the basic guard can be supplied without
assuming that either input column is already OD. Pick the pair-index
columns inside the actual HOD and transport the certified coding
convention. The projected set does not depend on the predicate A. -/
theorem kc_basic_validity_od_tree {w z Ω A B : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d I w) (oh : M.IsHartogsNumber I Ω w)
    (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z w)
    (realB : ∀ x, M.mem x B ↔ Fn0_d w w x) :
    ∃ f g δ Q F T, Kc_index_d I w f g ∧ Od_d (M := M) f ∧ Od_d (M := M) g ∧
      M.IsOrdinal δ ∧ M.IsCartesianProduct I Q w δ ∧
      Fseq_space_d I w Q F ∧ Tree_d (M := M) F T ∧ Od_d (M := M) T ∧
      ∀ p, Tp_projection_d I w w Q F T p ↔
        M.mem p B ∧ Rt_truth_d A B kc_valid_t (fun i => [f,g,p].get i) := by
  let H := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw₀
  obtain rfl : e.map w₀ = w := hw'.eq_l Z.1 hw
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W hw₀
  have up := idx.image_l W Z e.map e.inj e.full hw₀
  have of := hod_od_l f.property
  have og := hod_od_l g.property
  obtain ⟨δ,Q,F,T,hδ,hQ,fs,tree,od,law⟩ :=
    kc_validity_od_ordinal_projected_tree Z hw dc oh hz zw realB up of og
  exact ⟨f.val,g.val,δ,Q,F,T,up,of,og,hδ,hQ,fs,tree,od,law⟩

#print axioms kc_basic_validity_od_tree

end UltimateL.Intro.RankMarker
