import UltimateL_WoodinGHLarsonOrdinalProjection
import UltimateL_WoodinGHOrdinalGameLocalization
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift

/-! One direction of the concrete Larson game reading. The parameters
are the actual conditions P, strong-to-weak order L, indexed dense-set
graph B, nice-name graph τ and fixed strategy sigma. A raw letter has the
shape (real digit,(play ordinal,filter bit)). This module does not
construct the fair player-II run from a global generic. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonCell / ghLarsonCell_m (s i a p b) in M :=
  ⟪∃ u v, rd_entry0_sat_l(i,u,s) ∧ kpair0_sat_l(u,a,v) ∧ kpair0_sat_l(v,p,b)⟫

set_predicate GhLarsonPicked / ghLarsonPicked_m (s e i p) in M :=
  ⟪∃ a, GhLarsonCell(s,i,a,p,e)⟫

set_predicate GhLarsonLegalLabel / ghLarsonLegalLabel_m (P B p) in M :=
  ⟪p ∈ P ∨ ∃ D, rd_entry0_sat_l(p,D,B)⟫

/-- τ is a relation from conditions to ordered digit assignments. -/
set_predicate GhLarsonNamePair / ghLarsonNamePair_m (τ p i a) in M :=
  ⟪∃ t, kpair0_sat_l(t,i,a) ∧ rd_entry0_sat_l(p,t,τ)⟫

/-- h is exactly the ordinal-play history in the first i positions. -/
set_predicate GhLarsonHistory / ghLarsonHistory_m (κ i s h) in M :=
  ⟪Fn0_d(i,κ,h) ∧
    ∀ j ∈ i, ∀ p ∈ κ, rd_entry0_sat_l(j,p,h) ↔ ∃ a b, GhLarsonCell(s,j,a,p,b)⟫

/-- Local finite-prefix tests for the fixed game. The row n checks all
positions strictly below n. The finitely many positive-delivery
requirements may find witnesses anywhere in the supplied prefix s.
O is the actual set of I-turns; o and e are the two filter bits. -/
set_predicate GhLarsonConcreteCheck / ghLarsonConcreteCheck_m (w κ X P L B τ O sigma o e n s) in M :=
  ⟪(∃ m ∈ w, Fn0_d(m,X,s) ∧ n ⊆ m) ∧
    (∃ k ∈ w, ∃ p, GhLarsonPicked(s,e,k,p)) ∧
    (∀ i ∈ n, ∀ a p b, GhLarsonCell(s,i,a,p,b) →
      GhLarsonLegalLabel(P,B,p) ∧ (Formula.satisfies_extensionalEq_iff_eq(b,o) ∨ Formula.satisfies_extensionalEq_iff_eq(b,e)) ∧
      (Formula.satisfies_extensionalEq_iff_eq(b,e) → p ∈ P) ∧
      (i ∈ O → ∃ h, GhLarsonHistory(κ,i,s,h) ∧ rd_entry0_sat_l(h,p,sigma))) ∧
    (∀ i ∈ n, ∀ j ∈ n, ∀ a a' p b b', GhLarsonCell(s,i,a,p,b) →
      GhLarsonCell(s,j,a',p,b') → Formula.satisfies_extensionalEq_iff_eq(b,b')) ∧
    (∀ i ∈ n, ∀ j ∈ n, ∀ p a q b, GhLarsonPicked(s,e,i,p) → GhLarsonCell(s,j,a,q,b) →
      q ∈ P → rd_entry0_sat_l(p,q,L) → Formula.satisfies_extensionalEq_iff_eq(b,e)) ∧
    (∀ i ∈ n, ∀ j ∈ n, ∀ p q, GhLarsonPicked(s,e,i,p) → GhLarsonPicked(s,e,j,q) →
      ∃ k ∈ w, ∃ r, GhLarsonPicked(s,e,k,r) ∧ rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)) ∧
    (∀ i ∈ n, ∀ a j b D, GhLarsonCell(s,i,a,j,b) → rd_entry0_sat_l(j,D,B) →
      ∃ k ∈ w, ∃ r, GhLarsonPicked(s,e,k,r) ∧ r ∈ D) ∧
    (∀ i ∈ n, ∀ a p b, GhLarsonCell(s,i,a,p,b) →
      (∃ k ∈ w, ∃ r, GhLarsonPicked(s,e,k,r) ∧ GhLarsonNamePair(τ,r,i,a)) ∧
      (∀ j ∈ n, ∀ r d, GhLarsonPicked(s,e,j,r) → GhLarsonNamePair(τ,r,i,d) → Formula.satisfies_extensionalEq_iff_eq(d,a)))⟫

/-- The actual restricted filter: nonempty, upward closed in P on
played conditions, directed there, and meeting every played B-index. -/
set_predicate GhLarsonFilterOn / ghLarsonFilterOn_m (P L B Y G) in M :=
  ⟪G ⊆ P ∧ G ⊆ Y ∧ (∃ p, p ∈ G) ∧
    (∀ p ∈ G, ∀ q ∈ P, q ∈ Y → rd_entry0_sat_l(p,q,L) → q ∈ G) ∧
    (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)) ∧
    ∀ j ∈ Y, ∀ D, rd_entry0_sat_l(j,D,B) → ∃ r ∈ G, r ∈ D⟫

/-- Exactly the real graph read by the nice name with the selected filter.
The digit-index bound agrees with the actual nice-name convention. -/
set_predicate GhLarsonValueOn / ghLarsonValueOn_m (w τ G x) in M :=
  ⟪∀ i a, rd_entry0_sat_l(i,a,x) ↔ i ∈ w ∧ ∃ p ∈ G, GhLarsonNamePair(τ,p,i,a)⟫

set_predicate GhLarsonRunRange / ghLarsonRunRange_m (y Y) in M :=
  ⟪∀ p, p ∈ Y ↔ ∃ i, rd_entry0_sat_l(i,p,y)⟫

/-- The exact soundness part of I's payoff: every real read by any
generic filter through the played subcode belongs to E. This only tests
reals, not arbitrary sets containing the same ordered pairs. -/
set_predicate GhLarsonSoundRun / ghLarsonSoundRun_m (w P L B τ E y) in M :=
  ⟪∀ Y G x, GhLarsonRunRange(y,Y) → Fn0_d(w,w,x) →
    GhLarsonFilterOn(P,L,B,Y,G) → GhLarsonValueOn(w,τ,G,x) → x ∈ E⟫

private theorem larson_concrete_cell_push {s z i a p b : M.Domain} (sz : M.MemberSubset s z) :
    GhLarsonCell s i a p b → GhLarsonCell z i a p b := by
  rintro ⟨u,v,⟨r,ri,rs⟩,uav,vpb⟩
  exact ⟨u,v,⟨r,ri,sz r rs⟩,uav,vpb⟩

include Z in
private theorem larson_concrete_cell_pull {w X m s z i a p b : M.Domain}
    (sf : Fn0_d m X s) (zf : Fn0_d w X z) (sz : M.MemberSubset s z)
    (im : M.mem i m) (hit : GhLarsonCell z i a p b) : GhLarsonCell s i a p b := by
  obtain ⟨u,v,iu,uav,vpb⟩ := hit
  obtain ⟨q,_,iq⟩ := sf.2.1 i im
  have iq' : Rd_entry_d i q z := by
    obtain ⟨r,ri,rs⟩ := iq
    exact ⟨r,ri,sz r rs⟩
  have eq := (fn0_function_l K zf).1.2 i q u iq' iu
  exact ⟨u,v,eq ▸ iq,uav,vpb⟩

include Z in
private theorem larson_concrete_both_indices {w i j : M.Domain}
    (hw : M.IsOmega w) (iw : M.mem i w) (jw : M.mem j w) :
    ∃ n, M.mem n w ∧ M.mem i n ∧ M.mem j n := by
  have ow := hw.isOrdinal K
  rcases ow.compare_eq_l Z.1 iw jw with eq|ij|ji
  · subst j
    obtain ⟨n,suc,nw⟩ := hw.1.2 i iw
    exact ⟨n,nw,suc.predecessor_mem,suc.predecessor_mem⟩
  · obtain ⟨n,suc,nw⟩ := hw.1.2 j jw
    exact ⟨n,nw,(suc i).mpr (.inl ij),suc.predecessor_mem⟩
  · obtain ⟨n,suc,nw⟩ := hw.1.2 i iw
    exact ⟨n,nw,suc.predecessor_mem,(suc j).mpr (.inl ji)⟩

include Z in
private theorem larson_concrete_cell_unique {w X z i a p b a' p' b' : M.Domain}
    (zf : Fn0_d w X z) (c : GhLarsonCell z i a p b) (c' : GhLarsonCell z i a' p' b') :
    a=a' ∧ p=p' ∧ b=b' := by
  obtain ⟨u,v,iu,av,pb⟩ := c
  obtain ⟨u',v',iu',av',pb'⟩ := c'
  have eq := (fn0_function_l K zf).1.2 i u u' iu iu'
  have h := J.injective (eq ▸ av) av'
  have k := J.injective (h.2 ▸ pb) pb'
  exact ⟨h.1,k.1,k.2⟩

set_option maxHeartbeats 1600000 in
include Z in
/-- All finite checks on one full word produce an actual run following
sigma, the actual range of the run, a restricted generic filter and the
exact original input real as its name value. -/
theorem gh_larson_filter_value_of_local_tests {w κ A X I P L B τ O sigma o e z x : M.Domain}
    (hw : M.IsOmega w) (playbit : M.IsCartesianProduct J A κ I)
    (alphabet : M.IsCartesianProduct J X w A)
    (own : ∀ i, M.mem i w → (M.mem i O ↔ Gm_even_d J w i))
    (zf : Fn0_d w X z) (xleft : M.IsLeftFunctionProjection J x z w w)
    (test : ∀ n, M.mem n w → ∃ s, M.MemberSubset s z ∧ GhLarsonConcreteCheck w κ X P L B τ O sigma o e n s) :
    ∃ y Y G, M.IsSetFunctionFromTo J y w κ ∧ Gm_follows_d J true w sigma y ∧
      (∀ i p, Rd_entry_d i p y → GhLarsonLegalLabel P B p) ∧
      (∀ p, M.mem p Y ↔ ∃ i, Rd_entry_d i p y) ∧
      GhLarsonFilterOn P L B Y G ∧ GhLarsonValueOn w τ G x := by
  have ow := hw.isOrdinal K
  have label {i a p b : M.Domain} (hit : GhLarsonCell z i a p b) : M.mem p κ := by
    obtain ⟨u,v,iu,uav,vpb⟩ := hit
    obtain ⟨a',_,v',va,ua⟩ := (alphabet u).mp (zf.bound_l iu).2
    have vv := (J.injective ua uav).2
    obtain ⟨p',pk,b',_,vp⟩ := (playbit v).mp (vv ▸ va)
    exact (J.injective vp vpb).1 ▸ pk
  have cellTotal i (iw : M.mem i w) : ∃ a p b, GhLarsonCell z i a p b := by
    obtain ⟨u,ux,iu⟩ := zf.2.1 i iw
    obtain ⟨a,_,v,va,uv⟩ := (alphabet u).mp ux
    obtain ⟨p,_,b,_,vp⟩ := (playbit v).mp va
    exact ⟨a,p,b,u,v,iu,uv,vp⟩
  have xdigit {i a p b : M.Domain} (hit : GhLarsonCell z i a p b) : Rd_entry_d i a x := by
    obtain ⟨u,v,iu,uv,_⟩ := hit
    exact (xleft.2 i a).mpr ⟨u,v,iu,uv⟩
  obtainₛ (point) y,yf,yread := ⟪i ∈ w ↦ p ∈ κ | ∃ a b, GhLarsonCell(z,i,a,p,b)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,p,b,hit⟩ := cellTotal i iw
    refine ⟨p,label hit,⟨a,b,hit⟩,?_⟩
    rintro q ⟨a',b',hit'⟩
    exact (larson_concrete_cell_unique Z zf hit hit').2.1
  obtainₛ Y,range := ⟪p ∈ κ | ∃ i ∈ w, rd_entry0_sat_l(i,p,y)⟫
  obtainₛ G,chosen := ⟪p ∈ P | ∃ i ∈ w, GhLarsonPicked(z,e,i,p)⟫
  have isRange p : M.mem p Y ↔ ∃ i, Rd_entry_d i p y := by
    exact (range p).trans ⟨fun ⟨_,i,_,ip⟩ => ⟨i,ip⟩,
      fun ⟨i,ip⟩ => ⟨yf.output_mem_of_pairMember ip,i,yf.input_mem_of_pairMember ip,ip⟩⟩
  have window i j (iw : M.mem i w) (jw : M.mem j w) :
      ∃ n s, M.mem n w ∧ M.mem i n ∧ M.mem j n ∧ M.MemberSubset s z ∧
        GhLarsonConcreteCheck w κ X P L B τ O sigma o e n s ∧
        ∀ k, M.mem k n → ∀ a p b, GhLarsonCell z k a p b → GhLarsonCell s k a p b := by
    obtain ⟨n,nw,ik,jk⟩ := larson_concrete_both_indices Z hw iw jw
    obtain ⟨s,sz,ok⟩ := test n nw
    obtain ⟨m,_,sf,nm⟩ := ok.1
    exact ⟨n,s,nw,ik,jk,sz,ok,fun k kn _ _ _ c =>
      larson_concrete_cell_pull Z sf zf sz (nm k kn) c⟩
  have pickedPush {s i p : M.Domain} (sz : M.MemberSubset s z) :
      GhLarsonPicked s e i p → GhLarsonPicked z e i p := by
    rintro ⟨a,ap⟩
    exact ⟨a,larson_concrete_cell_push sz ap⟩
  have pickedMem {i p : M.Domain} (iw : M.mem i w) (hit : GhLarsonPicked z e i p) : M.mem p G := by
    obtain ⟨_,s,_,in',_,_,ok,back⟩ := window i i iw iw
    obtain ⟨a,cell⟩ := hit
    obtain ⟨_,_,legal,_,_,_,_,_⟩ := ok
    have pP := (legal i in' a p e (back i in' a p e cell)).2.2.1 rfl
    exact (chosen p).mpr ⟨pP,i,iw,a,cell⟩
  have legalRun i p (ip : Rd_entry_d i p y) : GhLarsonLegalLabel P B p := by
    obtain ⟨iw,a,b,hit⟩ := (yread i p).mp ip
    obtain ⟨_,s,_,in',_,_,ok,back⟩ := window i i iw iw
    obtain ⟨_,_,legal,_,_,_,_,_⟩ := ok
    exact (legal i in' a p b (back i in' a p b hit)).1
  have follows : Gm_follows_d J true w sigma y := by
    intro i iw turn h hs p ip
    have ie : Gm_even_d J w i := turn
    obtain ⟨_,a,b,hit⟩ := (yread i p).mp ip
    obtain ⟨_,s,_,in',_,sz,ok,back⟩ := window i i iw iw
    obtain ⟨_,_,rule,_,_,_,_,_⟩ := ok
    obtain ⟨h',hist,reply⟩ := (rule i in' a p b (back i in' a p b hit)).2.2.2 ((own i iw).mpr ie)
    have sub : M.MemberSubset h' y := by
      intro t tt
      obtain ⟨j,ji,q,qk,tjq⟩ := hist.1.1 t tt
      obtain ⟨a',b',cj⟩ := (hist.2 j ji q qk).mp ⟨t,tjq,tt⟩
      have jw := ow.transitive i iw j ji
      obtain ⟨r,rjq,ry⟩ := (yread j q).mpr ⟨jw,a',b',larson_concrete_cell_push sz cj⟩
      exact J.unique rjq tjq ▸ ry
    have hs' := (ds_restrict_iff_l J (fn0_function_l K hist.1) yf.1).mpr sub
    exact hs'.eq Z.1 hs ▸ reply
  refine ⟨y,Y,G,yf,follows,legalRun,isRange,?_,?_⟩
  · refine ⟨fun p pg => ((chosen p).mp pg).1,?_,?_,?_,?_,?_⟩
    · intro p pg
      obtain ⟨_,i,iw,a,hit⟩ := (chosen p).mp pg
      exact (isRange p).mpr ⟨i,(yread i p).mpr ⟨iw,a,e,hit⟩⟩
    · obtain ⟨n,_,nw⟩ := hw.1.1
      obtain ⟨s,sz,ok⟩ := test n nw
      obtain ⟨_,⟨i,iw,p,hit⟩,_,_,_,_,_,_⟩ := ok
      exact ⟨p,pickedMem iw (pickedPush sz hit)⟩
    · intro p pg q qP qY pq
      obtain ⟨_,i,iw,a,hit⟩ := (chosen p).mp pg
      obtain ⟨j,jq⟩ := (isRange q).mp qY
      obtain ⟨jw,d,b,cq⟩ := (yread j q).mp jq
      obtain ⟨_,s,_,in',jn,_,ok,back⟩ := window i j iw jw
      obtain ⟨_,_,_,_,up,_,_,_⟩ := ok
      have eq := up i in' j jn p d q b ⟨a,back i in' a p e hit⟩ (back j jn d q b cq) qP pq
      exact (chosen q).mpr ⟨qP,j,jw,d,eq ▸ cq⟩
    · intro p pg q qg
      obtain ⟨_,i,iw,a,hit⟩ := (chosen p).mp pg
      obtain ⟨_,j,jw,b,hit'⟩ := (chosen q).mp qg
      obtain ⟨_,s,_,in',jn,sz,ok,back⟩ := window i j iw jw
      obtain ⟨_,_,_,_,_,dir,_,_⟩ := ok
      obtain ⟨k,kw,r,rk,rp,rq⟩ := dir i in' j jn p q ⟨a,back i in' a p e hit⟩
        ⟨b,back j jn b q e hit'⟩
      exact ⟨r,pickedMem kw (pickedPush sz rk),rp,rq⟩
    · intro j jy D jd
      obtain ⟨i,ij⟩ := (isRange j).mp jy
      obtain ⟨iw,a,b,hit⟩ := (yread i j).mp ij
      obtain ⟨_,s,_,in',_,sz,ok,back⟩ := window i i iw iw
      obtain ⟨_,_,_,_,_,_,dense,_⟩ := ok
      obtain ⟨k,kw,r,rk,rd⟩ := dense i in' a j b D (back i in' a j b hit) jd
      exact ⟨r,pickedMem kw (pickedPush sz rk),rd⟩
  · intro i a
    constructor
    · intro ia
      have iw := xleft.1.input_mem_of_pairMember ia
      obtain ⟨a',p,b,c⟩ := cellTotal i iw
      have eq := xleft.1.1.2 i a' a (xdigit c) ia
      have c' : GhLarsonCell z i a p b := eq ▸ c
      obtain ⟨_,s,_,in',_,sz,ok,back⟩ := window i i iw iw
      obtain ⟨_,_,_,_,_,_,_,value⟩ := ok
      obtain ⟨k,kw,r,rk,name⟩ := (value i in' a p b (back i in' a p b c')).1
      exact ⟨iw,r,pickedMem kw (pickedPush sz rk),name⟩
    · rintro ⟨iw,r,rg,name⟩
      obtain ⟨_,j,jw,b,hit⟩ := (chosen r).mp rg
      obtain ⟨a',p,d,c⟩ := cellTotal i iw
      obtain ⟨_,s,_,in',jn,_,ok,back⟩ := window i j iw jw
      obtain ⟨_,_,_,_,_,_,_,value⟩ := ok
      have eq := (value i in' a' p d (back i in' a' p d c)).2 j jn r a
        ⟨b,back j jn b r e hit⟩ name
      exact eq.symm ▸ xdigit c

/-- The two free input slots are the requirement number and finite word. -/
noncomputable def ghLarsonConcreteSchema : BinarySchema 11 :=
  ⟨closedₛ ghLarsonConcreteCheck_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest⟩

def ghLarsonConcreteEnv (w κ X P L B τ O sigma o e : M.Domain) : Env M 11 :=
  ⟨fun i => [w,κ,X,P,L,B,τ,O,sigma,o,e].get i,fun _ => w⟩

include Z in
theorem gh_larson_concrete_schema_sat (w κ X P L B τ O sigma o e n s : M.Domain) :
    ghLarsonConcreteSchema.denote (ghLarsonConcreteEnv w κ X P L B τ O sigma o e) n s ↔
      GhLarsonConcreteCheck w κ X P L B τ O sigma o e n s := by
  simp only [ghLarsonConcreteSchema,schema_eval,ghLarsonConcreteCheck_sat_l Z.1]
  rfl

include Z in
/-- The sound part of the Larson payoff is itself an actual set in N. -/
theorem gh_larson_sound_payoff_exists (w P L B τ E Runs : M.Domain) :
    ∃ W, ∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P L B τ E y := by
  obtainₛ W,read := ⟪y ∈ Runs | GhLarsonSoundRun(w,P,L,B,τ,E,y)⟫
  exact ⟨W,read⟩

set_option maxHeartbeats 800000 in
include Z in
/-- The sound direction of the exact `meaning` premise in the
finite-schema projection theorem. The strategy is a native winning
strategy for W; W only needs to imply the actual restricted-code
soundness on legal runs. The converse needs a separate fair run. -/
theorem gh_larson_checked_path_mem_of_iwin
    {w κ A X I P L B τ O sigma o e E H Runs W F x : M.Domain}
    (hw : M.IsOmega w) (playbit : M.IsCartesianProduct J A κ I)
    (alphabet : M.IsCartesianProduct J X w A)
    (hist : Fseq_space_d J w κ H) (runs : M.IsFunctionSpace J Runs w κ)
    (parity : Gs_parity_d (M:=M) w O)
    (iwin : GhOrdinalWin (M:=M) true w κ H O Runs W sigma)
    (sound : ∀ y, M.mem y W → (∀ i p, Rd_entry_d i p y → GhLarsonLegalLabel P B p) →
      GhLarsonSoundRun w P L B τ E y)
    (hit : ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧
      ∀ i, M.mem i w → ∃ m, M.mem m w ∧ ∃ s, M.mem s F ∧ Fn0_d m X s ∧
        M.MemberSubset s z ∧
          ghLarsonConcreteSchema.denote (ghLarsonConcreteEnv w κ X P L B τ O sigma o e) i s) :
    M.mem x E := by
  obtain ⟨z,zf,xleft,checks⟩ := hit
  have localTests n (nw : M.mem n w) :
      ∃ s, M.MemberSubset s z ∧ GhLarsonConcreteCheck w κ X P L B τ O sigma o e n s := by
    obtain ⟨_,_,s,_,_,sz,ok⟩ := checks n nw
    exact ⟨s,sz,(gh_larson_concrete_schema_sat Z w κ X P L B τ O sigma o e n s).mp ok⟩
  have own := (gs_parity_iff_l Z hw).mp parity
  obtain ⟨y,Y,G,yf,follows,legal,range,filt,value⟩ :=
    gh_larson_filter_value_of_local_tests Z hw playbit alphabet own zf xleft localTests
  have wins := (gh_ordinal_win_iff_native Z true hw hist runs parity).mp iwin
  have yw : M.mem y W := wins.2 y (fn0_of_function_l K yf) follows
  exact sound y yw legal Y G x range (fn0_of_function_l K xleft.1) filt value

#print axioms gh_larson_filter_value_of_local_tests
#print axioms gh_larson_concrete_schema_sat
#print axioms gh_larson_sound_payoff_exists
#print axioms gh_larson_checked_path_mem_of_iwin
end UltimateL.Intro.RankMarker
