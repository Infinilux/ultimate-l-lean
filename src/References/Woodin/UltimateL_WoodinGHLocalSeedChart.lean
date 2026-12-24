import UltimateL_WoodinGHLocalMarkedChart
import UltimateL_WoodinGHVoteLowRetract

/-! The real surjection to the initial seed is itself an element of
the original Jensen layer. The graph is formed by bounded separation
from the actual product R × S; the ambient ZF cover alone is not used
to assert that a graph belongs to this layer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R A S p : M.Domain}

private set_predicate GhLocalSeedSupport / ghLocalSeedSupport_m (w R A p y) in M :=
  ⟪y ∈ R ∨ GhEqual(y,A) ∨ GhEqual(y,R) ∨ GhEqual(y,p) ∨ y ∈ w ∨
    ∃ i ∈ w, ∃ j ∈ w, kpair0_sat_l(y,i,j) ∨ pair0_sat_l(y,i,j)⟫

include Z in
private theorem seed_support_iff (real : Baire_d J w R) (ar : M.MemberSubset A R)
    (pair : Pair_d M p A R) (tc : Tc_d (M:=M) p S) :
    ∀ y, M.mem y S ↔ GhLocalSeedSupport w R A p y := by
  have rS := tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have aS := tc.1 p tc.2.1 A ((pair A).mpr (.inl rfl))
  have pairs {i j : M.Domain} (iw : M.mem i w) (jw : M.mem j w) :
      ∃ q, M.mem q S ∧ KPair_d M q i j := by
    obtain ⟨r,rf,read⟩ := ZF.exists_constantFunction Z J (source:=w) jw
    obtain ⟨q,k,qr⟩ := (read i j).mpr ⟨iw,rfl⟩
    exact ⟨q,tc.1 r (tc.1 R rS r ((real.2 r).mpr rf)) q qr,k⟩
  have good y (h : GhLocalSeedSupport w R A p y) : M.mem y S := by
    rcases h with xr|h|h|h|yw|⟨i,iw,j,jw,hy|hy⟩
    · exact tc.1 R rS y xr
    · exact h.symm ▸ aS
    · exact h.symm ▸ rS
    · exact h.symm ▸ tc.2.1
    · obtain ⟨q,qs,u,v,hu,_,qv⟩ := pairs yw yw
      exact tc.1 u (tc.1 q qs u ((qv u).mpr (.inl rfl))) y ((hu y).mpr rfl)
    · obtain ⟨q,qs,k⟩ := pairs iw jw
      exact (kpair_unique_l M Z.1 k hy) ▸ qs
    · obtain ⟨q,qs,_,u,_,hu,qu⟩ := pairs iw jw
      have e := Z.1.eq_of_same_members y u (fun t => (hy t).trans (hu t).symm)
      exact e.symm ▸ tc.1 q qs u ((qu u).mpr (.inr rfl))
  obtainₛ T,read := ⟪y ∈ S | GhLocalSeedSupport(w,R,A,p,y)⟫
  have trans : M.TransitiveSet T := by
    intro y yt z zy
    obtain ⟨ys,shape⟩ := (read y).mp yt
    refine (read z).mpr ⟨tc.1 y ys z zy,?_⟩
    rcases shape with yr|h|h|h|yw|⟨i,iw,j,jw,hy|hy⟩
    · let yf := (real.2 y).mp yr
      obtain ⟨i,j,k⟩ := yf.1.1 z zy
      have edge : M.PairMember J i j y := ⟨z,k,zy⟩
      exact .inr (.inr (.inr (.inr (.inr ⟨i,yf.input_mem_of_pairMember edge,
        j,yf.output_mem_of_pairMember edge,.inl k⟩))))
    · exact .inl (ar z (h ▸ zy))
    · exact .inl (h ▸ zy)
    · exact .inr ((pair z).mp (h ▸ zy) |>.elim Or.inl (fun h => .inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl ((real.1.isOrdinal K).transitive y yw z zy)))))
    · obtain ⟨u,v,hu,hv,uv⟩ := hy
      rcases (uv z).mp zy with rfl|rfl
      · have sg : Pair_d M z i i := fun t =>
          (hu t).trans ⟨Or.inl,fun h => h.elim id id⟩
        exact .inr (.inr (.inr (.inr (.inr ⟨i,iw,i,iw,.inr sg⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨i,iw,j,jw,.inr hv⟩))))
    · exact .inr (.inr (.inr (.inr (.inl
        (((hy z).mp zy).elim (fun h => h.symm ▸ iw) (fun h => h.symm ▸ jw))))))
  have pt : M.mem p T := (read p).mpr ⟨tc.2.1,.inr (.inr (.inr (.inl rfl)))⟩
  exact fun y => ⟨fun ys => ((read y).mp (tc.2.2 T trans pt y ys)).2,good y⟩

private set_predicate GhLocalSeedFields / ghLocalSeedFields_m (w t k i j) in M :=
  ⟪(∃ z ∈ w, num0_sat_l[0] (z) ∧ rd_entry0_sat_l(z,k,t)) ∧
    (∃ z ∈ w, num0_sat_l[1] (z) ∧ rd_entry0_sat_l(z,i,t)) ∧
    (∃ z ∈ w, num0_sat_l[2] (z) ∧ rd_entry0_sat_l(z,j,t))⟫

private theorem seed_fields_delta {n} (w t k i j : Term n) : (ghLocalSeedFields_m w t k i j).IsDelta0 :=
  .conj (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..)))
    (.conj (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..)))
      (.existsMem _ (.conj (num0_delta_l ..) (rd_entry0_delta_l ..))))

private set_predicate GhLocalSeedTag / ghLocalSeedTag_m (A R p k i j r y) in M :=
  ⟪(num0_sat_l[0] (k) ∧ GhEqual(y,r)) ∨
    (num0_sat_l[1] (k) ∧ GhEqual(y,A)) ∨
    (num0_sat_l[2] (k) ∧ GhEqual(y,R)) ∨
    (num0_sat_l[3] (k) ∧ GhEqual(y,p)) ∨
    (num0_sat_l[4] (k) ∧ GhEqual(y,i)) ∨
    (num0_sat_l[5] (k) ∧ kpair0_sat_l(y,i,j)) ∨
    (num0_sat_l[6] (k) ∧ pair0_sat_l(y,i,j)) ∨
    ((¬ (num0_sat_l[0] (k) ∨ num0_sat_l[1] (k) ∨ num0_sat_l[2] (k) ∨
         num0_sat_l[3] (k) ∨ num0_sat_l[4] (k) ∨ num0_sat_l[5] (k) ∨ num0_sat_l[6] (k))) ∧
      GhEqual(y,p))⟫

private theorem seed_tag_delta {n} (A R p k i j r y : Term n) : (ghLocalSeedTag_m A R p k i j r y).IsDelta0 :=
  .disj (.conj (num0_delta_l ..) (.atom ..)) <|
  .disj (.conj (num0_delta_l ..) (.atom ..)) <|
  .disj (.conj (num0_delta_l ..) (.atom ..)) <|
  .disj (.conj (num0_delta_l ..) (.atom ..)) <|
  .disj (.conj (num0_delta_l ..) (.atom ..)) <|
  .disj (.conj (num0_delta_l ..) (kpair0_delta_l ..)) <|
  .disj (.conj (num0_delta_l ..) (pair0_delta_l ..)) <|
  .conj (.neg (.disj (num0_delta_l ..) (.disj (num0_delta_l ..) (.disj (num0_delta_l ..)
    (.disj (num0_delta_l ..) (.disj (num0_delta_l ..) (.disj (num0_delta_l ..) (num0_delta_l ..))))))))
    (.atom ..)

include Z in
private theorem seed_tag_at {n : Nat} {k i j r y : M.Domain} (kn : Num_d n k) :
    GhLocalSeedTag A R p k i j r y ↔
      match n with
      | 0 => y = r
      | 1 => y = A
      | 2 => y = R
      | 3 => y = p
      | 4 => y = i
      | 5 => KPair_d M y i j
      | 6 => Pair_d M y i j
      | _ => y = p := by
  have read m : Num_d m k ↔ m = n :=
    ⟨fun h => num_injective_l K h kn,fun h => h.symm ▸ kn⟩
  rcases n with _|(_|(_|(_|(_|(_|(_|n)))))) <;> simp [GhLocalSeedTag,GhEqual,read]

include Z in
private theorem seed_num (hw : M.IsOmega w) (n : Nat) : ∃ z, M.mem z w ∧ Num_d n z := by
  obtain ⟨z,hn⟩ := num_exists_l K n
  exact ⟨z,num_mem_l Z.1 hw hn,hn⟩

include Z in
private theorem seed_fields_total (real : Baire_d J w R) {t : M.Domain} (tr : M.mem t R) :
    ∃ k i j, M.mem k w ∧ M.mem i w ∧ M.mem j w ∧ GhLocalSeedFields w t k i j := by
  have tf := (real.2 t).mp tr
  obtain ⟨o,ow,no⟩ := seed_num Z real.1 0
  obtain ⟨e,ew,ne⟩ := seed_num Z real.1 1
  obtain ⟨b,bw,nb⟩ := seed_num Z real.1 2
  obtain ⟨k,kw,ok⟩ := tf.2.2 o ow
  obtain ⟨i,iw,ei⟩ := tf.2.2 e ew
  obtain ⟨j,jw,bj⟩ := tf.2.2 b bw
  exact ⟨k,i,j,kw,iw,jw,⟨o,ow,no,ok⟩,⟨e,ew,ne,ei⟩,⟨b,bw,nb,bj⟩⟩

include Z in
private theorem seed_fields_unique {t k i j k' i' j' : M.Domain} (tf : Fn0_d w w t)
    (a : GhLocalSeedFields w t k i j) (b : GhLocalSeedFields w t k' i' j') :
    k = k' ∧ i = i' ∧ j = j' := by
  have eq {n : Nat} {u v : M.Domain}
      (a : ∃ z, M.mem z w ∧ Num_d n z ∧ Rd_entry_d z u t)
      (b : ∃ z, M.mem z w ∧ Num_d n z ∧ Rd_entry_d z v t) : u = v := by
    obtain ⟨o,_,no,ou⟩ := a
    obtain ⟨o',_,no',ov⟩ := b
    have e := num_unique_l Z.1 no' no
    exact (fn0_function_l K tf).1.2 o u v ou (e ▸ ov)
  exact ⟨eq a.1 b.1,eq a.2.1 b.2.1,eq a.2.2 b.2.2⟩

include Z in
private theorem seed_fields_make (real : Baire_d J w R) {k i j : M.Domain}
    (kw : M.mem k w) (iw : M.mem i w) (jw : M.mem j w) :
    ∃ t, M.mem t R ∧ GhLocalSeedFields w t k i j := by
  obtain ⟨o,ow,no⟩ := seed_num Z real.1 0
  obtain ⟨e,ew,ne⟩ := seed_num Z real.1 1
  obtain ⟨b,bw,nb⟩ := seed_num Z real.1 2
  have eo : e ≠ o := fun h => (by decide : (1:Nat) ≠ 0) (num_injective_l K (h ▸ ne) no)
  have bo : b ≠ o := fun h => (by decide : (2:Nat) ≠ 0) (num_injective_l K (h ▸ nb) no)
  have be : b ≠ e := fun h => (by decide : (2:Nat) ≠ 1) (num_injective_l K (h ▸ nb) ne)
  obtainₛ (point) t,tf,read := ⟪x ∈ w ↦ y ∈ w |
    (GhEqual(x,o) ∧ GhEqual(y,k)) ∨ (GhEqual(x,e) ∧ GhEqual(y,i)) ∨
      ((¬ GhEqual(x,o) ∧ ¬ GhEqual(x,e)) ∧ GhEqual(y,j))⟫ using J
  case value =>
    intro x _
    by_cases h : x = o
    · refine ⟨k,kw,.inl ⟨h,rfl⟩,?_⟩
      rintro y (⟨_,rfl⟩|⟨h',_⟩|⟨⟨h',_⟩,_⟩)
      · rfl
      · exact (eo (h'.symm.trans h)).elim
      · exact (h' h).elim
    by_cases h' : x = e
    · refine ⟨i,iw,.inr (.inl ⟨h',rfl⟩),?_⟩
      rintro y (⟨ho,_⟩|⟨_,rfl⟩|⟨⟨_,he⟩,_⟩)
      · exact (h ho).elim
      · rfl
      · exact (he h').elim
    refine ⟨j,jw,.inr (.inr ⟨⟨h,h'⟩,rfl⟩),?_⟩
    rintro y (⟨ho,_⟩|⟨he,_⟩|⟨_,rfl⟩)
    · exact (h ho).elim
    · exact (h' he).elim
    · rfl
  exact ⟨t,(real.2 t).mpr tf,⟨o,ow,no,(read o k).mpr ⟨ow,.inl ⟨rfl,rfl⟩⟩⟩,
    ⟨e,ew,ne,(read e i).mpr ⟨ew,.inr (.inl ⟨rfl,rfl⟩)⟩⟩,
    ⟨b,bw,nb,(read b j).mpr ⟨bw,.inr (.inr ⟨⟨bo,be⟩,rfl⟩)⟩⟩⟩

include Z in
private theorem seed_tag_total (hit : ∀ y, M.mem y S ↔ GhLocalSeedSupport w R A p y)
    {k i j r : M.Domain} (iw : M.mem i w) (jw : M.mem j w) (rr : M.mem r R) :
    ∃ y, M.mem y S ∧ GhLocalSeedTag A R p k i j r y ∧
      ∀ z, GhLocalSeedTag A R p k i j r z → y = z := by
  have same {y : M.Domain} (ys : M.mem y S)
      (read : ∀ z, GhLocalSeedTag A R p k i j r z ↔ z=y) :
      ∃ z, M.mem z S ∧ GhLocalSeedTag A R p k i j r z ∧
        ∀ t, GhLocalSeedTag A R p k i j r t → z=t :=
    ⟨y,ys,(read y).mpr rfl,fun z hz => ((read z).mp hz).symm⟩
  have ps : M.mem p S := (hit p).mpr (.inr (.inr (.inr (.inl rfl))))
  by_cases h : ∃ n, Num_d n k
  · obtain ⟨n,hn⟩ := h
    rcases n with _|(_|(_|(_|(_|(_|(_|n))))))
    · exact same ((hit r).mpr (.inl rr)) (fun _ => seed_tag_at Z hn)
    · exact same ((hit A).mpr (.inr (.inl rfl))) (fun _ => seed_tag_at Z hn)
    · exact same ((hit R).mpr (.inr (.inr (.inl rfl)))) (fun _ => seed_tag_at Z hn)
    · exact same ps (fun _ => seed_tag_at Z hn)
    · exact same ((hit i).mpr (.inr (.inr (.inr (.inr (.inl iw)))))) (fun _ => seed_tag_at Z hn)
    · obtain ⟨y,hy⟩ := J.total i j
      exact ⟨y,(hit y).mpr (.inr (.inr (.inr (.inr (.inr ⟨i,iw,j,jw,.inl hy⟩))))),
        (seed_tag_at Z hn).mpr hy,fun z hz => kpair_unique_l M Z.1 hy ((seed_tag_at Z hn).mp hz)⟩
    · obtain ⟨y,hy⟩ := KP.exists_pair K i j
      refine ⟨y,(hit y).mpr (.inr (.inr (.inr (.inr (.inr ⟨i,iw,j,jw,.inr hy⟩))))),
        (seed_tag_at Z hn).mpr hy,fun z hz => ?_⟩
      have hz' : Pair_d M z i j := (seed_tag_at Z hn).mp hz
      exact Z.1.eq_of_same_members y z (fun v => (hy v).trans (hz' v).symm)
    · exact same ps (fun _ => seed_tag_at Z hn)
  have no n : ¬ Num_d n k := fun hn => h ⟨n,hn⟩
  exact same ps (fun y => by simp [GhLocalSeedTag,GhEqual,no])

private set_predicate GhLocalSeedDecode / ghLocalSeedDecode_m (w R f g A p e y) in M :=
  ⟪∃ t ∈ R, ∃ r ∈ R, ∃ k ∈ w, ∃ i ∈ w, ∃ j ∈ w,
    GhCodePair(w,f,g,t,r,e) ∧ GhLocalSeedFields(w,t,k,i,j) ∧ GhLocalSeedTag(A,R,p,k,i,j,r,y)⟫

private theorem seed_pair_delta {n} (w f g t r e : Term n) :
    (ghCodePair_m w f g t r e).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem seed_decode_delta {n} (w R f g A p e y : Term n) :
    (ghLocalSeedDecode_m w R f g A p e y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (seed_pair_delta ..) (.conj (seed_fields_delta ..) (seed_tag_delta ..)))))))

variable {f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

include real idx in
private theorem seed_decode_total (hit : ∀ y, M.mem y S ↔ GhLocalSeedSupport w R A p y)
    {e : M.Domain} (er : M.mem e R) :
    ∃ y, M.mem y S ∧ GhLocalSeedDecode w R f g A p e y ∧
      ∀ z, GhLocalSeedDecode w R f g A p e z → y=z := by
  have rf v (vr : M.mem v R) := fn0_of_function_l K ((real.2 v).mp vr)
  have fr v (vf : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K vf)
  obtain ⟨t,r,tf,rr,pack⟩ := gh_unpair_real Z idx (rf e er)
  obtain ⟨k,i,j,kw,iw,jw,fields⟩ := seed_fields_total Z real (fr t tf)
  obtain ⟨y,ys,out,unique⟩ := seed_tag_total Z hit iw jw (fr r rr)
  refine ⟨y,ys,⟨t,fr t tf,r,fr r rr,k,kw,i,iw,j,jw,pack,fields,out⟩,?_⟩
  rintro z ⟨t',tr',r',rr',k',_,i',_,j',_,pack',fields',out'⟩
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx tf rr (rf t' tr') (rf r' rr') pack pack'
  obtain ⟨rfl,rfl,rfl⟩ := seed_fields_unique Z tf fields fields'
  exact unique z out'

include real idx in
private theorem seed_decode_hits (hit : ∀ y, M.mem y S ↔ GhLocalSeedSupport w R A p y)
    {y : M.Domain} (ys : M.mem y S) :
    ∃ e, M.mem e R ∧ GhLocalSeedDecode w R f g A p e y := by
  have rf v (vr : M.mem v R) := fn0_of_function_l K ((real.2 v).mp vr)
  have fr v (vf : Fn0_d w w v) := (real.2 v).mpr (fn0_function_l K vf)
  have ask (n : Nat) {i j r : M.Domain} (iw : M.mem i w) (jw : M.mem j w) (rr : M.mem r R)
      (out : ∀ k, Num_d n k → GhLocalSeedTag A R p k i j r y) :
      ∃ e, M.mem e R ∧ GhLocalSeedDecode w R f g A p e y := by
    obtain ⟨k,kw,hn⟩ := seed_num Z real.1 n
    obtain ⟨t,tr,fields⟩ := seed_fields_make Z real kw iw jw
    obtain ⟨e,code⟩ := gh_codePair_exists Z real.1 idx (rf t tr) (rf r rr)
    exact ⟨e,fr e code.1,t,tr,r,rr,k,kw,i,iw,j,jw,code,fields,out k hn⟩
  obtain ⟨o,ow,_⟩ := seed_num Z real.1 0
  rcases (hit y).mp ys with yr|h|h|h|yw|⟨i,iw,j,jw,hy|hy⟩
  · exact ask 0 ow ow yr (fun _ hn => (seed_tag_at Z hn).mpr rfl)
  · exact ask 1 ow ow (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr h)
  · exact ask 2 ow ow (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr h)
  · exact ask 3 ow ow (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr h)
  · exact ask 4 yw ow (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr rfl)
  · exact ask 5 iw jw (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr hy)
  · exact ask 6 iw jw (fr f idx.fst) (fun _ hn => (seed_tag_at Z hn).mpr hy)

private set_predicate GhLocalSeedRow / ghLocalSeedRow_m (w R f g A p S v) in M :=
  ⟪∃ e ∈ R, ∃ y ∈ S, kpair0_sat_l(v,e,y) ∧ GhLocalSeedDecode(w,R,f,g,A,p,e,y)⟫

private theorem seed_row_delta {n} (w R f g A p S v : Term n) :
    (ghLocalSeedRow_m w R f g A p S v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (seed_decode_delta ..)))

include real idx in
set_option maxHeartbeats 1800000 in
/-- The fixed seed has a genuine real chart belonging to the very
same limit Jensen carrier, not just some chart from the ambient ZF. -/
theorem gh_local_seed_surj {β X : M.Domain} (lim : M.IsLimitOrdinal β)
    (up : Ja_d S β X) (sX : M.mem S X)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) :
    ∃ F, M.mem F X ∧ M.IsSetFunctionFromTo J F R S ∧ M.IsSetSurjectiveOnto J F R S := by
  have ts := seed.transitive
  obtain ⟨p,pa,tc⟩ := seed
  have hit := seed_support_iff Z real ar pa tc
  have rS := tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have aS := tc.1 p tc.2.1 A ((pa A).mpr (.inl rfl))
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) ts up.2
  have rud := plain_jensen_limit_rud Z lim up
  have rX := tr S sX R rS
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨D,dX,prod⟩ := gh_club_product Z rud rX sX
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ghLocalSeedRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ seed_row_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,A,p,S].get i,fun _ => w⟩
  obtain ⟨F,fX,filter⟩ := plain_jensen_limit_separation Z lim ts up dX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases (tr R rX f fr) (Fin.cases (tr R rX g gr)
      (Fin.cases (tr S sX A aS) (Fin.cases (tr S sX p tc.2.1)
        (Fin.cases sX (fun j => j.elim0))))))))
  have cut v : M.mem v F ↔ M.mem v D ∧ GhLocalSeedRow w R f g A p S v := by
    rw [filter]; simp only [schema_read,φ,ghLocalSeedRow_sat_l Z.1]; rfl
  have read e y : Rd_entry_d e y F ↔ M.mem e R ∧ M.mem y S ∧ GhLocalSeedDecode w R f g A p e y := by
    constructor
    · rintro ⟨v,vp,vf⟩
      obtain ⟨_,e',er,y',ys,vp',code⟩ := (cut v).mp vf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
      exact ⟨er,ys,code⟩
    · rintro ⟨er,ys,code⟩
      obtain ⟨v,vp⟩ := J.total e y
      exact ⟨v,vp,(cut v).mpr ⟨(prod v).mpr ⟨e,er,y,ys,vp⟩,e,er,y,ys,vp,code⟩⟩
  have total e (er : M.mem e R) : ∃ y, M.mem y S ∧ Rd_entry_d e y F := by
    obtain ⟨y,ys,code,_⟩ := seed_decode_total Z real idx hit er
    exact ⟨y,ys,(read e y).mpr ⟨er,ys,code⟩⟩
  refine ⟨F,fX,⟨⟨?_,?_⟩,?_,total⟩,?_⟩
  · intro v vf
    obtain ⟨_,e,_,y,_,vp,_⟩ := (cut v).mp vf
    exact ⟨e,y,vp⟩
  · intro e y z ey ez
    obtain ⟨er,_,dy⟩ := (read e y).mp ey
    obtain ⟨t,_,_,same⟩ := seed_decode_total Z real idx hit er
    exact (same y dy).symm.trans (same z ((read e z).mp ez).2.2)
  · intro e
    exact ⟨fun er => (total e er).imp fun y h => h.2,fun ⟨y,ey⟩ => ((read e y).mp ey).1⟩
  · intro y ys
    obtain ⟨e,er,code⟩ := seed_decode_hits Z real idx hit ys
    exact ⟨e,er,(read e y).mpr ⟨er,ys,code⟩⟩

#print axioms gh_local_seed_surj
end UltimateL.Intro.RankMarker
