import UltimateL_WoodinGHNormRankDiagram

/-! Exact real syntax for verifying the auxiliary ordinal diagram.
The two oracle readers keep the minimized main certificate separate
from the auxiliary comparison relation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {k : Nat}

private noncomputable def jPairAt {n} (a b p q c : Fin n) : Rt_form_m n :=
  kc_rt_rename_m ghTablePair (fun i => [a,b,p,q,c].get i)

private theorem jPairAt_truth {n} {w R E : M.Domain} (s : Fin n → M.Domain)
    (a b p q c : Fin n) (real : Baire_d J w R) (idx : Kc_index_d J w (s p) (s q))
    (hr : ∀ i, M.mem (s i) R) :
    Rt_truth_d E R (jPairAt a b p q c) s ↔ GhCodePair w (s p) (s q) (s a) (s b) (s c) := by
  have eq : s ∘ (fun i : Fin 5 => [a,b,p,q,c].get i) = fun i => [s a,s b,s p,s q,s c].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
  rw [jPairAt,kc_rt_rename_truth_l,eq]
  exact gh_table_pair Z real idx (hr a) (hr b) (hr c)

private noncomputable def jOrd : Formula 1 1 := KP.ord0_m .newest
private theorem jOrd_closed : jOrd.FreeClosed := KP.ord0_m_freeClosed _ rfl
private theorem jOrd_delta : jOrd.IsDelta0 := KP.ord0_delta_l _

private def jLift {k} (i : Fin k) : Fin (k+2) := i.succ.succ
private def jChartSlots (p q : Fin k) : Fin 2 → Fin (k+2) :=
  Fin.cases (jLift p) (fun _ => jLift q)
private noncomputable def jLaneOrdinal (data : Rt_form_m (k+2)) (p q : Fin k) :
    Rt_form_m (k+2) :=
  .conj (gh_rt_decode_m data ghNormRawChartTest (jChartSlots p q) Fin.succ)
    (gh_rt_decode_m data (gh_real_raw_t jOrd jOrd_closed (jLift p) (jLift q) (fun _=>0))
      id Fin.succ)

variable {w R H : M.Domain} {v : Fin k → M.Domain} {p q : Fin k}
variable (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w (v p) (v q))
variable (vr : ∀ i, M.mem (v i) R)
variable (data : Rt_form_m (k+2))
private abbrev jEnv (v : Fin k → M.Domain) (R : M.Domain) := (⟨v,fun _=>R⟩ : Env M k)
private abbrev jFullEnv (v : Fin k → M.Domain) (H R : M.Domain) :=
  ((jEnv v R).push R).push H

include real dc idx vr in
private theorem jLaneOrdinal_truth {a r L : M.Domain}
    (ar : M.mem a R) (rr : M.mem r R)
    (Lread : GhNormJData (ghNormJDataSchema data) (jFullEnv v H R) R r L) :
    Rt_truth_d H R (jLaneOrdinal data p q) (Fin.cases a (Fin.cases r v)) ↔
      ∃ T G i, GhNormChartBase (M:=M) w R (v p) (v q) T L G ∧ M.IsOrdinal i ∧ Rd_entry_d a i G := by
  let s : Fin (k+2) → M.Domain := Fin.cases a (Fin.cases r v)
  have sr : ∀ i, M.mem (s i) R := Fin.cases ar (Fin.cases rr vr)
  have reader u (ur : M.mem u R) : M.mem u L ↔
      Rt_truth_d H R data (Fin.cases u (s ∘ Fin.succ)) :=
    (Lread.2 u ur).trans (gh_norm_j_data_schema Z data (jEnv v R) H R u r)
  have slots : s ∘ jChartSlots p q = fun i => [v p,v q].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have cs : ∀ i, M.mem (s (jChartSlots p q i)) R := fun i => sr _
  have ch := (gh_rt_decode_truth data ghNormRawChartTest (jChartSlots p q) Fin.succ s reader cs).trans
    ((Iff.of_eq (congrArg (Rt_truth_d L R ghNormRawChartTest) slots)).trans
      (gh_norm_raw_chart_test_exact Z real dc idx Lread.1))
  let raw := gh_real_raw_t jOrd jOrd_closed (jLift p) (jLift q) (fun _ => 0)
  have d := gh_rt_decode_truth data raw id Fin.succ s reader sr
  have test {T G i : M.Domain} (chart : GhNormChartBase (M:=M) w R (v p) (v q) T L G)
      (ai : Rd_entry_d a i G) :
      Rt_truth_d L R raw s ↔ M.IsOrdinal i := by
    refine ((gh_norm_raw_interprets Z real idx chart).evaluates jOrd jOrd_closed jOrd_delta
      (jLift p) (jLift q) (fun _ => 0) s (⟨fun _=>i,fun _=>i⟩ : Env M 1)
      rfl rfl (fun _=>ar) (fun _=>ai)).trans ?_
    exact KP.ord0_sat_l K _ _
  change (_ ∧ _) ↔ _
  rw [ch,d]
  constructor
  · rintro ⟨⟨T,G,chart⟩,h⟩
    have full := chart
    obtain ⟨_,_,_,wc,_,_,_⟩ := chart
    obtain ⟨i,_,ai⟩ := wc.function.2.1 a ar
    exact ⟨T,G,i,full,(test full ai).mp h,ai⟩
  · rintro ⟨T,G,i,chart,oi,ai⟩
    exact ⟨⟨T,G,chart⟩,(test chart ai).mpr oi⟩

private def jNodeSlots {k} : Fin (k+2) → Fin (k+3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

/-- Slots are [node, inherited real parameters]. The lane and raw name
are bound real witnesses, not additional free parameters. -/
noncomputable def ghNormJNode_t (data : Rt_form_m (k+2)) (p q : Fin k) :
    Rt_form_m (k+1) :=
  .existsR (.existsR (.conj
    (jPairAt 1 0 p.succ.succ.succ q.succ.succ.succ 2)
    (kc_rt_rename_m (jLaneOrdinal data p q) jNodeSlots)))

include real dc idx vr in
theorem gh_norm_j_node_truth {c : M.Domain} (cr : M.mem c R) :
    Rt_truth_d H R (ghNormJNode_t data p q) (Fin.cases c v) ↔
      ∃ i, GhNormJValue (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) c i := by
  have step a r (ar : M.mem a R) (rr : M.mem r R) :
      Rt_truth_d H R (jPairAt 1 0 p.succ.succ.succ q.succ.succ.succ 2)
        (Fin.cases a (Fin.cases r (Fin.cases c v))) ↔ GhCodePair w (v p) (v q) r a c :=
    jPairAt_truth Z _ _ _ _ _ _ real idx (Fin.cases ar (Fin.cases rr (Fin.cases cr vr)))
  have lane a r (ar : M.mem a R) (rr : M.mem r R) (L : M.Domain)
      (read : GhNormJData (ghNormJDataSchema data) (jFullEnv v H R) R r L) :
      Rt_truth_d H R (kc_rt_rename_m (jLaneOrdinal data p q) jNodeSlots)
        (Fin.cases a (Fin.cases r (Fin.cases c v))) ↔
      ∃ T G i, GhNormChartBase (M:=M) w R (v p) (v q) T L G ∧ M.IsOrdinal i ∧ Rd_entry_d a i G := by
    rw [kc_rt_rename_truth_l]
    have eq : Fin.cases a (Fin.cases r (Fin.cases c v)) ∘ jNodeSlots = Fin.cases a (Fin.cases r v) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
    rw [eq]
    exact jLaneOrdinal_truth Z real dc idx vr data ar rr read
  change (∃ r, M.mem r R ∧ ∃ a, M.mem a R ∧ _) ↔ _
  constructor
  · rintro ⟨r,rr,a,ar,cp,t⟩
    obtain ⟨L,read⟩ := gh_norm_j_data_exists Z (ghNormJDataSchema data) (jFullEnv v H R) R r
    obtain ⟨T,G,i,chart,oi,ai⟩ := (lane a r ar rr L read).mp t
    exact ⟨i,oi,r,rr,a,ar,(step a r ar rr).mp cp,L,T,G,read,chart,ai⟩
  · rintro ⟨i,oi,r,rr,a,ar,cp,L,T,G,read,chart,ai⟩
    exact ⟨r,rr,a,ar,(step a r ar rr).mpr cp,(lane a r ar rr L read).mpr ⟨T,G,i,chart,oi,ai⟩⟩


private def jPredSlots {k} : Fin (k+2) → Fin (k+6) :=
  Fin.cases 0 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ.succ))

/-- Slots are [left node,right node, inherited real parameters].
The predecessor must literally share the same code-lane real. -/
noncomputable def ghNormJPred_t (data : Rt_form_m (k+2)) (p q : Fin k) :
    Rt_form_m (k+2) :=
  .existsR (.existsR (.existsR (.existsR (.conj
    (jPairAt 3 2 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 4)
    (.conj
      (jPairAt 3 1 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 5)
      (.conj
        (jPairAt 2 1 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 0)
        (kc_rt_rename_m data jPredSlots)))))))

include real idx vr in
theorem gh_norm_j_pred_truth {c d : M.Domain} (cr : M.mem c R) (dr : M.mem d R) :
    Rt_truth_d H R (ghNormJPred_t data p q) (Fin.cases c (Fin.cases d v)) ↔
      GhNormJPred (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) c d := by
  let s (r a b ab : M.Domain) : Fin (k+6) → M.Domain := Fin.cases ab (Fin.cases b (Fin.cases a (Fin.cases r (Fin.cases c (Fin.cases d v)))))
  have sr r a b ab (rr : M.mem r R) (ar : M.mem a R) (br : M.mem b R) (abr : M.mem ab R) :
      ∀ i, M.mem (s r a b ab i) R :=
    Fin.cases abr (Fin.cases br (Fin.cases ar (Fin.cases rr (Fin.cases cr (Fin.cases dr vr)))))
  have rr r a b ab : s r a b ab ∘ jPredSlots = Fin.cases ab (Fin.cases r v) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  have bdy r a b ab (rr' : M.mem r R) (ar : M.mem a R) (br : M.mem b R) (abr : M.mem ab R) :
      (Rt_truth_d H R (jPairAt 3 2 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 4) (s r a b ab) ∧
       Rt_truth_d H R (jPairAt 3 1 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 5) (s r a b ab) ∧
       Rt_truth_d H R (jPairAt 2 1 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 0) (s r a b ab) ∧
       Rt_truth_d H R (kc_rt_rename_m data jPredSlots) (s r a b ab)) ↔
       GhCodePair w (v p) (v q) r a c ∧ GhCodePair w (v p) (v q) r b d ∧
       GhCodePair w (v p) (v q) a b ab ∧
       (ghNormJDataSchema data).denote (jFullEnv v H R) ab r := by
    rw [kc_rt_rename_truth_l,rr]
    have rs := sr r a b ab rr' ar br abr
    exact and_congr (jPairAt_truth Z _ _ _ _ _ _ real idx rs)
      (and_congr (jPairAt_truth Z _ _ _ _ _ _ real idx rs)
        (and_congr (jPairAt_truth Z _ _ _ _ _ _ real idx rs)
          (gh_norm_j_data_schema Z data (jEnv v R) H R ab r).symm))
  change (∃ r, M.mem r R ∧ ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ ∃ ab, M.mem ab R ∧ _) ↔ _
  exact exists_congr fun r => and_congr_right fun rr => exists_congr fun a =>
    and_congr_right fun ar => exists_congr fun b => and_congr_right fun br => exists_congr fun ab =>
    and_congr_right fun abr => bdy r a b ab rr ar br abr

private def jHitSlots {k} : Fin (k+1) → Fin (k+3) :=
  Fin.cases 0 (fun i => i.succ.succ.succ)

noncomputable def ghNormJHit_t (readQ : Rt_form_m (k+1)) (p q : Fin k) :
    Rt_form_m (k+2) :=
  .existsR (.conj (jPairAt 1 2 p.succ.succ.succ q.succ.succ.succ 0)
    (kc_rt_rename_m readQ jHitSlots))

include real idx vr in
theorem gh_norm_j_hit_truth {Q : M.Domain} (qr : M.MemberSubset Q R)
    (readQ : Rt_form_m (k+1))
    (reads : ∀ u, M.mem u R → (M.mem u Q ↔ Rt_truth_d H R readQ (Fin.cases u v)))
    {c d : M.Domain} (cr : M.mem c R) (dr : M.mem d R) :
    Rt_truth_d H R (ghNormJHit_t readQ p q) (Fin.cases c (Fin.cases d v)) ↔
      GhNormJHit w (v p) (v q) Q c d := by
  have bd u (ur : M.mem u R) :
      (Rt_truth_d H R (jPairAt 1 2 p.succ.succ.succ q.succ.succ.succ 0)
        (Fin.cases u (Fin.cases c (Fin.cases d v))) ∧
       Rt_truth_d H R (kc_rt_rename_m readQ jHitSlots) (Fin.cases u (Fin.cases c (Fin.cases d v)))) ↔
      (M.mem u Q ∧ GhCodePair w (v p) (v q) c d u) := by
    rw [kc_rt_rename_truth_l]
    have eq : Fin.cases u (Fin.cases c (Fin.cases d v)) ∘ jHitSlots = Fin.cases u v :=
      funext (Fin.cases rfl (fun _=>rfl))
    rw [eq]
    let sv : Fin (k+3) → M.Domain := Fin.cases u (Fin.cases c (Fin.cases d v))
    have sr : ∀ i, M.mem (sv i) R := Fin.cases ur (Fin.cases cr (Fin.cases dr vr))
    exact (and_congr (jPairAt_truth Z sv 1 2 p.succ.succ.succ q.succ.succ.succ 0 real idx sr) (reads u ur).symm).trans and_comm
  change (∃ u, M.mem u R ∧ _) ↔ _
  exact exists_congr fun u => ⟨fun ⟨ur,h⟩ => (bd u ur).mp h,
    fun h => ⟨qr u h.1,(bd u (qr u h.1)).mpr h⟩⟩

private noncomputable def jImp {n} (a b : Rt_form_m n) : Rt_form_m n :=
  .neg (.conj a (.neg b))
private noncomputable def jIff {n} (a b : Rt_form_m n) : Rt_form_m n :=
  .conj (jImp a b) (jImp b a)
private theorem jImp_truth {n} (s : Fin n → M.Domain) (a b : Rt_form_m n) :
    Rt_truth_d H R (jImp a b) s ↔ (Rt_truth_d H R a s → Rt_truth_d H R b s) :=
  ⟨fun h y => Classical.byContradiction (fun n => h ⟨y,n⟩),fun h p => p.2 (h p.1)⟩
private theorem jIff_truth {n} (s : Fin n → M.Domain) (a b : Rt_form_m n) :
    Rt_truth_d H R (jIff a b) s ↔ (Rt_truth_d H R a s ↔ Rt_truth_d H R b s) :=
  (and_congr (jImp_truth s a b) (jImp_truth s b a)).trans iff_iff_implies_and_implies.symm

private noncomputable def jCheck (node : Rt_form_m (k+1)) (pred hit : Rt_form_m (k+2)) :
    Rt_form_m k :=
  let nc : Rt_form_m (k+2) := kc_rt_rename_m node (Fin.cases 1 (fun i=>i.succ.succ))
  let nd : Rt_form_m (k+2) := kc_rt_rename_m node (Fin.cases 0 (fun i=>i.succ.succ))
  let cd : Rt_form_m (k+2) := kc_rt_rename_m hit (Fin.cases 1 (Fin.cases 0 (fun i=>i.succ.succ)))
  let na : Rt_form_m (k+3) := kc_rt_rename_m node (Fin.cases 0 (fun i=>i.succ.succ.succ))
  let ad : Rt_form_m (k+3) := kc_rt_rename_m pred (Fin.cases 0 (Fin.cases 1 (fun i=>i.succ.succ.succ)))
  let ac : Rt_form_m (k+3) := kc_rt_rename_m hit (Fin.cases 0 (Fin.cases 2 (fun i=>i.succ.succ.succ)))
  .forallR (.forallR (jImp (.conj nc nd) (jIff cd (.existsR (.conj na (.conj ad (.neg ac)))))))

private theorem jCheck_truth (node : Rt_form_m (k+1)) (pred hit : Rt_form_m (k+2)) :
    Rt_truth_d H R (jCheck node pred hit) v ↔
      ∀ c, M.mem c R → ∀ d, M.mem d R →
      (Rt_truth_d H R node (Fin.cases c v) → Rt_truth_d H R node (Fin.cases d v) →
        (Rt_truth_d H R hit (Fin.cases c (Fin.cases d v)) ↔ ∃ a, M.mem a R ∧
          Rt_truth_d H R node (Fin.cases a v) ∧ Rt_truth_d H R pred (Fin.cases a (Fin.cases d v)) ∧
          ¬ Rt_truth_d H R hit (Fin.cases a (Fin.cases c v)))) := by
  have cn c d : Fin.cases d (Fin.cases c v) ∘ Fin.cases 1 (fun i : Fin k=>i.succ.succ) =
      Fin.cases c v := funext (Fin.cases rfl (fun _=>rfl))
  have dn c d : Fin.cases d (Fin.cases c v) ∘ Fin.cases 0 (fun i : Fin k=>i.succ.succ) =
      Fin.cases d v := funext (Fin.cases rfl (fun _=>rfl))
  have cmp c d : Fin.cases d (Fin.cases c v) ∘ Fin.cases 1 (Fin.cases 0 (fun i : Fin k=>i.succ.succ)) =
      Fin.cases c (Fin.cases d v) := funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  have an a c d : Fin.cases a (Fin.cases d (Fin.cases c v)) ∘ Fin.cases 0 (fun i : Fin k=>i.succ.succ.succ) =
      Fin.cases a v := funext (Fin.cases rfl (fun _=>rfl))
  have ad a c d : Fin.cases a (Fin.cases d (Fin.cases c v)) ∘
      Fin.cases 0 (Fin.cases 1 (fun i : Fin k=>i.succ.succ.succ)) = Fin.cases a (Fin.cases d v) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  have ac a c d : Fin.cases a (Fin.cases d (Fin.cases c v)) ∘
      Fin.cases 0 (Fin.cases 2 (fun i : Fin k=>i.succ.succ.succ)) = Fin.cases a (Fin.cases c v) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  unfold jCheck
  change (∀ c, M.mem c R → ∀ d, M.mem d R → _) ↔ _
  refine forall_congr' fun c => forall_congr' fun _ => forall_congr' fun d => forall_congr' fun _ => ?_
  rw [jImp_truth]
  change ((_ ∧ _) → _) ↔ _
  rw [jIff_truth]
  change (((_ ∧ _) → (_ ↔ ∃ a, M.mem a R ∧ _ ∧ _ ∧ ¬ _)) ↔ _)
  simp only [kc_rt_rename_truth_l,cn,dn,cmp,an,ad,ac,and_imp]

/-- The only oracle is the packed certificate. The readers extract its
main and auxiliary lanes. Its free reals are exactly those in the
original data reader (including bound arithmetic names when used in
the outer certificate). -/
noncomputable def ghNormJCheck_t (data : Rt_form_m (k+2))
    (readH readQ : Rt_form_m (k+1)) (p q : Fin k) : Rt_form_m k :=
  jCheck
    (gh_rt_decode_m readH (ghNormJNode_t data p q) id Fin.succ)
    (gh_rt_decode_m readH (ghNormJPred_t data p q) id (fun i=>i.succ.succ))
    (ghNormJHit_t readQ p q)

include real dc idx vr in
set_option maxHeartbeats 1200000 in
theorem gh_norm_j_check_truth {C Q : M.Domain} (qr : M.MemberSubset Q R)
    (readH readQ : Rt_form_m (k+1))
    (readh : ∀ u, M.mem u R → (M.mem u H ↔ Rt_truth_d C R readH (Fin.cases u v)))
    (readq : ∀ u, M.mem u R → (M.mem u Q ↔ Rt_truth_d C R readQ (Fin.cases u v))) :
    Rt_truth_d C R (ghNormJCheck_t data readH readQ p q) v ↔
      GhNormJCheck (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) Q := by
  refine (jCheck_truth (H:=C) (R:=R) (v:=v)
    (gh_rt_decode_m readH (ghNormJNode_t data p q) id Fin.succ)
    (gh_rt_decode_m readH (ghNormJPred_t data p q) id (fun i=>i.succ.succ))
    (ghNormJHit_t readQ p q)).trans ?_
  have nt a (ar : M.mem a R) :
      Rt_truth_d C R (gh_rt_decode_m readH (ghNormJNode_t data p q) id Fin.succ) (Fin.cases a v) ↔
      ∃ i, GhNormJValue (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) a i := by
    let s : Fin (k+1) → M.Domain := Fin.cases a v
    have sr : ∀ i, M.mem (s i) R := Fin.cases ar vr
    have dec : Rt_truth_d C R
        (gh_rt_decode_m readH (ghNormJNode_t data p q) id Fin.succ) s ↔
        Rt_truth_d H R (ghNormJNode_t data p q) s :=
      gh_rt_decode_truth (D:=C) (E:=H) (R:=R) readH (ghNormJNode_t data p q)
        id Fin.succ s (fun u ur=>readh u ur) sr
    exact dec.trans (gh_norm_j_node_truth Z real dc idx vr data ar)
  have pt a b (ar : M.mem a R) (br : M.mem b R) :
      Rt_truth_d C R (gh_rt_decode_m readH (ghNormJPred_t data p q) id (fun i=>i.succ.succ))
        (Fin.cases a (Fin.cases b v)) ↔
      GhNormJPred (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) a b := by
    let s : Fin (k+2) → M.Domain := Fin.cases a (Fin.cases b v)
    have sr : ∀ i, M.mem (s i) R := Fin.cases ar (Fin.cases br vr)
    have dec : Rt_truth_d C R
        (gh_rt_decode_m readH (ghNormJPred_t data p q) id (fun i=>i.succ.succ)) s ↔
        Rt_truth_d H R (ghNormJPred_t data p q) s :=
      gh_rt_decode_truth (D:=C) (E:=H) (R:=R) readH (ghNormJPred_t data p q)
        id (fun i=>i.succ.succ) s (fun u ur=>readh u ur) sr
    exact dec.trans (gh_norm_j_pred_truth Z real idx vr data ar br)
  have ht a b (ar : M.mem a R) (br : M.mem b R) :
      Rt_truth_d C R (ghNormJHit_t readQ p q) (Fin.cases a (Fin.cases b v)) ↔
      GhNormJHit w (v p) (v q) Q a b :=
    gh_norm_j_hit_truth Z real idx vr qr readQ readq ar br
  constructor
  · intro h a b ar br ha hb
    refine (ht a b ar br).symm.trans ((h a ar b br ((nt a ar).mpr ha) ((nt b br).mpr hb)).trans ?_)
    exact exists_congr fun u => and_congr_right fun ur =>
      and_congr (nt u ur) (and_congr (pt u b ur br) (not_congr (ht u a ur ar)))
  · intro h a ar b br ha hb
    refine (ht a b ar br).trans ((h a b ar br ((nt a ar).mp ha) ((nt b br).mp hb)).trans ?_)
    exact exists_congr fun u => and_congr_right fun ur =>
      (and_congr (nt u ur) (and_congr (pt u b ur br) (not_congr (ht u a ur ar)))).symm


private def jCompareSlots {k} : Fin (k+2) → Fin (k+6) :=
  Fin.cases 1 (Fin.cases 0 (fun i=>i.succ.succ.succ.succ.succ.succ))

/-- Compare the ordinal denoted by (left lane,left name) with that in
(right lane,right name). Free slots are [left lane,left name,right
lane,right name, inherited real parameters]. -/
noncomputable def ghNormJCompare_t (readQ : Rt_form_m (k+1)) (p q : Fin k) : Rt_form_m (k+4) :=
  .existsR (.existsR (.conj
    (jPairAt 2 3 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 1)
    (.conj (jPairAt 4 5 p.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ 0)
      (kc_rt_rename_m (ghNormJHit_t readQ p q) jCompareSlots))))

include real idx vr in
theorem gh_norm_j_compare_truth {C Q l a r b : M.Domain}
    (qr : M.MemberSubset Q R) (readQ : Rt_form_m (k+1))
    (read : ∀ u, M.mem u R → (M.mem u Q ↔ Rt_truth_d C R readQ (Fin.cases u v)))
    (lr : M.mem l R) (ar : M.mem a R) (rr : M.mem r R) (br : M.mem b R) :
    Rt_truth_d C R (ghNormJCompare_t readQ p q) (Fin.cases l (Fin.cases a (Fin.cases r (Fin.cases b v)))) ↔
      ∃ c, M.mem c R ∧ ∃ d, M.mem d R ∧ GhCodePair w (v p) (v q) l a c ∧
        GhCodePair w (v p) (v q) r b d ∧ GhNormJHit w (v p) (v q) Q c d := by
  let s (c d : M.Domain) : Fin (k+6) → M.Domain := Fin.cases d (Fin.cases c (Fin.cases l (Fin.cases a (Fin.cases r (Fin.cases b v)))))
  have all c d (cr : M.mem c R) (dr : M.mem d R) : ∀ i, M.mem (s c d i) R :=
    Fin.cases dr (Fin.cases cr (Fin.cases lr (Fin.cases ar (Fin.cases rr (Fin.cases br vr)))))
  have cmp c d : s c d ∘ jCompareSlots = Fin.cases c (Fin.cases d v) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
  change (∃ c, M.mem c R ∧ ∃ d, M.mem d R ∧ _) ↔ _
  refine exists_congr fun c => and_congr_right fun cr => exists_congr fun d =>
    and_congr_right fun dr => ?_
  have rs := all c d cr dr
  refine and_congr (jPairAt_truth Z _ _ _ _ _ _ real idx rs)
    (and_congr (jPairAt_truth Z _ _ _ _ _ _ real idx rs) ?_)
  rw [kc_rt_rename_truth_l,cmp]
  exact gh_norm_j_hit_truth Z real idx vr qr readQ read cr dr

include real idx vr in
theorem gh_norm_j_compare_actual {C Q l a r b T U L D G F α β : M.Domain}
    (qr : M.MemberSubset Q R) (readQ : Rt_form_m (k+1))
    (read : ∀ u, M.mem u R → (M.mem u Q ↔ Rt_truth_d C R readQ (Fin.cases u v)))
    (ck : GhNormJCheck (ghNormJDataSchema data) (jFullEnv v H R) w R (v p) (v q) Q)
    (lr : M.mem l R) (ar : M.mem a R) (rr : M.mem r R) (br : M.mem b R)
    (ld : GhNormJData (ghNormJDataSchema data) (jFullEnv v H R) R l L)
    (rd : GhNormJData (ghNormJDataSchema data) (jFullEnv v H R) R r D)
    (ct : GhNormChartBase (M:=M) w R (v p) (v q) T L G)
    (cu : GhNormChartBase (M:=M) w R (v p) (v q) U D F)
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (aa : Rd_entry_d a α G) (bb : Rd_entry_d b β F) :
    Rt_truth_d C R (ghNormJCompare_t readQ p q) (Fin.cases l (Fin.cases a (Fin.cases r (Fin.cases b v)))) ↔
      M.mem α β := by
  rw [gh_norm_j_compare_truth Z real idx vr qr readQ read lr ar rr br]
  have proof c d (cr : M.mem c R) (dr : M.mem d R)
      (cp : GhCodePair w (v p) (v q) l a c) (dp : GhCodePair w (v p) (v q) r b d) :
      GhNormJHit w (v p) (v q) Q c d ↔ M.mem α β :=
    gh_norm_j_checked_comparison Z (ghNormJDataSchema data) real idx ck cr dr
      ⟨oa,l,lr,a,ar,cp,L,T,G,ld,ct,aa⟩ ⟨ob,r,rr,b,br,dp,D,U,F,rd,cu,bb⟩
  constructor
  · rintro ⟨c,cr,d,dr,cp,dp,h⟩
    exact (proof c d cr dr cp dp).mp h
  · intro ab
    have rf u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
    obtain ⟨c,cp⟩ := gh_codePair_exists Z real.1 idx (rf l lr) (rf a ar)
    obtain ⟨d,dp⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf b br)
    have cr := (real.2 c).mpr (fn0_function_l K cp.1)
    have dr := (real.2 d).mpr (fn0_function_l K dp.1)
    exact ⟨c,cr,d,dr,cp,dp,(proof c d cr dr cp dp).mpr ab⟩

#print axioms gh_norm_j_compare_actual
#print axioms gh_norm_j_node_truth
#print axioms gh_norm_j_pred_truth
#print axioms gh_norm_j_hit_truth
#print axioms gh_norm_j_check_truth
end UltimateL.Intro.RankMarker
