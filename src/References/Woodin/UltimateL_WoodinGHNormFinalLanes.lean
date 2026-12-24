import UltimateL_WoodinGHNormPassingRow
import UltimateL_WoodinGHNormRawKeyProjection

/-! Normalize the final three lanes before executing any checker.
Every arbitrary input oracle is parsed by real quantifiers; untagged
bits are rejected instead of silently contaminating signed comparisons.
The auxiliary arithmetic and ordinal diagrams are not part of the
minimized main certificate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] gh_real_edge_t ghTablePair

private noncomputable def packetImp {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj a (.neg b))

private theorem packetImp_truth {k} (O R : M.Domain) (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (packetImp a b) v ↔ (Rt_truth_d O R a v → Rt_truth_d O R b v) :=
  ⟨fun h x => Classical.byContradiction fun y => h ⟨x,y⟩,fun h t => t.2 (h t.1)⟩

private noncomputable def packetOr {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj (.neg a) (.neg b))

private theorem packetOr_truth {k} (O R : M.Domain) (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (packetOr a b) v ↔ (Rt_truth_d O R a v ∨ Rt_truth_d O R b v) :=
  ⟨fun h => (Classical.em (Rt_truth_d O R a v)).elim Or.inl
    (fun na => .inr (Classical.byContradiction fun nb => h ⟨na,nb⟩)),
    fun h ⟨na,nb⟩ => h.elim na nb⟩

/-- The only bits accepted for a two-lane packet are pairs carrying one
of the two literal original tags. -/
noncomputable def ghNormCleanLanes_t {k} (p q : Fin k) : Rt_form_m k :=
  .forallR (packetImp (.holds 0) (.existsR (packetOr
    (ghNormPairAt 0 p.succ.succ p.succ.succ q.succ.succ 1)
    (ghNormPairAt 0 q.succ.succ p.succ.succ q.succ.succ 1))))

private theorem clean_lanes_read {k} {w R f g O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g)
    (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d O R (ghNormCleanLanes_t p q) v ↔
      ∀ c, M.mem c R → M.mem c O → ∃ y, M.mem y R ∧
        (GhCodePair w f g y f c ∨ GhCodePair w f g y g c) := by
  apply forall_congr'
  intro c
  apply forall_congr'
  intro cr
  refine (packetImp_truth ..).trans (imp_congr_right fun _ => ?_)
  apply exists_congr
  intro y
  refine and_congr_right fun yr => ?_
  let s : Fin (k+2) → M.Domain := Fin.cases y (Fin.cases c v)
  have sr : ∀ i, M.mem (s i) R := Fin.cases yr (Fin.cases cr vr)
  have sf : s p.succ.succ=f := vf
  have sg : s q.succ.succ=g := vg
  have si : Kc_index_d J w (s p.succ.succ) (s q.succ.succ) := sf.symm ▸ sg.symm ▸ idx
  have sy : s 0=y := rfl
  have sc : s 1=c := rfl
  exact (packetOr_truth ..).trans (or_congr
    (by simpa only [sf,sg,sy,sc] using
      gh_norm_pair_at_truth (O:=O) Z real s 0 p.succ.succ p.succ.succ q.succ.succ 1 si sr)
    (by simpa only [sf,sg,sy,sc] using
      gh_norm_pair_at_truth (O:=O) Z real s 0 q.succ.succ p.succ.succ q.succ.succ 1 si sr))

/-- Exact parsing of an arbitrary two-lane input, not just readback of a
previously known genuine input. -/
theorem gh_norm_clean_lanes_exact {k} {w R f g O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (or' : M.MemberSubset O R)
    (p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g)
    (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d O R (ghNormCleanLanes_t p q) v ↔
      ∃ H A, M.MemberSubset H R ∧ M.MemberSubset A R ∧ GhNormTwoLanes w R f g H A O := by
  refine (clean_lanes_read Z real idx p q v vf vg vr).trans ⟨?_,?_⟩
  · intro clean
    obtainₛ H,h := ⟪y ∈ R | ∃ c ∈ O, GhCodePair(w,f,g,y,f,c)⟫
    obtainₛ A,a := ⟪y ∈ R | ∃ c ∈ O, GhCodePair(w,f,g,y,g,c)⟫
    refine ⟨H,A,fun y yh => ((h y).mp yh).1,fun y ya => ((a y).mp ya).1,fun c => ?_⟩
    constructor
    · intro co
      have cr := or' c co
      obtain ⟨y,yr,hit⟩ := clean c cr co
      exact ⟨cr,hit.elim (fun p' => .inl ⟨y,(h y).mpr ⟨yr,c,co,p'⟩,p'⟩)
        (fun p' => .inr ⟨y,(a y).mpr ⟨yr,c,co,p'⟩,p'⟩)⟩
    · rintro ⟨_,⟨y,hy,p'⟩ | ⟨y,hy,p'⟩⟩
      · obtain ⟨yr,c',co,cp⟩ := (h y).mp hy
        exact (gh_pair_unique Z idx (fn0_of_function_l K ((real.2 y).mp yr)) idx.fst p' cp).symm ▸ co
      · obtain ⟨yr,c',co,cp⟩ := (a y).mp hy
        exact (gh_pair_unique Z idx (fn0_of_function_l K ((real.2 y).mp yr)) idx.snd p' cp).symm ▸ co
  · rintro ⟨H,A,hR,aR,tagged⟩ c _ co
    rcases ((tagged c).mp co).2 with ⟨y,yh,hc⟩ | ⟨y,ya,ac⟩
    · exact ⟨y,hR y yh,.inl hc⟩
    · exact ⟨y,aR y ya,.inr ac⟩

private theorem packet_main_lane {w R f g H A O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R)
    (two : GhNormTwoLanes w R f g H A O) :
    GhNormMainLane (M:=M) w R f g O H := by
  let or' : M.MemberSubset O R := fun c co => ((two c).mp co).1
  refine ⟨hR,fun y yr => (gh_norm_lanes_read Z real idx hR aR two).1 y yr |>.trans ?_⟩
  exact (gh_real_edge_truth Z real idx.fst or').trans (exists_congr fun _ => and_comm)

/-- Transfer an arbitrary formula from the genuine input f-lane without a
free input-set parameter. -/
theorem gh_norm_tagged_main_at {n k} {w R f g O Q C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (oR : M.MemberSubset O R) (qR : M.MemberSubset Q R) (tag : GhNormTwoLanes w R f g O Q C)
    (φ : Rt_form_m n) (slots : Fin n → Fin k) (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v (slots i)) R) :
    Rt_truth_d C R (ghNormMainLaneAt φ slots p q) v ↔ Rt_truth_d O R φ (v ∘ slots) :=
  gh_norm_main_lane_at Z real idx (fun z h => ((tag z).mp h).1)
    (packet_main_lane Z real idx oR qR tag) φ slots p q v vf vg vr

/-- Sound literal membership readers of the outer input O, and of the
separate recursion diagram Q. The subscript k records the caller's
real environment, including f and g at its p and q coordinates. -/
noncomputable def ghNormPacketInput_t {k} (p q : Fin k) : Rt_form_m (k+1) :=
  ghNormLaneAt 0 p.succ p.succ q.succ

noncomputable def ghNormPacketRank_t {k} (p q : Fin k) : Rt_form_m (k+1) :=
  ghNormLaneAt 0 q.succ p.succ q.succ

theorem gh_norm_packet_read_exact {k} {w R f g O Q C z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (oR : M.MemberSubset O R) (qR : M.MemberSubset Q R) (tag : GhNormTwoLanes w R f g O Q C)
    (p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (zr : M.mem z R) :
    (M.mem z O ↔ Rt_truth_d C R (ghNormPacketInput_t p q) (Fin.cases z v)) ∧
    (M.mem z Q ↔ Rt_truth_d C R (ghNormPacketRank_t p q) (Fin.cases z v)) := by
  let s : Fin (k+1) → M.Domain := Fin.cases z v
  have sf : s p.succ=f := vf
  have sg : s q.succ=g := vg
  have sz : M.mem (s 0) R := zr
  exact gh_norm_lanes_read_at Z real idx oR qR tag 0 p.succ q.succ s sf sg sz

/-- H is f-lane of O and A is the g-lane. O is f-lane of C and Q is
g-lane. Exactly H is compared by the semantic Wadge minima. -/
structure GhNormThreeLanes (w R f g H A Q O C : M.Domain) : Prop where
  mainSubset : M.MemberSubset H R
  arithSubset : M.MemberSubset A R
  rankSubset : M.MemberSubset Q R
  inner : GhNormTwoLanes w R f g H A O
  outer : GhNormTwoLanes w R f g O Q C

include Z in
theorem gh_norm_three_lanes_ordinary {w R f g H A Q O C : M.Domain}
    (t : GhNormThreeLanes (M:=M) w R f g H A Q O C) :
    O = ghNormPackedLanes Z w R f g A H :=
  Z.1.eq_of_same_members _ _ fun z => (t.inner z).trans
    (gh_norm_packed_lanes_law Z w R f g A H z).symm

include Z in
theorem gh_norm_three_lanes_exists {w R f g H A Q : M.Domain}
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (qR : M.MemberSubset Q R) :
    ∃ O C, GhNormThreeLanes (M:=M) w R f g H A Q O C := by
  obtain ⟨O,o⟩ := gh_norm_two_lanes_exists Z (w:=w) (R:=R) (f:=f) (g:=g) (H:=H) (A:=A)
  obtain ⟨C,c⟩ := gh_norm_two_lanes_exists Z (w:=w) (R:=R) (f:=f) (g:=g) (H:=O) (A:=Q)
  exact ⟨O,C,hR,aR,qR,o,c⟩

/-- First reject untagged bits at the top level, then at the H,A level.
Arbitrary inputs satisfying the formula really have precisely three
model-internal component sets. -/
noncomputable def ghNormThreeLanes_t {k} (p q : Fin k) : Rt_form_m k :=
  .conj (ghNormCleanLanes_t p q) (ghNormMainLaneAt (ghNormCleanLanes_t p q) id p q)

theorem gh_norm_three_lanes_exact {k} {w R f g C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (cR : M.MemberSubset C R)
    (p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g)
    (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d C R (ghNormThreeLanes_t p q) v ↔
      ∃ H A Q O, GhNormThreeLanes (M:=M) w R f g H A Q O C := by
  have top := gh_norm_clean_lanes_exact Z real idx cR p q v vf vg vr
  have lower {O Q} (oR : M.MemberSubset O R) (qR : M.MemberSubset Q R)
      (tag : GhNormTwoLanes w R f g O Q C) :
      Rt_truth_d C R (ghNormMainLaneAt (ghNormCleanLanes_t p q) id p q) v ↔
        ∃ H A, M.MemberSubset H R ∧ M.MemberSubset A R ∧ GhNormTwoLanes w R f g H A O :=
    (gh_norm_main_lane_at Z real idx cR (packet_main_lane Z real idx oR qR tag)
      _ id p q v vf vg vr).trans (gh_norm_clean_lanes_exact Z real idx oR p q v vf vg vr)
  constructor
  · rintro ⟨ct,co⟩
    obtain ⟨O,Q,oR,qR,outer⟩ := top.mp ct
    obtain ⟨H,A,hR,aR,inner⟩ := (lower oR qR outer).mp co
    exact ⟨H,A,Q,O,hR,aR,qR,inner,outer⟩
  · rintro ⟨H,A,Q,O,t⟩
    have oR : M.MemberSubset O R := fun z h => ((t.inner z).mp h).1
    exact ⟨top.mpr ⟨O,Q,oR,t.rankSubset,t.outer⟩,
      (lower oR t.rankSubset t.outer).mpr ⟨H,A,t.mainSubset,t.arithSubset,t.inner⟩⟩

/-- The exact original evaluation through two f-lane projections.
No arithmetic or ordinal helper is used by this evaluator. -/
noncomputable def ghNormPackedEval_t (eval : Rt_form_m 4) : Rt_form_m 4 :=
  ghNormMainLaneAt (ghNormMainLaneAt eval id 2 3) id 2 3

theorem gh_norm_packed_eval_exact {w R x f g H A Q O C z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R) (zr : M.mem z R)
    (t : GhNormThreeLanes (M:=M) w R f g H A Q O C) (eval : Rt_form_m 4) :
    GhNormCertValue R x f g (ghNormPackedEval_t eval) C z ↔ GhNormCertValue R x f g eval H z := by
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have cr : M.MemberSubset C R := fun z h => ((t.outer z).mp h).1
  have or' : M.MemberSubset O R := fun z h => ((t.inner z).mp h).1
  let v : Fin 4 → M.Domain := Fin.cases z (fun i => [x,f,g].get i)
  have vr : ∀ i, M.mem (v i) R := Fin.cases zr (Fin.cases xr (Fin.cases fr (Fin.cases gr (fun i => i.elim0))))
  exact (gh_norm_main_lane_at Z real idx cr (packet_main_lane Z real idx or' t.rankSubset t.outer)
    _ id 2 3 v rfl rfl vr).trans
    (gh_norm_main_lane_at Z real idx or' (packet_main_lane Z real idx t.mainSubset t.arithSubset t.inner)
      _ id 2 3 v rfl rfl vr)

theorem gh_norm_packed_passing_iff {w R I x f g H A Q O C : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (t : GhNormThreeLanes (M:=M) w R f g H A Q O C) (eval : Rt_form_m 4) :
    GhNormCertPassingRow Z w R I x f g (ghNormPackedEval_t eval) C ↔
      GhNormCertPassingRow Z w R I x f g eval H := by
  have test {r E : M.Domain} :
      (∀ z, M.mem z R → (M.mem z E ↔ ∃ c, M.mem c R ∧ GhCodePair w f g r z c ∧
        GhNormCertValue R x f g (ghNormPackedEval_t eval) C c)) ↔
      (∀ z, M.mem z R → (M.mem z E ↔ ∃ c, M.mem c R ∧ GhCodePair w f g r z c ∧
        GhNormCertValue R x f g eval H c)) :=
    forall_congr' fun z => forall_congr' fun _ => iff_congr Iff.rfl
      (exists_congr fun c => and_congr_right fun cr => and_congr_right fun _ =>
        gh_norm_packed_eval_exact Z real idx xr cr t eval)
  constructor <;> rintro ⟨r,E,rr,er,read,pass,min⟩
  · exact ⟨r,E,rr,er,test.mp read,pass,min⟩
  · exact ⟨r,E,rr,er,test.mpr read,pass,min⟩

#print axioms gh_norm_three_lanes_exact
#print axioms gh_norm_packed_passing_iff
end UltimateL.Intro.RankMarker
