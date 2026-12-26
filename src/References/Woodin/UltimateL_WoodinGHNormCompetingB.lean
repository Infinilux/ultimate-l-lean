import UltimateL_WoodinGHNormNamedLaneBits
import UltimateL_WoodinGHNormCompareSets

/-! Native comparison of the seed generators of two actual
certificate presentations, without a set-valued name or reduction
map as a free parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Read the competitor's named set inside the actual signed preimage,
while leaving the common arithmetic helper unchanged. -/
noncomputable def ghNormCompetitorBit_t {k} (c n p q : Fin k)
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+1) :=
  gh_rt_decode_m ask (ghNormNamedBit 0 n.succ p.succ q.succ) id (Fin.cases c.succ Fin.succ)

theorem gh_norm_competitor_bit_exact {b : Basis M} {w R f g H A Y T L G B z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hr : M.MemberSubset H R) (ar : M.MemberSubset A R) (zr : M.mem z R)
    (lane : GhNormMainLane (M:=M) w R f g Y L) (chart : GhNormChartBase (M:=M) w R f g T L G)
    {k} (c n p q : Fin k) (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (named : Rd_entry_d (v n) B G) (cell : GhNormSignedCodeCell (b:=b) R f g H (v c) Y)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z w R f g A H) R (ghNormCompetitorBit_t c n p q ask)
      (Fin.cases z v) ↔ M.mem z B := by
  let s : Fin (k+1) → M.Domain := Fin.cases z v
  let row := ghNormNamedBit 0 n.succ p.succ q.succ
  let μ : Fin (k+1) → Fin (k+1) := Fin.cases c.succ Fin.succ
  have ep : s ∘ μ = Fin.cases (v c) v := funext (Fin.cases rfl fun _=>rfl)
  have e₀ : s ∘ id = s := rfl
  have read := gh_rt_decode_truth ask row id μ s
    (fun u ur => by rw [ep]; exact parser.read H (v c) Y hr cell u ur) (Fin.cases zr vr)
  rw [e₀] at read
  exact read.trans (gh_norm_named_bit Z real idx (gh_norm_signed_cell_subset cell) ar lane chart
    0 n.succ p.succ q.succ s vf vg (Fin.cases zr vr) named)

/-- First output checks B′ ≤ B. Second checks B ≤ B′. Both tests run
in the current packet and use the same named arithmetic helper. -/
noncomputable def ghNormCompetingB_t {k} (c nb' nb p q : Fin k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k × Rt_form_m k :=
  let rival := ghNormCompetitorBit_t c nb' p q ask
  let current := ghNormNamedBit 0 nb.succ p.succ q.succ
  (ghNormCompareSets_t rival current p q ok ask,ghNormCompareSets_t current rival p q ok ask)

theorem gh_norm_competing_b_exact {b : Basis M} {R f g H A Y T L G T' L' G' : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hr : M.MemberSubset H R) (ar : M.MemberSubset A R)
    {k} (c p q : Fin k) (ns nt : Fin 10 → Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    {o o' : Fin 10 → M.Domain}
    (current : GhNormNamedShape (M:=M) b.w R f g H T L G ns v o)
    (rival : GhNormNamedShape (M:=M) b.w R f g Y T' L' G' nt v o')
    (cell : GhNormSignedCodeCell (b:=b) R f g H (v c) Y)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask) :
    (Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormCompetingB_t c (nt 1) (ns 1) p q ok ask).1 v ↔
      GhSignedReducible Z R b.T (o' 1) (o 1)) ∧
    (Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormCompetingB_t c (nt 1) (ns 1) p q ok ask).2 v ↔
      GhSignedReducible Z R b.T (o 1) (o' 1)) := by
  let O := ghNormPackedLanes Z b.w R f g A H
  let a := ghNormCompetitorBit_t c (nt 1) p q ask
  let b' := ghNormNamedBit 0 (ns 1).succ p.succ q.succ
  have br : M.MemberSubset (o 1) R := current.full ▸ current.core.1
  have dr : M.MemberSubset (o' 1) R := rival.full ▸ rival.core.1
  have d (z : M.Domain) (zr : M.mem z R) :
      M.mem z (o' 1) ↔ Rt_truth_d O R a (Fin.cases z v) :=
    (gh_norm_competitor_bit_exact Z basis.reals idx hr ar zr rival.lane rival.chart
      c (nt 1) p q v vf vg vr (rival.values 1) cell parser).symm
  have e (z : M.Domain) (zr : M.mem z R) :
      M.mem z (o 1) ↔ Rt_truth_d O R b' (Fin.cases z v) := by
    let s : Fin (k+1) → M.Domain := Fin.cases z v
    exact (gh_norm_named_bit Z basis.reals idx hr ar current.lane current.chart
      0 (ns 1).succ p.succ q.succ s vf vg (Fin.cases zr vr) (current.values 1)).symm
  exact ⟨gh_norm_signed_compare_exact Z basis idx hr ar dr br p q v vf vg vr parser a b' d e,
    gh_norm_signed_compare_exact Z basis idx hr ar br dr p q v vf vg vr parser b' a e d⟩

private noncomputable def normEarlierOr {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj (.neg a) (.neg b))
private theorem norm_earlier_or {k} (a b : Rt_form_m k) (A R : M.Domain) (v : Fin k → M.Domain) :
    Rt_truth_d A R (normEarlierOr a b) v ↔ (Rt_truth_d A R a v ∨ Rt_truth_d A R b v) :=
  ⟨fun h => (Classical.em (Rt_truth_d A R a v)).elim .inl (fun hn =>
    .inr (Classical.byContradiction (fun hb => h ⟨hn,hb⟩))), fun ab hn => ab.elim hn.1 hn.2⟩

/-- Combine the actual signed generator tests and checked J bits.
Stage equality is absence of both strict comparisons. -/
noncomputable def ghNormEarlierSlots_t {k} (red back stageLt stageGt tagLt : Rt_form_m k) : Rt_form_m k :=
  normEarlierOr (.conj red (.neg back)) (.conj (.conj red back)
    (normEarlierOr stageLt (.conj (.conj (.neg stageLt) (.neg stageGt)) tagLt)))

theorem gh_norm_earlier_slots_exact {k} {R F A B' B β' β t' t : M.Domain}
    (red back stageLt stageGt tagLt : Rt_form_m k) (v : Fin k → M.Domain)
    (p₁ : Rt_truth_d A R red v ↔ GhSignedReducible Z R F B' B)
    (p₂ : Rt_truth_d A R back v ↔ GhSignedReducible Z R F B B')
    (p₃ : Rt_truth_d A R stageLt v ↔ M.mem β' β)
    (p₄ : Rt_truth_d A R stageGt v ↔ M.mem β β')
    (p₅ : Rt_truth_d A R tagLt v ↔ M.mem t' t)
    (a : M.IsOrdinal β') (b : M.IsOrdinal β) :
    Rt_truth_d A R (ghNormEarlierSlots_t red back stageLt stageGt tagLt) v ↔
      GhNormEarlierKey Z R F B' β' t' B β t := by
  have eq : (¬ M.mem β' β ∧ ¬ M.mem β β') ↔ β'=β := by
    constructor
    · intro n
      rcases KP.ordinal_trichotomy_l K a b with eq | lt | gt
      · exact eq
      · exact (n.1 lt).elim
      · exact (n.2 gt).elim
    · rintro rfl
      exact ⟨KP.mem_irrefl_d K _,KP.mem_irrefl_d K _⟩
  exact (norm_earlier_or _ _ A R v).trans (or_congr (and_congr p₁ (not_congr p₂))
    (and_congr (and_congr p₁ p₂) ((norm_earlier_or _ _ A R v).trans
      (or_congr p₃ (and_congr ((and_congr (not_congr p₃) (not_congr p₄)).trans eq) p₅)))))

#print axioms gh_norm_competing_b_exact
#print axioms gh_norm_earlier_slots_exact
end UltimateL.Intro.RankMarker
