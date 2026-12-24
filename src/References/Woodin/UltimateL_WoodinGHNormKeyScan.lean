import UltimateL_WoodinGHNormIdentity

/-! Traverse exactly the actual signed-degree window. Rival real names
are bound only after choosing a genuinely reversible signed pullback,
and the arithmetic and ordinal helpers are never minimized. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormMainLaneAt ghNormBackCheck ghNormExistsBlock ghNormBlockVals

private noncomputable def scanWindow {k} (p q : Fin k) (ok : Rt_form_m (k+1))
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+1) :=
  .conj (ghNormMainLaneAt ok id p.succ q.succ)
    (.existsR (ghNormMainLaneAt (ghNormBackCheck ok ask) id p.succ.succ q.succ.succ))

/-- No legal earlier rival exists in the genuine main signed-degree
window. Slots of bad are ten rival names, then the rival code, then v. -/
noncomputable def ghNormKeyScan {k} (p q : Fin k) (ok : Rt_form_m (k+1))
    (ask : Rt_form_m (k+2)) (bad : Rt_form_m ((k+1)+10)) : Rt_form_m k :=
  .forallR (.neg (.conj (scanWindow p q ok ask) (ghNormExistsBlock 10 bad)))

set_option maxHeartbeats 1600000 in
theorem gh_norm_key_scan_exact {k} {b : Basis M} {R f g H A Q C : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (hR : M.MemberSubset H R) (qR : M.MemberSubset Q R)
    (tag : GhNormTwoLanes b.w R f g (ghNormPackedLanes Z b.w R f g A H) Q C)
    (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask)
    (bad : Rt_form_m ((k+1)+10)) :
    Rt_truth_d C R (ghNormKeyScan p q ok ask bad) v ↔
      ∀ c Y, GhNormSignedCodeCell (b:=b) R f g H c Y →
        GhSignedReducible Z R b.T H Y → ∀ n : Fin 10 → M.Domain, (∀ i,M.mem (n i) R) →
          ¬ Rt_truth_d C R bad (ghNormBlockVals 10 n (Fin.cases c v)) := by
  let O := ghNormPackedLanes Z b.w R f g A H
  have oR := parser.packSubset H hR
  have valid c (cr : M.mem c R) :
      Rt_truth_d C R (ghNormMainLaneAt ok id p.succ q.succ) (Fin.cases c v) ↔
        ∃ Y, GhNormSignedCodeCell (b:=b) R f g H c Y := by
    let s : Fin (k+1) → M.Domain := Fin.cases c v
    have sf : s p.succ=f := vf
    have sg : s q.succ=g := vg
    have sr : ∀ i,M.mem (s i) R := Fin.cases cr vr
    exact (gh_norm_tagged_main_at Z bs.reals idx oR qR tag ok id p.succ q.succ s sf sg sr).trans
      (parser.valid H c hR cr)
  have rev c Y (cell : GhNormSignedCodeCell (b:=b) R f g H c Y) :
      (∃ d, M.mem d R ∧ Rt_truth_d C R
        (ghNormMainLaneAt (ghNormBackCheck ok ask) id p.succ.succ q.succ.succ)
        (Fin.cases d (Fin.cases c v))) ↔ GhSignedReducible Z R b.T H Y := by
    refine (exists_congr fun d => and_congr_right fun dr => ?_).trans
      (gh_norm_back_real_iff Z bs idx parser hR cell vr)
    let s : Fin (k+2) → M.Domain := Fin.cases d (Fin.cases c v)
    have sf : s p.succ.succ=f := vf
    have sg : s q.succ.succ=g := vg
    have sr : ∀ i,M.mem (s i) R := Fin.cases dr (Fin.cases cell.1 vr)
    exact gh_norm_tagged_main_at Z bs.reals idx oR qR tag (ghNormBackCheck ok ask)
      id p.succ.succ q.succ.succ s sf sg sr
  change (∀ c, M.mem c R → ¬ (Rt_truth_d C R (scanWindow p q ok ask) (Fin.cases c v) ∧
    Rt_truth_d C R (ghNormExistsBlock 10 bad) (Fin.cases c v))) ↔ _
  have win (c Y : M.Domain) (cell : GhNormSignedCodeCell (b:=b) R f g H c Y) :
      Rt_truth_d C R (scanWindow p q ok ask) (Fin.cases c v) ↔ GhSignedReducible Z R b.T H Y := by
    change (Rt_truth_d C R (ghNormMainLaneAt ok id p.succ q.succ) (Fin.cases c v) ∧
      ∃ d, M.mem d R ∧ Rt_truth_d C R (ghNormMainLaneAt (ghNormBackCheck ok ask) id p.succ.succ q.succ.succ)
        (Fin.cases d (Fin.cases c v))) ↔ _
    exact (and_iff_right ((valid c cell.1).mpr ⟨Y,cell⟩)).trans (rev c Y cell)
  constructor
  · intro scan c Y cell reversed n nr hit
    exact scan c cell.1 ⟨(win c Y cell).mpr reversed,
      (gh_norm_exists_block_exact (n:=10) C R bad (Fin.cases c v)).mpr ⟨n,nr,hit⟩⟩
  · intro no c cr conflict
    have ok' : Rt_truth_d C R (ghNormMainLaneAt ok id p.succ q.succ) (Fin.cases c v) :=
      (show Rt_truth_d C R (ghNormMainLaneAt ok id p.succ q.succ) (Fin.cases c v) ∧ _ from conflict.1).1
    obtain ⟨Y,cell⟩ := (valid c cr).mp ok'
    obtain ⟨n,nr,hit⟩ := (gh_norm_exists_block_exact (n:=10) C R bad (Fin.cases c v)).mp conflict.2
    exact no c Y cell ((win c Y cell).mp conflict.1) n nr hit

#print axioms gh_norm_key_scan_exact
end UltimateL.Intro.RankMarker
