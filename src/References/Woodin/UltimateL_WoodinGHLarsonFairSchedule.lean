import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.Card.Omega

/-! An actual schedule on the model's ω, servicing each natural-number
job cofinally on II's odd turns. No externally standard natural numbers
or externally chosen sequence of jobs are used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- Every row of the internal bijective pairing has unbounded image.
A bounded row would put the actual ω into one of its finite ordinals. -/
theorem gh_larson_pair_row_cofinal {w N c b : M.Domain}
    (hw : M.IsOmega w) (np : Npair_d J w N) (cw : M.mem c w) (bw : M.mem b w) :
    ∃ k v, M.mem k w ∧ M.mem v w ∧ M.mem b v ∧ Np_d J N c k v := by
  apply Classical.byContradiction
  intro none
  have ow := hw.isOrdinal K
  obtain ⟨s,suc,sw⟩ := hw.1.2 b bw
  obtainₛ (point) F,ff,read := ⟪k ∈ w ↦ v ∈ s | Np_d(N,c,k,v)⟫ using J
  case value =>
    intro k kw
    obtain ⟨v,vw,cv⟩ := np_total_l J np cw kw
    have vs : M.mem v s := by
      rcases ow.compare_eq_l Z.1 vw bw with eq|lt|gt
      · exact eq.symm ▸ suc.predecessor_mem
      · exact (suc v).mpr (.inl lt)
      · exact (none ⟨k,v,kw,vw,gt,cv⟩).elim
    exact ⟨v,vs,cv,fun _ h => np_unique_l J np cv h⟩
  have into : M.IsSetInjectionFromTo J F w s := by
    refine ⟨ff,fun k l v kv lv => ?_⟩
    exact (np_injective_l J np ((read k v).mp kv).2 ((read l v).mp lv).2).2
  have back := ZF.exists_inclusionInjection Z J (ow.transitive.memberSubset sw)
  exact (ZF.omega_cardinal_l J Z hw).2 s sw
    (ZF.equinumerous_of_cardinalLessOrEqual Z J back ⟨F,into⟩)

set_predicate GhLarsonOddSlot / ghLarsonOddSlot_m (w q t) in M using J :=
  ⟪∃ d ∈ w, ordAdd(d,q,q) ∧ KP.succ0_sat_l(t,d)⟫

include Z in
private theorem larson_odd_slot_exists {w q : M.Domain} (hw : M.IsOmega w) (qw : M.mem q w) :
    ∃ t, M.mem t w ∧ M.mem q t ∧ ¬ Gm_even_d J w t ∧ GhLarsonOddSlot Z w q t := by
  have oq := (hw.isOrdinal K).mem qw
  obtain ⟨d,qq,_⟩ := ZF.ordinalAddition_existsUnique Z J q oq
  have dw := ZF.ordinalAddition_mem_omega Z J hw qw qw qq
  obtain ⟨t,suc,tw⟩ := hw.1.2 d dw
  have qt : M.mem q t :=
    (ZF.ordinalAddition_left_eq_or_mem Z J oq qq).elim
      (fun eq => eq.symm ▸ suc.predecessor_mem) (fun lt => (suc q).mpr (.inl lt))
  have odd : ¬ Gm_even_d J w t := fun e =>
    ((gm_even_successor_l J Z hw dw suc).mp e) ⟨q,qw,qq⟩
  exact ⟨t,tw,qt,odd,d,dw,qq,suc⟩

include Z in
private theorem larson_double_strict {w a b d e : M.Domain} (hw : M.IsOmega w)
    (aw : M.mem a w) (bw : M.mem b w) (ab : M.mem a b)
    (aa : M.IsOrdinalAddition J d a a) (bb : M.IsOrdinalAddition J e b b) : M.mem d e := by
  have oa := (hw.isOrdinal K).mem aw
  have ob := (hw.isOrdinal K).mem bw
  obtain ⟨c,ac,_⟩ := ZF.ordinalAddition_existsUnique Z J a ob
  obtain ⟨c',bc,_⟩ := ZF.ordinalAddition_existsUnique Z J b oa
  have eq := Structure.natural_add_comm Z J hw aw bw ac bc
  have bc' : M.IsOrdinalAddition J c b a := eq.symm ▸ bc
  have dc := (ZF.ordinalAddition_values_mem_iff Z J oa oa ob aa ac).mpr ab
  have ce := (ZF.ordinalAddition_values_mem_iff Z J ob oa ob bc' bb).mpr ab
  exact (ZF.ordinalAddition_isOrdinal Z J ob ob bb).transitive c ce d dc

include Z in
private theorem larson_odd_slot_inj {w q r t : M.Domain} (hw : M.IsOmega w)
    (qw : M.mem q w) (rw : M.mem r w)
    (ht : GhLarsonOddSlot Z w q t) (hs : GhLarsonOddSlot Z w r t) : q=r := by
  obtain ⟨d,dw,qq,td⟩ := ht
  obtain ⟨e,_,rr,te⟩ := hs
  have de := Structure.SuccessorOf.predecessor_eq Z.1 ((hw.isOrdinal K).mem dw) td te
  rcases (hw.isOrdinal K).compare_eq_l Z.1 qw rw with eq|lt|gt
  · exact eq
  · have h := larson_double_strict Z hw qw rw lt qq rr
    exact (KP.mem_irrefl_d K e (de ▸ h)).elim
  · have h := larson_double_strict Z hw rw qw gt rr qq
    exact (KP.mem_irrefl_d K d (de.symm ▸ h)).elim

set_predicate GhLarsonScheduled / ghLarsonScheduled_m (w N c t) in M using Z, J :=
  ⟪∃ q ∈ w, GhLarsonOddSlot(w,q,t) ∧ ∃ k ∈ w, Np_d(N,c,k,q)⟫

include Z in
/-- Only odd turns service a job. At times not of the scheduled form
the actual schedule has the harmless default zero. The graph is a set,
not a metatheoretic oracle for next turns. -/
theorem gh_larson_fair_schedule {w : M.Domain} (hw : M.IsOmega w) :
    ∃ N S, Npair_d J w N ∧ M.IsSetFunctionFromTo J S w w ∧
      ∀ c b, M.mem c w → M.mem b w → ∃ t, M.mem t w ∧ M.mem b t ∧
        ¬ Gm_even_d J w t ∧ Rd_entry_d t c S := by
  classical
  obtain ⟨N,np⟩ := npair_exists_l J Z hw
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtainₛ (point) S,sf,read := ⟪t ∈ w ↦ c ∈ w |
    GhLarsonScheduled(w,N,c,t) ∨ (c = o ∧
     ∀ j ∈ w, ¬ GhLarsonScheduled(w,N,j,t))⟫ using J
  case value =>
    intro t tw
    by_cases hit : ∃ c, M.mem c w ∧ GhLarsonScheduled Z w N c t
    · obtain ⟨c,cw,cc⟩ := hit
      refine ⟨c,cw,.inl cc,?_⟩
      rintro j (cj|⟨_,no⟩)
      · obtain ⟨q,qw,qt,k,_,cq⟩ := cc
        obtain ⟨r,rw,rt,k',_,jr⟩ := cj
        have eq := larson_odd_slot_inj Z hw qw rw qt rt
        exact (np_injective_l J np (eq ▸ cq) jr).1
      · exact (no c cw cc).elim
    · have no j (jw : M.mem j w) : ¬ GhLarsonScheduled Z w N j t := fun h => hit ⟨j,jw,h⟩
      refine ⟨o,ow,.inr ⟨rfl,no⟩,?_⟩
      rintro j (h|⟨e,_⟩)
      · obtain ⟨q,qw,slot,k,kw,jq⟩ := h
        exact (no j (np_type_l J np jq).1 ⟨q,qw,slot,k,kw,jq⟩).elim
      · exact e.symm
  refine ⟨N,S,np,sf,?_⟩
  intro c b cw bw
  obtain ⟨k,q,kw,qw,bq,cq⟩ := gh_larson_pair_row_cofinal Z hw np cw bw
  obtain ⟨t,tw,qt,odd,slot⟩ := larson_odd_slot_exists Z hw qw
  exact ⟨t,tw,((hw.isOrdinal K).mem tw).transitive q qt b bq,
    odd,(read t c).mpr ⟨tw,.inl ⟨q,qw,slot,k,kw,cq⟩⟩⟩

#print axioms gh_larson_pair_row_cofinal
#print axioms gh_larson_fair_schedule
end UltimateL.Intro.RankMarker
