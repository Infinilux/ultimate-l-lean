import UltimateL_WoodinGHBoundedGeneratorCode
import UltimateL_WoodinGHLarsonThinPowersets
import UltimateL_WoodinGHLarsonFibreGeneric
import UltimateL_WoodinGHLarsonSmallCollapse
import YesMetaZFC.SetTheory.InnerModel.OD.Minimum
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters

/-! The countable local code quotients used in Woodin 1.63. A maximum
ordinal bound on the packet is not needed: the set of all traces is
collected directly from the powerset of the actual countable sample.
Each trace of a parameter-definable packet is again definable from
that parameter. Its canonical least ordinal index gives a relative
OD copy of the quotient. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLocalObMin / ghLocalObMin_m (p x q) in M using J :=
  ⟪Ob_eval_d(q,p,x) ∧ ∀ r ∈ q, ¬ Ob_eval_d(r,p,x)⟫

include Z in
private theorem local_ob_eval_ord {q p x : M.Domain} (h : Ob_eval_d J q p x) :
    M.IsOrdinal q := h.elim fun _ h => od_eval_ordinal_l J Z h.1

private theorem local_ob_min_exists {p x : M.Domain} (h : Ob_d p x) :
    ∃ q, GhLocalObMin Z p x q := by
  obtain ⟨a,ha⟩ := (ob_code_l J Z).mp h
  let φ : UnarySchema 2 := ⟨closedₛ ob_eval_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [p,x].get i,fun _ => p⟩
  have sat q : φ.denote ρ q ↔ Ob_eval_d J q p x := by
    simp only [φ,schema_eval,ob_eval_sat_l J Z.1]
    rfl
  obtain ⟨q,_,hq,hm⟩ := ZF.ordinal_min_l Z φ ρ (local_ob_eval_ord Z ha) ((sat a).mpr ha)
  exact ⟨q,(sat q).mp hq,fun r hr he => hm r hr ((sat r).mpr he)⟩

private theorem local_ob_min_unique {p x q r : M.Domain}
    (h : GhLocalObMin Z p x q) (g : GhLocalObMin Z p x r) : q = r := by
  rcases KP.ordinal_trichotomy_l K (local_ob_eval_ord Z h.1) (local_ob_eval_ord Z g.1) with e|lt|gt
  · exact e
  · exact (g.2 q lt h.1).elim
  · exact (h.2 r gt g.1).elim


/-- The actual choice of the least relative OD ordinal, uniform in a
set of relative-OD objects. No choice across non-OD objects. -/
theorem gh_relative_od_ordinal_index {p A : M.Domain}
    (a : ∀ x, M.mem x A → Ob_d p x) :
    ∃ B F, (∀ q, M.mem q B → M.IsOrdinal q) ∧
      M.IsSetInjectionFromTo J F A B ∧ M.IsSetSurjectiveOnto J F A B ∧
      ∀ x q, Rd_entry_d x q F ↔ M.mem x A ∧ GhLocalObMin Z p x q := by
  obtainₛ (via [local_ob_min_unique Z]) B,b := ⟪x ∈ A ↦ q | GhLocalObMin(p,x,q)⟫ using J
  case total => exact fun x hx => local_ob_min_exists Z (a x hx)
  obtainₛ (point) F,ff,read := ⟪x ∈ A ↦ q ∈ B | GhLocalObMin(p,x,q)⟫ using J
  case value =>
    intro x xa
    obtain ⟨q,h⟩ := local_ob_min_exists Z (a x xa)
    exact ⟨q,(b q).mpr ⟨x,xa,h⟩,h,fun r k => local_ob_min_unique Z h k⟩
  refine ⟨B,F,?_,⟨ff,fun x y q xq yq => ob_eval_unique_l J Z
    ((read x q).mp xq).2.1 ((read y q).mp yq).2.1⟩,fun q qb => ?_,read⟩
  · intro q qb
    obtain ⟨x,xa,h⟩ := (b q).mp qb
    exact local_ob_eval_ord Z h.1
  · obtain ⟨x,xa,h⟩ := (b q).mp qb
    exact ⟨x,xa,(read x q).mpr ⟨xa,h⟩⟩

#print axioms gh_relative_od_ordinal_index


set_predicate GhLocalPacketTrace / ghLocalPacketTrace_m (σ P Y) in M using Z, Z.1, J :=
  ⟪∀ x, x ∈ Y ↔ x ∈ σ ∧ GhPureBooleanHit(P,x)⟫

set_predicate GhLocalPacketRow / ghLocalPacketRow_m (p σ Y) in M using Z, Z.1, J :=
  ⟪∃ P α, KP.ord0_sat_l(α) ∧ P ⊆ α ∧ Ob_d(p,P) ∧ GhLocalPacketTrace(σ,P,Y)⟫

private theorem gh_local_packet_row_ob {p σ Y : M.Domain} (os : Ob_d p σ)
    (row : GhLocalPacketRow Z p σ Y) : Ob_d p Y := by
  obtain ⟨P,α,oa,sub,op,law⟩ := row
  let φ : UnarySchema 2 := ⟨closedₛ ghLocalPacketTrace_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [σ,P].get i,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases os (Fin.cases op (fun i => i.elim0)))
  intro A
  have sat : φ.denote ρ A ↔ GhLocalPacketTrace Z σ P A := by
    simp only [φ,schema_eval,ghLocalPacketTrace_sat_l Z]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members A Y fun x => (h x).trans (law x).symm,
    fun e => e.symm ▸ law⟩

include Z in
private theorem gh_local_ob_ordinal_set_hb {p B β : M.Domain}
    (ob : Ob_d p B) (bo : M.IsOrdinal β) (sub : M.MemberSubset B β) :
    Hb_d p B := by
  obtainₛ T,t := ⟪β ∪ {B}⟫
  have tr : M.TransitiveSet T := by
    intro x xt y yx
    exact (t y).mpr (.inl (((t x).mp xt).elim (fun h => bo.transitive x h y yx)
      (fun h => sub y (h ▸ yx))))
  exact ⟨T,tr,(t B).mpr (.inr rfl),fun x xt => oa_bracket_l.mpr (((t x).mp xt).elim
    (fun h => ob_ordinal_l Z p (bo.mem h)) (fun h => h ▸ ob))⟩

set_option maxHeartbeats 2400000
set_predicate GhLocalPacketLabels / ghLocalPacketLabels_m (p σ B) in M using Z, Z.1, J :=
  ⟪∀ q, q ∈ B ↔ ∃ Y, GhLocalPacketRow(p,σ,Y) ∧ GhLocalObMin(p,Y,q)⟫

/-- The actual set of every local packet readout, and its duplicate-free
ordinal copy. The set of labels belongs to the same relative HOD.
Here σ is an internally countable sample and belongs to OD(p).
No bound on the ordinal parameters of the allowable packets is
assumed, and no selection of packet representatives is needed. -/
theorem gh_woodin_local_packet_quotient {w R p σ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (os : Ob_d p σ) (count : M.CardinalLessOrEqual J σ w) :
    ∃ A B F, (∀ Y, M.mem Y A ↔ GhLocalPacketRow Z p σ Y) ∧
      GhLocalPacketLabels Z p σ B ∧ Hb_d p B ∧
      M.IsSetInjectionFromTo J F A B ∧ M.IsSetSurjectiveOnto J F A B ∧
      (∀ Y q, Rd_entry_d Y q F ↔ M.mem Y A ∧ GhLocalObMin Z p Y q) ∧
      M.CardinalLessOrEqual J A w ∧ M.CardinalLessOrEqual J B w := by
  obtainₛ W,pow := ⟪𝒫(σ)⟫
  obtainₛ A,a := ⟪Y ∈ W | GhLocalPacketRow(p,σ,Y)⟫
  have law Y : M.mem Y A ↔ GhLocalPacketRow Z p σ Y := by
    refine (a Y).trans ⟨And.right,fun row => ⟨?_,row⟩⟩
    obtain ⟨P,_,_,_,_,h⟩ := row
    exact (pow Y).mpr fun x xy => ((h x).mp xy).1
  obtain ⟨B,F,bo,fi,fs,read⟩ := gh_relative_od_ordinal_index Z
    (fun Y ya => gh_local_packet_row_ob Z os ((law Y).mp ya))
  obtain ⟨β,ob,sub⟩ := gh_field_bound Z bo
  have labels : GhLocalPacketLabels Z p σ B := by
    intro q
    refine ⟨fun qb => ?_,?_⟩
    · obtain ⟨Y,ya,yq⟩ := fs q qb
      exact ⟨Y,(law Y).mp ya,((read Y q).mp yq).2⟩
    · rintro ⟨Y,row,h⟩
      exact fi.1.output_mem_of_pairMember ((read Y q).mpr ⟨(law Y).mpr row,h⟩)
  let φ : UnarySchema 2 := ⟨closedₛ ghLocalPacketLabels_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [p,σ].get i,fun _ => p⟩
  have labOD : Ob_d p B := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p) (Fin.cases os (fun i => i.elim0)))
    intro C
    have sat : φ.denote ρ C ↔ GhLocalPacketLabels Z p σ C := by
      simp only [φ,schema_eval,ghLocalPacketLabels_sat_l Z K]
      rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members C B fun q => (h q).trans (labels q).symm,
      fun e => e.symm ▸ labels⟩
  obtain ⟨i,inc⟩ := ZF.exists_inclusionInjection Z J sub
  have iw : M.CardinalLessOrEqual J A β := ZF.exists_compositionInjection Z J fi inc
  have aw : M.CardinalLessOrEqual J A w := gh_larson_AD_wellorderable_real_codes_countable Z real ad dc ob iw
    (gh_larson_thin_power_into_reals Z real count (fun Y ya x xy => (pow Y).mp ((a Y).mp ya).1 x xy))
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection Z J ⟨fi,fs⟩
  obtain ⟨f,fw⟩ := aw
  exact ⟨A,B,F,law,labels,gh_local_ob_ordinal_set_hb Z labOD ob sub,fi,fs,read,
    ⟨f,fw⟩,ZF.exists_compositionInjection Z J inv.1 fw⟩

/-- All subsets of the actual local label set belonging to its relative
HOD form a countable family. In particular every dense subset in that
model is included in this bound; this is the cardinal input to the
local generic-existence step of Woodin 1.63. -/
theorem gh_woodin_local_hod_power_countable {w R p B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (count : M.CardinalLessOrEqual J B w) (bo : ∀ b, M.mem b B → M.IsOrdinal b) :
    ∃ Q, (∀ Y, M.mem Y Q ↔ M.MemberSubset Y B ∧ Hb_d p Y) ∧
      M.CardinalLessOrEqual J Q w := by
  obtainₛ P,pow := ⟪𝒫(B)⟫
  obtainₛ Q,q := ⟪Y ∈ P | Ob_d(p,Y)⟫
  obtain ⟨τ,oτ,bτ⟩ := gh_field_bound Z bo
  have law Y : M.mem Y Q ↔ M.MemberSubset Y B ∧ Hb_d p Y := by
    refine (q Y).trans ⟨fun ⟨yb,oy⟩ => ?_,fun ⟨yb,hy⟩ => ?_⟩
    · have sub := (pow Y).mp yb
      exact ⟨sub,gh_local_ob_ordinal_set_hb Z oy oτ (fun x xy => bτ x (sub x xy))⟩
    · obtain ⟨T,tt,od⟩ := (hb_statement_l Z).mp hy
      exact ⟨(pow Y).mpr yb,od Y tt.2.1⟩
  obtain ⟨A,F,oa,fi,_,_⟩ := gh_relative_od_ordinal_index Z
    (p:=p) (A:=Q) (fun Y yq => by
      obtain ⟨T,t,u⟩ := (hb_statement_l Z).mp ((law Y).mp yq).2
      exact u Y t.2.1)
  obtain ⟨β,ob,sub⟩ := gh_field_bound Z oa
  obtain ⟨_,i⟩ := ZF.exists_inclusionInjection Z J sub
  exact ⟨Q,law,gh_larson_AD_wellorderable_real_codes_countable Z real ad dc ob
    (ZF.exists_compositionInjection Z J fi i)
    (gh_larson_thin_power_into_reals Z real count (fun Y yq => ((law Y).mp yq).1))⟩

#print axioms gh_woodin_local_packet_quotient
#print axioms gh_woodin_local_hod_power_countable


/-- A countable native ordinal has an actual collapse generic over the
relative HOD with *any fixed whole-set parameter p*. Applied to p =
(U,S,σ,f), this supplies the local non-vacuity used in Woodin 1.63 (6.2).
It does not assert that HOD_p is itself countable. -/
theorem gh_woodin_relative_hod_collapse_generic {w R p κ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ok : M.IsOrdinal κ) (count : M.CardinalLessOrEqual J κ w) :
    let H := hb_model_l Z p
    let W := hb_model_zf_l Z p
    let I := kp_pair_l (ZF.modelsKP W)
    let k : H.Domain := ⟨κ,ha_ordinal_l Z false p ok⟩
    ∃ (v B L : H.Domain) (G : M.Domain), H.IsOmega v ∧ Fseq_space_d I v k B ∧
      Cond_order_d H B L B ∧ M.MemberSubset G B.val ∧
      Generic_d H B L B (fun a => M.mem a.val G) := by
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let C := hb_model_zfc_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  let k : H.Domain := ⟨κ,ha_ordinal_l Z false p ok⟩
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : H.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : e.map v = w := (image_omega_kp_l e.map e.inj e.full W K vw).eq_l Z.1 real.1
  obtain ⟨B,L,space,order,read⟩ := fseq_collapse_order_l W vw k
  have space' := image_fseq_l W Z e.map e.inj e.full vw
    (image_omega_kp_l e.map e.inj e.full W K vw) space
  have countB : M.CardinalLessOrEqual J (e.map B) w := by
    have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
    apply ZF.fseq_bound_l J Z real.1 ⟨ZF.omega_cardinal_l J Z real.1,ww⟩
    · exact count
    · simpa only [eq] using space'
  obtain ⟨Pow,pow⟩ := ZF.exists_powerSet W B
  obtain ⟨α,_,oα,ff,fo⟩ := ZFC.ordinal_enum_l C I Pow
  obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W I oα ff fo
  obtain ⟨a,empty,av⟩ := vw.1.1
  have af : Fn0_d a k a := ⟨fun x hx => (empty x hx).elim,fun i ii => (empty i ii).elim,
    fun i ii => (empty i ii).elim⟩
  have ab := (space a).mpr ⟨a,av,fn0_function_l (ZF.modelsKP W) af⟩
  have az : a ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP W) B (eq ▸ ab)
  obtain ⟨G,_,gb,hg⟩ := gh_larson_fibre_generic_of_countable_poset Z W e
    (by rw [eq]; exact real) ad (by rw [eq]; exact dc) order pow oα ⟨h,hi⟩
    (by rw [eq]; exact countB) ab az
  exact ⟨v,B,L,G,vw,space,order,gb,hg⟩

#print axioms gh_woodin_relative_hod_collapse_generic
end UltimateL.Intro.RankMarker
