import UltimateL_WoodinGHRelativePacketRead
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
  ⟪∀ x, x ∈ Y ↔ x ∈ σ ∧ GhPacketLaRead(P,x)⟫

set_predicate GhLocalPacketRow / ghLocalPacketRow_m (p σ Y) in M using Z, Z.1, J :=
  ⟪∃ P α, KP.ord0_sat_l(α) ∧ P ⊆ α ∧ Ob_d(p,P) ∧ GhLocalPacketTrace(σ,P,Y)⟫

include Z in
private theorem gh_local_packet_row_ob {p σ Y : M.Domain} (os : Ob_d p σ)
    (row : GhLocalPacketRow (M:=M) p σ Y) : Ob_d p Y := by
  obtain ⟨P,α,oa,sub,op,law⟩ := row
  let φ : UnarySchema 2 := ⟨closedₛ ghLocalPacketTrace_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [σ,P].get i,fun _ => p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases os (Fin.cases op (fun i => i.elim0)))
  intro A
  have sat : φ.denote ρ A ↔ GhLocalPacketTrace (M:=M) σ P A := by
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
    ∃ A B F, (∀ Y, M.mem Y A ↔ GhLocalPacketRow (M:=M) p σ Y) ∧
      GhLocalPacketLabels Z p σ B ∧ Hb_d p B ∧
      M.IsSetInjectionFromTo J F A B ∧ M.IsSetSurjectiveOnto J F A B ∧
      (∀ Y q, Rd_entry_d Y q F ↔ M.mem Y A ∧ GhLocalObMin Z p Y q) ∧
      M.CardinalLessOrEqual J A w ∧ M.CardinalLessOrEqual J B w := by
  obtainₛ W,pow := ⟪𝒫(σ)⟫
  obtainₛ A,a := ⟪Y ∈ W | GhLocalPacketRow(p,σ,Y)⟫
  have law Y : M.mem Y A ↔ GhLocalPacketRow (M:=M) p σ Y := by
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


set_predicate GhPacketTraceCandidate / ghPacketTraceCandidate_m (p σ Y P) in M using Z, Z.1, J :=
  ⟪∃ α, KP.ord0_sat_l(α) ∧ P ⊆ α ∧ Ob_d(p,P) ∧ GhLocalPacketTrace(σ,P,Y)⟫

set_predicate GhPacketTraceRepresentative / ghPacketTraceRepresentative_m (p σ Y P) in M using Z, Z.1, J :=
  ⟪GhPacketTraceCandidate(p,σ,Y,P) ∧
    ∃ i, Ob_eval_d(i,p,P) ∧ ∀ j ∈ i, ∀ Q, Ob_eval_d(j,p,Q) → ¬ GhPacketTraceCandidate(p,σ,Y,Q)⟫

include Z in
private theorem gh_packet_rep_exists {p σ Y : M.Domain} (row : GhLocalPacketRow (M:=M) p σ Y) :
    ∃ P, GhPacketTraceRepresentative Z p σ Y P := by
  obtain ⟨P,α,oa,sub,op,read⟩ := row
  obtain ⟨i,ip⟩ := (ob_code_l J Z).mp op
  let φ : UnarySchema 3 := ⟨closedₛ .existsE (.conj
    (ob_eval_m (.bound 1) (.bound 2) .newest)
    (ghPacketTraceCandidate_m (.bound 2) (.bound 3) (.bound 4) .newest))⟩
  let ρ : Env M 3 := ⟨fun i => [p,σ,Y].get i,fun _ => p⟩
  have sat q : φ.denote ρ q ↔ ∃ Q, Ob_eval_d J q p Q ∧ GhPacketTraceCandidate (M:=M) p σ Y Q := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      ob_eval_sat_l J Z.1,ghPacketTraceCandidate_sat_l Z K]
    rfl
  obtain ⟨q,_,hq,min⟩ := ZF.ordinal_min_l Z φ ρ (local_ob_eval_ord Z ip)
    ((sat i).mpr ⟨P,ip,α,oa,sub,op,read⟩)
  obtain ⟨Q,qp,qr⟩ := (sat q).mp hq
  exact ⟨Q,qr,q,qp,fun j jq P jp pr => min j jq ((sat j).mpr ⟨P,jp,pr⟩)⟩

private theorem gh_packet_rep_unique {p σ Y P Q : M.Domain}
    (h : GhPacketTraceRepresentative Z p σ Y P) (g : GhPacketTraceRepresentative Z p σ Y Q) : P = Q := by
  obtain ⟨a,i,ip,min⟩ := h
  obtain ⟨b,j,jq,min'⟩ := g
  rcases KP.ordinal_trichotomy_l K (local_ob_eval_ord Z ip) (local_ob_eval_ord Z jq) with e|lt|gt
  · exact ob_eval_unique_l J Z (e ▸ ip) jq
  · exact (min' i lt P ip a).elim
  · exact (min j gt Q jq b).elim

set_predicate GhLocalCodeRep / ghLocalCodeRep_m (p σ q P) in M using Z, Z.1, J :=
  ⟪∃ Y, GhLocalObMin(p,Y,q) ∧ GhPacketTraceRepresentative(p,σ,Y,P)⟫

set_predicate GhLocalCodeRepTable / ghLocalCodeRepTable_m (p σ B L) in M using Z, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(L) ∧
    ∀ q P, rd_entry0_sat_l(q,P,L) ↔ q ∈ B ∧ GhLocalCodeRep(p,σ,q,P)⟫

include Z in
private theorem gh_relative_hod_pair {p a b c : M.Domain}
    (ha : Hb_d p a) (hb : Hb_d p b) (pr : KPair_d M c a b) : Hb_d p c := by
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : H.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  let x : H.Domain := ⟨a,ha⟩
  let y : H.Domain := ⟨b,hb⟩
  obtain ⟨z,pair⟩ := I.total x y
  have eq := J.unique (image_kpair_l e.map e.full pair) pr
  exact eq ▸ z.property

/-- Canonically choose one actual ordinal-set packet for each local
trace label. The graph of chosen packets belongs to the same relative
HOD; the trace members themselves need not belong to HOD. -/
theorem gh_woodin_local_code_representatives {p σ B : M.Domain}
    (os : Ob_d p σ) (bo : Hb_d p B) (labels : GhLocalPacketLabels Z p σ B) :
    ∃ C L, Hb_d p L ∧ M.IsSetFunctionFromTo J L B C ∧
      ∀ q P, Rd_entry_d q P L ↔ M.mem q B ∧ GhLocalCodeRep Z p σ q P := by
  let φ : BinarySchema 2 := ⟨closedₛ ghLocalCodeRep_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [p,σ].get i,fun _ => p⟩
  have sat q P : φ.denote ρ q P ↔ GhLocalCodeRep Z p σ q P := by
    simp only [φ,schema_eval,ghLocalCodeRep_sat_l Z K]
    rfl
  have total q (qb : M.mem q B) : ∃ P, GhLocalCodeRep Z p σ q P := by
    obtain ⟨Y,row,min⟩ := (labels q).mp qb
    obtain ⟨P,rep⟩ := gh_packet_rep_exists Z row
    exact ⟨P,Y,min,rep⟩
  have unique q (_ : M.mem q B) P Q (a : GhLocalCodeRep Z p σ q P)
      (b : GhLocalCodeRep Z p σ q Q) : P=Q := by
    obtain ⟨Y,min,r⟩ := a
    obtain ⟨Y',min',r'⟩ := b
    obtain rfl := ob_eval_unique_l J Z min.1 min'.1
    exact gh_packet_rep_unique Z r r'
  obtain ⟨C,cc⟩ := ZF.collection_exists_d Z φ ρ B
    (fun q qb => (total q qb).imp fun P h => (sat q P).mpr h)
  obtain ⟨L,lf,rd⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ
    (fun q qb => (total q qb).imp fun P h => (sat q P).mpr h)
    (fun q qb P Q h g => unique q qb P Q ((sat q P).mp h) ((sat q Q).mp g))
    (target:=C) (by
      intro q P qb h
      obtain ⟨Q,qc,g⟩ := cc q qb
      exact (unique q qb P Q ((sat q P).mp h) ((sat q Q).mp g)).symm ▸ qc)
  have read q P := (rd q P).trans (and_congr_right fun _ => sat q P)
  let ψ : UnarySchema 3 := ⟨closedₛ ghLocalCodeRepTable_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let η : Env M 3 := ⟨fun i => [p,σ,B].get i,fun _ => p⟩
  have ol : Ob_d p L := by
    apply ob_closed_l Z p ψ η (Fin.cases (ob_parameter_l Z p) (Fin.cases os
      (Fin.cases (oa_bracket_l.mp (ha_oa_l bo)) (fun i => i.elim0))))
    intro V
    have law : ψ.denote η V ↔ GhLocalCodeRepTable Z p σ B V := by
      simp only [ψ,schema_eval,ghLocalCodeRepTable_sat_l Z K]
      rfl
    exact law.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 lf.1.1
      (fun q P => (h.2 q P).trans (read q P).symm),fun e => e.symm ▸ ⟨lf.1.1,read⟩⟩
  have hl : Hb_d p L := ha_of_members_l Z (oa_bracket_l.mpr ol) fun z zl => by
    obtain ⟨q,P,pr⟩ := lf.1.1 z zl
    obtain ⟨qb,Y,min,rep⟩ := (read q P).mp ⟨z,pr,zl⟩
    obtain ⟨α,oa,sub,op,_⟩ := rep.1
    exact gh_relative_hod_pair Z (ha_trans_l bo qb) (gh_local_ob_ordinal_set_hb Z op oa sub) pr
  exact ⟨C,L,hl,lf,read⟩

set_predicate GhLocalFilterRead / ghLocalFilterRead_m (L q x) in M :=
  ⟪∃ P, rd_entry0_sat_l(q,P,L) ∧ GhPacketLaRead(P,x)⟫

/- Exact recovery of the local ordered trace of a real. The table and
the real are the only parameters in the smaller model, and the
constructible read was proved absolute for every packet. -/
include Z in
theorem gh_woodin_local_filter_recovery {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {B L x : N.Domain} :
    ∃ F : N.Domain, ∀ q, M.mem q (e.map F) ↔ M.mem q (e.map B) ∧
      GhLocalFilterRead (M:=M) (e.map L) q (e.map x) := by
  let K' := ZF.modelsKP W
  have abs q : GhLocalFilterRead (M:=N) L q x ↔
      GhLocalFilterRead (M:=M) (e.map L) (e.map q) (e.map x) := by
    constructor
    · rintro ⟨P,qp,h⟩
      exact ⟨e.map P,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K') Z.1 q P L).mp qp,
        (gh_packet_la_read_absolute Z W e ontoOrd).mp h⟩
    · rintro ⟨P,qp,h⟩
      obtain ⟨q',P',ep,eq,rfl⟩ := image_entry_pull_l K' Z.1 e.map e.inj e.full qp
      exact ⟨P',e.inj eq ▸ ep,(gh_packet_la_read_absolute Z W e ontoOrd).mpr h⟩
  let φ : UnarySchema 2 := ⟨closedₛ ghLocalFilterRead_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env N 2 := ⟨fun i => [L,x].get i,fun _ => x⟩
  obtain ⟨F,f⟩ := ZF.separation_exists_d W φ ρ B
  have read q : N.mem q F ↔ N.mem q B ∧ GhLocalFilterRead (M:=N) L q x := by
    refine (f q).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,ghLocalFilterRead_sat_l W.1 W]
    rfl
  refine ⟨F,fun q => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨q',qf,rfl⟩ := (e.full F q).mp h
    obtain ⟨qb,yes⟩ := (read q').mp qf
    exact ⟨e.mem.mpr qb,(abs q').mp yes⟩
  · rintro ⟨qb,yes⟩
    obtain ⟨q',qb',rfl⟩ := (e.full B q).mp qb
    exact e.mem.mpr ((read q').mpr ⟨qb',(abs q').mpr yes⟩)

#print axioms gh_woodin_local_code_representatives
#print axioms gh_woodin_local_filter_recovery
end UltimateL.Intro.RankMarker
