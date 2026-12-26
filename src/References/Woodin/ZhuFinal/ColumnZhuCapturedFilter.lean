import ColumnZhuCapturedDirected
import YesMetaZFC.SetTheory.Stationary.CountableGeneric

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 2800000

set_predicate ZhuPredensePad / zhu_predense_pad_m (Q R D p A) in M satisfies zhu_predense_pad_read :=
  ⟪(∀ q ∈ A, q ∈ Q ∧ (q ∈ D ∨ ¬ ∃ r ∈ Q, rd_entry0_sat_l(r,p,R) ∧ rd_entry0_sat_l(r,q,R))) ∧
    (∀ q ∈ Q, (q ∈ D ∨ ¬ ∃ r ∈ Q, rd_entry0_sat_l(r,p,R) ∧ rd_entry0_sat_l(r,q,R)) → q ∈ A)⟫

theorem zhu_predense_pad_delta {n} (Q R D p A : Term n) :
    (zhu_predense_pad_m Q R D p A).IsDelta0 := by
  refine .conj (.forallMem _ (.conj (.mem ..) ?_)) (.forallMem _ (.imp ?_ (.mem ..)))
  all_goals exact .disj (.mem ..) (.neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

noncomputable def ZhuCapturedCondition (X Q a : M.Domain) : Prop :=
  M.mem a Q ∧ M.mem a X ∧ ∃ t,M.mem t a ∧ Ch_hit_d a X t

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Exact filter of all captured actual conditions in one stage. Dense
tests are actual ground-relative tests for sets belonging to the capture
hull; no claim of genericity over the entire ambient ground. -/
theorem zhu_captured_filter
    {w χ H c R X d T δ V Q S : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (count : M.CardinalLessOrEqual I X w)
    (wX : M.mem w X) (vX : M.mem V X) (qX : M.mem Q X) (sX : M.mem S X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (capture : ∀ D,M.mem D X→M.MemberSubset D V→Ct_predense_d I w V D→Ch_capture_d D X) :
    (∃ p,ZhuCapturedCondition X Q p) ∧
    (∀ p q,ZhuCapturedCondition X Q p→M.mem q Q→M.mem q X→Ft_le_d p q→ZhuCapturedCondition X Q q) ∧
    (∀ p q,ZhuCapturedCondition X Q p→ZhuCapturedCondition X Q q→
      ∃ r,ZhuCapturedCondition X Q r∧Ft_le_d r p∧Ft_le_d r q) ∧
    (∀ p,ZhuCapturedCondition X Q p→∀ D,M.mem D X→
      Dense_d M Q S Q (fun q=>M.mem q D) p→
      ∃ q,ZhuCapturedCondition X Q q∧M.mem q D) := by
  have qV : M.MemberSubset Q V := fun a ha=>((carrier a).mp ha).1.1
  have inhabit : ∃ p,ZhuCapturedCondition X Q p := by
    obtain ⟨a,aq,ax,t,ta,ht⟩ := capture Q qX qV (ct_predense_carrier_l I carrier)
    exact ⟨a,aq,ax,t,ta,ht⟩
  have directed (a b : M.Domain) (ha : ZhuCapturedCondition X Q a)
      (hb : ZhuCapturedCondition X Q b) :
      ∃ e,ZhuCapturedCondition X Q e∧Ft_le_d e a∧Ft_le_d e b := by
    obtain ⟨e,eq,ex,eh,ea,eb⟩ := zhu_captured_directed CM hw reg above hH model sub elem count
      wX vX lim rank wV carrier ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
    exact ⟨e,⟨eq,ex,eh⟩,ea,eb⟩
  refine ⟨inhabit,?_,directed,?_⟩
  · intro p q hp hq qx le
    obtain ⟨t,tp,hit⟩ := hp.2.2
    obtain ⟨A,B,au,bu,ab,read⟩ := le
    obtain ⟨s,sq,trace⟩ := read t tp
    have tcap : Sp_inter_d A X t := fun x=>⟨fun hx=>⟨hit.1 x hx,(au x).mpr (hit.2.1 x hx)⟩,
      fun h=>by
        obtain ⟨z,zp,xz⟩ := (au x).mp h.2
        exact hit.2.2 z zp x xz h.1⟩
    exact ⟨hq,qx,s,sq,ch_hit_of_trace_l bu (tcap.comp_l ab trace)⟩
  · intro p hp D DX dense
    obtain ⟨A,pred,ar⟩ := ct_relative_predense_l I Z carrier order hp.1 dense
    have compat q (hq : M.mem q Q) : Ct_compatible_d I w V p q ↔
        ∃ r, M.mem r Q ∧ Rd_entry_d r p S ∧ Rd_entry_d r q S := by
      constructor
      · rintro ⟨r,rc,rp,rq⟩
        have rq' := (carrier r).mpr rc
        exact ⟨r,rq',(order r p).mpr ⟨rq',hp.1,rp⟩,(order r q).mpr ⟨rq',hq,rq⟩⟩
      · rintro ⟨r,rQ,rp,rq⟩
        exact ⟨r,(carrier r).mp rQ,((order r p).mp rp).2.2,((order r q).mp rq).2.2⟩
    have pad : ZhuPredensePad Q S D p A := by
      constructor
      · intro q qa
        obtain ⟨hq,h⟩ := (ar q).mp qa
        exact ⟨hq,h.elim Or.inl (fun n=>Or.inr (fun rr=>n ((compat q hq).mpr rr)))⟩
      · intro q hq h
        exact (ar q).mpr ⟨hq,h.elim Or.inl (fun n=>Or.inr (fun rr=>n ((compat q hq).mp rr)))⟩
    have aH := ZF.h_subsets_l I Z reg.isLimitOrdinal hH (sub.subset Q qX) A (fun q hq=>((ar q).mp hq).1)
    let ρ : Env M 4 := ⟨fun i=>[Q,S,D,p].get i,fun _=>w⟩
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ zhu_predense_pad_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
      delta0 := deltaₛ zhu_predense_pad_delta .. }
    have rd x : φ.toUnarySchema.denote ρ x ↔ ZhuPredensePad Q S D p x := by
      simp only [φ,schema_eval,zhu_predense_pad_read Z.1]
      rfl
    obtain ⟨A',AX,ap⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
      (Fin.cases qX (Fin.cases sX (Fin.cases DX (Fin.cases hp.2.1 (fun i=>Fin.elim0 i)))))
      aH ((rd A).mpr pad)
    obtain ⟨pa₁,pa₂⟩ := (rd A').mp ap
    obtain ⟨a₁,a₂⟩ := pad
    have eq : A' = A := Z.1.eq_of_same_members _ _ (fun q=>⟨fun h=>let r:=pa₁ q h; a₂ q r.1 r.2,
      fun h=>let r:=a₁ q h; pa₂ q r.1 r.2⟩)
    subst A'
    obtain ⟨q,qa,qx,t,tq,hq⟩ := capture A AX (fun z hz=>qV z ((ar z).mp hz).1) pred
    have cq : ZhuCapturedCondition X Q q := ⟨((ar q).mp qa).1,qx,t,tq,hq⟩
    rcases ((ar q).mp qa).2 with qD|no
    · exact ⟨q,cq,qD⟩
    · obtain ⟨r,cr,rp,rq⟩ := directed p q hp cq
      exact (no ⟨r,(carrier r).mp cr.1,rp,rq⟩).elim

#print axioms zhu_captured_filter
end UltimateL.RouteCol
