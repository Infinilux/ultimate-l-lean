import ColumnZhuCapturedStationary

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 2500000

set_predicate ZhuIntersectBounded / zhu_inter_bounded_m (A z t) in M :=
  ⟪(∀ x ∈ t, x ∈ z ∧ x ∈ A) ∧ (∀ x ∈ z, x ∈ A → x ∈ t)⟫

theorem zhu_inter_bounded_iff {A z t : M.Domain} :
    ZhuIntersectBounded A z t ↔ Sp_inter_d A z t :=
  ⟨fun h x=>⟨fun hx=>h.1 x hx,fun hx=>h.2 x hx.1 hx.2⟩,
    fun h=>⟨fun x hx=>(h x).mp hx,fun x hz ha=>(h x).mpr ⟨hz,ha⟩⟩⟩

theorem zhu_inter_bounded_delta {n} (A z t : Term n) :
    (zhu_inter_bounded_m A z t).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..))) (.forallMem _ (.imp (.mem ..) (.mem ..)))

set_predicate ZhuMeetPoints / zhu_meet_points_m (D a b A B C) in M satisfies zhu_meet_points_read :=
  ⟪(∀ t ∈ C, t ∈ D ∧ (∃ s ∈ a, ZhuIntersectBounded(A,t,s)) ∧
      (∃ s ∈ b, ZhuIntersectBounded(B,t,s))) ∧
    (∀ t ∈ D, (∃ s ∈ a, ZhuIntersectBounded(A,t,s)) ∧
      (∃ s ∈ b, ZhuIntersectBounded(B,t,s)) → t ∈ C)⟫

theorem zhu_meet_points_delta {n} (D a b A B C : Term n) :
    (zhu_meet_points_m D a b A B C).IsDelta0 := by
  refine .conj (.forallMem _ (.conj (.mem ..) ?_)) (.forallMem _ (.imp ?_ (.mem ..)))
  all_goals
    exact .conj (.existsMem _ (zhu_inter_bounded_delta ..)) (.existsMem _ (zhu_inter_bounded_delta ..))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Actual common refinement of two captured low conditions using one
actual union-support counted point space. The new condition is an old
member of the same capture hull and really stationary, not just a
formal intersection assumed positive. -/
theorem zhu_captured_meet
    {w χ H c R X d T δ V Q a b A B U S D t sa sb : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (aX : M.mem a X) (bX : M.mem b X)
    (AX : M.mem A X) (BX : M.mem B X) (UX : M.mem U X) (SX : M.mem S X) (DX : M.mem D X)
    (rank : V_d I δ V) (dV : M.mem D V) (vH : M.MemberSubset V H)
    (carrier : Ct_carrier_d I w V Q)
    (_aQ : M.mem a Q) (_bQ : M.mem b Q)
    (au : M.IsUnionOf A a) (bu : M.IsUnionOf B b)
    (asub : M.MemberSubset A U) (bsub : M.MemberSubset B U)
    (space : Fseq_space_d I w U S)
    (dom : ∀ x, M.mem x D ↔ M.MemberSubset x U ∧ M.CardinalLessOrEqual I x w)
    (trace : Sp_inter_d U X t) (tD : M.mem t D)
    (saa : M.mem sa a) (sbb : M.mem sb b)
    (ta : Sp_inter_d A X sa) (tb : Sp_inter_d B X sb) :
    ∃ e, M.mem e Q ∧ M.mem e X ∧ M.mem t e ∧
      Ch_hit_d e X t ∧ Ft_le_d e a ∧ Ft_le_d e b := by
  obtainₛ C,sep := ⟪t ∈ D | (∃ s ∈ a, ZhuIntersectBounded(A,t,s)) ∧
    (∃ s ∈ b, ZhuIntersectBounded(B,t,s))⟫
  have CP : ZhuMeetPoints D a b A B C :=
    ⟨fun x hx=>(sep x).mp hx,fun x hx h=>(sep x).mpr ⟨hx,h⟩⟩
  have CH : M.mem C H := vH C (v_subset_mem_l I rank dV (fun x hx=>((sep x).mp hx).1))
  let ρ : Env M 5 := ⟨fun i => [D,a,b,A,B].get i,fun _ => w⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ zhu_meet_points_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ zhu_meet_points_delta .. }
  have rd x : φ.toUnarySchema.denote ρ x ↔ ZhuMeetPoints D a b A B x := by
    simp only [φ,schema_eval,zhu_meet_points_read]
    rfl
  obtain ⟨e,eX,er⟩ := mh_delta_witness_l I Z hw (ZF.h_transitive_l I Z hH) model sub elem φ ρ
    (Fin.cases DX (Fin.cases aX (Fin.cases bX (Fin.cases AX (Fin.cases BX (fun i=>Fin.elim0 i))))))
    CH ((rd C).mpr CP)
  obtain ⟨er₁,er₂⟩ := (rd e).mp er
  have et : M.mem t e := er₂ t tD
    ⟨⟨sa,saa,zhu_inter_bounded_iff.mpr (trace.restrict_l asub ta)⟩,
    ⟨sb,sbb,zhu_inter_bounded_iff.mpr (trace.restrict_l bsub tb)⟩⟩
  have stat := zhu_captured_trace_stationary CM hw reg above hH model sub elem wX UX SX eX space
    (fun u ue=>((dom u).mp (er₁ u ue).1).1) et trace
  have uni := stat.union_l I Z hw
  have cond : Ct_cond_d I w V e :=
    ⟨⟨v_subset_mem_l I rank dV (fun x hx=>(er₁ x hx).1),U,S,uni,stat⟩,
      fun u ue=>((dom u).mp (er₁ u ue).1).2⟩
  have hit := ch_hit_of_trace_l uni trace
  have lea : Ft_le_d e a := by
    refine ⟨U,A,uni,au,asub,?_⟩
    intro x hx
    obtain ⟨y,ya,rel⟩ := (er₁ x hx).2.1
    exact ⟨y,ya,zhu_inter_bounded_iff.mp rel⟩
  have leb : Ft_le_d e b := by
    refine ⟨U,B,uni,bu,bsub,?_⟩
    intro x hx
    obtain ⟨y,yb,rel⟩ := (er₁ x hx).2.2
    exact ⟨y,yb,zhu_inter_bounded_iff.mp rel⟩
  exact ⟨e,(carrier e).mpr cond,eX,et,hit,lea,leb⟩

#print axioms zhu_captured_meet
end UltimateL.RouteCol
