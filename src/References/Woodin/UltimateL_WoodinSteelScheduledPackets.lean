import UltimateL_WoodinSteelOuterSchedule
import YesMetaZFC.Tactic.Witness.Let

/-! The original bounded tower packets also admit a single ground
function table. Compose its check image with the new outer cofinal
sequence to obtain one actual internal table of old tower packets,
not an external choice made separately for each checkpoint. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate SteelGroundCheckpoint / steelGroundCheckpoint_m (w V γ p) in M using I, Z.1 :=
  ⟪∃ X Q U q, kpair_sat_l(q,X,Q) ∧ kpair_sat_l(p,q,U) ∧
    v_sat_l(γ,X) ∧ X ∈ V ∧ Q ∈ V ∧ U ∈ V ∧
    (∀ a, a ∈ Q ↔ ct_cond_sat_l(w,X,a)) ∧
    (∀ a b, entry_sat_l(a,b,U) ↔ a ∈ Q ∧ b ∈ Q ∧ ft_le_sat_l(a,b))⟫

set_option maxHeartbeats 850000 in
/-- A genuine ground set function picking the old stage carriers/orders. -/
private theorem steel_ground_checkpoint_table
    {w δ A V : M.Domain} (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (sub : M.MemberSubset A δ) :
    ∃ B f, M.IsSetFunctionFromTo I f A B ∧
      ∀ γ p, Rd_entry_d γ p f → SteelGroundCheckpoint C w V γ p := by
  obtain ⟨D,dD⟩ := ZF.exists_cartesianProduct Z I V V
  obtain ⟨B,dB⟩ := ZF.exists_cartesianProduct Z I D V
  let φ : BinarySchema 2 := { code := closedₛ steelGroundCheckpoint_m (.bound 2) (.bound 3) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨fun i => [w,V].get i,fun _ => V⟩
  have rf γ p : φ.denote ρ γ p ↔ SteelGroundCheckpoint C w V γ p :=
    steelGroundCheckpoint_sat_l C ((ρ.push γ).push p) (.bound 2) (.bound 3) (.bound 1) .newest
  obtain ⟨f,fn,read⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=A) (Y:=B) (by
    intro γ hγ
    obtain ⟨X,Q,U,xRank,xV,qV,uV,carrier,order⟩ :=
      steel_checkpoint_stays_in_ground_rank C lim rank (sub γ hγ)
    obtain ⟨q,qp⟩ := I.total X Q
    obtain ⟨p,pp⟩ := I.total q U
    exact ⟨p,(dB p).mpr ⟨q,(dD q).mpr ⟨X,xV,Q,qV,qp⟩,U,uV,pp⟩,
      (rf γ p).mpr ⟨X,Q,U,q,qp,pp,xRank,xV,qV,uV,carrier,order⟩⟩)
  exact ⟨B,f,fn,fun γ p h => (rf γ p).mp (read γ p h)⟩

/-- The single internal outer list stores the checked original rank, carrier
and order of every entry of the new height sequence. It does not rebuild
the stationary order in the collapsed model. The exact β=check γ and the
two literal pair codes allow downstream constructions to recover all fields. -/
theorem steel_schedule_has_internal_packet_table
    {E : Structure.{v}} (ZE : E.Models ZF) (e : FullMap M E)
    {w δ A V : M.Domain} (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (sub : M.MemberSubset A δ) (woodin : ∀ γ, M.mem γ A → Woodin_d I γ)
    {η : E.Domain} (heights : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) η (e.map w) (e.map A)) :
    ∃ B, ∃ tab : E.Domain,
      E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) tab (e.map w) (e.map B) ∧
      ∀ i β p, Rd_entry_d i β η → Rd_entry_d i p tab →
        ∃ γ X Q U q p₀ : M.Domain, M.mem γ A ∧ Woodin_d I γ ∧ e.map γ = β ∧ e.map p₀ = p ∧
          KPair_d M q X Q ∧ KPair_d M p₀ q U ∧ V_d I γ X ∧ M.mem X V ∧ M.mem Q V ∧ M.mem U V ∧
          Ct_carrier_d I w X Q ∧
          (∀ a b, Entry_d M a b U ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M:=M) a b) := by
  obtain ⟨B,table,tfn,records⟩ := steel_ground_checkpoint_table C lim rank sub
  have tf := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE))
    e.map e.inj e.full tfn
  obtain ⟨tab,fn,entries⟩ := ZF.exists_compositionFunction ZE (kp_pair_l (ZF.modelsKP ZE)) heights tf
  refine ⟨B,tab,fn,fun i β p hβ hp => ?_⟩
  obtain ⟨_,b,hb,bs⟩ := (entries i p).mp hp
  have bβ := heights.1.2 _ _ _ hb hβ
  subst b
  obtain ⟨γ,γA,rfl⟩ := (e.full A β).mp (heights.output_mem_of_pairMember hβ)
  obtain ⟨p₀,_,rfl⟩ := (e.full B p).mp (tf.output_mem_of_pairMember bs)
  have read := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZE.1 _ _ _).mpr bs
  obtain ⟨X,Q,U,q,qp,pp,xRank,xV,qV,uV,car,order⟩ := records γ p₀ read
  exact ⟨γ,X,Q,U,q,p₀,γA,woodin γ γA,rfl,rfl,qp,pp,xRank,xV,qV,uV,car,order⟩

#print axioms steel_schedule_has_internal_packet_table
end UltimateL.Intro.WeakCollapse
