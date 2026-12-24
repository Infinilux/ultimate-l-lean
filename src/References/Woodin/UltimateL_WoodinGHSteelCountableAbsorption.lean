import UltimateL_CountableSealing
import YesMetaZFC.SetTheory.Stationary.CountableOldOrdinals
import YesMetaZFC.Model.Forcing.Ground.CountableDense
import YesMetaZFC.Model.Forcing.Boolean.NameQuotient
import YesMetaZFC.SetTheory.Card.PowerBound

/-! The small-forcing absorption used by Steel 5.1. The countable
stationary tower extension itself contains a ground small generic
through any chosen positive condition, and is identified with a
bounded quotient extension of that exact small generic. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
local_alias "O" => ct_order_l Z car ord
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

include C hw wd rank car ord gen in
set_option maxHeartbeats 3600000 in
/-- The actual countable tower extension is an actual small generic
through the given condition followed by a quotient whose size has a
ground ordinal bound below the larger strong limit. The isomorphism
preserves every check value from the original ground. -/
theorem steel_ct_absorb_small_below {Q T z κ p L : M.Domain}
    (OQ : Cond_order_d M Q T z) (kδ : M.mem κ δ)
    (qsmall : M.CardinalLessOrEqual I Q κ) (hp : M.mem p Q) (nz : p ≠ z)
    (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L) :
    ∃ (H : M.Domain → Prop) (h : Generic_d M Q T z H), H p ∧
      let E₀ := extension_l M Z Q T z H
      let Z₀ := preserves_zf_l OQ Z h
      ∃ j : M.Domain → E₀.Domain, Function.Injective j ∧
        (∀ a y, E₀.mem y (j a) ↔ ∃ b, M.mem b a ∧ j b = y) ∧
        (∀ a, Gval_d M Q T z H a (j a)) ∧
        ∃ (D S : E₀.Domain) (J : E₀.Domain → Prop),
          Cond_order_d E₀ D S D ∧ Generic_d E₀ D S D J ∧
          (∃ β, M.mem β L ∧ E₀.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z₀)) D (j β)) ∧
          Miso_over_d E (extension_l E₀ Z₀ D S D J)
            (Gval_d M P U P G) (fun x => Gval_d E₀ D S D J (j x)) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨e,check,full,inj⟩ := check_map_l O Z gen hb
  have ground x := (gval_check_map_l O Z gen hb e check x (e x)).mpr rfl
  obtain ⟨w₀,_,hw₀,wδ,reg,strong,_,_⟩ := wd
  have wδ : M.mem w δ := (hw₀.eq_l Z.1 hw) ▸ wδ
  have ew := image_omega_kp_l e inj full Z (ZF.modelsKP ZE) hw
  obtain ⟨Family,dense⟩ := dense_family_l Z Q T z
  obtain ⟨Power,pow⟩ := ZF.exists_powerSet Z Q
  have fsub : M.MemberSubset Family Power :=
    fun F hF => (pow F).mpr (fun q hq => (((dense F).mp hF).1 q hq).1)
  obtain ⟨ν,vδ,pv⟩ := ZF.strong_power_bound_l I Z strong kδ qsmall pow
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I fsub
  obtain ⟨l,li⟩ := pv
  obtain ⟨f,fi⟩ := ZF.exists_compositionInjection Z I hi li
  have checked := image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e inj full fi
  obtain ⟨g,gi⟩ := ct_old_ordinal_count_l C hw wδ reg.isLimitOrdinal rank vδ car ord gen e inj full ground
  obtain ⟨Y,hit,bound,small⟩ := gg_countable_dense_l K ZE e inj full OQ dense ew
    (ZFC.dc_l IE (preserves_zfc_l O C gen) ew)
    (ZF.exists_compositionInjection ZE IE checked gi) hp nz
  obtain ⟨τ,_,value⟩ := value_name_l Y
  obtain ⟨c,_,_,_,_,_,Algebra,_,_,_,gc,data,_⟩ :=
    gn_value_complete_l Z O OQ gen hb value e inj full check small bound
  obtain ⟨H,h,read,_,_,_,_,_,_,_,_,_,_,_,a,ha,j,ji,jfull,jcheck,D,quotient,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,S,_,_,_,_,OS,gS,_,_,_,_,_,_,_,iso⟩ := data.quotient_l Z gen gc
  let E₀ := extension_l M Z Q T z H
  let Z₀ := preserves_zf_l OQ Z h
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  have hpH : H p := by
    obtain ⟨n,cn,_,_⟩ := zf_check_l M Z (gen.proper b hb).1 p
    exact (read p).mpr ⟨n,cn,(qval_mem_forcing_l O Z gen (check p n cn) value).mpr hit⟩
  have allGround x : Gval_d M Q T z H x (j x) := by
    obtain ⟨t,ct,_,_⟩ := zf_check_l M Z (h.proper a ha).1 x
    exact ⟨a,t,ha,ct,jcheck x t ct⟩
  have pV : M.MemberSubset P V := fun q hq => ((car q).mp hq).1.1
  obtain ⟨enum,fe⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ inv,rev := ⟪invₛ(enum)⟫ via fe
  obtain ⟨m,mi⟩ := ZF.exists_inclusionInjection Z I pV
  have pδ := ZF.exists_compositionInjection Z I mi rev.1
  obtain ⟨Sub,powP⟩ := ZF.exists_powerSet Z P
  obtain ⟨β,bL,subβ⟩ := ZF.strong_power_bound_l I Z sl dL pδ powP
  have algSub : M.MemberSubset Algebra Sub := fun X hX =>
    (powP X).mpr (fun q hq => (((data.localFamily X).mp hX).1.1 q hq).1)
  obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection Z I algSub
  obtain ⟨l,li⟩ := subβ
  obtain ⟨f,fi⟩ := ZF.exists_compositionInjection Z I ui li
  have image := image_injection_l (hEN:=Z₀.1) (hPN:=KP.exists_pair (ZF.modelsKP Z₀)) j ji jfull fi
  have dAlg : E₀.MemberSubset D (j Algebra) := by
    intro x hx
    obtain ⟨A,hA,_,rfl,_⟩ := (quotient x).mp hx
    exact (jfull _ _).mpr ⟨A,hA,rfl⟩
  obtain ⟨v,vi⟩ := ZF.exists_inclusionInjection Z₀ I₀ dAlg
  exact ⟨H,h,hpH,j,ji,jfull,allGround,D,S,_,OS,gS,
    ⟨β,bL,ZF.exists_compositionInjection Z₀ I₀ vi image⟩,iso⟩

#print axioms steel_ct_absorb_small_below
end UltimateL.Sealing.Measure
