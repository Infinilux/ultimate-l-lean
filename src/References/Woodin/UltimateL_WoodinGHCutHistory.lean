import YesMetaZFC.SetTheory.InnerModel.Recursion.OrdinalPrefix
import UltimateL_WoodinGHCutTop

/-! Closure under ordinal recursion with uniformly available local step
certificates. The entire history lies in the true Jensen level. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

variable (φ : S1_binary 1)
    (single : ∀ T f y z : M.Domain, φ.schema.denote (ja_env_l T) f y → φ.schema.denote (ja_env_l T) f z → y = z)
    (spread : GhClubSpreads φ S κ)

include hw wk reg tr ju single spread in
set_option maxHeartbeats 1200000 in
theorem gh_cut_history (tu : M.mem T U) (ak : M.mem a κ) :
    ∃ F D, M.mem F U ∧ M.mem D U ∧ Fn0_d a D F ∧
      ∀ i y, Rd_entry_d i y F ↔ M.mem i a ∧ Rc_value_d φ (ja_env_l T) i y := by
  obtain ⟨b,bk,B,jb,tb⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 T).mp tu
  obtain ⟨d,dk,D,jd,td,rd,ad,bd,old⟩ := gh_club_uniform Z (rc_value_s φ)
    hw wk reg tr ak bk jb (fun i ia =>
      gh_club_recursion Z φ single hw wk reg tr spread
        (reg.isCardinal.1.transitive a ak i ia) bk jb)
  have du := ja_mem_l S P₀ dk jd ju.2
  obtain ⟨G,gu,_,fn,entry⟩ := gh_club_prefix_graph Z φ
    (ja_transitive_l S P₀ tr ju.2) (plain_jensen_limit_rud Z reg.isLimitOrdinal ju)
    du td rd ad (bd T tb) (single T) (old T tb)
  exact ⟨G,D,gu,du,fn,entry⟩

include hw wk reg tr ju single spread in
theorem gh_cut_steps (tu : M.mem T U) (ak : M.mem a κ) :
    ∃ F D, M.mem F U ∧ M.mem D U ∧ Fn0_d a D F ∧
      ∀ i, M.mem i a → ∀ y, Rd_entry_d i y F →
        ∃ G, M.IsRestrictionOf J G F i ∧ φ.schema.denote (ja_env_l T) G y := by
  obtain ⟨F,D,fu,du,fn,e⟩ := gh_cut_history Z hw wk reg tr ju φ single spread tu ak
  exact ⟨F,D,fu,du,fn,rc_ord_prefix_steps_l P₀ φ (ja_env_l T) (single T) (reg.isCardinal.1.mem ak) e⟩

include hw wk reg tr in
theorem gh_cut_spreads
    (localStep : ∀ {C B X F : M.Domain}, M.TransitiveSet C → Rd_closed_d C →
      M.mem B C → M.TransitiveSet B → Rd_closed_d B → M.mem X B → M.mem F B →
        ∃ Y, Si_cert_d C φ (ja_env_l X) F Y) : GhClubSpreads φ S κ := by
  intro b bk B jb
  obtain ⟨d,dk,bd,_,D,jd,td,rd,_⟩ := gh_club_larger Z hw wk reg tr bk bk
  obtain ⟨e,ek,de,_,E,je,te,re,_⟩ := gh_club_larger Z hw wk reg tr dk dk
  have sub := ja_mono_l S P₀ ((reg.isCardinal.1.mem dk).transitive b bd) jb jd
  exact ⟨e,ek,E,je,fun X xb F fb =>
    localStep te re (ja_mem_l S P₀ de jd je) td rd (sub X xb) (sub F fb)⟩

#print axioms gh_cut_history
#print axioms gh_cut_steps
#print axioms gh_cut_spreads
end UltimateL.Intro.RankMarker
