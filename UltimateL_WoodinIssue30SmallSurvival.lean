import UltimateL_WoodinIssue30AbsorbSmall
/-!
# Arbitrary small presentations preserve the needed tail of Woodins

Apply small_woodin on the low-rank cone, then bring back Woodinness
through the actual isomorphism. A small carrier by cardinality is not
silently treated as a set of small rank.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g
variable {μ δ : M.Domain}
  (O : Cond_order_d M X T X) (gen : Generic_d M X T X g)
   (j : FullMap M L) (own : ∀ x, Gval_d M X T X g x (j.map x))
local_alias "W₀" => preserves_zf_l O Z gen
local_alias "D₀" => preserves_zfc_l O C gen
local_alias "J" => kp_pair_l (ZF.modelsKP W₀)

include own in
set_option maxHeartbeats 2000000 in
theorem survives (hw : M.IsOmega w) (hd : Woodin_d I δ) (md : M.mem μ δ)
    (size : M.CardinalLessOrEqual I X μ) : Woodin_d J (j.map δ) := by
  obtain ⟨Y,U,v,h,sub,rel,ord,gh,hv,_,iso⟩ := normalized C O gen size
  let E := extension_l M Z Y U Y h
  let ze := preserves_zf_l ord Z gh
  obtain ⟨i,check,full,inj⟩ := check_map_l ord Z gh hv
  have src := hd
  obtain ⟨_,V,_,_,reg,_,rank,_⟩ := src
  have yV := v_subset_mem_l I rank (ZF.v_ordinal_mem_l I Z rank md) sub
  have uV := v_relation_mem_l I rank reg.isLimitOrdinal yV (F:=U) (fun r hr => by
    obtain ⟨a,b,ha,hb,q⟩ := rel r hr
    exact ⟨a,ha,b,hb,q⟩)
  have wd := small_woodin C hw hd rank yV uV yV ord gh hv i inj full check
  obtain ⟨φ,onto,over⟩ := full_iso iso
  have eq : φ.map (i δ) = j.map δ :=
    ((over δ _).mp ((gval_check_map_l ord Z gh hv i check δ _).mpr rfl)).unique_l O Z gen (own δ)
  let ρ : Env E 1 := ⟨fun _ => i δ,fun _ => i δ⟩
  rw [←eq]
  exact (woodin_sat_l J W₀.1 (image_env_l φ.map ρ) .newest).mp
    ((formula_image_l φ.map onto (fun _ _ => φ.mem.symm) _ ρ).mp
      ((woodin_sat_l (kp_pair_l (ZF.modelsKP ze)) ze.1 ρ .newest).mpr wd))

include own in
theorem survives_limit (hw : M.IsOmega w) (ord : M.IsOrdinal Ω) (cof : Unbounded C Ω)
    (mo : M.mem μ Ω) (size : M.CardinalLessOrEqual I X μ) :
    Unbounded D₀ (j.map Ω) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (j.full Ω a).mp ha
  obtain ⟨v,hv,mv,bv⟩ := late Z ord mo hb
  obtain ⟨d,do',vd,wd⟩ := cof v hv
  have less {u} (hu : M.mem u Ω) (sub : M.MemberSubset u v) : M.mem u d := by
    rcases ord.compare_eq_l Z.1 hu hv with eq|lt|gt
    · exact eq.symm ▸ vd
    · exact (ord.mem do').transitive _ vd _ lt
    · exact (KP.mem_irrefl_d k v (sub v gt)).elim
  exact ⟨j.map d,j.mem.mpr do',j.mem.mpr (less hb bv),survives C O gen j own hw wd (less mo mv) size⟩

include C in
theorem next_prefix (lim : M.IsLimitOrdinal Ω) (ko : M.mem κ Ω) :
    ∃ α, M.mem α Ω ∧ M.SuccessorOf α κ := by
  obtain ⟨α,oα,s⟩ := KP.ordinal_successor_l k (lim.1.mem ko)
  obtain ⟨d,hd,kd⟩ := lim.2.2 κ ko
  refine ⟨α,?_,s⟩
  rcases KP.ordinal_trichotomy_l k oα (lim.1.mem hd) with rfl|lt|gt
  · exact hd
  · exact lim.1.transitive _ hd _ lt
  · rcases (s d).mp gt with h|h
    · exact (KP.mem_irrefl_d k d ((lim.1.mem hd).transitive _ kd _ h)).elim
    · exact (KP.mem_irrefl_d k κ (Z.1.eq_of_same_members d κ h ▸ kd)).elim

include own in
theorem absorb_at_limit (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω)
    (cof : Unbounded C Ω) (mo : M.mem μ Ω) (size : M.CardinalLessOrEqual I X μ)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) (high : Levy Z w Ω K Q S) :
    ∃ H G, Generic_d M Q S Q H ∧ Generic_d L (j.map Q) (j.map S) (j.map Q) G ∧
      Matched C D₀ (unitMap M) j w Ω Q S H G := by
  obtain ⟨κ,ko,mk,v,_,hv,above,reg,_⟩ := cof μ mo
  have card : M.IsUncountableCardinal I w κ :=
    ⟨reg.isCardinal,hv.eq_l Z.1 hw ▸ above⟩
  obtain ⟨α,ao,s⟩ := next_prefix C lim ko
  obtain ⟨F,fn,inj⟩ := size
  exact absorb_small C O gen j own hw card lim.1 ao s high
    ⟨F,fn.mono_target_l I ((lim.1.mem ko).transitive μ mk),inj⟩
    (cofinal_of_woodins C cof) count

#print axioms survives
#print axioms survives_limit
#print axioms absorb_at_limit
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
