import UltimateL_LevyInitialSegments
import UltimateL_MatchRealFragments
import YesMetaZFC.SetTheory.Stationary.CountableStageCollapse

/-! # Actual small tail generics inside the given countable tower

Every ground table for a bounded tail over a visible bounded collapse
has a code in the power set of the product of the two small posets.
That checked code set is internally countable in the actual tower
extension, so this argument produces an internal filter object,
not just an externally chosen generic. The result meets every dense set
of the old collapse extension. It does not claim that the chosen tail
absorbs a prescribed tower real or realizes the remaining comparison.
-/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable (c : Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
variable (a : CountablePresentation c.C w.order w.generic)

/-- A visible old bounded stage admits a tail-generic filter in the same
tower extension for any bounded ground tail poset, through any specified
condition of that poset. No external well-foundedness is required. -/
theorem tower_bounded_tail_generic
    (s : InitialGeneric c.C c.w c.δ) (smallQ : c.M.mem s.carrier w.V)
    {H : E.Domain} (hit : ∀ x, E.mem x H ↔ ∃ p, s.filter p ∧ a.e.map p = x)
    {B T b : c.M.Domain} (smallB : c.M.mem B w.V)
    (tail : Cond_order_d c.M B T B) (hb : c.M.mem b B) :
    let D := extension_l c.M Z s.carrier s.order s.carrier s.filter
    ∃ j : FullMap c.M D, (∀ x, Gval_d c.M s.carrier s.order s.carrier s.filter x (j.map x)) ∧
      ∃ K, E.MemberSubset K (a.e.map B) ∧ E.mem (a.e.map b) K ∧
        Generic_d D (j.map B) (j.map T) (j.map B)
          (Em_generic_d j.map (fun p => E.mem (a.e.map p) K)) := by
  let hZF := Z
  let lo := Levy.poset Z s.levy
  let CE := preserves_zfc_l O c.C w.generic
  have ext := Z.1
  obtain ⟨j,jg⟩ := check_map Z lo s.generic
  let Q := s.carrier
  obtainₛ D₀, prod := ⟪B × Q⟫ using I
  obtainₛ N, pow := ⟪𝒫(D₀)⟫
  have wd := c.woodin
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
  have lim := reg.isLimitOrdinal
  have Nsmall := v_power_mem_l I w.rank lim
    (ZF.v_product_mem_l I Z w.rank lim smallB smallQ prod) pow
  obtain ⟨β,W,bδ,rW,NW⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 N).mp Nsmall
  have tr := v_transitive_l I rW
  obtainₛ f, fi := ⟪N ↪ W⟫ using I via (tr N NW)
  let J := kp_pair_l (ZF.modelsKP ZE)
  have fE := image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE))
    a.e.map a.e.inj a.e.full fi
  obtain ⟨jW,boundW⟩ := tower_bounded_rank_countable c w a bδ rW
  have boundN := ZF.exists_compositionInjection ZE J fE boundW
  have ChOmega := image_omega_kp_l a.e.map a.e.inj a.e.full Z (ZF.modelsKP ZE) c.omega
  obtain ⟨R,br⟩ := baire_exists_l I Z c.omega
  have TpOmega := (countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a br).1
  have same := TpOmega.eq_l ZE.1 ChOmega
  have countN : E.CardinalLessOrEqual J (a.e.map N) (a.e.map c.w) := same ▸ boundN
  obtain ⟨K,sub,hK,gK⟩ := ct_countable_tables_generic_l Z ZE lo tail prod pow s.generic
    j.map j.inj j.full jg a.e.map a.e.inj a.e.full hit ChOmega
    (ZFDC.dc_l (ZFC.models_zfdc_l CE) ChOmega) countN hb
  exact ⟨j,jg,K,sub,hK,gK⟩

#print axioms tower_bounded_tail_generic

end UltimateL.Sealing.Levy
