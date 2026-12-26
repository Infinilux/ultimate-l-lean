import UltimateL_WoodinGHNormCountableOrder
import UltimateL_WoodinGHOrdinalNameFibers
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable

/-! A *single* bounded real-quantifier test accepts exactly the codes
of countable ordinals. Individual fibres are not chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 620000

private noncomputable def ordHC : Kh_form_m 1 :=
  Kh_form_m.of_formula_l (KP.ord0_m (.newest : Term 1)) (KP.ord0_m_freeClosed _ rfl)
noncomputable def ghNormCountableOrdinalTest : Rt_form_m 3 :=
  .conj kc_valid_t (kc_hc_compile_m ordHC (0 : Fin 3) (1 : Fin 3) (fun _=>2))

 theorem gh_norm_counted_trans {w x : M.Domain} (hc : Kh_counted_d w x) {y} (yx : M.mem y x) :
    Kh_counted_d w y := by
  obtain ⟨T,h,tr,xt,rest⟩ := hc
  exact ⟨T,h,tr,tr x xt y yx,rest⟩

 theorem gh_norm_counted_injection {w x : M.Domain} (hc : Kh_counted_d w x) : M.CardinalLessOrEqual J x w := by
  obtain ⟨T,h,tr,xt,fn,inj⟩ := hc
  exact co_injection_restrict_l K (tr x xt) ⟨fn0_function_l K fn,fun a b k ak bk=>
    inj a (fn.bound_l ak).1 b (fn.bound_l bk).1 k (fn.bound_l ak).2 ak bk⟩

private theorem ord_read {w R f g z p x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ez : ∀ a, ¬M.mem a z)
    (zw : M.mem z w) (named : Kh_name_d w z f g p x) (hc : Kh_counted_d w x) :
    Rt_truth_d z R (kc_hc_compile_m ordHC (0:Fin 3) 1 (fun _=>2)) (fun i=>[f,g,p].get i) ↔ M.IsOrdinal x := by
  let vals : Fin 3 → M.Domain := fun i=>[f,g,p].get i
  have realiff r : M.mem r R ↔ Fn0_d w w r := (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have read := kc_hc_compile_truth_l Z real.1 dc ez zw realiff (fun a az=>False.elim (ez a az)) ordHC
    (0:Fin 3) 1 (fun _=>2) vals (fun _:Fin 1=>x) idx (fun _=>named)
  apply read.trans
  let φ : Formula 1 1 := KP.ord0_m .newest
  have right := kh_delta0_truth_l Z.1 z (fun a (ha:Kh_counted_d w a) b ba=>gh_norm_counted_trans ha ba)
    φ (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) (fun _:Fin 1=>x) (fun _=>hc) hc
  exact right.trans (KP.ord0_sat_l K _ _)

 theorem gh_norm_countable_ordinal_code_read {w R f g z p Ω : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ez : ∀ a, ¬M.mem a z)
    (zw : M.mem z w) (pr : M.mem p R) (hartogs : M.IsHartogsNumber J Ω w) :
    Rt_truth_d z R ghNormCountableOrdinalTest (fun i=>[f,g,p].get i) ↔
      ∃ x, M.mem x Ω ∧ GhHcLeaf (M:=M) w z f g p x := by
  have realiff r : M.mem r R ↔ Fn0_d w w r := (real.2 r).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  constructor
  · rintro ⟨valid,oo⟩
    obtain ⟨x,hc,name⟩ := kc_valid_name_l Z real.1 dc ez zw realiff idx pr valid
    have ox := (ord_read Z real idx dc ez zw name hc).mp oo
    exact ⟨x,(hartogs.2 x ox).mpr (gh_norm_counted_injection Z hc),name⟩
  · rintro ⟨x,xΩ,D,T,F,name⟩
    obtain ⟨e,cover⟩ := name.cover_kp_l K
    exact ⟨name.valid_l Z real.1 ez zw realiff idx ((realiff p).mp pr),
      (ord_read Z real idx dc ez zw ⟨D,T,F,name⟩ ⟨T,e,cover⟩).mpr (hartogs.1.mem xΩ)⟩

#print axioms gh_norm_countable_ordinal_code_read
end UltimateL.Intro.RankMarker
