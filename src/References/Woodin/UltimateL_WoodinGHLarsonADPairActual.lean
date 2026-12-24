import UltimateL_WoodinGHLarsonPairCodeForcing
import UltimateL_WoodinGHLarsonADActual

/-! Use a genuinely small ccc forcing in the first expansion and return
the exact old-address interpretation of the real it adds. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (C : N.Models ZFC) (Zₘ : M.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP Zₘ)

theorem gh_larson_ad_pair_actual_extension (e : FullMap N M)
    {w κ A D T W R₀ : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (hw : N.IsOmega w) (first : N.IsHartogsNumber J κ w)
    (oldPow : N.IsPowerSetOf A w)
    (pairs : N.IsCartesianProduct J D A A) (f : N.Domain)
    (bij : N.IsSetBijectionFromTo J f κ A)
    (columns : N.IsSetFunctionFromTo J T D A) (rows : Co_ad_rows_d w T)
    (size : N.CardinalLessOrEqual J κ R₀) (fibre : M.MemberSubset (e.map R₀) R) :
    ∃ (Q T' P L : N.Domain) (H : M.Domain) (O : Cond_order_d N P L P)
      (g : Generic_d N P L P (fun p => M.mem (e.map p) H)),
      let G := fun p => M.mem (e.map p) H
      let E := extension_l N Z P L P G
      let ZE := preserves_zf_l O Z g
      ∃ (i : FullMap N E) (j : FullMap E M) (x : E.Domain),
        M.MemberSubset H (e.map P) ∧ (∀ a, j.map (i.map a) = e.map a) ∧
        M.MemberSubset (j.map x) (e.map w) ∧
        (∀ a b, M.mem a (e.map A) → M.mem b (e.map A) →
          (Rd_entry_d a b (e.map W) ↔ gh_pair_col_hit_d (e.map w) (e.map D)
            (e.map A) (e.map T) (j.map x) a b)) ∧
        (∀ p, N.mem p P → (G p ↔ GhLarsonADRecovered
          (e.map Q) (e.map A) (e.map T') (j.map x) (e.map p))) ∧
        (∀ a y, Gval_d N P L P G a y → j.map y = e.map a) ∧
        (∀ τ x, Qval_d N P L P G τ x → GhLarsonFibreValue e P τ H (j.map x)) ∧
        CH_d (kp_pair_l (ZF.modelsKP ZE)) := by
  have ww := ZF.exists_inclusionInjection Z J (show N.MemberSubset w w from fun _ h => h)
  have wκ := (first.2 w (hw.isOrdinal K)).mpr ww
  have sub := first.1.transitive.memberSubset wκ
  have inf : N.IsInfiniteCardinal J w κ := ⟨first.isCardinal Z J,ZF.exists_inclusionInjection Z J sub⟩
  have pos : ∃ a, N.mem a κ := ⟨w,wκ⟩
  obtain ⟨C',chart⟩ := gh_larson_pair_chart_of_ch Z hw inf pos bij pairs
  obtain ⟨T',B,Q,P,L,fn,comp,chosen,pow,rows',O,ccc,small⟩ :=
    gh_larson_pair_code_forcing Z C hw sub inf chart columns rows (W:=W)
  obtain ⟨m,mi⟩ := small
  obtain ⟨l,li⟩ := size
  have rf := ZF.exists_compositionInjection Z J mi li
  obtain ⟨_,aκ⟩ := ZF.exists_inverseBijection Z J bij
  obtain ⟨H,g,i,j,x,HB,align,code,filter,fixed,read,ch⟩ :=
    gh_larson_ad_actual_extension C Zₘ e real ad dc hw sub first pow fn rows' O ccc ⟨m,mi⟩ rf fibre oldPow ⟨_,aκ.1⟩
  let ZE := preserves_zf_l O.order Z g
  have hw' := image_subset_iff_l j.map j.inj j.full |>.mpr code.1
  have pairs' := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) i.map i.inj i.full pairs
  let J' := kp_pair_l (ZF.modelsKP ZE)
  have col' : (extension_l N Z P L P (fun p => M.mem (e.map p) H)).IsSetFunctionFromTo J'
       (i.map T) (i.map D) (i.map A) :=
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) i.map i.inj i.full columns
  have chart' := KP.kp_bijection_image_l K (ZF.modelsKP ZE) i.map i.inj i.full chart
  have em a b G := image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) ZE.1 a b G
  have rel' a b : Rd_entry_d a b (i.map T') ↔
      ∃ p, Rd_entry_d a p (i.map C') ∧ Rd_entry_d p b (i.map T) := by
    have ft := fn0_function_l K fn
    constructor
    · intro h
      obtain ⟨a',b',ab,rfl,rfl⟩ := (image_entries_l i.map i.full ft.1.1 a b).mp h
      obtain ⟨p,ap,pb⟩ := (comp a' b').mp ab
      exact ⟨i.map p,(em a' p C').mp ap,(em p b' T).mp pb⟩
    · rintro ⟨p,ap,pb⟩
      obtain ⟨a',p',ap',rfl,rfl⟩ := (image_entries_l i.map i.full chart.1.1.1.1 a p).mp ap
      obtain ⟨b',_,rfl⟩ := (i.full A b).mp (col'.output_mem_of_pairMember pb)
      exact (em a' b' T').mp ((comp a' b').mpr ⟨p',ap',(em p' b' T).mpr pb⟩)
  have sel' a p (ap : Rd_entry_d a p (i.map C')) :
      (extension_l N Z P L P (fun p => M.mem (e.map p) H)).mem a (i.map B) ↔
      (extension_l N Z P L P (fun p => M.mem (e.map p) H)).mem p (i.map W) := by
    obtain ⟨a',p',h,rfl,rfl⟩ := (image_entries_l i.map i.full chart.1.1.1.1 a p).mp ap
    exact i.mem.trans ((chosen a' p' h).trans i.mem.symm)
  have oldHits := gh_larson_reindex_pair_read ZE pairs' chart' col' rel' sel' code
  have out := gh_larson_pair_code_in_ambient ZE Zₘ j oldHits
  exact ⟨Q,T',P,L,H,O.order,g,i,j,x,HB,align,by simpa only [align] using hw',
    by simpa only [align] using out,filter,fixed,read,ch⟩

#print axioms gh_larson_ad_pair_actual_extension
end UltimateL.Intro.RankMarker
