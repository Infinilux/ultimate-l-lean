import UltimateL_WoodinIssue30Virtual
/-!
# Issue 30: on a genuine marked chart the collapse reading is exact

This direction only requires ZF. No choice in the original readout
model or in its pointed extension. A proposed digit is tested below
its own enabling condition against the lifted original chart.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_option maxHeartbeats 1200000 in
theorem issue30_virtual_actual_countable
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {w L S h ξ z : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo I h w w)
    (hit : Issue30AtRank Z w S h ξ z) :
    ∀ r, Issue30Virtual Z w S h ξ r ↔ r = z := by
  have ox : M.IsOrdinal ξ := by
    obtain ⟨_,_,_,_,_,index,_⟩ := hit
    exact index.1
  refine issue30_virtual_iff_of_digits Z hw ox (issue30_rank_real Z hit) ?_
  intro δ P R _ seq O _ d i
  obtain ⟨v,onto⟩ := count
  have run (G : M.Domain → Prop) (g : Generic_d M P R P G) :
      let W := extension_l M Z P R P G
      let ZW := preserves_zf_l O Z g
      ∃ e : M.Domain → W.Domain, (∀ x, Gval_d M P R P G x (e x)) ∧
        (Issue30Digit ZW (e w) (e S) (e h) (e ξ) (e d) (e i) ↔ Entry_d M d i z) := by
    intro W ZW
    obtain ⟨p,gp⟩ := g.inhabited
    obtain ⟨e,checks,ef,ei⟩ := check_map_l O Z g gp
    let l : FullMap M W := ⟨e,ei,ef⟩
    have eg a := (gval_check_map_l O Z g gp e checks a (e a)).mpr rfl
    have ew := image_omega_kp_l e ei ef Z (ZF.modelsKP ZW) hw
    have es := image_fseq_l Z ZW e ei ef hw ew space
    have eh := image_function_l (hEN:=ZW.1) (hPN:=KP.exists_pair (ZF.modelsKP ZW)) e ei ef fh
    have known := issue30_rank_image Z ZW l fh.1 hit
    have exactDigit := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZW.1 d i z
    refine ⟨e,eg,?_,?_⟩
    · rintro ⟨y,hy,bit⟩
      obtain rfl := issue30_rank_unique ZW ew es eh (issue30_fence_image Z ZW l safe) hy known
      exact exactDigit.mpr bit
    · intro bit
      exact ⟨_,known,exactDigit.mp bit⟩
  constructor
  · intro can
    obtain ⟨r,rp,atR⟩ := issue30_digit_witness Z O can
    obtain ⟨G,g,gr⟩ := internal_generic_l O v onto rp
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ rp))
    obtain ⟨e,eg,law⟩ := run G g
    exact law.mp (atR _ g gr e eg)
  · intro bit
    obtainₛ b, empty := ⟪∅[M]⟫
    have bw := num_mem_l Z.1 hw (show Num_d 0 b from empty)
    have bp := (seq b).mpr ⟨b,bw,ds_empty_fun_l I empty⟩
    obtain ⟨G,g,_⟩ := internal_generic_l O v onto bp
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ bp))
    obtain ⟨e,eg,law⟩ := run G g
    exact issue30_digit_possible Z O g e eg (law.mpr bit)

set_predicate Issue30GenuineSource / issue30GenuineSource_m (a:6) bound in M using Z, I, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ Fseq_space_d(a[0] ,a[0] ,a[1] ) ∧
    Issue30Fence(a[0] ,a[2] ,a[1] ) ∧
    Formula.satisfies_isFunctionFromTo_iff(a[3] ,a[0] ,a[0] ) ∧
    Issue30AtRank(a[0] ,a[2] ,a[3] ,a[4] ,a[5] )⟫

set_predicate Issue30VirtualRead / issue30VirtualRead_m (a:6) bound in M using Z, Z.1 :=
  ⟪∀ r, Issue30Virtual(a[0] ,a[2] ,a[3] ,a[4] ,r) ↔
    Formula.satisfies_extensionalEq_iff_eq(r,a[5] )⟫

theorem issue30_virtual_actual
    {w L S h ξ z : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo I h w w)
    (hit : Issue30AtRank Z w S h ξ z) :
    ∀ r, Issue30Virtual Z w S h ξ r ↔ r = z := by
  let a : Env M 6 := ⟨fun i => [w,L,S,h,ξ,z].get i,fun _ => w⟩
  have start := (issue30GenuineSource_sat_l Z a).mpr ⟨hw,space,safe,fh,hit⟩
  change Issue30VirtualRead Z a.bound
  apply (issue30VirtualRead_sat_l Z a).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF)
    issue30GenuineSource_m issue30VirtualRead_m
    issue30GenuineSource_m_freeClosed issue30VirtualRead_m_freeClosed _ Z a start
  intro N ZN e onto r prem
  obtain ⟨hw',space',safe',fh',hit'⟩ := (issue30GenuineSource_sat_l ZN r).mp prem
  exact (issue30VirtualRead_sat_l ZN r).mpr
    (issue30_virtual_actual_countable ZN ⟨e,onto⟩ hw' space' safe' fh' hit')

#print axioms issue30_virtual_actual
end UltimateL.Intro.WeakCollapse
