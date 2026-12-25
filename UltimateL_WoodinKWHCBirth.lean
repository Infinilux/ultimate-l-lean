import UltimateL_WoodinKWCollapseBirth
import UltimateL_WoodinRStarHartogs

/-! One actual generic can carry an entire hereditarily countable object,
rather than just a single real. This is proved by coding over the
fixed ground pairing indexes, then decoding in its collapse extension.
The only use of DC is inside the latter, a model of ZFC. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 680000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)
include real birth

theorem gh_kw_hc_birth {x : M.Domain} (hx : Kh_counted_d w x) :
    GhKWCollapseBirth C e Ω x := by
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have ev := (image_omega_kp_l e.map e.inj e.full W K hv).eq_l Z.1 real.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W hv
  have index := idx.image_l W Z e.map e.inj e.full hv
  rw [ev] at index
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨T,h,cov⟩ := hx
  obtain ⟨r,B,F,rf,up⟩ := kc_object_encode_l Z real.1 zw index cov
  intro a low
  obtain ⟨n,κ,D,O,hw,card,ak,klt,sp,ord,read,G,gg,k,fix,y,ky⟩ :=
    birth r ((real.2 r).mpr (fn0_function_l K rf.1)) a low
  let E := extension_l N W D O D G
  have we := preserves_zf_l ord W gg
  obtain ⟨q,qg⟩ := gg.inhabited
  obtain ⟨i,ic,fi,ii⟩ := check_map_l ord W gg qg
  have ground c : k.map (i c) = e.map c := fix c (i c)
    ((gval_check_map_l ord W gg qg i ic c (i c)).mpr rfl)
  have iw := image_omega_kp_l i ii fi W (ZF.modelsKP we) hv
  have ii' := idx.image_l W we i ii fi hv
  have yr : Fn0_d (i v) (i v) y := by
    apply (image_fn0_weak_iff_l (ZF.modelsKP we) Z.1 k.map k.inj k.full).mpr
    rw [ground,ev,ky]
    exact rf.1
  have dc : Dc_d (kp_pair_l (ZF.modelsKP we)) (i v) :=
    fun X L b hb h => ZFC.dependent_choice_l (kp_pair_l (ZF.modelsKP we))
      (preserves_zfc_l ord C gg) iw hb h
  have decoded := hc_return_of_single_root_code (D:=B) (T:=T) (F:=F) (x:=x)
    we Z k iw dc ii' yr empty
  rw [ground,ground,ground,ev,ky] at decoded
  obtain ⟨X,_,same⟩ := decoded up
  exact ⟨n,κ,D,O,hw,card,ak,klt,sp,ord,read,G,gg,k,fix,X,same⟩

#print axioms gh_kw_hc_birth
end UltimateL.Intro.RankMarker
