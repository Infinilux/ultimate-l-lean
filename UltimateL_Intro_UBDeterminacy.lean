import UltimateL_Intro_TaggedAD
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRank

/-!
# Determinacy of universally Baire sets in the countable-model reduction

The complementing trees are selected for the one collapse used by the
upstream twin-tree dichotomy. No appeal to AD in any inner model.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

open YesMetaZFC.SetTheory.Internal LargeCardinal Stationary
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w R D A Y F T : M.Domain}

theorem winning_projection (reals : Baire_d I w R) (finite : Fseq_space_d I w w D)
    (b : Bool) (win : Tp_win_d Z b b w w Y F T)
    (pay : ∀ x, M.mem x R →
      ((if b then Tp_projection_d I w w Y F T x else ¬Tp_projection_d I w w Y F T x) ↔
        M.mem x A)) :
    ∃ σ, Gm_win_d I b w R D A σ := by
  obtain ⟨H,J,B,W,σ,hist,run,turn,truth,fs,win⟩ := win
  obtain rfl := C.1.eq_of_same_members H D fun s => (hist s).trans (finite s).symm
  refine ⟨σ,fn0_function_l _ fs,?_⟩
  intro x hx follow
  have xb := (run x).mpr ((reals.2 x).mp hx)
  have cg : Cg_follows_d I b w J σ x := by
    intro i hi jt
    apply follow i hi
    cases b
    · exact fun ev => (show ¬M.mem i J from jt) ((turn i).mpr ⟨hi,ev⟩)
    · exact ((turn i).mp jt).2
  have eq : M.mem x W ↔ M.mem x A := (truth x).trans
    ((and_iff_right xb).trans (pay x hx))
  have ok := win x xb cg
  cases b
  · exact (not_congr eq).mp ok
  · exact eq.mp ok

set_option maxHeartbeats 700000 in
theorem tree_determined (cnt : ∃ e : Nat → M.Domain, Function.Surjective e)
    (pc : Wd_proper_d I) (reals : Baire_d I w R) (finite : Fseq_space_d I w w D)
    (tree : TreeUB Z w A) : Det_d I w R D A := by
  obtain ⟨δ,low,wd⟩ := pc w (reals.1.isOrdinal (ZF.modelsKP Z))
  have ⟨_,_,_,_,reg,_,_,_⟩ := wd
  obtain ⟨X,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have hwX := ZF.v_ordinal_mem_l I Z rank low
  obtain ⟨P,Q,collapse,order,O⟩ := td_collapse_order_l C (δ := δ) reals.1
  obtain ⟨z,hz,zw⟩ := reals.1.1.1
  have zp := (collapse z).mpr ⟨z,zw,ds_empty_fun_l I hz⟩
  obtain ⟨enum,onto⟩ := cnt
  obtain ⟨G,gen,gz⟩ := internal_generic_l O enum onto zp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ zp))
  obtain ⟨e,hv,full,inj⟩ := check_map_l O Z gen gz
  obtain ⟨H,Y,F,T,S,_,alphabet,words,left,right,proj,cover⟩ := tree P Q O
  have total := Cr_force_cover_d.truth_l C cover O gen e
    (fun x => (gval_check_map_l O Z gen gz e hv x (e x)).mpr rfl)
  obtain ⟨_,win⟩ := td_generic_dichotomy_l C reals.1 wd rank hwX zw
    alphabet words left alphabet words right collapse order O gen gz e inj full hv
    (fun x fx => total x (fn0_of_function_l (ZF.modelsKP (preserves_zf_l O Z gen)) fx))
  rcases win with h|h
  · exact .inl (winning_projection C reals finite true h
      (fun x hx => (proj x (fn0_of_function_l _ ((reals.2 x).mp hx))).1))
  · refine .inr (winning_projection C reals finite false h ?_)
    intro x hx
    have neg := (proj x (fn0_of_function_l _ ((reals.2 x).mp hx))).2
    exact (not_congr neg).trans Classical.not_not

theorem ub_determined (cnt : ∃ e : Nat → M.Domain, Function.Surjective e)
    (pc : Wd_proper_d I) (reals : Baire_d I w R) (finite : Fseq_space_d I w w D)
    (sub : M.MemberSubset A R) (ub : UniversalBaire (M := M) w R A) :
    Det_d I w R D A :=
  tree_determined C cnt pc reals finite ((theorem32 C reals sub).mp ub)

end UltimateL.Intro.Wadge
