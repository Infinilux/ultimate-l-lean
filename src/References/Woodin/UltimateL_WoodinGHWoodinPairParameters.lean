import UltimateL_WoodinGHWoodinProductFrame
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage

/-! The two decoding reals for the canonical natural ordinal-pair
function do not need to be supplied as extra HOD parameters. They are
the same pair in every full relative HOD and are rigid in the product. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Pmax Descriptive FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2100000

private theorem index_incl {w f g a b : M.Domain}
    (v : Kc_index_d J w f g) (u : Kc_index_d J w a b) :
    (∀ i j, Rd_entry_d i j f → Rd_entry_d i j a) ∧
    (∀ i j, Rd_entry_d i j g → Rd_entry_d i j b) := by
  constructor
  · intro i j ij
    obtain ⟨k,_,ik⟩ := v.snd.2.1 i (v.fst.bound_l ij).1
    exact ((u.read i j k).mpr ((v.read i j k).mp ⟨ij,ik⟩)).1
  · intro i k ik
    obtain ⟨j,_,ij⟩ := v.fst.2.1 i (v.snd.bound_l ik).1
    exact ((u.read i j k).mpr ((v.read i j k).mp ⟨ij,ik⟩)).2

theorem pair_parameters_unique {w f g a b : M.Domain}
    (v : Kc_index_d J w f g) (u : Kc_index_d J w a b) : f=a ∧ g=b := by
  have lr := index_incl Z v u
  have rl := index_incl Z u v
  exact ⟨(fn0_function_l K v.fst).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K u.fst).1.1
    (fun i j => ⟨lr.1 i j,rl.1 i j⟩),
    (fn0_function_l K v.snd).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K u.snd).1.1
    (fun i j => ⟨lr.2 i j,rl.2 i j⟩)⟩

theorem pair_parameters_hod {w f g : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (p : M.Domain) :
    Hb_d p f ∧ Hb_d p g := by
  let N := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  obtain ⟨v,vo⟩ := ZF.exists_omega V
  have eq := (image_omega_kp_l e.map e.inj e.full V K vo).eq_l Z.1 hw
  obtain ⟨a,b,ab⟩ := kc_index_exists_l V vo
  have idx' : Kc_index_d J w (e.map a) (e.map b) := eq ▸ (ab.image_l V Z e.map e.inj e.full vo)
  have same := pair_parameters_unique Z idx' idx
  exact ⟨same.1 ▸ a.property,same.2 ▸ b.property⟩

theorem pair_parameter_sections {I U F P w f g : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U) (idx : Kc_index_d J w f g) :
    let e := fullMap Z hw dc params u cc
    ∃ a b : Section I F, (∀ i : Index I, val a i=f) ∧ (∀ i : Index I, val b i=g) ∧
      e.map (germ u.1 a)=f ∧ e.map (germ u.1 b)=g := by
  obtain ⟨a,ar⟩ := constant_section (F:=F) Z f (fun _ p _ => (pair_parameters_hod Z hw idx p).1)
  obtain ⟨b,br⟩ := constant_section (F:=F) Z g (fun _ p _ => (pair_parameters_hod Z hw idx p).2)
  exact ⟨a,b,ar,br,(constant_real Z hw dc params u cc idx.fst
    ((constant_value_iff Z hw dc params u cc).mpr ⟨a,ar,rfl⟩)).symm,
    (constant_real Z hw dc params u cc idx.snd ((constant_value_iff Z hw dc params u cc).mpr ⟨b,br,rfl⟩)).symm⟩

#print axioms pair_parameters_hod
#print axioms pair_parameter_sections
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
