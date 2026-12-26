import UltimateL_WoodinGHWoodinNamePairMarked
import UltimateL_WoodinGHWoodinBooleanTest
import UltimateL_WoodinGHWoodinFibreChart
import UltimateL_WoodinGHWoodinLocalParameters
import UltimateL_WoodinGHLowDefinition

/-! # Woodin 1.57: one original HOD code for an arbitrary name

For every name of the actual full-real Vopěnka algebra, first select
one Boolean value and one ground representative. It decides evaluation
of that name by G_x followed by reading at y, for all exterior reals
x,y at once. The values are the real grounded forcing-name values, not
a chosen family of conditional codes or merely the values of checks. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem gh_woodin_full_name_code {w R S p f g : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w S) (idx : Kc_index_d J w f g)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {τ : (hb_model_l Z p).Domain} (name : Name_d (hb_model_l Z p) B τ) :
    ∃ c, Hb_d p c ∧ GhWideCode Z w S c ∧ ∀ x y t,
      Fn0_d w w x → Fn0_d w w y → GhCodePair w f g x y t → ∀ G u,
      GhWideFilter Z w S B.val L.val x G → GhLarsonFibreValue (rowMap Z p) B τ G u →
        (GhWideCodeRead Z w S c t ↔ GhWideCodeRead Z w S u y) := by
  let N := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  have ords a (oa : M.IsOrdinal a) : ∃ b, e.map b=a := ⟨⟨a,ha_ordinal_l Z false p oa⟩,rfl⟩
  have rp := ob_of_od_l Z p (gh_baire_od Z real)
  have hs := gh_wide_fseq_hod Z real.1 space p
  obtain ⟨ba,cf,points⟩ := gh_wide_fibre_sound Z real.1 space hs rp
    (B:=B) (O:=O) (z:=z) (L:=L) (C:=C) chart
  have ord := cond_order_l N V.1 (KP.exists_pair (ZF.modelsKP V)) ba.toBoolean_d
  obtain ⟨D,td,supp⟩ := name
  obtain ⟨W,wo⟩ := ZF.exists_omega V
  have wEq := (image_omega_kp_l e.map e.inj e.full V K wo).eq_l Z.1 real.1
  let A : N.Domain := ⟨S,hs⟩
  let a : N.Domain := ⟨f,(pair_parameters_hod Z real.1 idx p).1⟩
  let b : N.Domain := ⟨g,(pair_parameters_hod Z real.1 idx p).2⟩
  let args : Fin 9 → N.Domain := fun i => [W,A,B,L,C,a,b,D,τ].get i
  obtain ⟨q,qB,bv⟩ := marked_boolean_value V ba ghWoodinNamePointFormula gh_woodin_name_point_closed args
  obtain ⟨_,c,_,_,hc,valid,_,law⟩ := gh_wide_label_read Z chart.1 chart.2.1 qB
  refine ⟨c,hc,valid,?_⟩
  intro x y t fx fy pair G v fG vv
  obtain ⟨F,ft⟩ := gh_woodin_local_point_filter Z w S B.val L.val t
  have tr := (real.2 t).mpr (fn0_function_l K pair.1)
  have eq : (fun u : N.Domain => N.mem u B ∧ GhWideAt Z w S L.val u.val t) =
      (fun u : N.Domain => M.mem (e.map u) F) := funext fun u => propext (ft u.val).symm
  have gen := eq ▸ points t tr
  have sub : M.MemberSubset F (e.map B) := fun u h => ((ft u).mp h).1
  have decide : M.mem (e.map q) F ↔ GhWideCodeRead Z w S c t :=
    (ft q.val).trans ((and_iff_right qB).trans (law t))
  have dec := gh_prefix_decode_points Z real.1 space (fn0_of_function_l K cf) pair.1 (fun s q sq => by
    obtain ⟨_,qb,rs⟩ := (chart.2.2.2.2.2.2 s q).mp sq
    exact (ft q).trans ((and_iff_right qb).trans (rs t tr)))
  obtain ⟨R',X,H,er,ev⟩ := nv_eval_exists_l Z G (e.map D)
  obtain ⟨v',_,ev'⟩ := ev.function.2.1 (e.map τ) (e.mem.mpr td)
  have v'v : Nv_value_d G (e.map D) (e.map τ) v' := ⟨e.mem.mpr td,R',X,H,er,ev,ev'⟩
  obtain ⟨_,_,one⟩ := gh_larson_fibre_values_exist Z V e G (show Name_d N B τ from ⟨D,td,supp⟩)
  have same := (one v' ⟨D,td,supp,v'v⟩).trans (one v vv).symm
  have native : Nv_value_d G (e.map D) (e.map τ) v := same ▸ v'v
  have rw' := @gh_name_pair_marked M N Z V e ords W A B O z L C a b D τ wo supp td
  rw [wEq] at rw'
  exact decide.symm.trans ((bv _ gen).trans (rw' idx fx fy pair ord sub gen dec fG native))

#print axioms gh_woodin_full_name_code
end UltimateL.Intro.RankMarker
