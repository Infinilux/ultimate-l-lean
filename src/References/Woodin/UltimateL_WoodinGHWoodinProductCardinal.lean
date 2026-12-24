import UltimateL_WoodinGHWoodinProductGeneric
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! The actual cardinal of the product Boolean algebra is [σ ↦ κσ].
The representative is one genuine internal function in the original
choiceless universe. The displayed cardinal law holds in every row,
not just on a measure-one subset. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {I U P F : M.Domain}
set_option maxHeartbeats 2400000

theorem cardinal_section (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (B : Section I F) :
    ∃ κ : Section I F, (∀ i : Index I, (hb_model_l Z (param params i)).IsCardinalOf
      (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i)))) (atRow Z params i κ) (atRow Z params i B)) ∧
      (model Z u.1 F).IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (model_zfc Z params u))))
        (germ u.1 κ) (germ u.1 B) := by
  let φ : Formula 1 2 := Formula.isCardinalOf kpair_convention_l (.bound 0) (.bound 1)
  have hc : φ.FreeClosed := Formula.isCardinalOf_freeClosed kpair_convention_l _ _ rfl rfl
  let a : Fin 1 → Section I F := fun _ => B
  obtain ⟨ψ,η,truth⟩ := witness_schema Z φ hc params a B
  have total (i : M.Domain) (ii : M.mem i I) : ∃ x, ψ.denote η i x := by
    let j : Index I := ⟨i,ii⟩
    let W := hb_model_zf_l Z (param params j)
    let J := kp_pair_l (ZF.modelsKP W)
    obtain ⟨κ,card⟩ := ZFC.cardinal_rep_l J (hb_model_zfc_l Z (param params j)) (atRow Z params j B)
    exact ⟨κ.val,(truth j κ.val).mpr ⟨κ.property,(Formula.satisfies_isCardinalOf_iff J W.1
      ((localEnv Z params j a B).push κ) (.bound 0) (.bound 1)).mpr card⟩⟩
  obtain ⟨D,g,fn,read⟩ := varying_hod_schema Z params ψ η total (fun i ii p ip x h => by
    let j : Index I := ⟨i,ii⟩
    have eq := (fn0_function_l (ZF.modelsKP Z) params).1.2 i _ _ (param_entry params j) ip
    exact eq ▸ ((truth j x).mp h).elim (fun hx _ => hx))
  let κ : Section I F := ⟨D,g,fn,fun i p x ip ix => (read i x ix).2 p ip⟩
  have row (i : Index I) := (truth i (val κ i)).mp ((read _ _ (val_entry κ i)).1)
  have card (i : Index I) := (Formula.satisfies_isCardinalOf_iff
    (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i)))) (hb_model_zf_l Z (param params i)).1
    ((localEnv Z params i a B).push (atRow Z params i κ)) (.bound 0) (.bound 1)).mp (row i).choose_spec
  let v : Fin 2 → Section I F := fun j => [κ,B].get j
  let W := ZFC.models_zf_l (model_zfc Z params u)
  refine ⟨κ,card,(Formula.satisfies_isCardinalOf_iff (kp_pair_l (ZF.modelsKP W)) W.1
    (productEnv Z u.1 v B) (.bound 0) (.bound 1)).mp ((los Z params u φ hc v B).mpr ⟨I,u.1.2.1,fun i _ => ?_⟩)⟩
  exact (Formula.satisfies_isCardinalOf_iff (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (param params i))))
    (hb_model_zf_l Z (param params i)).1 (localEnv Z params i v B) (.bound 0) (.bound 1)).mpr (card i)

#print axioms cardinal_section
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
