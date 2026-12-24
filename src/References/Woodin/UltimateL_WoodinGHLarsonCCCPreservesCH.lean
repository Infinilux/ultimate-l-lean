import UltimateL_WoodinGHLarsonCCCNiceNames
import UltimateL_WoodinGHLarsonCCCCountableCodes
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! A genuine ccc forcing of size at most the first uncountable
cardinal preserves CH in an arbitrary internal ZFC ground. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonNiceEval / ghLarsonNiceEval_m (w H F x) in M :=
  ⟪∀ i, i ∈ x ↔ i ∈ w ∧ ∃ p ∈ H, rd_entry0_sat_l(i,p,F)⟫

include Z in
private theorem larson_hartogs_into_power (C : M.Models ZFC)
    {w R κ : M.Domain} (pow : M.IsPowerSetOf R w) (first : M.IsHartogsNumber J κ w) :
    M.CardinalLessOrEqual J κ R := by
  obtain ⟨μ,cm,⟨f,ff⟩⟩ := ZFC.cardinal_rep_l J C R
  rcases KP.ordinal_trichotomy_l K cm.1 first.1 with eq|mk|km
  · subst μ
    exact ⟨f,ff.1⟩
  · obtain ⟨g,gg⟩ := (first.2 μ cm.1).mp mk
    obtain ⟨h,hh⟩ := ZF.exists_inverseBijection Z J ff
    have cant := ZF.cardinalLess_powerSet Z J pow
    exact (cant.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cant.1
      (ZF.exists_compositionInjection Z J hh.1 gg))).elim
  · obtain ⟨h,hh⟩ := ZF.exists_inclusionInjection Z J (cm.1.transitive.memberSubset km)
    exact ZF.exists_compositionInjection Z J hh ff.1

include Z in
theorem gh_larson_small_ccc_preserves_ch (C : M.Models ZFC)
    {w κ R P Q z : M.Domain}
    (O : Cond_order_d M P Q z) (ccc : Ccc_d M J w P Q z) (hw : M.IsOmega w)
    (pow : M.IsPowerSetOf R w) (first : M.IsHartogsNumber J κ w)
    (ch : M.CardinalLessOrEqual J R κ) (size : M.CardinalLessOrEqual J P κ)
    {G : M.Domain → Prop} (g : Generic_d M P Q z G) :
    CH_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) := by
  have wκ := ZF.exists_inclusionInjection Z J
    (show M.MemberSubset w w from fun _ h => h)
  have wk := (first.2 w (hw.isOrdinal K)).mpr wκ
  have kw : M.CardinalLessOrEqual J w κ :=
    ZF.exists_inclusionInjection Z J (first.1.transitive.memberSubset wk)
  have inf : M.IsInfiniteCardinal J w κ := ⟨first.isCardinal Z J,kw⟩
  obtainₛ W,ww := ⟪w × P⟫ using J
  obtain ⟨i,ii⟩ := ZF.infinite_product_l J Z hw inf kw size ww
  obtain ⟨j,jj⟩ := larson_hartogs_into_power Z C pow first
  obtainₛ U,uu := ⟪𝒫(W)⟫
  obtainₛ A,aa := ⟪a ∈ U | Formula.satisfies_cardinalLessOrEqual_iff(a,w)⟫ using J
  have aSpec a : M.mem a A ↔ M.MemberSubset a W ∧ M.CardinalLessOrEqual J a w :=
    (aa a).trans (and_congr_left' (uu a))
  obtain ⟨h,hh⟩ := gh_larson_countable_subsets_bound Z C hw inf pow ch
    (ZF.exists_compositionInjection Z J ii jj) (fun a aA => (aSpec a).mp aA)
  let E := extension_l M Z P Q z G
  let WZ : E.Models ZF := preserves_zf_l O Z g
  let WC : E.Models ZFC := preserves_zfc_l O C g
  let EL := ZF.modelsKP WZ
  let EJ := kp_pair_l EL
  obtain ⟨b,bG⟩ := g.inhabited
  obtain ⟨e,ev,ef,ei⟩ := check_map_l O Z g bG
  have val a := (gval_check_map_l O Z g bG e ev a (e a)).mpr rfl
  obtain ⟨H,memH,_⟩ := Generic_d.value_set_l Z O g e val
  let v := e w
  let A' := e A
  obtain ⟨R',pow'⟩ := ZF.exists_powerSet WZ v
  have vv : E.IsOmega v := image_omega_kp_l e ei ef Z EL hw
  have pair a b T : Rd_entry_d a b T ↔ Rd_entry_d (e a) (e b) (e T) :=
    image_entry_iff_l e ei ef (KP.exists_pair K) WZ.1 a b T
  obtainₛ (point) f,ff,read := ⟪T ∈ A' ↦ y ∈ R' | GhLarsonNiceEval(v,H,T,y)⟫ using EJ
  case value =>
    intro T _
    obtainₛ y,yy := ⟪n ∈ v | ∃ p ∈ H, rd_entry0_sat_l(n,p,T)⟫ using EJ
    exact ⟨y,(pow' y).mpr (fun n ny => ((yy n).mp ny).1),yy,
      fun y' yy' => WZ.1.eq_of_same_members y y' (fun n => (yy n).trans (yy' n).symm)⟩
  have onto : E.IsSetSurjectiveOnto EJ f A' R' := by
    intro x xR
    obtain ⟨t,_,tx⟩ := value_name_l x
    obtain ⟨T,sub,count,result⟩ := gh_larson_nice_code_of_value Z C O ccc hw ww g bG e ev tx
    have Ta := (aSpec T).mpr ⟨sub,count⟩
    have Ta' : E.mem (e T) A' := (ef A (e T)).mpr ⟨T,Ta,rfl⟩
    have eval : GhLarsonNiceEval (M:=E) v H (e T) x := by
      intro n
      constructor
      · intro nx
        have nw := (pow' x).mp xR n nx
        obtain ⟨i,iw,rfl⟩ := (ef w n).mp nw
        obtain ⟨p,pg,ip⟩ := (result i iw).mp nx
        exact ⟨nw,e p,(memH (e p)).mpr ⟨p,pg,rfl⟩,(pair i p T).mp ip⟩
      · rintro ⟨nw,p,pg,np⟩
        obtain ⟨i,iw,rfl⟩ := (ef w n).mp nw
        obtain ⟨q,qg,rfl⟩ := (memH p).mp pg
        exact (result i iw).mpr ⟨q,qg,(pair i q T).mpr np⟩
    exact ⟨e T,Ta',(read (e T) x).mpr ⟨Ta',eval⟩⟩
  obtain ⟨q,qq⟩ := ZFC.surjection_bound_l EJ WC ff onto
  have code := image_injection_l (hEN:=WZ.1) (hPN:=KP.exists_pair EL) e ei ef hh
  have bound := ZF.exists_compositionInjection WZ EJ qq code
  have kord := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z g) first.1
  apply ZFC.continuum_bound_l EJ WC vv pow' kord ?_ bound
  intro α ak
  obtain ⟨a,aa,rfl⟩ := (ef κ α).mp ak
  obtain ⟨m,mm⟩ := (first.2 a (first.1.mem aa)).mp aa
  exact ⟨e m,image_injection_l (hEN:=WZ.1) (hPN:=KP.exists_pair EL) e ei ef mm⟩

#print axioms gh_larson_small_ccc_preserves_ch
end UltimateL.Intro.RankMarker
