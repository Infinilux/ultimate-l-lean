import UltimateL_WoodinGHPoolOrder
import UltimateL_WoodinGHFamilyDomain
import UltimateL_SteelForcingLift

/-! Reindex the OD witness letters of a Steel attempt tree by ordinals.
The graph of the reindexing, not just its existence, is OD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate Gh72InverseValue / gh72InverseValue_m (F a U) in M :=
  ⟪rd_entry0_sat_l(U,a,F)⟫

include Z in
private theorem inverse_ordinal_value_od {w D β F U a : M.Domain} (hw : M.IsOmega w)
    (oa : M.IsOrdinal a) (ofn : Od_d F) (inj : M.IsSetInjectionFromTo J F D β)
    (ua : Rd_entry_d U a F) : Od_d U := by
  let φ : UnarySchema 2 := ⟨closedₛ gh72InverseValue_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [F,a].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ
    (Fin.cases ofn (Fin.cases (od_ordinal_l Z oa) (fun i => i.elim0)))
  intro V
  have read : φ.denote ρ V ↔ Rd_entry_d V a F := by
    simp only [φ,schema_eval,gh72InverseValue_sat_l Z.1]
    rfl
  exact read.trans ⟨fun va => inj.2 V U a va ua,fun e => e.symm ▸ ua⟩

include Z in
theorem gh_numbered_members_od {w θ D : M.Domain} (hw : M.IsOmega w)
    (ot : M.IsOrdinal θ) (num : GhNumbered Z θ D) :
    ∀ U, M.mem U D → Od_d U := by
  obtain ⟨_,β,bt,F,ofn,bij⟩ := num
  intro U ud
  obtain ⟨a,ab,ua⟩ := bij.1.1.2.2 U ud
  exact inverse_ordinal_value_od Z hw ((ot.mem bt).mem ab) ofn bij.1 ua

include Z in
theorem gh_ordinal_number_od {w D : M.Domain} (hw : M.IsOmega w)
    (od : Od_d D) (each : ∀ x, M.mem x D → Od_d x) :
    ∃ β F, M.IsOrdinal β ∧ Od_d F ∧ M.IsSetInjectionFromTo J F D β := by
  obtain ⟨T,ot,order⟩ := gh_pool_order Z hw od each
  obtain ⟨β,type,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have bo := type.isOrdinal Z J order
  obtain ⟨F,col,ran⟩ := type
  have ff : M.IsSetFunctionFromTo J F D β :=
    ⟨col.1,col.2.1,fun i hi => ((col.2.1 i).mp hi).imp
      fun x ix => ⟨(ran x).mpr ⟨i,ix⟩,ix⟩⟩
  refine ⟨β,F,bo,?_,ff,col.isSetInjective Z J order⟩
  let φ : UnarySchema 2 := ⟨closedₛ ghPoolNumber_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [D,T].get i,fun _ => D⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases od (Fin.cases ot (fun i => i.elim0)))
  intro H
  have sat : φ.denote ρ H ↔ GhPoolNumber Z D T H := by
    simp only [schema_eval,φ,ghPoolNumber_sat_l Z Z.1]
    rfl
  refine sat.trans ⟨fun h => ?_,fun e => e.symm ▸ col⟩
  apply Structure.IsWellOrderCollapseFunction.eq_of_collapseValue_unique Z J order h col
  intro i hi a b ia ib
  obtain ⟨_,_,unique⟩ := ZF.wellOrderCollapseValue_existsUnique Z J order i hi
  exact (unique _ ia).trans (unique _ ib).symm

include Z in
theorem gh_cartesian_od {w A B C : M.Domain} (hw : M.IsOmega w) (oa : Od_d A) (ob : Od_d B)
    (pair : M.IsCartesianProduct J C A B) : Od_d C :=
  (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_of_od_l Z w oa) (ob_of_od_l Z w ob) pair)

include Z in
theorem gh_cartesian_members_od {w A B C : M.Domain} (hw : M.IsOmega w)
    (oa : ∀ x, M.mem x A → Od_d x) (ob : ∀ x, M.mem x B → Od_d x)
    (pair : M.IsCartesianProduct J C A B) : ∀ x, M.mem x C → Od_d x := by
  intro x xc
  obtain ⟨a,ha,b,hb,h⟩ := (pair x).mp xc
  exact (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_pair_l Z w (ob_of_od_l Z w (oa a ha)) (ob_of_od_l Z w (ob b hb)) h)

private set_predicate Gh72LetterMap / gh72LetterMap_m (C Y F L) in M using J, Z.1 :=
  ⟪Formula.satisfies_isRelation_iff(L) ∧
    ∀ p q, rd_entry0_sat_l(p,q,L) ↔ p ∈ C ∧ q ∈ Y ∧
      ∃ a b c, kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,a,c) ∧ rd_entry0_sat_l(b,c,F)⟫

include Z in
private theorem gh72_letter_map_od {w DP C β Y F L : M.Domain}
    (hw : M.IsOmega w) (oc : Od_d C) (oy : Od_d Y) (ofn : Od_d F)
    (map : CoordInj Z w DP β C Y F L) : Od_d L := by
  let φ : UnarySchema 3 := ⟨closedₛ gh72LetterMap_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [C,Y,F].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ
    (Fin.cases oc (Fin.cases oy (Fin.cases ofn (fun i => i.elim0))))
  intro P
  have sat : φ.denote ρ P ↔ Gh72LetterMap Z C Y F P := by
    simp only [φ,schema_eval,gh72LetterMap_sat_l Z]
    rfl
  exact sat.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 map.inj.1.1.1
    (fun p q => (h.2 p q).trans (map.graph p q).symm),
    fun h => h.symm ▸ ⟨map.inj.1.1.1,map.graph⟩⟩

private set_predicate Gh72ImageTree / gh72ImageTree_m (L T H U) in M using J :=
  ⟪∀ s, s ∈ U ↔ s ∈ H ∧ ∃ t ∈ T, Fseq_recode_d(L,t,s)⟫

include Z in
private theorem gh72_image_tree_od {w L T H U : M.Domain}
    (hw : M.IsOmega w) (ol : Od_d L) (ot : Od_d T) (oh : Od_d H)
    (read : ∀ s, M.mem s U ↔ M.mem s H ∧ ∃ t, M.mem t T ∧ Fseq_recode_d J L t s) :
    Od_d U := by
  let φ : UnarySchema 3 := ⟨closedₛ gh72ImageTree_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [L,T,H].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ
    (Fin.cases ol (Fin.cases ot (Fin.cases oh (fun i => i.elim0))))
  intro A
  have sat : φ.denote ρ A ↔ Gh72ImageTree Z L T H A := by
    simp only [φ,schema_eval,gh72ImageTree_sat_l Z]
    rfl
  exact sat.trans ⟨fun h => Z.1.eq_of_same_members A U (fun s => (h s).trans (read s).symm),
    fun h => h.symm ▸ read⟩

include Z in
/-- An OD tree on ω times an OD set of OD letters has an OD ordinal tree
with exactly the same projection in the original model. -/
theorem gh_ordinal_od_tree_recode {w DP C H T : M.Domain} (hw : M.IsOmega w)
    (odp : Od_d DP) (each : ∀ a, M.mem a DP → Od_d a)
    (pair : M.IsCartesianProduct J C w DP) (words : Fseq_space_d J w C H)
    (ot : Od_d T) (tr : Tree_d H T) :
    ∃ β Y F U, M.IsOrdinal β ∧ M.IsCartesianProduct J Y w β ∧ Fseq_space_d J w Y F ∧
      Od_d U ∧ Tree_d F U ∧ ∀ x, Tp_projection_d J w w Y F U x ↔ Tp_projection_d J w w C H T x := by
  obtain ⟨β,i,ob,oi,inj⟩ := gh_ordinal_number_od Z hw odp each
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  obtain ⟨Y,py⟩ := ZF.exists_cartesianProduct Z J w β
  have oy := gh_cartesian_od Z hw ow (od_ordinal_l Z ob) py
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨L,map⟩ := exists_coord_inj Z pair py inj
  have ol := gh72_letter_map_od Z hw (gh_cartesian_od Z hw ow odp pair) oy oi map
  obtain ⟨U,tree,read,proj⟩ := recode_tree_of_inj Z hw map words fs tr
  exact ⟨β,Y,F,U,ob,py,fs,gh72_image_tree_od Z hw ol ot (gh_words_od Z hw oy fs) read,tree,proj⟩

#print axioms gh_numbered_members_od
#print axioms gh_ordinal_od_tree_recode
end UltimateL.Intro.RankMarker
