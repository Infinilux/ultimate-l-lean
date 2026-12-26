import ColumnActualDeltaBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem actual_cutoff_countable_large {w R o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ G D B F,M.MemberSubset G R ∧ RelPositive R S G ∧ RelDegreeSpace R S D ∧ VpCutGraph Z S D B F ∧
      ∀ x d a,M.mem x G → RelDegree R S x d → Rd_entry_d d a F →
        M.CardinalLessOrEqual J a w ∧ ∃ e,RelLe (M:=M) P e x ∧ M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a := by
  obtain ⟨G,sub,pos,col⟩ := strong_columns_positive Z real ad dc empty sord pord no
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨F,B,graph⟩ := vp_relative_cut_graph Z (S:=S) (D:=D)
  refine ⟨G,D,B,F,sub,pos,space,graph,?_⟩
  intro x d a xG deg da
  obtain ⟨e,er⟩ := vp_relative_cut_enumerable Z real (sub x xG) space graph
    (fun d degree=>strong_column_degree_factor Z real (sub x xG) degree (col x xG))
  obtain ⟨le,d',a',deg',da',ef,eo⟩ := er
  have dd := (relative_degree_eq Z (sub x xG) (sub x xG) deg deg').mpr ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
  subst d'
  have eq := graph.1.1.2 _ _ _ da' da
  subst a'
  have onto : M.IsSetSurjectiveOnto J e w a := eo
  obtain ⟨g,gi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J (real.1.isOrdinal K) ef onto
  exact ⟨⟨g,gi⟩,e,le,ef,onto⟩
#print axioms actual_cutoff_countable_large
end UltimateL.RouteCol
