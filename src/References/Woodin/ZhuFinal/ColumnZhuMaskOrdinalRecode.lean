import ColumnZhuRankMaskImage
import UltimateL_SteelRecodedComplement
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem zhu_mask_cardinal_upper {a b:M.Domain}(oa:M.IsOrdinal a)(ob:M.IsOrdinal b):
    ∃κ,M.IsCardinal J κ∧M.mem a κ∧M.mem b κ:=by
  rcases KP.ordinal_trichotomy_l K oa ob with eq|ab|ba
  · subst b
    obtain ⟨κ,ck,aκ⟩:=ZF.exists_cardinalAbove Z J oa
    exact ⟨κ,ck,aκ,aκ⟩
  · obtain ⟨κ,ck,bκ⟩:=ZF.exists_cardinalAbove Z J ob
    exact ⟨κ,ck,ck.1.transitive b bκ a ab,bκ⟩
  · obtain ⟨κ,ck,aκ⟩:=ZF.exists_cardinalAbove Z J oa
    exact ⟨κ,ck,aκ,ck.1.transitive a aκ b ba⟩

include Z in
/-- A finite product of the old ordinal witness alphabet and the
bounded arithmetic rank track is wellorderable. Recode the complete
tree preserving the REAL first coordinate in every full extension. -/
theorem zhu_mask_ordinal_recode {w Λ P Q β A Y drop hmap dmap W U:M.Domain}
    (frame:ZhuRankTrackFrame Z w Λ P Q β A Y drop hmap dmap)
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)(ob:M.IsOrdinal β)
    (ws:Fseq_space_d J w Y W)(tree:Tree_d W U):
    ∃κ f Q' F' V g,M.IsOrdinal κ∧M.IsCartesianProduct J Q' w κ∧Fseq_space_d J w Q' F'∧
      Tree_d F' V∧CoordInj Z w A κ Y Q' f g∧
      (∀r,M.mem r V↔M.mem r F'∧∃s,M.mem s U∧Fseq_recode_d J g s r)∧
      ∀x,Tp_projection_d J w w Q' F' V x↔Tp_projection_d J w w Y W U x:=by
  obtain ⟨κ₁,c₁,w₁,l₁⟩:=zhu_mask_cardinal_upper Z (hw.isOrdinal K) ol
  obtain ⟨κ,ck,κ₁κ,bκ⟩:=zhu_mask_cardinal_upper Z c₁.1 ob
  have wκ:=ck.1.transitive κ₁ κ₁κ w w₁
  have lκ:=ck.1.transitive κ₁ κ₁κ Λ l₁
  have inf:M.IsInfiniteCardinal J w κ:=⟨ck,ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset wκ)⟩
  have psmall:=ZF.infinite_product_l J Z hw inf inf.2
    (ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset lκ)) frame.pairP
  obtain ⟨f,fi⟩:=ZF.infinite_product_l J Z hw inf psmall
    (ZF.exists_inclusionInjection Z J (ck.1.transitive.memberSubset bκ)) frame.pairA
  obtain ⟨Q',qp'⟩:=ZF.exists_cartesianProduct Z J w κ
  obtain ⟨F',fs'⟩:=ZF.fseq_space_exists_l J Z hw Q'
  obtain ⟨g,ci⟩:=exists_coord_inj Z frame.pairY qp' fi
  obtain ⟨V,vt,vr,read⟩:=recode_tree_of_inj Z hw ci ws fs' tree
  exact ⟨κ,f,Q',F',V,g,ck.1,qp',fs',vt,ci,vr,read⟩

#print axioms zhu_mask_ordinal_recode
end UltimateL.RouteCol
