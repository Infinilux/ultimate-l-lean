import ColumnFixedLevelTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem fixed_base_layer {w S x U γ t o p a b : M.Domain}
    (hw : M.IsOmega w) (ord : ∀z,M.mem z S→M.IsOrdinal z)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x U) (pair : KPair_d M p S x)
    (og : M.IsOrdinal γ) (oo : M.IsOrdinal o)
    (tU : La_d U t) (aU : La_d U a) (bU : La_d U b) :
    ∃ V,M.TransitiveSet V ∧ (∀y,M.mem y V→La_d U y) ∧
      (∀y,M.mem y V→Ob_d p y) ∧
      M.mem w V∧M.mem S V∧M.mem x V∧M.mem γ V∧M.mem t V∧M.mem o V∧M.mem a V∧M.mem b V := by
  let f : Fin 8→M.Domain := fun i=>[w,S,x,γ,t,o,a,b].get i
  have wa := la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)
  have sa := seed.contains_left Z
  have xa := seed.contains_right Z
  have ga := la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive og
  have oa := la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oo
  have all : ∀i,La_d U (f i) := fun i=>Fin.cases wa (fun i=>Fin.cases sa (fun i=>Fin.cases xa
    (fun i=>Fin.cases ga (fun i=>Fin.cases tU (fun i=>Fin.cases oa (fun i=>Fin.cases aU (fun i=>Fin.cases bU (fun j=>Fin.elim0 j) i) i) i) i) i) i) i) i
  obtain ⟨η,V,lev,read⟩ := la_finite_bound_l U (ZF.models_kpi_l Z) f all
  have vu y (yv : M.mem y V) : La_d U y := ⟨η,V,lev,yv⟩
  exact ⟨V,ja_transitive_l U (ZF.models_kpi_l Z) seed.transitive lev.2,vu,
    fun y yv=>relative_factor_all_ob Z hw ord xf seed pair y (vu y yv),
    read 0,read 1,read 2,read 3,read 4,read 5,read 6,read 7⟩

include Z in
theorem fixed_larger_ordinal {γ ξ : M.Domain} (og : M.IsOrdinal γ) (oξ : M.IsOrdinal ξ) :
    ∃ η,M.IsOrdinal η∧M.mem γ η∧M.mem ξ η := by
  rcases KP.ordinal_trichotomy_l K og oξ with eq|lt|gt
  · obtain ⟨s,os,ss⟩ := KP.ordinal_successor_l K og
    exact ⟨s,os,ss.predecessor_mem,eq ▸ ss.predecessor_mem⟩
  · obtain ⟨s,os,ss⟩ := KP.ordinal_successor_l K oξ
    exact ⟨s,os,os.transitive ξ ss.predecessor_mem γ lt,ss.predecessor_mem⟩
  · obtain ⟨s,os,ss⟩ := KP.ordinal_successor_l K og
    exact ⟨s,os,ss.predecessor_mem,os.transitive γ ss.predecessor_mem ξ gt⟩

#print axioms fixed_base_layer
#print axioms fixed_larger_ordinal
end UltimateL.RouteCol
