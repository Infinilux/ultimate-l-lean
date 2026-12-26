import ColumnNiceTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include AC in
theorem hc_countable_sub {w A B : M.Domain} (hw : M.IsOmega w)
    (ct : M.CardinalLessOrEqual J A w) (sub : M.MemberSubset B A)
    (hs : ∀ x,M.mem x A → HCActual (M:=M) w x) : HCActual (M:=M) w B := by
  obtain ⟨f,fi⟩ := ct
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z J sub
  exact hc_countable_set AC hw (ZF.exists_compositionInjection Z J gi fi) (fun x xb=>hs x (sub x xb))

include AC in
theorem hc_words {w X F : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w X F)
    (hc : ∀ x,M.mem x X → HCActual (M:=M) w x) :
    ∀ t,M.mem t F → HCActual (M:=M) w t := by
  intro t tf
  obtain ⟨n,nw,fn⟩ := (space t).mp tf
  exact hc_actual_function AC hw (ZF.exists_inclusionInjection Z J ((hw.isOrdinal K).transitive n nw))
    fn (fun i ni=>hc_nat AC hw ((hw.isOrdinal K).transitive n nw i ni))
    (fun i x ix=>hc x (fn.output_mem_of_pairMember ix))

include AC in
theorem prefix_mathias_hc {w B X F P U : M.Domain}
    (hw : M.IsOmega w)
    (base : Fseq_space_d J w w B)
    (xs : ∀ a,M.mem a X ↔ M.MemberSubset a B ∧ Finite_d J w a)
    (ct : M.CardinalLessOrEqual J X w)
    (space : Fseq_space_d J w X F)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p) :
    (∀ p,M.mem p P → HCActual (M:=M) w p) ∧ HCActual (M:=M) w F ∧
      HCActual (M:=M) w X := by
  have bct := ZF.countable_fseq_l J Z hw (ZF.exists_inclusionInjection Z J (fun _ h=>h)) base
  have bhc := hc_words AC hw base (fun n nw=>hc_nat AC hw nw)
  have xhc x (xx : M.mem x X) : HCActual (M:=M) w x :=
    hc_countable_sub AC hw bct ((xs x).mp xx).1 bhc
  have fhc := hc_words AC hw space xhc
  have fct := ZF.countable_fseq_l J Z hw ct space
  refine ⟨?_,hc_countable_set AC hw fct fhc,hc_countable_set AC hw ct xhc⟩
  intro p pp
  obtain ⟨t,C,pair,tree⟩ := (pc p).mp pp
  exact hc_actual_pair AC hw (fhc t tree.1)
    (hc_countable_sub AC hw fct (fun s sc=>(tree.2.2.1 s sc).1) fhc) pair

#print axioms prefix_mathias_hc
end UltimateL.RouteCol
