import ColumnVpRankRealChoice
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The same actual locally available real code gives countable real
choice in the rank model, without assuming its full choice axiom. -/
theorem vp_rank_real_choice {w R Q J D U : M.Domain}
    (real : Baire_d I w R) (prod : M.IsCartesianProduct I Q w w)
    (inj : M.IsSetInjectionFromTo I J Q w) (tr : M.TransitiveSet D) (cl : Rd_closed_d D)
    (ud : M.mem U D) (ut : M.TransitiveSet U)
    (wu : M.mem w U) (ru : M.mem R U) (qu : M.mem Q U) (ju : M.mem J U)
    (A : M.Domain) (total : ∀i,M.mem i w→∃y,M.mem y R∧Rd_entry_d i y A) :
    ∃F,M.mem F D∧M.IsSetFunctionFromTo I F w R∧∀i y,Rd_entry_d i y F→Rd_entry_d i y A := by
  let ρ : Env M 1 := ⟨fun _=>A,fun _=>w⟩
  let φ : BinarySchema 1 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  have sat i y : φ.denote ρ i y↔Rd_entry_d i y A := by
    simp only [φ,ρ,schema_eval,rd_entry0_sat_l Z.1]; rfl
  obtain ⟨F,ff,fr⟩ := ZFC.uniformize_formula_l I C φ ρ (X:=w) (Y:=R)
    (fun i iw=>by obtain ⟨y,yr,iy⟩ := total i iw; exact ⟨y,yr,(sat i y).mpr iy⟩)
  exact ⟨F,vp_real_sequence_rud_capture Z real prod inj ff tr cl ud ut wu ru qu ju,ff,
    fun i y iy=>(sat i y).mp (fr i y iy)⟩

theorem vp_rank_pomega {D w P : M.Domain}
    (tr : M.TransitiveSet D) (ne : Nonempty {x // M.mem x D})
    (wd : M.mem w D) (pd : M.mem P D) (ps : M.IsPowerSetOf P w) :
    (rt_model_l D ne).IsPowerSetOf ⟨P,pd⟩ ⟨w,wd⟩ := by
  intro A
  exact (ps A.val).trans ⟨fun h b ba=>h b.val ba,fun h b ba=>h ⟨b,tr A.val A.property b ba⟩ ba⟩

#print axioms vp_rank_real_choice
#print axioms vp_rank_pomega
end UltimateL.RouteCol

