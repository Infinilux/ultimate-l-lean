import ColumnFactorQuotientRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {E : Structure.{0}} (ZE : E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

/-- Actual ordinal rank certifies native internal well-foundedness.
This step neither assumes external WF nor dependent choice in the forcing extension. -/
theorem wf_of_actual_ordinal_rank {C T Γ F : E.Domain}
    (_ord : E.IsOrdinal Γ) (ff : E.IsSetFunctionFromTo JE F C Γ)
    (decreases : ∀ a b u v,Rd_entry_d a b T → Rd_entry_d a u F → Rd_entry_d b v F → E.mem u v) :
    Wf_rel_d C T := by
  intro A sub ne
  obtainₛ B,br := ⟪v ∈ Γ | ∃ a ∈ A,rd_entry0_sat_l(a,v,F)⟫
  obtain ⟨a,aa⟩ := ne
  obtain ⟨v,vΓ,av⟩ := ff.2.2 a (sub a aa)
  obtain ⟨u,uB,least⟩ := KP.mem_minimal_exists_d KE (show ∃ t,E.mem t B from ⟨v,(br v).mpr ⟨vΓ,a,aa,av⟩⟩)
  obtain ⟨_,b,ba,bu⟩ := (br u).mp uB
  refine ⟨b,ba,?_⟩
  intro c ca cb
  obtain ⟨z,zΓ,cz⟩ := ff.2.2 c (sub c ca)
  exact least z ((br z).mpr ⟨zΓ,c,ca,cz⟩) (decreases c b z u cb cz bu)

theorem actual_factor_collapse {C T Γ F : E.Domain}
    (ord : E.IsOrdinal Γ) (ff : E.IsSetFunctionFromTo JE F C Γ)
    (decreases : ∀ a b u v,Rd_entry_d a b T → Rd_entry_d a u F → Rd_entry_d b v F → E.mem u v)
    (ext : ∀ a b,E.mem a C → E.mem b C → (∀ c,E.mem c C → (Rd_entry_d c a T ↔ Rd_entry_d c b T)) → a=b) :
    ∃ B J',Wc_iso_d C T B J' := by
  obtain ⟨B,J',map⟩ := wc_map_exists_l ZE (wf_of_actual_ordinal_rank ZE ord ff decreases)
  exact ⟨B,J',map.iso_l ZE (fun a ac b bc h=>ext a b ac bc h)⟩

#print axioms wf_of_actual_ordinal_rank
#print axioms actual_factor_collapse
end UltimateL.RouteCol
