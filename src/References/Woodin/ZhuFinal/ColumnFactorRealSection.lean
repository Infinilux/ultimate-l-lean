import ColumnFactorIdentityReal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem factor_real_section {R S V F X o y : M.Domain}
    (yv : M.mem y V) (ov : M.mem o V) (oo : M.IsOrdinal o)
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y) :
    ∃g,M.mem g X ∧ ∀ x,M.mem x R → RelLe S y x → Rd_entry_d x y g := by
  obtainₛ (point) g,gf,gr := ⟪x ∈ R ↦ z ∈ V | (RelLe(S,y,x) ∧ z=y) ∨ (¬ RelLe(S,y,x) ∧ z=o)⟫ using J
  case value =>
    intro x xr
    by_cases h : RelLe S y x
    · exact ⟨y,yv,.inl ⟨h,rfl⟩,fun z r=>r.elim (fun r=>r.2.symm) (fun r=>(r.1 h).elim)⟩
    · exact ⟨o,ov,.inr ⟨h,rfl⟩,fun z r=>r.elim (fun r=>(h r.1).elim) (fun r=>r.2.symm)⟩
  refine ⟨g,(secs g).mpr ⟨fn0_of_function_l K gf,?_⟩,fun x xr h=>(gr x y).mpr ⟨xr,.inl ⟨h,rfl⟩⟩⟩
  intro x Y z xY xz
  obtain ⟨U,seed⟩ := seed_exists Z S x
  apply (car x Y xY z).mpr
  obtain ⟨p,pp,tc⟩ := seed
  refine ⟨gf.output_mem_of_pairMember xz,p,U,pp,tc,?_⟩
  rcases ((gr x z).mp xz).2 with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact (rel_le_seed Z ⟨p,pp,tc⟩).mp h
  · exact la_ordinal_l U (ZF.models_kpi_l Z) tc.1 oo

#print axioms factor_real_section
end UltimateL.RouteCol
