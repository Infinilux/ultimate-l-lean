import ColumnFactorConstTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem generic_countable_section {w R S P L f p : M.Domain}{G : M.Domain→Prop}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G) (pg : G p)
    (cover : ∀ x,M.mem x p → ∃ n,M.mem n w ∧ Rd_entry_d x n f) :
    ∃ n,M.mem n w ∧ ∃ q,G q ∧ ∀ x,M.mem x q → Rd_entry_d x n f := by
  obtainₛ D,dr := ⟪q ∈ P | ∃ n ∈ w,∀ x ∈ q,rd_entry0_sat_l(x,n,f)⟫
  have dense : Dense_d M P L P (fun q=>M.mem q D) p := by
    intro q qp
    obtain ⟨n,nw,C,Cq,Cp,hit⟩ := vp_positive_countable_cover Z real ad dc
      ((pc q).mp qp.1).1 ((pc q).mp qp.1).2 (F:=f)
      (fun x xq=>cover x (((order q p).mp qp.2.2).2.2 x xq))
    have CP := (pc C).mpr ⟨fun x xc=>((pc q).mp qp.1).1 x (Cq x xc),Cp⟩
    exact ⟨C,⟨CP,fun e=>KP.mem_irrefl_d K P (e ▸ CP),(order C q).mpr ⟨CP,qp.1,Cq⟩⟩,
      (dr C).mpr ⟨CP,n,nw,hit⟩⟩
  obtain ⟨q,qg,qd⟩ := gen.meets p pg D dense
  obtain ⟨_,n,nw,hit⟩ := (dr q).mp qd
  exact ⟨n,nw,q,qg,hit⟩

#print axioms generic_countable_section
end UltimateL.RouteCol
