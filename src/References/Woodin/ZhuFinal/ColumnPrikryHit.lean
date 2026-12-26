import ColumnPrikryNoNewReals
import ColumnMathiasBranch
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate HasTrunkHit / hasTrunkHit_m (p A) in M :=
  ⟪∃ t C,kpair0_sat_l(p,t,C) ∧ ∃ i x, x ∈ A ∧ rd_entry0_sat_l(i,x,t)⟫

include Z in
theorem prikry_hit_dense {w F X U P R A : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (au : M.mem A U) :
    ∃ D,Dense_set_d M P R P D ∧ ∀ p,M.mem p D ↔ M.mem p P ∧ HasTrunkHit p A := by
  obtainₛ D,dr := ⟪p ∈ P | HasTrunkHit(p,A)⟫
  refine ⟨D,⟨fun p pd=>⟨((dr p).mp pd).1,fun eq=>KP.mem_irrefl_d K P (eq ▸ ((dr p).mp pd).1)⟩,?_⟩,dr⟩
  intro p pp ne
  obtain ⟨t,C,pt,ct⟩ := (pc p).mp pp
  obtain ⟨B,bu,br⟩ := ct.2.2.2.2 t ct.2.1 (fun _ h=>h)
  obtain ⟨H,hu,ha,hb⟩ := ult.1.2.2.2 A B au bu
  obtain ⟨x,xh⟩ := ult.2.1 H hu
  obtain ⟨xx,v,vc,vf,ve⟩ := (br x).mp (hb x xh)
  obtain ⟨V,Vtree,VC⟩ := mathias_reroot Z hw space ct (ve.subset_l J) vc
  obtain ⟨q,qp⟩ := J.total v V
  have qP := (pc q).mpr ⟨v,V,qp,Vtree⟩
  obtain ⟨n,nw,tf⟩ := (space t).mp ct.1
  have hit := (ve.entries_l J Z.1 tf.2.1 n x).mpr (.inr ⟨rfl,rfl⟩)
  exact ⟨q,⟨qP,fun eq=>KP.mem_irrefl_d K P (eq ▸ qP),
    (order q p).mpr ⟨qP,pp,v,V,t,C,qp,pt,ve.subset_l J,VC⟩⟩,
    (dr q).mpr ⟨qP,v,V,qp,n,x,ha x xh,hit⟩⟩

#print axioms prikry_hit_dense
end UltimateL.RouteCol
