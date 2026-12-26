import ColumnVpElementaryCut
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The exact cut-union is itself an element of the next genuine stage.
It is read by two rudimentary operations on the literal chart prefix. -/
theorem vp_growing_cut_member {B P θ F D γ X : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (gθ : M.mem γ θ)
    (cut : ∀x,M.mem x X↔∃b Y,M.mem b γ∧Rd_entry_d b Y F∧M.mem x Y) :
    M.mem X D := by
  obtain ⟨Y,gY⟩ := (rec.1.2.2 γ).mp gθ
  obtain ⟨H,L,U,hr,lr,ut,uy,hu,lu,gu,bu,yt,yc,old⟩ := vp_grow_chart_stage Z rec gY
  have hy := yt U uy H hu
  obtain ⟨A,ay,ar⟩ := yc.exists_l K .range hy hy hy
  obtain ⟨W,wy,wr⟩ := yc.exists_l K .union ay ay ay
  have eq : W=X := Z.1.eq_of_same_members W X fun x=>by
    constructor
    · intro xw
      obtain ⟨V,va,xv⟩ := wr x |>.mp xw
      obtain ⟨b,bV⟩ := ar V |>.mp va
      exact (cut x).mpr ⟨b,V,((hr.2 b V).mp bV).1,((hr.2 b V).mp bV).2,xv⟩
    · intro xx
      obtain ⟨b,V,bγ,bV,xv⟩ := (cut x).mp xx
      exact (wr x).mpr ⟨V,(ar V).mpr ⟨b,(hr.2 b V).mpr ⟨bγ,bV⟩⟩,xv⟩
  exact (read X).mpr ⟨γ,Y,gY,eq ▸ wy⟩

theorem vp_growing_member_small {F D κ X : M.Domain}
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (stages : ∀a Y,Rd_entry_d a Y F→M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ)
    (xd : M.mem X D) : M.CardinalLessOrEqual I X κ := by
  obtain ⟨a,Y,ay,xy⟩ := (read X).mp xd
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I ((stages a Y ay).1 X xy)
  obtain ⟨g,gg⟩ := (stages a Y ay).2
  exact ZF.exists_compositionInjection Z I ff gg

#print axioms vp_growing_cut_member
end UltimateL.RouteCol

