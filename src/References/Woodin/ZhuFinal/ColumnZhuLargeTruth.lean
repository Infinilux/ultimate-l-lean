import ColumnLargeTruth
import ColumnZhuFactorExtensional
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem zhu_large_truth_not {w R P L : M.Domain} {G : M.Domain→Prop} {A : M.Domain→Prop}
    (real : Baire_d J w R)
    (pc : ZhuBodyLaw R P G)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (code : ∃ B,∀ x,M.mem x B ↔ M.mem x R ∧ A x) :
    GroundLarge G (fun x=>¬ A x) ↔ ¬ GroundLarge G A := by
  constructor
  · rintro ⟨p,pg,pa⟩ ⟨q,qg,qa⟩
    obtain ⟨r,rg,rp,rq⟩ := gen.directed p q pg qg
    obtain ⟨x,xr⟩ := zhu_body_nonempty Z real pc (gen.proper r rg).1
    exact pa x (((order r p).mp rp).2.2 x xr) (qa x (((order r q).mp rq).2.2 x xr))
  · intro no
    obtain ⟨B,br⟩ := code
    rcases zhu_body_decides Z real pc order gen (A:=B) with ⟨p,pg,pb⟩|⟨p,pg,pb⟩
    · exact (no ⟨p,pg,fun x xp=>((br x).mp (pb x xp)).2⟩).elim
    · exact ⟨p,pg,fun x xp ax=>pb x xp ((br x).mpr ⟨(pc.sub p (gen.proper p pg).1) x xp,ax⟩)⟩

#print axioms zhu_large_truth_not
end UltimateL.RouteCol
