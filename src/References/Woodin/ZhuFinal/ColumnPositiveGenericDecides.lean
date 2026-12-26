import ColumnBoundFactorChoice
import UBRelativePositiveGame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem positive_partition {w R S A B C : M.Domain}
    (real : Baire_d J w R) (apos : RelPositive R S A)
    (partition : ∀ x,M.mem x A → M.mem x B ∨ M.mem x C) :
    RelPositive R S B ∨ RelPositive R S C := by
  by_cases bp : RelPositive R S B
  · exact .inl bp
  · right
    have nb : ∃ b,M.mem b R ∧ ∀ y,M.mem y R → M.mem y B → ¬ RelLe S b y := by
      apply Classical.byContradiction
      intro no
      apply bp
      intro b br
      apply Classical.byContradiction
      intro h
      exact no ⟨b,br,fun y yr yB by' => h ⟨y,yr,yB,by'⟩⟩
    obtain ⟨b,br,bad⟩ := nb
    intro c cr
    obtain ⟨p,pr,bp,cp⟩ := rel_le_canonical_pair Z (S:=S) real br cr
    obtain ⟨x,xr,xa,px⟩ := apos p pr
    exact ⟨x,xr,(partition x xa).resolve_left (fun xb=>bad x xr xb (rel_le_trans Z bp px)),
      rel_le_trans Z cp px⟩

/-- A generic positive filter decides every genuine old subset of the
real carrier. No decision on new subsets of the real carrier is asserted. -/
theorem positive_generic_decides {w R S P L A : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G) :
    (∃ p,G p ∧ M.MemberSubset p A) ∨ (∃ p,G p ∧ ∀ x,M.mem x p → ¬ M.mem x A) := by
  obtainₛ D,dr := ⟪p ∈ P | p ⊆ A ∨ ∀ x ∈ p,x ∉ A⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have d : Dense_d M P L P (fun p=>M.mem p D) b := by
    intro q qb
    obtainₛ B,br := ⟪x ∈ q | x ∈ A⟫
    obtainₛ C,cr := ⟪x ∈ q | x ∉ A⟫
    have qp := (pc q).mp qb.1
    have bs : M.MemberSubset B q := fun x xb=>((br x).mp xb).1
    have cs : M.MemberSubset C q := fun x xc=>((cr x).mp xc).1
    rcases positive_partition Z real qp.2 (A:=q) (B:=B) (C:=C) (fun x xq=>by
      by_cases xa : M.mem x A
      · exact .inl ((br x).mpr ⟨xq,xa⟩)
      · exact .inr ((cr x).mpr ⟨xq,xa⟩)) with bp|cp
    · have bP := (pc B).mpr ⟨fun x xb=>qp.1 x (bs x xb),bp⟩
      exact ⟨B,⟨bP,fun e=>KP.mem_irrefl_d K P (e ▸ bP),(order B q).mpr ⟨bP,qb.1,bs⟩⟩,
        (dr B).mpr ⟨bP,.inl (fun x xb=>((br x).mp xb).2)⟩⟩
    · have cP := (pc C).mpr ⟨fun x xc=>qp.1 x (cs x xc),cp⟩
      exact ⟨C,⟨cP,fun e=>KP.mem_irrefl_d K P (e ▸ cP),(order C q).mpr ⟨cP,qb.1,cs⟩⟩,
        (dr C).mpr ⟨cP,.inr (fun x xc=>((cr x).mp xc).2)⟩⟩
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D d
  rcases ((dr p).mp pd).2 with yes|no
  · exact .inl ⟨p,pg,yes⟩
  · exact .inr ⟨p,pg,no⟩
#print axioms positive_partition
#print axioms positive_generic_decides
end UltimateL.RouteCol
