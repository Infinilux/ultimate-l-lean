import ColumnBoundFactorQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_predicate FactorDiscord / factorDiscord_m (f g x y) in M :=
  ⟪∃ a b,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,b,g) ∧
    ((y ∈ a ∧ y ∉ b) ∨ (y ∈ b ∧ y ∉ a))⟫

theorem factor_discord_section {w R S V F X f g o : M.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (fx : M.mem f X) (gx : M.mem g X) :
    ∃ h,M.mem h X ∧ ∀ x a b y,Rd_entry_d x a f → Rd_entry_d x b g →
      Rd_entry_d x y h → a≠b → ((M.mem y a ∧ ¬ M.mem y b) ∨ (M.mem y b ∧ ¬ M.mem y a)) := by
  have ff := fn0_function_l K ((secs f).mp fx).1
  have gf := fn0_function_l K ((secs g).mp gx).1
  obtainₛ C,cr := ⟪R ∪ V⟫
  obtainₛ P,_pr,read := ⟪x,y ∈ C | FactorDiscord(f,g,x,y) ∨
    (y=o ∧ ∃ a,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,a,g))⟫ using J
  obtain ⟨h,hX,hr⟩ := bound_factor_choice Z real ord secs car (P:=P) (by
    intro x xr
    obtain ⟨Y,xY,oY⟩ := ffam x xr
    obtain ⟨a,aV,xa⟩ := ff.2.2 x xr
    obtain ⟨b,bV,xb⟩ := gf.2.2 x xr
    have aY := ((secs f).mp fx).2 x Y a xY xa
    have bY := ((secs g).mp gx).2 x Y b xY xb
    have pair y (yY : M.mem y Y) := (car x Y xY y).mp yY
    by_cases eq : a=b
    · exact ⟨Y,o,xY,oY,(read x o).mpr ⟨(cr x).mpr (.inl xr),(cr o).mpr (.inr (pair o oY).1),
        .inr ⟨rfl,a,xa,eq.symm ▸ xb⟩⟩⟩
    · have dis : ∃ y,(M.mem y a ∧ ¬ M.mem y b) ∨ (M.mem y b ∧ ¬ M.mem y a) := by
        apply Classical.byContradiction
        intro no
        exact eq (Z.1.eq_of_same_members a b (fun y=>⟨fun ya=>Classical.byContradiction (fun nb=>no ⟨y,.inl ⟨ya,nb⟩⟩),
          fun yb=>Classical.byContradiction (fun na=>no ⟨y,.inr ⟨yb,na⟩⟩)⟩))
      obtain ⟨y,dy⟩ := dis
      have yY := dy.elim (fun h=>trans x Y xY a aY y h.1) (fun h=>trans x Y xY b bY y h.1)
      exact ⟨Y,y,xY,yY,(read x y).mpr ⟨(cr x).mpr (.inl xr),(cr y).mpr (.inr (pair y yY).1),
        .inl ⟨a,b,xa,xb,dy⟩⟩⟩)
  refine ⟨h,hX,?_⟩
  intro x a b y xa xb xy ne
  rcases ((read x y).mp (hr x y xy)).2.2 with ⟨a',b',xa',xb',dy⟩|⟨_,u,xu,xu'⟩
  · exact ff.1.2 x a' a xa' xa ▸ gf.1.2 x b' b xb' xb ▸ dy
  · exact (ne ((ff.1.2 x a u xa xu).trans (gf.1.2 x u b xu' xb))).elim
#print axioms factor_discord_section
end UltimateL.RouteCol
