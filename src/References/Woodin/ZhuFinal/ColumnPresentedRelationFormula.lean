import ColumnPresentedUniversalRelations
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R θ η F L : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
def VpRankEq (F x y : M.Domain) : Prop := ∃i,Rd_entry_d x i F∧Rd_entry_d y i F
def VpRelBit (F L p x y : M.Domain) : Prop := ∃E i j,Rd_entry_d p E L∧Rd_entry_d x i F∧Rd_entry_d y j F∧Rd_entry_d i j E
include real ad dc th in
theorem vp_rank_eq_test (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo I F R η)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F)) :
    GhBinaryTest Z w R θ (VpRankEq (M:=M) F) := by
  intro p q pn qn
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp qn pn))
    (gh_pc_not Z real ad dc th (cmp pn qn)))
  intro t tf
  have pr := (real.2 _).mpr (fn0_function_l K (pn.2.2 t tf))
  have qr := (real.2 _).mpr (fn0_function_l K (qn.2.2 t tf))
  obtain ⟨i,_,pi⟩ := fn.2.2 _ pr
  exact (gh_test_equal_rank Z ord fn pr qr pi).trans
    ⟨fun q=>⟨i,pi,q⟩,fun ⟨j,pj,qj⟩=>(fn.1.2 _ _ _ pi pj).symm ▸ qj⟩

/- Finite formulas over real names, equality of ranks, and the single
universal binary-relation decoder. Quantifiers are genuine all old reals. -/
inductive VpRelForm : Nat→Type where
  | eq {n} : Fin n→Fin n→VpRelForm n
  | bit {n} : Fin n→Fin n→Fin n→VpRelForm n
  | neg {n} : VpRelForm n→VpRelForm n
  | and {n} : VpRelForm n→VpRelForm n→VpRelForm n
  | ex {n} : VpRelForm (n+1)→VpRelForm n
def VpRelForm.all {n} (φ : VpRelForm (n+1)) : VpRelForm n := .neg (.ex (.neg φ))
def VpRelForm.or {n} (a b : VpRelForm n) : VpRelForm n := .neg (.and (.neg a) (.neg b))
def VpRelForm.imp {n} (a b : VpRelForm n) : VpRelForm n := .or (.neg a) b
def VpRelForm.iff {n} (a b : VpRelForm n) : VpRelForm n := .and (.imp a b) (.imp b a)
def VpRelForm.truth (R F L : M.Domain) : {n : Nat}→VpRelForm n→(Fin n→M.Domain)→Prop
  | _,.eq i j,v=>VpRankEq F (v i) (v j)
  | _,.bit p i j,v=>VpRelBit F L (v p) (v i) (v j)
  | _,.neg φ,v=>¬φ.truth R F L v
  | _,.and φ ψ,v=>φ.truth R F L v∧ψ.truth R F L v
  | _,.ex φ,v=>∃y,M.mem y R∧φ.truth R F L (Fin.cases y v)
include real ad dc th in
theorem vp_rel_formula_pointclass (eq : GhBinaryTest Z w R θ (VpRankEq (M:=M) F))
    (bit : VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    {n} (φ : VpRelForm n) (v : M.Domain→Fin n→M.Domain)
    (names : GhVariables (M:=M) w v) :
    GhPointclass Z w R θ (fun x=>φ.truth R F L (v x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  induction φ with
  | eq i j => exact eq (names i) (names j)
  | bit p i j => exact bit (names p) (names i) (names j)
  | neg φ ih => exact gh_pc_not Z real ad dc th (ih v names)
  | and φ ψ ih jh => exact gh_pc_and Z real ad dc th (ih v names) (jh v names)
  | ex φ ih =>
    exact gh_pc_ex Z real ad dc th co
      (body := fun x y=>φ.truth R F L (Fin.cases y (v x))) (ih _ (gh_variables_push Z real co names))

#print axioms vp_rank_eq_test
#print axioms vp_rel_formula_pointclass
end UltimateL.RouteCol
