import ColumnPresentedSmallFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R θ : M.Domain} (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
def VpNameTest (w R θ : M.Domain) {n : Nat} (p : (Fin n→M.Domain)→Prop) : Prop :=
    ∀v : M.Domain→Fin n→M.Domain,GhVariables (M:=M) w v→GhPointclass Z w R θ (fun x=>p (v x))

theorem vp_name_rename {n m} {p : (Fin n→M.Domain)→Prop} (f : Fin n→Fin m)
    (test : VpNameTest Z w R θ p) : VpNameTest Z w R θ (fun v=>p (v∘f)) := by
  intro v names
  exact test (fun x i=>v x (f i)) (fun i=>names (f i))
include real ad dc th in
theorem vp_name_and {n} {p q : (Fin n→M.Domain)→Prop} (hp : VpNameTest Z w R θ p)
    (hq : VpNameTest Z w R θ q) : VpNameTest Z w R θ (fun a=>p a∧q a) := by
  intro v names
  exact gh_pc_and Z real ad dc th (hp v names) (hq v names)
include real ad dc th in
theorem vp_name_ex {n} {p : (Fin (n+1)→M.Domain)→Prop}
    (hp : VpNameTest Z w R θ p) : VpNameTest Z w R θ (fun a=>∃y,M.mem y R∧p (Fin.cases y a)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro v names
  exact gh_pc_ex Z real ad dc th co (body := fun x y=>p (Fin.cases y (v x)))
    (hp _ (gh_variables_push Z real co names))
include real ad dc th in
theorem vp_name_pin {n} {p : (Fin (n+1)→M.Domain)→Prop} (q : M.Domain)
    (qr : M.mem q R) (hp : VpNameTest Z w R θ p) :
    VpNameTest Z w R θ (fun a=>p (Fin.cases q a)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro v names
  exact gh_pc_pin_real Z real ad dc th co qr (fun x y=>p (Fin.cases y (v x)))
    (hp _ (gh_variables_push Z real co names))

theorem vp_name_congr {n} {p q : (Fin n→M.Domain)→Prop} (real : Baire_d I w R)
    (hp : VpNameTest Z w R θ p) (eq : ∀a,(∀i,M.mem (a i) R)→(p a↔q a)) :
    VpNameTest Z w R θ q := by
  intro v names
  apply gh_pc_congr Z (hp v names)
  intro x xf
  exact eq _ (fun i=>(real.2 _).mpr (fn0_function_l K ((names i).2.2 x xf)))

#print axioms vp_name_rename
#print axioms vp_name_and
#print axioms vp_name_ex
#print axioms vp_name_pin
#print axioms vp_name_congr
end UltimateL.RouteCol
