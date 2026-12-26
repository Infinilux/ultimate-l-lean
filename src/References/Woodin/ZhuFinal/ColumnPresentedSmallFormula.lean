import ColumnPresentedRelationFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R θ η F X L : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
inductive VpSmall : Nat→Nat→Type where
  | eq {n m} : Fin n→Fin n→VpSmall n m
  | bit {n m} : Fin m→Fin n→Fin n→VpSmall n m
  | neg {n m} : VpSmall n m→VpSmall n m
  | and {n m} : VpSmall n m→VpSmall n m→VpSmall n m
  | exO {n m} : VpSmall (n+1) m→VpSmall n m
  | exR {n m} : VpSmall n (m+1)→VpSmall n m
def VpSmall.allO {n m} (φ : VpSmall (n+1) m) : VpSmall n m := .neg (.exO (.neg φ))
def VpSmall.allR {n m} (φ : VpSmall n (m+1)) : VpSmall n m := .neg (.exR (.neg φ))
def VpSmall.or {n m} (φ ψ : VpSmall n m) : VpSmall n m := .neg (.and (.neg φ) (.neg ψ))
def VpSmall.imp {n m} (φ ψ : VpSmall n m) : VpSmall n m := .or (.neg φ) ψ
def VpSmall.iff {n m} (φ ψ : VpSmall n m) : VpSmall n m := .and (.imp φ ψ) (.imp ψ φ)
def VpSmall.realTruth (R F L : M.Domain) : {n m : Nat}→VpSmall n m→(Fin n→M.Domain)→(Fin m→M.Domain)→Prop
  | _,_,.eq i j,a,_=>VpRankEq F (a i) (a j)
  | _,_,.bit p i j,a,b=>VpRelBit F L (b p) (a i) (a j)
  | _,_,.neg φ,a,b=>¬φ.realTruth R F L a b
  | _,_,.and φ ψ,a,b=>φ.realTruth R F L a b∧ψ.realTruth R F L a b
  | _,_,.exO φ,a,b=>∃y,M.mem y R∧φ.realTruth R F L (Fin.cases y a) b
  | _,_,.exR φ,a,b=>∃y,M.mem y R∧φ.realTruth R F L a (Fin.cases y b)
def VpSmall.nativeTruth (η X : M.Domain) : {n m : Nat}→VpSmall n m→(Fin n→M.Domain)→(Fin m→M.Domain)→Prop
  | _,_,.eq i j,a,_=>a i=a j
  | _,_,.bit p i j,a,b=>Rd_entry_d (a i) (a j) (b p)
  | _,_,.neg φ,a,b=>¬φ.nativeTruth η X a b
  | _,_,.and φ ψ,a,b=>φ.nativeTruth η X a b∧ψ.nativeTruth η X a b
  | _,_,.exO φ,a,b=>∃y,M.mem y η∧φ.nativeTruth η X (Fin.cases y a) b
  | _,_,.exR φ,a,b=>∃y,M.mem y X∧φ.nativeTruth η X a (Fin.cases y b)
include real ad dc th in
theorem vp_small_real_pointclass (eq : GhBinaryTest Z w R θ (VpRankEq (M:=M) F))
    (bit : VpTernaryTest Z w R θ (VpRelBit (M:=M) F L))
    {n m} (φ : VpSmall n m) (a : M.Domain→Fin n→M.Domain) (b : M.Domain→Fin m→M.Domain)
    (an : GhVariables (M:=M) w a) (bn : GhVariables (M:=M) w b) :
    GhPointclass Z w R θ (fun x=>φ.realTruth R F L (a x) (b x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  induction φ with
  | eq i j => exact eq (an i) (an j)
  | bit p i j => exact bit (bn p) (an i) (an j)
  | neg φ ih => exact gh_pc_not Z real ad dc th (ih a b an bn)
  | and φ ψ ih jh => exact gh_pc_and Z real ad dc th (ih a b an bn) (jh a b an bn)
  | exO φ ih =>
    exact gh_pc_ex Z real ad dc th co
      (body := fun x y=>φ.realTruth R F L (Fin.cases y (a x)) (b x))
      (ih _ _ (gh_variables_push Z real co an) (fun i=>gh_real_comp Z real (bn i) co.1))
  | exR φ ih =>
    exact gh_pc_ex Z real ad dc th co
      (body := fun x y=>φ.realTruth R F L (a x) (Fin.cases y (b x)))
      (ih _ _ (fun i=>gh_real_comp Z real (an i) co.1) (gh_variables_push Z real co bn))

theorem vp_small_formula_read
    (fn : M.IsSetFunctionFromTo I F R η) (fo : M.IsSetSurjectiveOnto I F R η)
    (lf : M.IsSetFunctionFromTo I L R X) (lo : M.IsSetSurjectiveOnto I L R X)
    {n m} (φ : VpSmall n m) (a a' : Fin n→M.Domain) (b b' : Fin m→M.Domain)
    (an : ∀i,Rd_entry_d (a i) (a' i) F) (bn : ∀i,Rd_entry_d (b i) (b' i) L) :
    φ.realTruth R F L a b↔φ.nativeTruth η X a' b' := by
  induction φ with
  | eq i j =>
    exact ⟨fun ⟨k,ik,jk⟩=>(fn.1.2 _ _ _ (an i) ik).trans (fn.1.2 _ _ _ (an j) jk).symm,
      fun e=>⟨a' i,an i,e ▸ an j⟩⟩
  | bit p i j =>
    exact ⟨fun ⟨E,u,v,pE,iu,jv,uv⟩=>by
      obtain rfl := lf.1.2 _ _ _ (bn p) pE
      obtain rfl := fn.1.2 _ _ _ (an i) iu
      obtain rfl := fn.1.2 _ _ _ (an j) jv
      exact uv,fun h=>⟨b' p,a' i,a' j,bn p,an i,an j,h⟩⟩
  | neg φ ih => exact not_congr (ih a a' b b' an bn)
  | and φ ψ ih jh => exact and_congr (ih a a' b b' an bn) (jh a a' b b' an bn)
  | exO φ ih =>
    constructor
    · rintro ⟨y,yr,h⟩
      obtain ⟨i,ih',yi⟩ := fn.2.2 y yr
      exact ⟨i,ih',(ih _ _ _ _ (Fin.cases yi an) bn).mp h⟩
    · rintro ⟨i,ih',h⟩
      obtain ⟨y,yr,yi⟩ := fo i ih'
      exact ⟨y,yr,(ih _ _ _ _ (Fin.cases yi an) bn).mpr h⟩
  | exR φ ih =>
    constructor
    · rintro ⟨y,yr,h⟩
      obtain ⟨i,ih',yi⟩ := lf.2.2 y yr
      exact ⟨i,ih',(ih _ _ _ _ an (Fin.cases yi bn)).mp h⟩
    · rintro ⟨i,ih',h⟩
      obtain ⟨y,yr,yi⟩ := lo i ih'
      exact ⟨y,yr,(ih _ _ _ _ an (Fin.cases yi bn)).mpr h⟩

#print axioms vp_small_real_pointclass
#print axioms vp_small_formula_read
end UltimateL.RouteCol
