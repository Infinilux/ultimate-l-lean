import ColumnMaximalFunctionClosure
import ColumnReadyClockHC
import UltimateL_WoodinGHRelativeProjective
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1000000

/-- Finite HC formula with literal delta-zero atoms and one real-set
oracle. The syntax is just a convenience layer over the existing
verified native HC-to-real compiler. -/
inductive VpHF : Nat → Type where
  | pure {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (d : φ.IsDelta0) : VpHF n
  | pred {n} (i : Fin n) : VpHF n
  | neg {n} : VpHF n → VpHF n
  | conj {n} : VpHF n → VpHF n → VpHF n
  | ex {n} : VpHF (n+1) → VpHF n

noncomputable def VpHF.compile : {n : Nat}→VpHF n→Kh_form_m n
  | _, .pure φ cl _ => Kh_form_m.of_formula_l φ cl
  | _, .pred i => .holds i
  | _, .neg φ => .neg φ.compile
  | _, .conj φ ψ => .conj φ.compile ψ.compile
  | _, .ex φ => .existsE φ.compile

noncomputable def VpHF.truth (A : M.Domain) (P : M.Domain→Prop) : {n : Nat}→VpHF n→(Fin n→M.Domain)→Prop
  | _, .pure φ _ _, v => Formula.satisfies (⟨v,fun _=>A⟩ : Env M _) φ
  | _, .pred i,v => M.mem (v i) A
  | _, .neg φ,v => ¬ φ.truth A P v
  | _, .conj φ ψ,v => φ.truth A P v∧ψ.truth A P v
  | _, .ex φ,v => ∃x,P x∧φ.truth A P (Fin.cases x v)

include Z in
theorem vp_hf_truth {w A : M.Domain} (hw : M.IsOmega w) {n} (φ : VpHF n) (v : Fin n→M.Domain)
    (vh : ∀i,Kh_counted_d w (v i)) :
    Kh_truth_d A (Kh_counted_d w) φ.compile v↔φ.truth A (Kh_counted_d w) v := by
  induction φ with
  | pure ψ cl d =>
    exact (kh_delta0_truth_l Z.1 A gh_hc_trans ψ cl d v vh (vp_omega_hc Z hw)).trans
      (Formula.closed_env_l ψ cl rfl)
  | pred => rfl
  | neg ψ ih => exact not_congr (ih v vh)
  | conj ψ χ ih jh => exact and_congr (ih v vh) (jh v vh)
  | ex ψ ih => exact exists_congr (fun x=>and_congr_right (fun xh=>ih (Fin.cases x v) (Fin.cases xh vh)))

/-- This is a data-receiver rather than an assumed projective basis:
the actual old homogeneous presentation is consumed by the existing
relative-projective theorem. -/
theorem vp_hf_relative_pointclass {w R θ o f g A : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
    (oe : ∀a,¬M.mem a o) (ow : M.mem o w) (idx : Kc_index_d I w f g)
    (pres : GhPresented Z w R θ A)
    {n m : Nat} (φ : VpHF n) (fi gi : Fin m) (slot : Fin n→Fin m)
    (v : M.Domain→Fin m→M.Domain) (names : GhVariables (M:=M) w v)
    (fixed : ∀x,Fn0_d w w x→v x fi=f∧v x gi=g)
    (read : ∀x,Fn0_d w w x→∃a : Fin n→M.Domain,
      (∀i,Kh_counted_d w (a i))∧(∀i,Kh_name_d w o f g (v x (slot i)) (a i))) :
    GhPointclass Z w R θ (fun x=>∃a : Fin n→M.Domain,
      (∀i,Kh_counted_d w (a i))∧(∀i,Kh_name_d w o f g (v x (slot i)) (a i))∧
      φ.truth A (Kh_counted_d w) a) := by
  have sub : M.MemberSubset A R := by
    obtain ⟨_,_,_,_,_,_,rd⟩ := pres
    exact fun x xa=>((rd x).mp xa).1
  have rr u : M.mem u R↔Fn0_d w w u := (real.2 u).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  let χ := kc_hc_compile_m φ.compile fi gi slot
  apply gh_pc_congr Z (gh_relative_projective_pointclass Z real ad dc th pres χ v names)
  intro x xf
  have fEq := (fixed x xf).1
  have gEq := (fixed x xf).2
  constructor
  · intro h
    obtain ⟨a,ah,an⟩ := read x xf
    have ix' : Kc_index_d I w (v x fi) (v x gi) := fEq.symm ▸ gEq.symm ▸ idx
    have nn i : Kh_name_d w o (v x fi) (v x gi) (v x (slot i)) (a i) := fEq.symm ▸ gEq.symm ▸ an i
    have rd := kc_hc_compile_truth_l Z real.1 dc oe ow rr sub φ.compile fi gi slot (v x) a ix' nn
    exact ⟨a,ah,an,(vp_hf_truth Z real.1 φ a ah).mp (rd.mp h)⟩
  · rintro ⟨a,ah,an,h⟩
    have ix' : Kc_index_d I w (v x fi) (v x gi) := fEq.symm ▸ gEq.symm ▸ idx
    have nn i : Kh_name_d w o (v x fi) (v x gi) (v x (slot i)) (a i) := fEq.symm ▸ gEq.symm ▸ an i
    exact (kc_hc_compile_truth_l Z real.1 dc oe ow rr sub φ.compile fi gi slot (v x) a ix' nn).mpr
      ((vp_hf_truth Z real.1 φ a ah).mpr h)

#print axioms vp_hf_truth
#print axioms vp_hf_relative_pointclass
end UltimateL.RouteCol
