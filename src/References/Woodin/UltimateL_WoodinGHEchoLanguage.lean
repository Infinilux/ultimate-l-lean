import UltimateL_WoodinGHEchoMap

/-! The HC formula and its reading in the original language of set theory. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

noncomputable def ghEchoSyntax : Formula 1 4 :=
  ghEchoCheck_m (𝒞:=kpair_convention_l) .newest (.bound 1) (.bound 2) (.bound 3)

theorem gh_echo_syntax_closed : ghEchoSyntax.FreeClosed :=
  ghEchoCheck_m_freeClosed _ _ _ _ rfl rfl rfl rfl

noncomputable def ghEchoHC : Kh_form_m 4 :=
  Kh_form_m.of_formula_l ghEchoSyntax gh_echo_syntax_closed

noncomputable def ghEchoLiteral_m {d} (w X Y j : Term d) : Formula 1 d :=
  ghEchoHC.native_l (fun i => [w,X,Y,j].get i) w w

theorem ghEchoLiteral_m_freeClosed {d} (w X Y j : Term d)
    (hw : w.freeSupport = []) (hx : X.freeSupport = [])
    (hy : Y.freeSupport = []) (hj : j.freeSupport = []) :
    (ghEchoLiteral_m w X Y j).FreeClosed :=
  ghEchoHC.native_closed_l _ w w
    (Fin.cases hw (Fin.cases hx (Fin.cases hy (Fin.cases hj (fun i => i.elim0))))) hw hw

def GhEchoLiteral (w X Y j : M.Domain) : Prop :=
  Kh_truth_d w (Kh_counted_d w) ghEchoHC (fun i => [w,X,Y,j].get i)

theorem ghEchoLiteral_sat_l (ext : Extensional M) {d} (ρ : Env M d) (w X Y j : Term d) :
    Formula.satisfies ρ (ghEchoLiteral_m w X Y j) ↔
      GhEchoLiteral (M:=M) (w.eval ρ) (X.eval ρ) (Y.eval ρ) (j.eval ρ) := by
  apply (gh_hc_language_read ext ghEchoHC ρ (fun i => [w,X,Y,j].get i) w w).trans
  apply Iff.of_eq
  apply congrArg (Kh_truth_d (w.eval ρ) (Kh_counted_d (w.eval ρ)) ghEchoHC)
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

variable (real : Baire_d J w R)
include real dc in
set_option maxHeartbeats 2200000 in
theorem gh_echo_literal (xh : Kh_counted_d w X) (yh : Kh_counted_d w Y)
    (jh : Kh_counted_d w j) (wx : M.mem w X) (wy : M.mem w Y) :
    GhEchoLiteral (M:=M) w X Y j ↔ GhEchoElem Z w X Y j := by
  obtain ⟨H,hc⟩ := gh_hc_exists Z dc real
  have wh := (hc w).mpr (gh_counted_omega_reals Z real.1).1
  let ne : Nonempty {y // M.mem y H} := ⟨⟨w,wh⟩⟩
  let L := rt_model_l H ne
  let u : L.Domain := ⟨w,wh⟩
  let A : L.Domain := ⟨X,(hc _).mpr xh⟩
  let B : L.Domain := ⟨Y,(hc _).mpr yh⟩
  let v : L.Domain := ⟨j,(hc _).mpr jh⟩
  let η : Env L 4 := ⟨fun i => [u,A,B,v].get i,fun _ => u⟩
  have same : (fun i => (η.bound i).val) = (fun i => [w,X,Y,j].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  refine (Iff.of_eq (congrArg (Kh_truth_d w (Kh_counted_d w) ghEchoHC) same.symm)).trans ?_
  refine (gh_hc_space_formula Z hc ne _ gh_echo_syntax_closed η).trans ?_
  exact gh_echo_check Z dc hc real ne u A B v rfl wx wy η .newest
    (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl

#print axioms gh_echo_syntax_closed
#print axioms ghEchoLiteral_m_freeClosed
#print axioms ghEchoLiteral_sat_l
#print axioms gh_echo_literal
end UltimateL.Intro.RankMarker
