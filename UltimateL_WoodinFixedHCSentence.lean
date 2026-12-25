import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinGHHcTruthPack
import UltimateL_WoodinDerivedHCTwoFormula

/-!
# The original marked test as a sentence over HC with two real predicates

The first predicate is exactly the singleton of the original real x; the
second is the variable witness B. Neither a chosen wellorder nor a real
coding the original successful witness is passed as a parameter.
We bind the two index columns and *check* them against the actual collapse
of the natural square. Uniqueness identifies the checked columns with
the original f,g; the assertion is an equivalence for each B separately.

This is the syntactic input to the two-predicate reflection problem.
It does not postulate or prove a reflection principle.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- All unary predicate occurrences of the HC test use the second predicate. -/
def ghSecond : {n : Nat} → Kh_form_m n → HcTwoFormula n
  | _, .falsum => .falsum
  | _, .equal a b => .equal a b
  | _, .member a b => .member a b
  | _, .holds a => .holds true a
  | _, .neg φ => .neg (ghSecond φ)
  | _, .conj φ ψ => .conj (ghSecond φ) (ghSecond ψ)
  | _, .existsE φ => .existsE (ghSecond φ)

theorem gh_second_truth {n} (H : M.Domain → Prop) (A B : M.Domain)
    (φ : Kh_form_m n) (row : Fin n → M.Domain) :
    (ghSecond φ).truth H A B row ↔ Kh_truth_d B H φ row := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds _ => rfl
  | neg _ ih => exact not_congr (ih row)
  | conj _ _ ih jh => exact and_congr (ih row) (jh row)
  | existsE _ ih => exact exists_congr fun x => and_congr_right fun _ => ih (Fin.cases x row)

private noncomputable def coordinateCheck : Kh_form_m 5 :=
  .conj (Kh_form_m.of_formula_l (omega0_m (.bound 1)) (omega0_m_freeClosed _ rfl))
    (Kh_form_m.of_formula_l (ghHcIndex_m (.bound 1) (.bound 4) (.bound 2) (.bound 3))
      (ghHcIndex_m_freeClosed _ _ _ _ rfl rfl rfl rfl))

private def row5 (x w f g D : M.Domain) : Fin 5 → M.Domain :=
  Fin.cases x (Fin.cases w (Fin.cases f (Fin.cases g (Fin.cases D Fin.elim0))))

include Z in
private theorem coordinate_truth {w x u f g D : M.Domain} (B : M.Domain)
    (hw : M.IsOmega w) (xh : Kh_counted_d w x) (uh : Kh_counted_d w u)
    (fh : Kh_counted_d w f) (gh : Kh_counted_d w g) (dh : Kh_counted_d w D) :
    Kh_truth_d B (Kh_counted_d w) coordinateCheck (row5 (M:=M) x u f g D) ↔
      u = w ∧ GhHcIndex (M:=M) u D f g := by
  let v := row5 (M:=M) x u f g D
  have own : ∀ i, Kh_counted_d w (v i) :=
    Fin.cases xh (Fin.cases uh (Fin.cases fh (Fin.cases gh (Fin.cases dh (fun i => i.elim0)))))
  let ρ : Env M 5 := ⟨v,fun _ => w⟩
  have wh := (gh_counted_omega_reals Z hw).1
  exact and_congr
    ((kh_delta0_truth_l Z.1 B gh_hc_trans _ _ (omega0_delta_l _) v own wh).trans
      ((omega0_sat_l Z.1 ρ (.bound 1)).trans (omega0_iff_l (ZF.models_kpi_l Z) hw)))
    ((kh_delta0_truth_l Z.1 B gh_hc_trans _ _ (gh_hc_index_delta ..) v own wh).trans
      (ghHcIndex_sat_l Z ρ (.bound 1) (.bound 4) (.bound 2) (.bound 3)))

private noncomputable def markedCheck : Kh_form_m 5 :=
  .conj coordinateCheck
    (kh_rename_m (ghTraceHC decode decode_closed) (fun i => [0,1,2,3].get i))

/-- A parameter-free sentence, not a formula with an extra free tuple. -/
noncomputable def ghMarkedTwo : HcTwoFormula 0 :=
  .existsE (.existsE (.existsE (.existsE (.existsE
    (.conj (.holds false 0) (ghSecond markedCheck))))))

variable {w R x f g A B : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (xr : M.mem x R) (sub : M.MemberSubset B R)

include real dc idx xr sub in
private theorem marked_truth (D : M.Domain) :
    Kh_truth_d B (Kh_counted_d w)
      (kh_rename_m (ghTraceHC decode decode_closed) (fun i => [0,1,2,3].get i))
      (row5 (M:=M) x w f g D) ↔ GhFixedGoal (M:=M) x f g B R := by
  have eq : row5 (M:=M) x w f g D ∘ (fun i : Fin 4 => [0,1,2,3].get i) =
      fun i => [x,w,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  rw [kh_rename_truth_l,eq]
  exact (gh_trace_hc_truth Z real idx xr sub decode decode_closed).trans
    (gh_trace_real_truth_dc Z real dc idx sub xr decode decode_closed).symm

include real dc idx xr sub in
set_option maxHeartbeats 1000000 in
theorem gh_fixed_hc_sentence (one : ∀ z, M.mem z A ↔ z = x) :
    ghMarkedTwo.truth (Kh_counted_d w) A B Fin.elim0 ↔ GhFixedGoal (M:=M) x f g B R := by
  constructor
  · rintro ⟨D,dh,b,bh,a,ah,u,uh,y,yh,ay,h⟩
    obtain rfl := (one y).mp ay
    have check := (gh_second_truth (Kh_counted_d w) A B markedCheck (row5 (M:=M) y u a b D)).mp h
    obtain ⟨cert,pass⟩ := check
    obtain ⟨rfl,names⟩ := (coordinate_truth Z B real.1 yh uh ah bh dh).mp cert
    obtain ⟨rfl,rfl⟩ := gh_index_unique Z (gh_hc_index_read Z real.1 names) idx
    exact (marked_truth Z real dc idx xr sub D).mp pass
  · intro pass
    obtain ⟨P,H,sq,ph,hh⟩ := gh_hc_square Z real.1
    obtain ⟨D,dh,inside⟩ := gh_hc_family Z real.1 (fun j : Fin 2 => [P,H].get j)
      (Fin.cases ph (Fin.cases hh (fun j => j.elim0)))
    have names := gh_hc_index_make Z idx sq (inside 0) (inside 1)
    obtain ⟨wh,re⟩ := gh_counted_omega_reals Z real.1
    have xh := re x (fn0_of_function_l K ((real.2 x).mp xr))
    have fh := re f idx.fst
    have gh := re g idx.snd
    refine ⟨D,dh,g,gh,f,fh,w,wh,x,xh,(one x).mpr rfl,?_⟩
    apply (gh_second_truth (Kh_counted_d w) A B markedCheck (row5 (M:=M) x w f g D)).mpr
    exact ⟨(coordinate_truth Z B real.1 xh wh fh gh dh).mpr ⟨rfl,names⟩,
      (marked_truth Z real dc idx xr sub D).mpr pass⟩

#print axioms gh_second_truth
#print axioms gh_fixed_hc_sentence
end UltimateL.Intro.RankMarker
