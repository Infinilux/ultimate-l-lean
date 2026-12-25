import UltimateL_WoodinIssue30SimultaneousGround
/-!
# The two ranges and the real trace in one simultaneous extension
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {C} (U : Ultra Index) (s : ∀ i : Index, Sample C w Λ pack i)
local_alias "W" => fun i => (s i).W
local_alias "K" => fun i => (s i).K
local_alias "N" => Constant M
local_alias "W'" => U.product W
local_alias "K'" => U.product K
local_alias "N'" => U.product N
local_alias "u" => U.productFull (fun i => (s i).u)
local_alias "v" => U.productFull (fun i => (s i).v)
local_alias "π" => U.liftMap (fun i => (s i).π)
local_alias "σ" => U.liftMap (fun i => (s i).σ)
local_alias "j" => U.liftMap (fun i => (s i).j)
local_alias "n₀" => U.give W (fun i => (s i).n)
local_alias "l₀" => U.give W (fun i => (s i).l)
local_alias "Q₀" => U.give K (fun i => (s i).Q)
local_alias "H₀" => U.give N (fun i => (s i).H)
local_alias "P₀" => U.give W (fun i => (s i).P)
local_alias "R₀" => U.give W (fun i => (s i).R)
local_alias "G₀" => fun p => N'.mem (u.map p) H₀

theorem joined_triangle (a : W'.Domain) : σ (j a) = π a := by
  obtain ⟨p,rfl⟩ := U.rep W a
  exact (U.give_eq N).mpr (U.all fun i => (s i).triangle _)

theorem joined_sub : N'.MemberSubset H₀ (u.map P₀) := by
  intro a
  obtain ⟨p,rfl⟩ := U.rep N a
  exact fun h => U.mono h (fun i hi => (s i).sub (p i) hi)

theorem joined_gen : Generic_d W' P₀ R₀ P₀ G₀ :=
  U.row_generic W (fun i => (s i).kw.1) _ _ _
    (fun i p => M.mem ((s i).u.map p) (s i).H) (fun i => (s i).generic) (fun _ => Iff.rfl)

theorem joined_actual :
    Formula.satisfies (⟨fun a => [j n₀,Q₀].get a,fun _ => Q₀⟩ : Env K' 2) actual_m := by
  let ρ (i : Index) : Env (K i) 2 :=
    ⟨fun a => [(s i).j (s i).n,(s i).Q].get a,fun _ => (s i).Q⟩
  have eq : (⟨fun a => [j n₀,Q₀].get a,fun _ => Q₀⟩ : Env K' 2) = U.joint K ρ := by
    unfold Ultra.joint
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))),rfl⟩
  rw [eq,U.los]
  exact U.all fun i => (s i).actual

theorem joined_graph (a : W'.Domain) :
    Entry_d N' (u.map a) (v.map (j a)) (U.give N (fun i => (s i).J)) := by
  obtain ⟨p,rfl⟩ := U.rep W a
  exact (U.row_entry N (fun _ => Z.1) (fun i => (s i).u.map (p i))
    (fun i => (s i).v.map ((s i).j (p i))) (fun i => (s i).J)).mpr
    (U.all (fun i => (s i).graph (p i)))

theorem joined_function :
    N'.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (ambient C U))))
      (U.give N (fun i => (s i).J)) := by
  let ρ (i : Index) : Env (N i) 1 := ⟨fun _ => (s i).J,fun _ => (s i).J⟩
  apply (functionGraph_sat_l (ZFC.models_zf_l (ambient C U)) (U.joint N ρ)).mp
  apply (U.los _ _ _).mpr
  exact U.all fun i => (functionGraph_sat_l Z (ρ i)).mpr (s i).fn

theorem joined_match (kw : W'.Models KP) (x : N'.Domain) :
    N'.mem x (v.map Q₀) ↔ Fn0_d (M:=N') (u.map n₀) (u.map n₀) x ∧
      OldRead u kw G₀ n₀ l₀ x := by
  obtain ⟨a,rfl⟩ := U.rep N x
  have real := U.row_real N (fun _ => Z.1) (fun i => (s i).u.map (s i).n)
    (fun i => (s i).u.map (s i).n) a
  have read := U.row_old_read W N (fun i => (s i).u) (fun i => (s i).kw) kw
    (fun i => (s i).n) (fun i => (s i).l) a G₀
    (fun i p => M.mem ((s i).u.map p) (s i).H) (fun _ => Iff.rfl)
  exact (U.row_equiv (fun i => (s i).agreed (a i))).trans
    ((U.conj _ _).trans (and_congr real.symm read.symm))

#print axioms joined_match
#print axioms joined_gen
end UltimateL.Intro.WeakCollapse.Steel66
