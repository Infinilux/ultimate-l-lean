import UltimateL_WoodinIssue30StarValue
/-!
# Transfer back to the originally specified collapse

Two arbitrary generics on this very collapse, in an arbitrary set model.
Every ground argument is passed by its actual ground check value; each
symmetric argument is characterized by StandardRStar in *its own*
extension. In particular the two star sets need not be externally equal.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

open ProductLevy
variable {o r s : M.Domain}
variable {G : M.Domain → Prop}
variable {H : M.Domain → Prop}

local_alias "MG" => extension_l M Z P R P G
local_alias "MH" => extension_l M Z P R P H

def ReadsStar (w δ P R : M.Domain) (G : M.Domain → Prop) (x : MG.Domain) : Prop :=
  ∀ y, MG.mem y x ↔ StandardRStar Z w δ P R G y

theorem StarName.read (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (cof : CofinalCardinals C δ)
    (empty : ∀ x, ¬ M.mem x o) (star : StarName Z w o δ P r)
    (gen : Generic_d M P R P G) {x : MG.Domain} (read : ReadsStar C w δ P R G x) :
    Qval_d M P R P G r x := by
  obtain ⟨X,valX,members⟩ := StarName.value C L hw od cof empty star gen
  have eq := (preserves_zf_l (Levy.poset Z L) Z gen).1.eq_of_same_members X x
    (fun y => (members y).trans (read y).symm)
  exact eq ▸ valX

theorem read_check (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (empty : ∀ x, ¬ M.mem x o) (gen : Generic_d M P R P G)
    {x : MG.Domain} {a t : M.Domain} (valx : Gval_d M P R P G a x)
    (check : Check_d M o a t) : Qval_d M P R P G t x := by
  have go := generic_empty C L hw empty gen
  have O := Levy.poset Z L
  obtain ⟨j,checks,_,_⟩ := check_map_l O Z gen go
  exact (gval_check_map_l O Z gen go j checks a x).mp valx ▸ checks a t check

theorem fixed_truth (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (cof : CofinalCardinals C δ)
    (gen : Generic_d M P R P G) (orig : Generic_d M P R P H)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (η : Env MG n) (θ : Env MH n)
    (params : ∀ i, (ReadsStar C w δ P R G (η.bound i) ∧ ReadsStar C w δ P R H (θ.bound i)) ∨
      ∃ a, Gval_d M P R P G a (η.bound i) ∧ Gval_d M P R P H a (θ.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies θ φ := by
  obtain ⟨o,empty⟩ := KP.exists_empty k
  obtain ⟨r,star⟩ := name_exists Z L hw empty od
  have names (i : Fin n) : ∃ t, (t = r ∨ ∃ a, Check_d M o a t) ∧
      Qval_d M P R P G t (η.bound i) ∧ Qval_d M P R P H t (θ.bound i) := by
    rcases params i with ⟨x,y⟩|⟨a,x,y⟩
    · exact ⟨r,Or.inl rfl,StarName.read C L hw od cof empty star gen x,
        StarName.read C L hw od cof empty star orig y⟩
    · obtain ⟨t,check,_⟩ := zf_check_l M Z (empty_mem Z L hw empty) a
      exact ⟨t,Or.inr ⟨a,check⟩,read_check C L hw empty gen x check,
        read_check C L hw empty orig y check⟩
  let ρ : Env M n := ⟨fun i => Classical.choose (names i),fun _ => o⟩
  have prop (i) := Classical.choose_spec (names i)
  exact (StarName.top_truth Z L hw od empty star gen φ closed ρ
    (fun i => (prop i).1) η (fun i => (prop i).2.1)).symm.trans
    (StarName.top_truth Z L hw od empty star orig φ closed ρ
      (fun i => (prop i).1) θ (fun i => (prop i).2.2))

#print axioms fixed_truth
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
