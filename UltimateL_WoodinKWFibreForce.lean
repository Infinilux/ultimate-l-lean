import UltimateL_WoodinKWFibreCut
/-! The closed test asks about the first coordinate escaping the old
cut. Its Boolean rows are ordinary regular truth values. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 360000
open LargeCardinal Pmax

noncomputable def ghKWFirstBody : Formula 1 3 :=
  ghKWFirstBit_m (.bound 0) (.bound 1) (.bound 2)
theorem gh_kw_first_closed : ghKWFirstBody.FreeClosed :=
  ghKWFirstBit_m_freeClosed _ _ _ rfl rfl rfl

noncomputable def ghKWForceBit_m {n} (P O t X a p : Term n) : Formula 1 n :=
  force_at_m ghKWFirstBody (fun i => [t,X,a].get i) P O P p

include Z in
theorem ghKWForceBit_sat_l {n} (ρ : Env M n) (P O t X a p : Term n) :
    Formula.satisfies ρ (ghKWForceBit_m P O t X a p) ↔
      Forces_d M (P.eval ρ) (O.eval ρ) (P.eval ρ) ghKWFirstBody
        ⟨fun i => [t.eval ρ,X.eval ρ,a.eval ρ].get i,fun _ => t.eval ρ⟩ (p.eval ρ) := by
  have h := force_at_anchor_sat_l Z.1 ghKWFirstBody gh_kw_first_closed ρ
    (fun i => [t,X,a].get i) P O P p t
  have eq : (fun i : Fin 3 => (([t,X,a].get i).eval ρ)) =
      (fun i => [t.eval ρ,X.eval ρ,a.eval ρ].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  rw [eq] at h
  exact h

@[simp] theorem ghKWForceBit_m_freeClosed {n} (P O t X a p : Term n)
    (pP : P.freeSupport = []) (pO : O.freeSupport = []) (pt : t.freeSupport = [])
    (pX : X.freeSupport = []) (pa : a.freeSupport = []) (pp : p.freeSupport = []) :
    (ghKWForceBit_m P O t X a p).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ gh_kw_first_closed
    (Fin.cases pt (Fin.cases pX (Fin.cases pa (fun i => i.elim0)))) pP pO pP pp

set_predicate GhKWFibreRow / ghKWFibreRow_m (P O b t X i C) in M using Z.1, Z :=
  ⟪∀ p, p∈C ↔ p∈P ∧ ∃ u a, check_sat_l(b,X,u) ∧ check_sat_l(b,i,a) ∧
    ghKWForceBit_sat_l(P,O,t,u,a,p)⟫

include Z in
theorem gh_kw_fibre_row_law {P O b t X i C u a : M.Domain}
    (row : GhKWFibreRow (M:=M) P O b t X i C) (cx : Check_d M b X u) (ci : Check_d M b i a)
    (p : M.Domain) : M.mem p C ↔ M.mem p P ∧ Forces_d M P O P ghKWFirstBody
      ⟨fun j => [t,u,a].get j,fun _ => t⟩ p := by
  refine (row p).trans (and_congr_right fun _ => ⟨?_,fun h => ⟨u,a,cx,ci,h⟩⟩)
  rintro ⟨u',a',cx',ci',forced⟩
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b X u' u cx' cx
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b i a' a ci' ci
  exact forced

include Z in
theorem gh_kw_fibre_row_regular {P O b t X i C : M.Domain}
    (pre : Cond_order_d M P O P) (bp : M.mem b P) (name : Name_d M P t)
    (row : GhKWFibreRow (M:=M) P O b t X i C) : Regular_d M P O P (fun p => M.mem p C) := by
  obtain ⟨a,ci,na,_⟩ := zf_check_l M Z bp i
  obtain ⟨u,cx,nu,_⟩ := zf_check_l M Z bp X
  have law := gh_kw_fibre_row_law Z row cx ci
  have reg := forces_closed_regular_l pre Z ghKWFirstBody gh_kw_first_closed
    ⟨fun j => [t,u,a].get j,fun _ => t⟩
    (Fin.cases name (Fin.cases nu (Fin.cases na (fun j => j.elim0))))
  exact ⟨fun p q pp qp pc => (law q).mpr ⟨qp.1,reg.1 p q pp qp ((law p).mp pc).2⟩,
    fun p pp pn dense => (law p).mpr ⟨pp,reg.2 p pp pn (fun q qp => by
      obtain ⟨r,rq,rc⟩ := dense q qp
      exact ⟨r,rq,((law r).mp rc).2⟩)⟩⟩

#print axioms gh_kw_fibre_row_regular
end UltimateL.Intro.RankMarker
