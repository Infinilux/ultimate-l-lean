import UltimateL_WoodinIssue30TailMove
/-!
# Forcing reduction to a checked restriction of the condition

The prefix need not be empty. For any old names, the truth of the
question in an actual generic is equivalent to a forcing witness
inside its prefix, with the forcing relation still that of the full poset.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

variable {s t r u v : M.Domain}

variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ)
variable {o : M.Domain}
variable (empty : ∀ x, ¬ M.mem x o) (star : StarName Z w o δ P r)
include Z L hw od small card kd empty star

theorem StarName.tail_force {l n} (φ : Formula l n) (closed : φ.FreeClosed) (ρ : Env M n)
    (params : ∀ i, ρ.bound i = r ∨ Name_d M B (ρ.bound i))
    (hp : M.mem p P) (cut : M.IsRestrictionOf I a p A) :
    Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ a := by
  have sub := ((as_standard Z).mpr small).subset ((as_standard Z).mpr L)
    (od.transitive _ kd)
  have ha := sub _ (cut_mem Z L small card hp cut)
  have names i : Name_d M P (ρ.bound i) := (params i).elim
    (fun eq => eq.symm ▸ star.1) (fun h => name_conditions_mono_l sub h)
  have regular := forces_closed_regular_l (Levy.poset Z L) Z φ closed ρ names
  have nz {q} (hq : M.mem q P) : q ≠ P := fun eq => KP.mem_irrefl_d k P (eq ▸ hq)
  have pa := (L.order p a).mpr ⟨hp,ha,restrict_sub Z cut⟩
  refine ⟨fun forced => regular.2 a ha (nz ha) fun q hq => ?_,regular.1 a p ha ⟨hp,nz hp,pa⟩⟩
  obtain ⟨T,s,auto,fix,ps,v,vs,vq⟩ := tail_move Z L hw od small card kd hp cut hq
  have move i : Nmap_d M T (ρ.bound i) (ρ.bound i) :=
    (params i).elim (fun eq => eq.symm ▸ StarName.fixed Z L hw od empty star auto)
      (fix_old_name Z L hw od small card kd auto fix)
  have transported := (aut_forces_closed_l Z auto φ closed ρ ρ names move ps).mp forced
  exact ⟨v,⟨vs.1,vs.2.1,vq⟩,regular.1 s v (auto.domain p s ps).2 vs transported⟩

theorem StarName.tail_truth {G} (gen : Generic_d M P R P G)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env M n)
    (params : ∀ i, ρ.bound i = r ∨ Name_d M B (ρ.bound i))
    (η : Env (extension_l M Z P R P G) n)
    (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    Formula.satisfies η φ ↔ ∃ a, M.mem a B ∧ G a ∧ Forces_d M P R P φ ρ a := by
  have truth := forcing_closed_truth_l Z (Levy.poset Z L) gen φ closed ρ η values
  refine ⟨fun valid => ?_,fun ⟨a,_,ga,fa⟩ => truth.mp ⟨a,ga,fa⟩⟩
  obtain ⟨p,gp,forced⟩ := truth.mpr valid
  have hp := (gen.proper p gp).1
  obtain ⟨a,cut⟩ := ZF.exists_restriction Z I p A
  have ha := shrink Z L hp (restrict_sub Z cut)
  exact ⟨a,cut_mem Z L small card hp cut,
    gen.upward p a gp ha ((L.order p a).mpr ⟨hp,ha,restrict_sub Z cut⟩),
    (StarName.tail_force Z L hw od small card kd empty star φ closed ρ params hp cut).mp forced⟩

#print axioms StarName.tail_force
#print axioms StarName.tail_truth
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
