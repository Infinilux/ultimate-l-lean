import ColumnSolovayChartSyntax
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def chartVector (n : Fin 8 → M.Domain) (v : Fin 5 → M.Domain) : Fin 13 → M.Domain :=
  fun i => if h : i.val<8 then n ⟨i.val,h⟩ else v ⟨i.val-8,by omega⟩

@[simp] theorem chartVector_name (n : Fin 8 → M.Domain) (v : Fin 5 → M.Domain) (i : Fin 8) :
    chartVector n v (nameSlots i)=n i := by simp [chartVector,nameSlots,i.isLt]
@[simp] theorem chartVector_literal (n : Fin 8 → M.Domain) (v : Fin 5 → M.Domain) (i : Fin 5) :
    chartVector n v (litSlots i)=v i := by simp [chartVector,litSlots]; omega

variable {w R f g E P T F : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (sub : M.MemberSubset E R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
      (Rd_entry_d a b P ↔ M.mem u v))

include real dc idx sub read in
theorem rowAt_read (v : Fin 13 → M.Domain) (a b : Fin 13)
    (vf : v 10=f) (vg : v 11=g) (ar : M.mem (v a) R) (br : M.mem (v b) R) :
    Rt_truth_d E R (rowAt a b) v ↔ GhRealRow Z w R P (v a) (v b) := by
  rw [rowAt,kc_rt_rename_truth_l]
  have eq : v ∘ (fun i : Fin 4 => [a,b,10,11].get i) = fun i => [v a,v b,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases vf (Fin.cases vg (fun i=>i.elim0)))))
  rw [eq]
  exact (gh_four_real_truth_dc Z real dc idx sub ar br gh_row_hc_t).trans
    (gh_row_hc_truth Z real idx ar br read)

include real idx sub read wf edge in
theorem raw_named_read (hne : ∃ a, M.mem a R)
    (ne : Nonempty {u // M.mem u T})
    {k m} (φ : Formula 1 k) (cl : φ.FreeClosed) (p q : Fin m) (slots : Fin k → Fin m)
    (v : Fin m → M.Domain) (vf : v p=f) (vg : v q=g)
    (η : Env (rt_model_l T ne) k) (rows : ∀ i, Rd_entry_d (v (slots i)) (η.bound i).val F) :
    Rt_truth_d E R (gh_real_raw_t φ cl p q slots) v ↔ Formula.satisfies η φ := by
  let L := smdl_structure_l J (R:=P) hne
  let ρ : Env L k := ⟨fun i => ⟨v (slots i),(wf.function.bound_l (rows i)).1⟩,
    fun _=>⟨hne.choose,hne.choose_spec⟩⟩
  obtain ⟨j,move,_,truth⟩ := collapse_formula Z hne wf (gh_forward_congr Z wf edge) ne
  have eq i : j (ρ.bound i) = η.bound i :=
    Subtype.ext ((fn0_function_l K wf.function).1.2 _ _ _ (move (ρ.bound i)) (rows i))
  exact (gh_real_raw_truth Z real idx sub read hne φ cl p q slots v vf vg ρ (fun _=>rfl)).trans
    ((truth φ ρ).trans (Formula.closed_env_l _ cl (funext eq)))

#print axioms rowAt_read
#print axioms raw_named_read
end EmptyBasis
end UltimateL.Intro.RankMarker
