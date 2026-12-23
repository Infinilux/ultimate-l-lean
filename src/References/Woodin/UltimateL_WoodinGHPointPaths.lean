import UltimateL_WoodinGHPointEdges
import UltimateL_WoodinGHProgramUpdate

/-! Coding a finite path by one real preserves homogeneous representability of the program rows. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {δ₀ : M.Domain → M.Domain} (out : ∀ x, Fn0_d w w x → Rd_entry_d z (δ₀ x) x)

variable (base : GhBinaryTest Z w R θ (fun u v => Rd_entry_d u v D))
    (edge : GhBinaryTest Z w R θ (fun u v => Rd_entry_d u v E))

include real ad dc th np zw coord top out edge in
theorem gh_pc_edges (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => ∀ i, M.mem i (δ₀ (β x)) → GhRunEdge Z w R N E (α x) i) := by
  have a := gh_real_comp Z real na coord.1
  have b := gh_real_comp Z real nb coord.1
  have p := gh_pc_imp Z real ad dc th
    (gh_pc_less Z real ad dc th zw top out coord.2.1 b)
    (gh_pc_edge Z real ad dc th np zw coord top out edge a coord.2.1)
  apply gh_pc_congr Z (gh_pc_all_nat Z real ad dc th zw coord out (body := fun x i =>
    M.mem i (δ₀ (β x)) → GhRunEdge Z w R N E (α x) i) p)
  intro x xf
  have bf := nb.2.2 x xf
  have nw := (bf.bound_l (out _ bf)).2
  exact ⟨fun h i hi => h i ((real.1.isOrdinal K).transitive _ nw i hi) hi,fun h i _ => h i⟩

include real ad dc th np zw coord top base edge in
set_option maxHeartbeats 1600000 in
theorem gh_pc_reaches : GhBinaryTest Z w R θ (GhFiniteRun Z w R N D E z) := by
  intro α β na nb
  obtain ⟨δ₀,out⟩ := gh_digit_read zw
  let ok x s n := GhUnpack Z w N s n (α x) ∧ GhRunBase Z w R N D z s (β x) ∧
    ∀ i, M.mem i n → GhRunEdge Z w R N E s i
  refine gh_pc_ex Z real ad dc th coord (body := fun x s => ∃ n, M.mem n w ∧ ok x s n) ?_
  refine gh_pc_exists_nat Z real ad dc th zw coord out (body := fun u n => ok (l u) (r u) n) ?_
  have ll := gh_real_comp Z real coord.1 coord.1
  have rl := gh_real_comp Z real coord.2.1 coord.1
  exact gh_pc_and Z real ad dc th
    (gh_pc_lookup Z real ad dc th np zw top out rl coord.2.1 (gh_real_comp Z real na ll))
    (gh_pc_and Z real ad dc th
      (gh_pc_base Z real ad dc th np zw coord top base rl (gh_real_comp Z real nb ll))
      (gh_pc_edges Z real ad dc th np zw coord top out edge rl coord.2.1))

include real ad dc th coord top base edge in
theorem gh_pc_program_rows :
    ∃ U, GhProgramRows (M := M) R D E U ∧ GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U) := by
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨U,rows,read⟩ := gh_finite_rows Z real np zero zw D E
  refine ⟨U,rows,?_⟩
  intro α β na nb
  apply gh_pc_congr Z (gh_pc_reaches Z real ad dc th np zw coord top base edge na nb)
  intro x xf
  exact (read _ _ ((real.2 _).mpr (fn0_function_l K (na.2.2 x xf)))
    ((real.2 _).mpr (fn0_function_l K (nb.2.2 x xf)))).symm

#print axioms gh_pc_edges
#print axioms gh_pc_reaches
#print axioms gh_pc_program_rows
end UltimateL.Intro.RankMarker
