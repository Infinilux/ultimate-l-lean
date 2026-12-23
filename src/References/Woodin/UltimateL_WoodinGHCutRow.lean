import UltimateL_WoodinGHCutFiber
import UltimateL_WoodinGHRankChart

/-! Each column uses one finite-run comparison and one exact-rank test. -/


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

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

variable (runs : ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
    ∀ E, GhCutEdges Z w R η F P a b t u i E →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y))

variable (less : GhBinaryTest Z w R θ (GhCutLess (M := M) η F o))

include real ad dc th np zw coord spl top ord rank eval onto emits runs less in
set_option maxHeartbeats 2200000 in
theorem gh_pc_cut_row (ot : M.mem o η) (v : M.Domain) :
    GhPointclass Z w R θ (fun p => GhMarkedRow Z w R F U v p o) := by
  obtain ⟨E,edges⟩ := gh_cut_edges Z w R η F P a b t u o
  have base : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y D) :=
    gh_pc_restrict Z real emits (gh_pc_emit Z real ad dc th coord spl top a)
  have edge : GhBinaryTest Z w R θ (fun p q => Rd_entry_d p q E) :=
    gh_pc_restrict Z real (gh_cut_read Z edges)
      (gh_pc_cut_step Z real ad dc th coord spl top ord rank eval less a b t u)
  let ok p y := GhFiniteRun Z w R N D E z p y ∧ Rd_entry_d y o F ∧ r y = v
  have prog := gh_pc_reaches Z real ad dc th np zw coord top base edge coord.1 coord.2.1
  have fiber := gh_pc_cut_fiber Z real ad dc th coord top ord rank onto less ot coord.2.1
  have tag := gh_pc_const Z real ad dc th top (gh_real_comp Z real coord.2.1 coord.2.1) v
  have localRead := gh_pc_and Z real ad dc th prog (gh_pc_and Z real ad dc th fiber tag)
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord (body := ok) localRead)
  intro p pf
  have pr := (real.2 _).mpr (fn0_function_l K pf)
  refine exists_congr fun y => and_congr_right fun yr => ?_
  have yf := fn0_of_function_l K ((real.2 _).mp yr)
  constructor
  · rintro ⟨run,yo,eq⟩
    exact ⟨(runs p y pr yr o yo E edges).mpr run,yo,
      _,(real.2 _).mpr (fn0_function_l K (coord.1.2.2 y yf)),eq ▸ spl y yf⟩
  · rintro ⟨py,yo,x,_,h⟩
    exact ⟨(runs p y pr yr o yo E edges).mp py,yo,(gh_split_eq Z real.1 (spl y yf) h).2⟩

include real coord spl less in
theorem gh_lift_cut_less (lift : GhLiftedRank Z w R η F G) :
    GhBinaryTest Z w R θ (GhCutLess (M := M) η G o) := by
  intro α β na nb
  apply gh_pc_congr Z (less (gh_real_comp Z real coord.1 na) (gh_real_comp Z real coord.1 nb))
  intro x xf
  have law p (pf : Fn0_d w w p) := lift.2.2 p _ _ ((real.2 _).mpr (fn0_function_l K pf))
    ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf)))
    ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf))) (spl p pf)
  exact exists_congr fun i => and_congr_right fun _ =>
    and_congr (law _ (na.2.2 x xf) i).symm (exists_congr fun j => and_congr_right fun _ =>
      and_congr (law _ (nb.2.2 x xf) j).symm Iff.rfl)

#print axioms gh_pc_cut_row
#print axioms gh_lift_cut_less
end UltimateL.Intro.RankMarker
