import UltimateL_WoodinGHUnionExit
import UltimateL_WoodinGHConeBound

/-! The first failing length is below Theta, with real codes for all finite-word subsets. -/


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

variable {C S Y ρ σ ν τ δ₁ ξ h₀ : M.Domain}
    (ok : M.IsOrdinal κ)
    (below : M.MemberSubset κ η)

variable (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (cells : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

include th ok in
theorem gh_local_norm_below (localNorm : GhLocalNorm Z w R θ κ) : M.mem κ θ := by
  obtain ⟨_,F,_,le,fn,onto,_⟩ := localNorm
  rcases KP.ordinal_trichotomy_l K ok th.1 with e|kt|tk
  · exact (gh_no_real_hit Z th (D := F) (fun j jt => onto j (le j (e.symm ▸ jt))) fn.1.2).elim
  · exact kt
  exact (gh_no_real_hit Z th (D := F)
    (fun j jt => onto j (le j (ok.transitive _ tk j jt))) fn.1.2).elim

include real ad dc th ok small in
set_option maxHeartbeats 1600000 in
theorem gh_exit_package (bad : ¬ GhUnionClosed Z w R θ κ) :
    M.IsInfiniteCardinal J w κ ∧ M.mem κ θ ∧ GhLocalNorm Z w R θ κ ∧
      (∀ X, M.CardinalLessOrEqual J X κ → GhPlainChart Z w R θ X) ∧
      ∀ P, M.CardinalLessOrEqual J P κ → ∀ D, Fseq_space_d J w P D → GhPlainChart Z w R θ D := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro W each A all
  apply Classical.byContradiction
  intro miss
  have inf := gh_union_infinite Z real ad dc th ok small each all miss
  have norm := gh_exit_norm Z real ad dc th ok small each all miss
  have charts X (size : M.CardinalLessOrEqual J X κ) := gh_exit_chart Z real ad dc th
    ok small each all miss size
  exact no ⟨inf,gh_local_norm_below Z th ok norm,norm,charts,
    fun _ size D space => charts D (ZF.fseq_bound_l J Z real.1 inf size space)⟩

include Z in
theorem gh_first_union {Λ : M.Domain} (o : M.IsOrdinal Λ) (bad : ¬ GhUnionClosed Z w R θ Λ) :
    ∃ κ, M.IsOrdinal κ ∧ M.MemberSubset κ Λ ∧ ¬ GhUnionClosed Z w R θ κ ∧
      ∀ i, M.mem i κ → GhUnionClosed Z w R θ i := by
  obtain ⟨s,os,succ⟩ := KP.ordinal_successor_l K o
  obtainₛ X,get := ⟪i ∈ s | ¬ GhUnionClosed(w,R,θ,i)⟫
  obtain ⟨κ,kx,min⟩ := KP.mem_minimal_exists_d K ⟨Λ,(get Λ).mpr ⟨succ.predecessor_mem,bad⟩⟩
  obtain ⟨ks,fail⟩ := (get κ).mp kx
  refine ⟨κ,os.mem ks,?_,fail,fun i ik => Classical.byContradiction fun h =>
    min i ((get i).mpr ⟨os.transitive _ ks i ik,h⟩) ik⟩
  rcases (succ κ).mp ks with lt|eq
  · exact o.transitive.memberSubset lt
  · obtain rfl := Z.1.eq_of_same_members _ _ eq
    exact fun _ h => h

#print axioms gh_local_norm_below
#print axioms gh_exit_package
#print axioms gh_first_union
end UltimateL.Intro.RankMarker
