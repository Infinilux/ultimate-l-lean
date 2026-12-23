import UltimateL_WoodinGHUnionHeightLaw
import UltimateL_WoodinGHTotalAdjunction

/-! The transitive quotient carriers are themselves members of the union. Adjoining a uniformly definable family of subsets also produces a carrier, with no distinguished names required for literal reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

include real idx ad dc th in
set_option maxHeartbeats 2600000 in
theorem gh_union_adjoin {rel rule : M.Domain → M.Domain → Prop} {u : M.Domain → M.Domain}
    (wc : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (rel a b ↔ M.mem x y))
    (sub : ∀ k, M.mem k R → M.MemberSubset (u k) T)
    (read : ∀ k b y, M.mem k R → Rd_entry_d b y F → (rule k b ↔ M.mem y (u k)))
    (ep : GhBinaryTest Z w R θ rel) (bp : GhBinaryTest Z w R θ rule) :
    ∃ V, GhSCSQuotient Z w R f g V ∧ (∀ x, M.mem x V ↔ M.mem x T ∨ ∃ k, M.mem k R ∧ x = u k) := by
  obtain ⟨V,B,Q,H,pres,law,wf,rd,edge',_⟩ :=
    gh_adjoin_subset_family_total Z real ad dc th idx wc edge sub read @ep @bp
  have pq : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b Q) :=
    gh_presented_edges_pc Z real ad dc th pres rd
  exact ⟨V,gh_union_of_binary Z real idx ad dc th wf.transitive (fn0_function_l K wf.function)
    wf.onto (test:=fun a b => Rd_entry_d a b Q) @pq edge',law⟩

include real idx ad dc un in
theorem gh_union_carrier_member (q : GhSCSQuotient Z w R f g T) : M.mem T U := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  obtain ⟨P,F,_,B,wc,_,s,edge,read,_⟩ := (gh_parameter_carrier_iff Z real idx).mp q
  have p := (gh_martin_two_suslin Z real ad dc th s).1
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    gh_presented_edges_pc Z real ad dc th p read
  have bp : GhBinaryTest Z w R θ (fun _ _ => True) := fun _ _ => gh_pc_unconditional_top Z real ad dc th
  obtain ⟨V,v,law⟩ := gh_union_adjoin Z real idx ad dc th (u:=fun _ => T) wc edge
    (fun _ _ _ => id) (rule:=fun _ _ => True)
    (fun _ _ _ _ h => iff_of_true trivial (wc.function.bound_l h).2) @ep @bp
  exact (un T).mpr ⟨V,(law T).mpr (.inr ⟨f,(real.2 f).mpr (fn0_function_l K idx.fst),rfl⟩),v⟩

#print axioms gh_union_adjoin
#print axioms gh_union_carrier_member
end UltimateL.Intro.RankMarker
