import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHVoteRootCoherence

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- No separate topological coding of the label set is needed. In a
transitive carrier with a nonempty element, every label for a value is
incident to an edge, including labels for the empty set. -/
theorem gh_presented_core_domain_of_incidence {w R θ f g E L P W H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pres : GhPresented Z w R θ E) (core : Wc_map_d L P W H)
    (lr : M.MemberSubset L R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (ends : ∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L)
    (edge : ∀ a b u v, Rd_entry_d a u H → Rd_entry_d b v H →
      (Rd_entry_d a b P ↔ M.mem u v))
    (nontrivial : ∃ y, M.mem y W ∧ ∃ z, M.mem z y) :
    GhPointclass Z w R θ (fun a => M.mem a L) := by
  obtainₛ Wne,wn := ⟪v ∈ W | ∃ x, x ∈ v⟫
  obtain ⟨y,ym,min⟩ := KP.mem_minimal_exists_d K
    (show ∃ z, M.mem z Wne from nontrivial.imp (fun z h => (wn z).mpr h))
  obtain ⟨yw,z,zy⟩ := (wn y).mp ym
  have emp v (vz : M.mem v z) : False := min z ((wn z).mpr
    ⟨core.transitive y yw z zy,v,vz⟩) zy
  have inc a : (∃ b, M.mem b R ∧ (Rd_entry_d a b P ∨ Rd_entry_d b a P)) ↔ M.mem a L := by
    constructor
    · rintro ⟨b,_,h|h⟩
      · exact (ends a b h).1
      · exact (ends b a h).2
    · intro al
      obtain ⟨u,uw,au⟩ := core.function.2.1 a al
      by_cases ex : ∃ v, M.mem v u
      · obtain ⟨v,vu⟩ := ex
        obtain ⟨b,bl,bv⟩ := core.onto v (core.transitive u uw v vu)
        exact ⟨b,lr b bl,.inr ((edge b a v u bv au).mpr vu)⟩
      · have eq : u = z := Z.1.eq_of_same_members _ _ (fun v =>
          iff_of_false (fun vu => ex ⟨v,vu⟩) (emp v))
        obtain ⟨b,bl,by'⟩ := core.onto y yw
        exact ⟨b,lr b bl,.inl ((edge a b u y au by').mpr (eq.symm ▸ zy))⟩
  have pc : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres read
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  exact gh_pc_congr Z (gh_pc_ex Z real ad dc th co
    (body := fun a b => Rd_entry_d a b P ∨ Rd_entry_d b a P)
    (gh_pc_or Z real ad dc th (pc co.1 co.2.1) (pc co.2.1 co.1))) (fun a _ => inc a)

theorem gh_incident_core_totalized {w R θ f g E L P W H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (pres : GhPresented Z w R θ E) (core : Wc_map_d L P W H)
    (lr : M.MemberSubset L R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (ends : ∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L)
    (edge : ∀ a b u v, Rd_entry_d a u H → Rd_entry_d b v H →
      (Rd_entry_d a b P ↔ M.mem u v))
    (nontrivial : ∃ y, M.mem y W ∧ ∃ z, M.mem z y)
    (mark : GhLiteralAnchors (M := M) w R f g H) :
    GhNativeCarrier Z w R θ f g W := by
  obtain ⟨y,yw,n⟩ := nontrivial
  obtain ⟨d,dl,_⟩ := core.onto y yw
  exact gh_totalize_presented_core Z real ad dc th idx lr
    (gh_presented_core_domain_of_incidence Z real ad dc th pres core lr read ends edge ⟨y,yw,n⟩)
    ⟨d,dl⟩ pres core read edge mark

#print axioms gh_presented_core_domain_of_incidence
#print axioms gh_incident_core_totalized
end UltimateL.Intro.RankMarker
