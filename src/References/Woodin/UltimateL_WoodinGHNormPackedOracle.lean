import UltimateL_WoodinGHRealTableFusion
import UltimateL_WoodinGHNormCertificateDiagram
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Actual tags keep the graph and the unique internally chosen names
disjoint. Replacing names therefore need not change external row indices. -/
theorem gh_norm_pack_oracle_lanes {w R f g D m : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dr : M.MemberSubset D R) (mr : M.mem m R) :
    ∃ H, M.MemberSubset H R ∧
      (∀ u, M.mem u R → (M.mem u D ↔
        Rt_truth_d H R gh_real_edge_t (fun i => [u,f,f,g].get i))) ∧
      (∀ u, M.mem u R → (u=m ↔
        Rt_truth_d H R gh_real_edge_t (fun i => [u,g,f,g].get i))) := by
  obtainₛ H,law := ⟪c ∈ R | (∃ u ∈ D, GhCodePair(w,f,g,u,f,c)) ∨ GhCodePair(w,f,g,m,g,c)⟫
  have sub : M.MemberSubset H R := fun c ch => ((law c).mp ch).1
  have rf u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  have ne := gh_index_distinct Z real.1 idx
  refine ⟨H,sub,?_,?_⟩
  · intro u ur
    rw [gh_real_edge_truth Z real idx.fst sub]
    constructor
    · intro ud
      obtain ⟨c,uc⟩ := gh_codePair_exists Z real.1 idx (rf u ur) idx.fst
      exact ⟨c,uc,(law c).mpr ⟨(real.2 c).mpr (fn0_function_l K uc.1),.inl ⟨u,ud,uc⟩⟩⟩
    · rintro ⟨c,uc,ch⟩
      rcases ((law c).mp ch).2 with ⟨v,vd,vc⟩|mc
      · exact ((gh_codePair_inj Z idx (rf u ur) idx.fst (rf v (dr v vd)) idx.fst uc vc).1).symm ▸ vd
      · exact (ne (gh_codePair_inj Z idx (rf u ur) idx.fst (rf m mr) idx.snd uc mc).2).elim
  · intro u ur
    rw [gh_real_edge_truth Z real idx.fst sub]
    constructor
    · rintro rfl
      obtain ⟨c,uc⟩ := gh_codePair_exists Z real.1 idx (rf u ur) idx.snd
      exact ⟨c,uc,(law c).mpr ⟨(real.2 c).mpr (fn0_function_l K uc.1),.inr uc⟩⟩
    · rintro ⟨c,uc,ch⟩
      rcases ((law c).mp ch).2 with ⟨v,vd,vc⟩|mc
      · exact (ne (gh_codePair_inj Z idx (rf v (dr v vd)) idx.fst (rf u ur) idx.snd vc uc).2).elim
      · exact (gh_codePair_inj Z idx (rf u ur) idx.snd (rf m mr) idx.snd uc mc).1

#print axioms gh_norm_pack_oracle_lanes
end UltimateL.Intro.RankMarker
