import UltimateL_WoodinGHUBGroundSelection

/-! Concentrate an old family of representative graphs on a *single*
stationary condition in the generic. No countability of the support of
the old measure is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBGraphDomain / ghUBGraphDomain_m (p g) in M :=
  ⟪∀ z, z ∈ p ↔ ∃ t, rd_entry0_sat_l(z,t,g)⟫

theorem gh_ub_common_domain {P X μ A W H : M.Domain} {G : M.Domain → Prop}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (complete : CompleteOn (M:=M) P μ)
    (large : M.mem A μ) (fam : M.IsSetFunctionFromTo I H A W)
    (nonempty : ∃ p, M.mem p P ∧ G p)
    (rows : ∀ u g, Rd_entry_d u g H → ∃ p, M.mem p P ∧ G p ∧ M.IsDomainOf I p g) :
    ∃ p B, G p ∧ M.mem B μ ∧ M.MemberSubset B A ∧
      ∀ u, M.mem u B → ∀ g, Rd_entry_d u g H → M.IsDomainOf I p g := by
  obtain ⟨Q,q⟩ := ZF.exists_powerSet Z X
  obtainₛ (point) L,fn,read := ⟪p ∈ P ↦ Y ∈ Q | ∀ u, u ∈ Y ↔ u ∈ X ∧
    (u ∉ A ∨ ∃ g, rd_entry0_sat_l(u,g,H) ∧ GhUBGraphDomain(p,g))⟫ using I
  case value =>
    intro p _
    obtainₛ Y,yr := ⟪u ∈ X | u ∉ A ∨ ∃ g, rd_entry0_sat_l(u,g,H) ∧ GhUBGraphDomain(p,g)⟫
    exact ⟨Y,(q _).mpr (fun u uy => ((yr u).mp uy).1),yr,
      fun Y' yr' => Z.1.eq_of_same_members _ _ (fun u => (yr u).trans (yr' u).symm)⟩
  obtain ⟨x,hx,point⟩ := UltimateL.Sealing.Measure.simultaneous Z ultra complete
    (fn0_of_function_l K fn) (fun Y hy => (q Y).mp hy)
  have choose : ∃ p, M.mem p P ∧ G p ∧ (¬ M.mem x A ∨ ∃ g, Rd_entry_d x g H ∧ M.IsDomainOf I p g) := by
    by_cases xa : M.mem x A
    · obtain ⟨g,_,xg⟩ := fam.2.2 x xa
      obtain ⟨p,hp,pg,dom⟩ := rows _ _ xg
      exact ⟨p,hp,pg,.inr ⟨g,xg,dom⟩⟩
    obtain ⟨p,hp,pg⟩ := nonempty
    exact ⟨p,hp,pg,.inl xa⟩
  obtain ⟨p,hp,pg,good⟩ := choose
  obtain ⟨Y,_,py⟩ := fn.2.2 p hp
  have readY := ((read p Y).mp py).2
  have ym := (point _ _ py).mp ((readY x).mpr ⟨hx,good⟩)
  obtain ⟨B,bm,ba,by'⟩ := ultra.1.2.2.2 _ _ large ym
  refine ⟨p,B,pg,bm,ba,?_⟩
  intro u ub g ug
  obtain ⟨g',ug',dom⟩ := ((readY u).mp (by' u ub)).2.resolve_left (fun no => no (ba u ub))
  exact (fam.1.2 _ _ _ ug ug').symm ▸ dom

#print axioms gh_ub_common_domain
end UltimateL.Intro.RankMarker
