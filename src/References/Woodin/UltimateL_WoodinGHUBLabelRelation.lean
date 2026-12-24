import UltimateL_WoodinGHUBAlignedOrder

/-! Compare ordinal labels by a *set* relation in the common extension.
External well-foundedness would be an invalid substitute. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K


include Z in
theorem gh_ub_ordinal_relation {S T L : M.Domain}
    (so : M.IsOrdinal S) (to' : M.IsOrdinal T)
    (total : ∀ x, M.mem x S → ∃ y, M.mem y T ∧ Rd_entry_d x y L)
    (onto : ∀ y, M.mem y T → ∃ x, M.mem x S ∧ Rd_entry_d x y L)
    (strict : ∀ x y x' y', Rd_entry_d x y L → Rd_entry_d x' y' L → (M.mem x x' ↔ M.mem y y'))
    (bounds : ∀ x y, Rd_entry_d x y L → M.mem x S ∧ M.mem y T) :
    S=T ∧ ∀ x y, Rd_entry_d x y L → x=y := by
  obtainₛ A,read := ⟪x ∈ S | ∃ y, rd_entry0_sat_l(x,y,L) ∧ ¬ (x = y)⟫
  have id x y (xy : Rd_entry_d x y L) : x=y := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,ua,least⟩ := KP.mem_minimal_exists_d K ⟨x,(read x).mpr ⟨(bounds _ _ xy).1,y,xy,ne⟩⟩
    obtain ⟨us,v,uv,neq⟩ := (read u).mp ua
    have vt := (bounds _ _ uv).2
    rcases KP.ordinal_trichotomy_l K (so.mem us) (to'.mem vt) with eq|lt|gt
    · exact neq eq
    · obtain ⟨t,ts,tu⟩ := onto u (to'.transitive v vt u lt)
      have hit := (strict _ _ _ _ tu uv).mpr lt
      exact least t ((read t).mpr ⟨ts,u,tu,fun h => KP.mem_irrefl_d K u (h ▸ hit)⟩) hit
    obtain ⟨t,_,tv⟩ := total v (so.transitive u us v gt)
    have hit := (strict _ _ _ _ tv uv).mp gt
    exact least v ((read v).mpr ⟨so.transitive u us v gt,t,tv,fun h => KP.mem_irrefl_d K v (h.symm ▸ hit)⟩) gt
  refine ⟨Z.1.eq_of_same_members S T fun x => ⟨?_,?_⟩,id⟩
  · intro xs
    obtain ⟨y,yt,xy⟩ := total x xs
    exact (id _ _ xy).symm ▸ yt
  intro xt
  obtain ⟨y,ys,yx⟩ := onto x xt
  exact id _ _ yx ▸ ys

theorem gh_ub_quotient_elementary {N : Structure.{0}} (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {X κ μ F α q : M.Domain}
    (quot : Rq_ordinal_quotient_d Z X κ μ F α q) :
    Rq_ordinal_quotient_d W (j X) (j κ) (j μ) (j F) (j α) (j q) := by
  let ρ : Env M 6 := ⟨fun l => [X,κ,μ,F,α,q].get l,fun _ => q⟩
  exact (rq_ordinal_spec_l W).mp
    ((rq_ordinal_spec_sat_l W (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      ((el _ (rq_ordinal_spec_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ρ).mp
        ((rq_ordinal_spec_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
          ((rq_ordinal_spec_l Z).mpr quot))))

theorem gh_ub_image_edge_read {N : Structure.{0}} (_W : N.Models ZF) (k : FullMap M N)
    {A B q : M.Domain} (fn : M.IsSetFunctionFromTo I q A B)
    {x y : N.Domain} (edge : Rd_entry_d x y (k.map q)) :
    ∃ u v, Rd_entry_d u v q ∧ k.map u=x ∧ k.map v=y := by
  obtain ⟨p,hp,pq⟩ := edge
  obtain ⟨b,bq,rfl⟩ := (k.full q p).mp pq
  obtain ⟨u,v,bu⟩ := fn.1.1 b bq
  obtain ⟨ux,vy⟩ := kpair_injective_l N (image_kpair_l k.map k.full bu) hp
  exact ⟨u,v,⟨b,bu,bq⟩,ux,vy⟩

#print axioms gh_ub_ordinal_relation
end UltimateL.Intro.RankMarker
