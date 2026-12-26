import UltimateL_WoodinGHFirstGap

/-! Base labels and successor labels control the first gap. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable (seq : M.IsRecursiveSequence J (GhNewLabels Z ω R F a b t T) H θ)
variable (kt : M.mem κ θ) (gap : GhGap (M := M) R H κ)

include seq kt gap in
theorem gh_gap_earlier {z} (zr : M.mem z R)
    (enable : ∀ L, M.IsRestrictionOf J L H κ → M.IsDomainOf J κ L → GhEnabled Z ω R F a b t T L z) :
    ∃ i, M.mem i κ ∧ ∃ L, M.IsRestrictionOf J L H i ∧ M.IsDomainOf J i L ∧
      GhEnabled Z ω R F a b t T L z := by
  obtain ⟨L,cut,dom,law⟩ := gh_stage_step Z seq kt
  have prior : ∃ i, GhAtStage (M := M) L z i := Classical.byContradiction fun no =>
    gap.1 ⟨z,zr,(law z).mpr ⟨zr,no,enable L cut dom⟩⟩
  obtain ⟨i,h⟩ := prior
  obtain ⟨ik,g⟩ := (gh_stage_restrict Z cut).mp h
  obtain ⟨Y,r,d,l⟩ := gh_stage_step Z seq (seq.1.1.transitive κ kt i ik)
  exact ⟨i,ik,Y,r,d,((l z).mp g).2.2⟩

include seq kt gap real tags in
theorem gh_gap_misses_base
    (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    {x} (xr : M.mem x R) (xk : Rd_entry_d x κ F) : False := by
  obtain ⟨z,zr,h⟩ := gh_split_pair Z real tags.ar xr
  obtain ⟨i,ik,L,_,dom,early⟩ := gh_gap_earlier Z seq kt gap zr
    (fun _ _ d => .inl ⟨x,xr,h,κ,xk,d⟩)
  rcases early with ⟨y,_,g,j,yj,d⟩ | ⟨_,_,g,_⟩ | ⟨_,_,_,_,g,_⟩
  · obtain rfl := (gh_split_eq Z real.1 g h).2
    have eq := Structure.IsDomainOf.eq Z.1 dom (show M.IsDomainOf J j L from d)
    exact KP.mem_irrefl_d K κ ((eq.trans (fn _ _ _ yj xk)) ▸ ik)
  · exact tags.at' (gh_split_eq Z real.1 h g).1
  · exact gh_tag_ne Z real.1 (Ne.symm tags.ab) g h

include seq kt gap real tags in
theorem gh_gap_larger (j) (jk : M.mem j κ) : ∃ i, M.mem i κ ∧ M.mem j i := by
  obtain ⟨x,xr,hx⟩ := gap.2 j jk
  obtain ⟨z,zr,h⟩ := gh_split_pair Z real tags.tr xr
  obtain ⟨i,ik,L,cut,_,early⟩ := gh_gap_earlier Z seq kt gap zr
    (fun _ r _ => .inr (.inl ⟨x,xr,h,j,(gh_stage_restrict Z r).mpr ⟨jk,hx⟩⟩))
  rcases early with ⟨_,_,g,_⟩ | ⟨_,_,g,l,hl⟩ | ⟨_,_,_,_,g,_⟩
  · exact (tags.at' (gh_split_eq Z real.1 g h).1).elim
  · obtain rfl := (gh_split_eq Z real.1 g h).2
    obtain ⟨li,m⟩ := (gh_stage_restrict Z cut).mp hl
    exact ⟨i,ik,gh_label_stage_unique Z seq m hx ▸ li⟩
  · exact (gh_tag_ne Z real.1 tags.bt g h).elim

include Z in
theorem gh_prior_cut {G L j i} (cut : M.IsRestrictionOf J L H i) (sub : M.MemberSubset j i) :
    GhPrior (M := M) R L j G ↔ GhPrior (M := M) R H j G := by
  constructor
  · intro h z
    refine (h z).trans ⟨?_,?_⟩
    · rintro ⟨x,xr,l,lj,p,g⟩
      exact ⟨x,xr,l,lj,p,((gh_stage_restrict Z cut).mp g).2⟩
    · rintro ⟨x,xr,l,lj,p,g⟩
      exact ⟨x,xr,l,lj,p,(gh_stage_restrict Z cut).mpr ⟨sub l lj,g⟩⟩
  · intro h z
    refine (h z).trans ⟨?_,?_⟩
    · rintro ⟨x,xr,l,lj,p,g⟩
      exact ⟨x,xr,l,lj,p,(gh_stage_restrict Z cut).mpr ⟨sub l lj,g⟩⟩
    · rintro ⟨x,xr,l,lj,p,g⟩
      exact ⟨x,xr,l,lj,p,((gh_stage_restrict Z cut).mp g).2⟩

#print axioms gh_gap_earlier
#print axioms gh_gap_misses_base
#print axioms gh_gap_larger
#print axioms gh_prior_cut
end UltimateL.Intro.RankMarker
