import UltimateL_WoodinGHPathRelation

/-! The real output is read continuously from the branch. The
ordinal rank attached to the other coordinate plays no role in this
separation step. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R κ P δ A G T f g B L U x y i j a b c t r s n m u v p q z : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
variable (pr : M.IsCartesianProduct J P w κ) (outer : M.IsCartesianProduct J A P δ)
    (words : Fseq_space_d J w P G)
variable {l d : M.Domain → M.Domain} (co : GhCoordinates (M:=M) w l d)

variable (out : ∀ b, Fn0_d w w b → ∀ x, Rd_entry_d (M:=M) b x L ↔ x = l b)
    (code : ∀ b, Fn0_d w w b → ∀ u, Rd_entry_d (M:=M) b u U ↔ u = d b)

variable (graph : ∀ z x, Rd_entry_d (M:=M) z x B ↔ GhRankedPath (M:=M) w κ P δ A G T f g L U z x)

include co out code graph in
theorem gh_ranked_path_read :
    Rd_entry_d z x B ↔ Fn0_d w A z ∧ ∃ y r b c,
      Fn0_d w P y ∧ Fn0_d w δ r ∧ Td_zip_d y r z ∧
      Fn0_d w w b ∧ Fn0_d w κ c ∧ Td_zip_d b c y ∧ Branch_d G T y ∧
      x = l b ∧ GhPathRanks (M:=M) f g (d b) r := by
  refine (graph z x).trans ?_
  constructor
  · rintro ⟨zf,_,y,r,b,c,u,yf,rf,yr,bf,cf,bc,tt,bx,bu,rank⟩
    have eq := (code b bf u).mp bu
    subst u
    exact ⟨zf,y,r,b,c,yf,rf,yr,bf,cf,bc,tt,(out b bf x).mp bx,rank⟩
  rintro ⟨zf,y,r,b,c,yf,rf,yr,bf,cf,bc,tt,rfl,rank⟩
  exact ⟨zf,co.1.2.2 _ bf,y,r,b,c,d b,yf,rf,yr,bf,cf,bc,tt,
    (out b bf _).mpr rfl,(code b bf _).mpr rfl,rank⟩

include Z co out code graph in
theorem gh_ranked_path_apart : GhPathSeparates (M:=M) w B := by
  intro z x v zx ne
  obtain ⟨_,y,r,b,c,yf,rf,yr,bf,cf,bc,_,eq,_⟩ :=
    (gh_ranked_path_read co out code graph).mp zx
  subst x
  have diff : ∃ a, ¬ (M.mem a (l b) ↔ M.mem a v) :=
    Classical.byContradiction fun no => ne (Z.1.eq_of_same_members _ _
      fun a => Classical.byContradiction fun bad => no ⟨a,bad⟩)
  obtain ⟨a,bad⟩ := diff
  obtain ⟨n,nw,stable⟩ := co.1.2.1 b bf a
  refine ⟨n,nw,?_⟩
  intro t tv close
  obtain ⟨_,y',r',b',c',yf',rf',yr',bf',cf',bc',_,eq',_⟩ :=
    (gh_ranked_path_read co out code graph).mp tv
  subst v
  have mid := (gh_path_unpair Z yf rf yr yf' rf' yr' close).1
  exact bad (stable _ bf' (gh_path_unpair Z bf cf bc bf' cf' bc' mid).1)

#print axioms gh_ranked_path_read
#print axioms gh_ranked_path_apart
end UltimateL.Intro.RankMarker
