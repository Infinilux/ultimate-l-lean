import UltimateL_WoodinGHPathLive

/-! Finite approximation on an arbitrary alphabet. The edges code
full paths and their outputs. Both the limit condition and the ability to
separate one output are verified separately for the concrete paths. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

def GhPathLimit (w A F : M.Domain) : Prop :=
  ∀ f, Fn0_d w A f → (∀ n, M.mem n w →
    ∃ g x, Rd_entry_d g x F ∧ GhNear (M:=M) n f g) → ∃ x, Rd_entry_d f x F

def GhPathSeparates (w F : M.Domain) : Prop :=
  ∀ f x y, Rd_entry_d f x F → x ≠ y → ∃ n, M.mem n w ∧
    ∀ g, Rd_entry_d g y F → ¬ GhNear (M:=M) n f g

include Z in
theorem gh_path_near (pf : Fn0_d n A p) (ff : Fn0_d w A f) (gf : Fn0_d w A g)
    (pf' : M.MemberSubset p f) (pg : M.MemberSubset p g) : GhNear (M:=M) n f g := by
  have law {a} (af : Fn0_d w A a) (pa : M.MemberSubset p a) :=
    (ds_restrict_iff_l J (fn0_function_l K pf) (fn0_function_l K af).1).mpr pa
  intro i h v
  have eq {a} (af : Fn0_d w A a) (pa : M.MemberSubset p a) :
      Rd_entry_d i v p ↔ Rd_entry_d i v a :=
    ((law af pa).2 i v).trans (and_iff_right h)
  exact (eq ff pf').symm.trans (eq gf pg)

include Z in
theorem gh_path_below (pf : Fn0_d n A p) (tf : Fn0_d m A t)
    (ff : Fn0_d w A f) (ps : M.MemberSubset p f) (ts : M.MemberSubset t f)
    (nm : M.MemberSubset n m) : M.MemberSubset p t := by
  have law := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K ff).1).mpr ts
  intro a ap
  obtain ⟨i,hi,v,_,pair⟩ := pf.1 a ap
  obtain ⟨b,be,bt⟩ := ((law.2 i v).mpr ⟨nm i hi,⟨a,pair,ps _ ap⟩⟩)
  exact J.unique be pair ▸ bt

include Z hw in
theorem gh_path_bound (nw : M.mem n w) (mw : M.mem m w) :
    ∃ l, M.mem l w ∧ M.MemberSubset n l ∧ M.MemberSubset m l := by
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem nw) (ow.mem mw) with eq|lt|gt
  · subst m
    exact ⟨n,nw,fun _ => id,fun _ => id⟩
  · exact ⟨m,mw,(ow.mem mw).transitive.memberSubset lt,fun _ => id⟩
  exact ⟨n,nw,fun _ => id,(ow.mem nw).transitive.memberSubset gt⟩

include Z hw in
theorem gh_path_restrict (nw : M.mem n w) (ff : Fn0_d w A f) :
    ∃ p, Fn0_d n A p ∧ M.MemberSubset p f := by
  obtain ⟨p,pf,res,_⟩ := ds_prefix_l J Z hw (fn0_function_l K ff) nw
  exact ⟨p,fn0_of_function_l K pf,(ds_restrict_iff_l J pf (fn0_function_l K ff).1).mp res⟩

#print axioms gh_path_near
#print axioms gh_path_below
#print axioms gh_path_bound
#print axioms gh_path_restrict
end UltimateL.Intro.RankMarker
