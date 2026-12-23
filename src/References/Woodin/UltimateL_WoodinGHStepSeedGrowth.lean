import UltimateL_WoodinGHEchoGrowth

/-! Cover an arbitrary point of the true carrier together with the entire old range.
Only A must be fixed by the collapse. The point need not be hereditarily countable. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

include hw dc in
set_option maxHeartbeats 2600000 in
theorem gh_step_seed_growth (tt : M.TransitiveSet T) (ta : M.TransitiveSet A)
    (seed : M.mem s T) (at' : M.MemberSubset A T) (sa : M.CardinalLessOrEqual J A w)
    (old : GhHullMap Z w T U B j) :
    ∃ C k f t, Rd_entry_d t s k ∧ GhHullMap Z w T A C k ∧ GhEchoElem Z w B C f ∧
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z k → Rd_entry_d x z j := by
  have orig : GhEchoElem Z w B T j := old.2.2.2.2
  have ij := gh_echo_elem_inj Z orig
  obtain ⟨P,pt,sp,ran⟩ := gh_echo_range Z ij old.2.1
  obtainₛ L,both := ⟪A ∪ P⟫
  have lt : M.MemberSubset L T := fun y yl => ((both y).mp yl).elim (at' y) (pt y)
  obtainₛ D,ins := ⟪L ∪ {s}⟫
  have dt : M.MemberSubset D T := by
    intro y yd
    rcases (ins y).mp yd with yl|rfl
    · exact lt y yl
    exact seed
  have sd := ZF.countable_insert_l J Z hw (ZF.countable_union_two_l J Z hw sa sp both) ins
  obtain ⟨c,R,mt,read⟩ := smdl_membership_l J Z ⟨s,seed⟩
  obtain ⟨N,d,S,sub,dn,⟨e,einj⟩,el⟩ := gh_countable_elementary Z hw dc mt
    ⟨s,(ins s).mpr (.inr rfl)⟩ dt sd
  have ln : M.MemberSubset L N := fun z zl => dn z ((ins z).mpr (.inl zl))
  obtain ⟨C,F,k,m,Q,tc,iso,bij,inv,mc,emb⟩ :=
    selem_collapse_l Z hw tt ⟨mt,read⟩ sub el
  have an : M.MemberSubset A N := fun x xa => ln _ ((both x).mpr (.inl xa))
  have fixes (x) (xa : M.mem x A) : M.mem x C ∧ Rd_entry_d x x k := by
    obtain ⟨y,yc,xy⟩ := iso.function.2.1 x (an x xa)
    obtain rfl := mc_fixed_transitive_l (ZF.models_kpi_l Z) ta an xa
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tc xy)
    exact ⟨yc,(inv x x).mpr xy⟩
  obtainₛ (point) f,fn,law := ⟪x ∈ B ↦ y ∈ C |
    ∃ z, rd_entry0_sat_l(x,z,j) ∧ rd_entry0_sat_l(y,z,k)⟫ using J
  case value =>
    intro x xb
    obtain ⟨z,_,xz⟩ := ij.1.2.2 x xb
    obtain ⟨y,yc,yz⟩ := bij.2 z (ln z ((both z).mpr (.inr (ran x z xz))))
    refine ⟨y,yc,⟨z,xz,yz⟩,?_⟩
    rintro y' ⟨z',xz',yz'⟩
    obtain rfl := ij.1.1.2 x z z' xz xz'
    exact bij.1.2 y y' z yz yz'
  have comm x y z (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z k) : Rd_entry_d x z j := by
    obtain ⟨a,xa,ya⟩ := ((law x y).mp xy).2
    exact bij.1.1.1.2 y a z ya yz ▸ xa
  have fresh : GhEchoElem Z w C T k := ⟨m,Q,c,R,mc,⟨mt,read⟩,emb⟩
  obtain ⟨t,_,ts⟩ := bij.2 s (dn s ((ins s).mpr (.inr rfl)))
  exact ⟨C,k,f,t,ts,⟨tc,ZF.exists_compositionInjection Z J bij.1 einj,
    fun x xa => (fixes x xa).1,fun x xa => (fixes x xa).2,fresh⟩,
    gh_echo_factor Z orig fresh fn comm,comm⟩

#print axioms gh_step_seed_growth
end UltimateL.Intro.RankMarker
