import UltimateL_WoodinSTRealProduct

/-! Eliminate quantified ordinal values from comparison at one degree:
one eligible value on the left is strictly below every eligible value
on the right. This remains exact when either strategy misses the degree
or gives inconsistent local ranks. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S D μ κ z W V H γ q C P c e i j t d f g Y : M.Domain}

def GhSTPool (S R C c t x : M.Domain) : Prop :=
  (GhSIn S t x ∧ GhSIn S x t) ∧ (Rd_entry_d c x C ∨
    ¬ ∃ y, M.mem y R ∧ (GhSIn S t y ∧ GhSIn S y t) ∧ Rd_entry_d c y C)

def GhSTLocalLt (P i x j y : M.Domain) : Prop :=
  ∃ a b, GhSTValue (M:=M) P i x a ∧ GhSTValue (M:=M) P j y b ∧ M.mem a b

def GhSTLower (R S P C c i e j t : M.Domain) : Prop :=
  ∃ x, M.mem x R ∧ GhSTPool (M:=M) S R C c t x ∧
    ∀ y, M.mem y R → GhSTPool (M:=M) S R C e t y →
      GhSTLocalLt (M:=M) P i x j y

include Z in
theorem gh_st_pool_iff (tr : M.mem t R) (dt : GhSDegree S R t d) {x : M.Domain}
    (xr : M.mem x R) : GhSTPool (M:=M) S R C c t x ↔ GhSTFibre (M:=M) S R C c d x := by
  have law y (yr : M.mem y R) : (GhSIn S t y ∧ GhSIn S y t) ↔ GhSDegree S R y d := by
    obtain ⟨d',dy⟩ := gh_s_degree_exists Z S R y
    constructor
    · intro same
      have eq := (gh_s_degree_same_iff Z tr yr dt dy).mpr same
      exact eq.symm ▸ dy
    intro same
    exact (gh_s_degree_same_iff Z tr yr dt same).mp rfl
  exact ((and_iff_right xr).symm).trans (and_congr_right fun _ =>
    and_congr (law x xr) (or_congr Iff.rfl (not_congr (exists_congr fun y =>
      and_congr_right fun yr => and_congr (law y yr) Iff.rfl))))

include Z in
set_option maxHeartbeats 2300000 in
theorem gh_st_fibre_order (rows : GhSTLocalRows (M:=M) w S R V P)
    (ir : M.mem i R) (jr : M.mem j R)
    (tr : M.mem t R) (dt : GhSDegree S R t d) (dd : M.mem d D)
    (dY : Rd_entry_d d Y V) (oy : M.IsOrdinal Y)
    (left : GhSTReads (M:=M) S R D C P c i f)
    (right : GhSTReads (M:=M) S R D C P e j g)
    (ff : Fn0_d D κ f) (gf : Fn0_d D κ g) :
    GhRankModPoint (M:=M) D f g d ↔ GhSTLower (M:=M) R S P C c i e j t := by
  constructor
  · rintro ⟨_,a,b,da,db,ab⟩
    obtain ⟨⟨x,dx,xa⟩,_⟩ := (left d dd a).mp da
    obtain ⟨bb,min⟩ := (right d dd b).mp db
    refine ⟨x,dx.1,(gh_st_pool_iff Z tr dt dx.1).mpr dx,?_⟩
    intro y yr hy
    obtain ⟨v,yv⟩ := rows.total j jr y yr
    have vv : GhSTAt (M:=M) S R C P e j d v := ⟨y,(gh_st_pool_iff Z tr dt yr).mp hy,yv⟩
    have vy := gh_st_at_bound rows jr dY vv
    refine ⟨a,v,xa,yv,?_⟩
    rcases oy.compare_eq_l Z.1 (gh_st_at_bound rows jr dY bb) vy with eq|lt|gt
    · exact eq ▸ ab
    · exact (oy.mem vy).transitive _ lt _ ab
    exact (min v gt vv).elim
  rintro ⟨x,xr,px,smaller⟩
  obtain ⟨b,_,db⟩ := gf.2.1 d dd
  obtain ⟨⟨y,dy,yb⟩,_⟩ := (right d dd b).mp db
  obtain ⟨v,b',xv,yb',vb'⟩ := smaller _ dy.1 ((gh_st_pool_iff Z tr dt dy.1).mpr dy)
  obtain rfl := rows.unique _ _ _ _ yb' yb
  have vv : GhSTAt (M:=M) S R C P c i d v := ⟨x,(gh_st_pool_iff Z tr dt xr).mp px,xv⟩
  obtain ⟨a,_,da⟩ := ff.2.1 d dd
  have least := (left d dd a).mp da
  have ay := gh_st_at_bound rows ir dY least.1
  refine ⟨dd,a,_,da,db,?_⟩
  rcases oy.compare_eq_l Z.1 ay (gh_st_at_bound rows ir dY vv) with eq|lt|gt
  · exact eq.symm ▸ vb'
  · exact (oy.mem (gh_st_at_bound rows jr dY
      ((right d dd _).mp db).1)).transitive v vb' a lt
  exact (least.2 v gt vv).elim

#print axioms gh_st_pool_iff
#print axioms gh_st_fibre_order
end UltimateL.Intro.RankMarker
