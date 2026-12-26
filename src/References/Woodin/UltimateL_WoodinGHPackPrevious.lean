import UltimateL_WoodinGHPackCollect
import UltimateL_WoodinGHWitnessRankPrefixes

/-! Extract the relative power-set equation and show that adding any set
of natural numbers to a member costs no rank above omega. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

variable {o h k c a' r' v' i' j' : M.Domain}

include Z
theorem gh_pack_previous (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (xy : M.mem X Y) (rank : Vr_d Y α X) (suc : M.SuccessorOf α β) :
    ∃ V, M.mem V X ∧ Vr_d Y β V ∧ ∀ y, M.mem y Y → (M.mem y X ↔ M.MemberSubset y V) := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  have ba := suc.predecessor_mem
  obtain ⟨V,vd,bv⟩ := (cert X xy).2.1.2.1 β ba
  have vy := ty D dy V vd
  obtain ⟨vx,rv⟩ := gh_rank_history_value Z ty ry xy dy fy cert bv
  refine ⟨V,vx,rv,fun y hy => ⟨?_,fun yv => ((cert y hy).2.2.2).mpr ⟨β,ba,V,vd,bv,yv⟩⟩⟩
  intro yx v hv
  obtain ⟨j,ja,W,wd,jw,yw⟩ := ((cert y hy).2.2.2).mp yx
  rcases (suc j).mp ja with jb|same
  · have wv := ((cert W (ty D dy W wd)).2.2.1 β ba V vd bv).mpr
      ⟨j,jb,W,wd,jw,fun _ => id⟩
    exact rv.transitive_l ty vy W wv v (yw v hv)
  have eq := Z.1.eq_of_same_members _ _ same
  subst j
  have e := (fn0_function_l K (cert X xy).2.1).1.2 _ _ _ jw bv
  exact e ▸ yw v hv

theorem gh_pack_rank (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (vy : M.mem V Y) (rank : Vr_d Y β V) (wb : M.mem w β)
    (xv : M.mem x V) (py : M.mem p Y) (bound : ∀ t, M.mem t p → M.mem t x ∨ M.mem t w) :
    M.mem p V := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  obtain ⟨ob,fn,_⟩ := cert V vy
  obtain ⟨j,jb,W,wd,jw,xw⟩ := ((cert x (ty V vy x xv)).2.2.2).mp xv
  apply ((cert p py).2.2.2).mpr
  rcases KP.ordinal_trichotomy_l K (ob.mem jb) (ob.mem wb) with e|jw'|wj
  · subst j
    have sub := (gh_rank_history_value Z ty ry vy dy fy cert jw).2.ordinal_subset_l Z ty (ty D dy W wd)
    exact ⟨w,wb,W,wd,jw,fun t tp => (bound t tp).elim (xw t) (sub t)⟩
  · obtain ⟨B,bd,wB⟩ := fn.2.1 w wb
    have rb := (gh_rank_history_value Z ty ry vy dy fy cert wB).2
    have by' := ty D dy B bd
    have xb := ((cert x (ty V vy x xv)).2.2.1 w wb B bd wB).mpr ⟨j,jw',W,wd,jw,xw⟩
    exact ⟨w,wb,B,bd,wB,fun t tp => (bound t tp).elim (rb.transitive_l ty by' x xb t)
      (rb.ordinal_subset_l Z ty by' t)⟩
  have sub := (gh_rank_history_value Z ty ry vy dy fy cert jw).2.ordinal_subset_l Z ty (ty D dy W wd)
  exact ⟨j,jb,W,wd,jw,fun t tp => (bound t tp).elim (xw t) (fun tw => sub t
    ((ob.mem jb).transitive w wj t tw))⟩

#print axioms gh_pack_previous
#print axioms gh_pack_rank
end UltimateL.Intro.RankMarker
