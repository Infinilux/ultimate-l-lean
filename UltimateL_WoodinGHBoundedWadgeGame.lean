import UltimateL_WoodinWadgeAD

/-! A partial Wadge game with arbitrary allowed challenges Y and arbitrary
legal output set X.  All maps and strategies are internal.  In particular,
one may take Y to be Cantor space without adding determinacy assumptions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro Wadge
open UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/- Either the complement of B on all allowed challenges pulls back
from T through X, or some continuous preimage of B agrees with T on X.
No continuity or definability assumption on X, Y, T or B. -/
set_option maxHeartbeats 1100000 in
theorem gh_bounded_wadge_game {w R : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (T X B Y : M.Domain) :
    (∃ h, Map (M:=M) w R h ∧ ∀ y, M.mem y R → ∀ x, M.mem x R →
      Rd_entry_d y x h → M.mem y Y → M.mem x X ∧ (M.mem x T ↔ ¬ M.mem y B)) ∨
    (∃ A, M.MemberSubset A R ∧ Reduces (M:=M) w R A B ∧
      ∀ x, M.mem x R → M.mem x X → (M.mem x A ↔ M.mem x T)) := by
  let hZF := Z
  obtain ⟨W,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨L,H,t⟩ := turns_exist Z real.1
  obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R,
    Re_d(L,r,x) ∧ Re_d(H,r,y) ∧ (¬ y ∈ Y ∨ (x ∈ X ∧ (x ∈ T ↔ ¬ y ∈ B)))⟫ using I
  rcases (ad_iff_l I Z.1 real finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I false w j) :
        ∃ i, Rd_entry_d (M:=M) i j H := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact (turn (t.even i j ij)).elim
      · exact ⟨i,ij⟩
    have start (y : M.Domain) (yr : M.mem y R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I H r y := by
      obtain ⟨r,fr,_,ry⟩ := t.join ((real.2 y).mp yr) ((real.2 y).mp yr)
      exact ⟨r,fr,ry⟩
    obtain ⟨h,map,read⟩ := winning_response_map Z true real finite t.right.1 t.left.1
      (fun i j hij => .inr (t.lowH i j hij)) t.odd cover fn start
    refine .inl ⟨h,map,fun y _ x _ yx yy => ?_⟩
    obtain ⟨r,hr,ry,rx,follow⟩ := ((read y x).mp yx).2.2
    obtain ⟨_,x',_,y',_,rx',ry',law⟩ := (pay r).mp (win r hr follow)
    have ex := re_unique_l I Z.1 rx' rx
    have ey := re_unique_l I Z.1 ry' ry
    subst x' y'
    exact law.resolve_left (fun no => no yy)
  · have cover (j : M.Domain) (jw : M.mem j w) (turn : Gm_turn_d I true w j) :
        ∃ i, Rd_entry_d (M:=M) i j L := by
      obtain ⟨i,_,ij|ij⟩ := t.cover j jw
      · exact ⟨i,ij⟩
      · exact (t.odd i j ij turn).elim
    have start (x : M.Domain) (xr : M.mem x R) : ∃ r, M.IsSetFunctionFromTo I r w w ∧ Re_d I L r x := by
      obtain ⟨r,fr,rx,_⟩ := t.join ((real.2 x).mp xr) ((real.2 x).mp xr)
      exact ⟨r,fr,rx⟩
    obtain ⟨h,map,read⟩ := winning_response_map Z false real finite t.left.1 t.right.1 t.lowL t.even cover fn start
    obtainₛ A,pre := ⟪x ∈ R | ∃ y ∈ R, rd_entry0_sat_l(x,y,h) ∧ y ∈ B⟫
    have pull x (xr : M.mem x R) y (yr : M.mem y R) (xy : Rd_entry_d x y h) :
        M.mem x A ↔ M.mem y B := by
      constructor
      · intro xa
        obtain ⟨_,z,_,xz,zb⟩ := (pre x).mp xa
        obtain rfl := map.1.2.2 x xr z ((read x z).mp xz).2.1 y yr xz xy
        exact zb
      · intro yb
        exact (pre x).mpr ⟨xr,y,yr,xy,yb⟩
    refine .inr ⟨A,fun x ax => ((pre x).mp ax).1,⟨h,map,pull⟩,?_⟩
    intro x xr xx
    obtain ⟨y,yr,xy⟩ := map.1.2.1 x xr
    obtain ⟨r,hr,rx,ry,follow⟩ := ((read x y).mp xy).2.2
    have lose : ¬ (M.mem x T ↔ ¬ M.mem y B) :=
      fun law => win r hr follow ((pay r).mpr ⟨hr,x,xr,y,yr,rx,ry,.inr ⟨xx,law⟩⟩)
    rw [pull x xr y yr xy]
    constructor
    · intro yb
      exact Classical.byContradiction fun nt =>
        lose ⟨fun xt => (nt xt).elim,fun nb => (nb yb).elim⟩
    · intro xt
      exact Classical.byContradiction fun nb => lose ⟨fun _ => nb,fun _ => xt⟩

#print axioms gh_bounded_wadge_game
end UltimateL.Intro.RankMarker

