import UltimateL_WoodinSTPointedCover

/-! Give every pair of reals a genuine product representative.
At an S-degree where the strategy range has no point, use the whole
degree instead. At other degrees restrict to the range. In either
case minimize the local rank, so inconsistent codes are allowed and
no choice of a degree representative occurs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R S D μ κ z W V H γ q C P i c d a b f x Y : M.Domain}

set_predicate GhSTFibre / ghSTFibre_m (S R C c d x) in M using Z.1, K :=
  ⟪x ∈ R ∧ GhSDegree(S,R,x,d) ∧ (rd_entry0_sat_l(c,x,C) ∨
    ¬ ∃ y ∈ R, GhSDegree(S,R,y,d) ∧ rd_entry0_sat_l(c,y,C))⟫

set_predicate GhSTAt / ghSTAt_m (S R C P c i d a) in M using Z.1, K :=
  ⟪∃ x, GhSTFibre(S,R,C,c,d,x) ∧ GhSTValue(P,i,x,a)⟫

set_predicate GhSTLeast / ghSTLeast_m (S R C P c i d a) in M using Z.1, K :=
  ⟪GhSTAt(S,R,C,P,c,i,d,a) ∧ ∀ b ∈ a, ¬ GhSTAt(S,R,C,P,c,i,d,b)⟫

set_predicate GhSTReads / ghSTReads_m (S R D C P c i f) in M using Z.1, K :=
  ⟪∀ d ∈ D, ∀ a, rd_entry0_sat_l(d,a,f) ↔ GhSTLeast(S,R,C,P,c,i,d,a)⟫

theorem gh_st_fibre_nonempty (degrees : GhSDegrees S R D) (C c : M.Domain) (dd : M.mem d D) :
    ∃ x, GhSTFibre (M:=M) S R C c d x := by
  by_cases hit : ∃ y, M.mem y R ∧ GhSDegree S R y d ∧ Rd_entry_d c y C
  · obtain ⟨y,yr,dy,cy⟩ := hit
    exact ⟨y,yr,dy,.inl cy⟩
  obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
  exact ⟨x,xr,dx,.inr hit⟩

theorem gh_st_at_bound (rows : GhSTLocalRows (M:=M) w S R V P)
    (ir : M.mem i R) (dY : Rd_entry_d d Y V)
    (at' : GhSTAt (M:=M) S R C P c i d a) : M.mem a Y := by
  obtain ⟨x,⟨xr,dx,_⟩,read⟩ := at'
  exact rows.bound i x d Y a ir xr dx dY read

include Z in
theorem gh_st_least_eq (rows : GhSTLocalRows (M:=M) w S R V P)
    (ir : M.mem i R) (dY : Rd_entry_d d Y V) (oy : M.IsOrdinal Y)
    (ha : GhSTLeast (M:=M) S R C P c i d a) (hb : GhSTLeast (M:=M) S R C P c i d b) : a=b := by
  rcases oy.compare_eq_l Z.1 (gh_st_at_bound rows ir dY ha.1)
      (gh_st_at_bound rows ir dY hb.1) with e|lt|gt
  · exact e
  · exact (hb.2 a lt ha.1).elim
  exact (ha.2 b gt hb.1).elim

set_option maxHeartbeats 2100000 in
theorem gh_st_reader_exists (degrees : GhSDegrees S R D)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P) (C c : M.Domain) (ir : M.mem i R) :
    ∃ f, M.mem f H ∧ GhSTReads (M:=M) S R D C P c i f := by
  obtainₛ (point) f,ff,law := ⟪d ∈ D ↦ a ∈ κ | GhSTLeast(S,R,C,P,c,i,d,a)⟫ using J
  case value =>
    intro d dd
    obtain ⟨Y,_,dY⟩ := prod.bounds.functions.2.1 d dd
    obtain ⟨x,dx⟩ := gh_st_fibre_nonempty degrees C c dd
    obtain ⟨a,ax⟩ := rows.total _ ir x dx.1
    have aa : GhSTAt (M:=M) S R C P c i d a := ⟨x,dx,ax⟩
    have oy := (prod.small _ _ dY).1
    obtainₛ X,read := ⟪b ∈ Y | GhSTAt(S,R,C,P,c,i,d,b)⟫
    obtain ⟨b,bx,min⟩ := KP.mem_minimal_exists_d K
      ⟨a,(read a).mpr ⟨gh_st_at_bound rows ir dY aa,aa⟩⟩
    obtain ⟨by',ab⟩ := (read b).mp bx
    have least : GhSTLeast (M:=M) S R C P c i d b :=
      ⟨ab,fun v vb av => min v ((read v).mpr ⟨gh_st_at_bound rows ir dY av,av⟩) vb⟩
    exact ⟨b,prod.bounds.bound _ _ dY _ by',least,
      fun _ => gh_st_least_eq Z rows ir dY oy least⟩
  have read : GhSTReads (M:=M) S R D C P c i f := fun d dd a =>
    (law d a).trans (and_iff_right dd)
  refine ⟨f,(prod.family f).mpr ⟨fn0_of_function_l K ff,?_⟩,read⟩
  refine ⟨D,ultra.1.2.1,?_⟩
  intro d dd
  obtain ⟨a,_,da⟩ := ff.2.2 d dd
  obtain ⟨Y,_,dY⟩ := prod.bounds.functions.2.1 d dd
  exact ⟨Y,a,dY,da,gh_st_at_bound rows ir dY ((read d dd a).mp da).1⟩

#print axioms gh_st_fibre_nonempty
#print axioms gh_st_at_bound
#print axioms gh_st_least_eq
#print axioms gh_st_reader_exists
end UltimateL.Intro.RankMarker
