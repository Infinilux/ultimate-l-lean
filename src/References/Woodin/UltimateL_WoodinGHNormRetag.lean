import UltimateL_WoodinGHPairMap
import UltimateL_WoodinGHVoteLowRetract

/-! A continuous involution of the literal packed real space can change
one marker in the tag-g lane while fixing every tag-f point.  The
unconstrained other lanes are transported, not assumed empty. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2100000

set_predicate_rule ghNormSwapEq := Formula.satisfies_extensionalEq_iff_eq
set_predicate GhNormSwapDigit / ghNormSwapDigit_m (a b d e) in M using Z.1 :=
  ⟪(ghNormSwapEq(d,a) ∧ ghNormSwapEq(e,b)) ∨
    (¬ ghNormSwapEq(d,a) ∧ ghNormSwapEq(d,b) ∧ ghNormSwapEq(e,a)) ∨
    (¬ ghNormSwapEq(d,a) ∧ ¬ ghNormSwapEq(d,b) ∧ ghNormSwapEq(e,d))⟫

theorem gh_norm_swap_value {w a b d : M.Domain}
    (aw : M.mem a w) (bw : M.mem b w) (dw : M.mem d w) :
    ∃ e, M.mem e w ∧ GhNormSwapDigit (M:=M) a b d e ∧
      ∀ e', GhNormSwapDigit (M:=M) a b d e' → e'=e := by
  classical
  by_cases da : d=a
  · subst d
    exact ⟨b,bw,.inl ⟨rfl,rfl⟩,fun e h => h.elim And.right
      (fun h => h.elim (fun k => (k.1 rfl).elim) (fun k => (k.1 rfl).elim))⟩
  · by_cases db : d=b
    · subst d
      exact ⟨a,aw,.inr (.inl ⟨da,rfl,rfl⟩),fun e h => h.elim
        (fun h => (da h.1).elim) (fun h => h.elim (fun k => k.2.2) (fun k => (k.2.1 rfl).elim))⟩
    · exact ⟨d,dw,.inr (.inr ⟨da,db,rfl⟩),fun e h => h.elim
        (fun h => (da h.1).elim) (fun h => h.elim (fun k => (db k.2.1).elim) (fun k => k.2.2))⟩

theorem gh_norm_swap_symm {a b d e : M.Domain}
    (h : GhNormSwapDigit (M:=M) a b d e) : GhNormSwapDigit (M:=M) a b e d := by
  rcases h with ⟨da,eb⟩|⟨h,db,ea⟩|⟨h,k,ed⟩
  · subst d
    subst e
    by_cases eq : b=a
    · subst b
      exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨eq,rfl,rfl⟩)
  · subst d
    subst e
    exact .inl ⟨rfl,rfl⟩
  · subst e
    exact .inr (.inr ⟨h,k,rfl⟩)

set_predicate GhNormSwapAt / ghNormSwapAt_m (a b x i e) in M using J, Z.1 :=
  ⟪∃ A B d, rd_entry0_sat_l(i,A,a) ∧ rd_entry0_sat_l(i,B,b) ∧ rd_entry0_sat_l(i,d,x) ∧ GhNormSwapDigit(A,B,d,e)⟫

set_predicate GhNormSwapReal / ghNormSwapReal_m (w a b x y) in M using J,Z.1 :=
  ⟪Fn0_d(w,w,y) ∧ ∀ i ∈ w, ∀ e ∈ w, rd_entry0_sat_l(i,e,y) ↔ GhNormSwapAt(a,b,x,i,e)⟫

include Z in
theorem gh_norm_swap_at_unique {w a b x i e e' : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (xf : Fn0_d w w x)
    (h : GhNormSwapAt (M:=M) a b x i e) (g : GhNormSwapAt (M:=M) a b x i e') : e=e' := by
  obtain ⟨A,B,d,ia,ib,ix,h⟩ := h
  obtain ⟨A',B',d',ia',ib',ix',g⟩ := g
  obtain rfl := (fn0_function_l K af).1.2 i A A' ia ia'
  obtain rfl := (fn0_function_l K bf).1.2 i B B' ib ib'
  obtain rfl := (fn0_function_l K xf).1.2 i d d' ix ix'
  obtain ⟨e₀,_,_,unique⟩ := gh_norm_swap_value (af.bound_l ia).2 (bf.bound_l ib).2 (xf.bound_l ix).2
  exact (unique e h).trans (unique e' g).symm

include Z in
theorem gh_norm_swap_real_exists {w a b x : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (xf : Fn0_d w w x) :
    ∃ y, GhNormSwapReal (M:=M) w a b x y := by
  obtainₛ (point) y,yf,read := ⟪i ∈ w ↦ e ∈ w | GhNormSwapAt(a,b,x,i,e)⟫ using J
  case value =>
    intro i iw
    obtain ⟨A,aw,ia⟩ := af.2.1 i iw
    obtain ⟨B,bw,ib⟩ := bf.2.1 i iw
    obtain ⟨d,dw,ix⟩ := xf.2.1 i iw
    obtain ⟨e,ew,h,_⟩ := gh_norm_swap_value aw bw dw
    exact ⟨e,ew,⟨A,B,d,ia,ib,ix,h⟩,fun e' h' =>
      gh_norm_swap_at_unique Z af bf xf ⟨A,B,d,ia,ib,ix,h⟩ h'⟩
  exact ⟨y,fn0_of_function_l K yf,fun i iw e ew => (read i e).trans (and_iff_right iw)⟩

include Z in
theorem gh_norm_swap_real_unique {w a b x y z : M.Domain}
    (h : GhNormSwapReal (M:=M) w a b x y) (g : GhNormSwapReal (M:=M) w a b x z) : y=z := by
  apply (fn0_function_l K h.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K g.1).1.1
  intro i e
  constructor
  · intro ie
    obtain ⟨iw,ew⟩ := h.1.bound_l ie
    exact (g.2 i iw e ew).mpr ((h.2 i iw e ew).mp ie)
  · intro ie
    obtain ⟨iw,ew⟩ := g.1.bound_l ie
    exact (h.2 i iw e ew).mpr ((g.2 i iw e ew).mp ie)

include Z in
theorem gh_norm_swap_real_symm {w a b x y : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (xf : Fn0_d w w x)
    (h : GhNormSwapReal (M:=M) w a b x y) : GhNormSwapReal (M:=M) w a b y x := by
  refine ⟨xf,fun i iw e ew => ?_⟩
  obtain ⟨A,aw,ia⟩ := af.2.1 i iw
  obtain ⟨B,bw,ib⟩ := bf.2.1 i iw
  obtain ⟨d,dw,ix⟩ := xf.2.1 i iw
  obtain ⟨v,vw,swap,_⟩ := gh_norm_swap_value aw bw dw
  have iy := (h.2 i iw v vw).mpr ⟨A,B,d,ia,ib,ix,swap⟩
  constructor
  · intro ie
    obtain rfl := (fn0_function_l K xf).1.2 i e d ie ix
    exact ⟨A,B,v,ia,ib,iy,gh_norm_swap_symm swap⟩
  · intro hh
    have e' := gh_norm_swap_at_unique Z af bf h.1 hh ⟨A,B,v,ia,ib,iy,gh_norm_swap_symm swap⟩
    exact e'.symm ▸ ix

include Z in
theorem gh_norm_swap_marker {w a b : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) : GhNormSwapReal (M:=M) w a b a b := by
  refine ⟨bf,fun i iw e ew => ?_⟩
  obtain ⟨A,aw,ia⟩ := af.2.1 i iw
  obtain ⟨B,bw,ib⟩ := bf.2.1 i iw
  have swap : GhNormSwapAt (M:=M) a b a i B := ⟨A,B,A,ia,ib,ia,.inl ⟨rfl,rfl⟩⟩
  constructor
  · intro ie
    obtain rfl := (fn0_function_l K bf).1.2 i e B ie ib
    exact swap
  · intro h
    exact (gh_norm_swap_at_unique Z af bf af h swap).symm ▸ ib

#print axioms gh_norm_swap_value
#print axioms gh_norm_swap_symm
#print axioms gh_norm_swap_real_exists
#print axioms gh_norm_swap_real_unique
#print axioms gh_norm_swap_real_symm
#print axioms gh_norm_swap_marker
end UltimateL.Intro.RankMarker
