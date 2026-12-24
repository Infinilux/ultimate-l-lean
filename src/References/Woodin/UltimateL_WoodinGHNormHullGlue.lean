import UltimateL_WoodinGHNormHullDeterminacy

/-! Two certified derivations need not use the same tree shape, ranks or
node order. Their internal finite supports may simply be unioned and one
higher-rank parent inserted. No ambient standardness of the ranks. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1250000

namespace GhNormTermData
variable (P : GhNormTermData M)
def Derives (B r y : M.Domain) : Prop :=
  M.mem r P.reals ∧ M.mem y P.base ∧ ∃ E l, M.MemberSubset E B ∧ Finite_d J P.w E ∧ P.Valid E ∧
    M.mem l P.w ∧ P.Node E l r y
variable {P}
include Z in
private theorem graft (ok : P.Correct Z) {B E l r y : M.Domain} (budget : M.IsCartesianProduct J B P.w P.namePairs)
    (eb : M.MemberSubset E B) (fe : Finite_d J P.w E) (valid : P.Valid E) (lw : M.mem l P.w)
    (rr : M.mem r P.reals) (yd : M.mem y P.base) (line : P.Line E l r y) : P.Derives Z B r y := by
  obtain ⟨q,pair⟩ := J.total r y
  have qp := (ok.product q).mpr ⟨r,rr,y,yd,pair⟩
  obtain ⟨t,tag⟩ := J.total l q
  have tb := (budget t).mpr ⟨l,lw,q,qp,tag⟩
  obtainₛ W,add := ⟪E ∪ {t}⟫
  have ew : M.MemberSubset E W := fun k ke=>(add k).mpr (.inl ke)
  have check : P.Valid W := by
    rintro k kw s sr x xd ⟨p,pp,u,uw,sx,ku⟩
    rcases (add u).mp uw with ue|eq
    · exact line_mono ew (valid k kw s sr x xd ⟨p,pp,u,ue,sx,ku⟩)
    · subst u
      obtain ⟨rfl,rfl⟩ := J.injective ku tag
      obtain ⟨rfl,rfl⟩ := J.injective sx pair
      exact line_mono ew line
  refine ⟨rr,yd,W,l,fun u uw=>((add u).mp uw).elim (eb u) (fun eq=>eq ▸ tb),
    ZF.finite_insert_l J Z ok.real.1 fe add,check,lw,?_⟩
  exact ⟨q,qp,t,(add t).mpr (.inr rfl),pair,tag⟩

theorem derive_leaf (ok : P.Correct Z) {B y : M.Domain} (budget : M.IsCartesianProduct J B P.w P.namePairs)
    (ys : M.mem y P.seed) : ∃ r, P.Derives Z B r y := by
  obtain ⟨s,sr,sy⟩ := ok.names.1 y ys
  obtain ⟨r,rr,rs⟩ := real_pair Z ok ok.left sr
  obtain ⟨e,ee,ew⟩ := ok.real.1.1.1
  exact ⟨r,graft Z ok budget (fun z ze=>(ee z ze).elim) (ZF.finite_empty_l J Z ok.real.1 ee)
    (fun _ _ _ _ _ _ ⟨_,_,t,te,_⟩=>(ee t te).elim) ew rr (ok.seedSubset y ys) (.inl ⟨ys,s,sr,rs,sy⟩)⟩

theorem derive_fork (ok : P.Correct Z) {B a b r s i y : M.Domain} (budget : M.IsCartesianProduct J B P.w P.namePairs)
    (ra : P.Derives Z B r a) (sb : P.Derives Z B s b) (iw : M.mem i P.w)
    (yd : M.mem y P.base) (op : P.Apply i a b y) : ∃ t, P.Derives Z B t y := by
  obtain ⟨rr,ad,E,l,eb,fe,ve,lw,le⟩ := ra
  obtain ⟨sr,bd,F,k,fb,ff,vf,kw,kf⟩ := sb
  obtainₛ W,un := ⟪E ∪ F⟫
  have ew : M.MemberSubset E W := fun t h=>(un t).mpr (.inl h)
  have fw : M.MemberSubset F W := fun t h=>(un t).mpr (.inr h)
  have valid : P.Valid W := by
    rintro j jw u ur z zd ⟨p,pp,h,hW,uz,hp⟩
    rcases (un h).mp hW with he|hf
    · exact line_mono ew (ve j jw u ur z zd ⟨p,pp,h,he,uz,hp⟩)
    · exact line_mono fw (vf j jw u ur z zd ⟨p,pp,h,hf,uz,hp⟩)
  have bound : ∃ h, M.mem h P.w ∧ M.mem l h ∧ M.mem k h := by
    rcases (ok.real.1.isOrdinal K).compare_eq_l Z.1 lw kw with eq|lk|kl
    · obtain ⟨h,succ,hw⟩ := ok.real.1.1.2 k kw
      exact ⟨h,hw,eq ▸ succ.predecessor_mem,succ.predecessor_mem⟩
    · obtain ⟨h,succ,hw⟩ := ok.real.1.1.2 k kw
      exact ⟨h,hw,(succ l).mpr (.inl lk),succ.predecessor_mem⟩
    · obtain ⟨h,succ,hw⟩ := ok.real.1.1.2 l lw
      exact ⟨h,hw,succ.predecessor_mem,(succ k).mpr (.inl kl)⟩
  obtain ⟨h,hw,lh,kh⟩ := bound
  obtain ⟨t,tr,tk⟩ := fork_code Z ok iw rr sr
  exact ⟨t,graft Z ok budget (fun x xW=>((un x).mp xW).elim (eb x) (fb x))
    (ZF.finite_union_l J Z ok.real.1 fe ff un) valid hw tr yd
    (.inr ⟨i,iw,r,rr,s,sr,tk,l,lh,k,kh,a,ad,b,bd,node_mono ew le,node_mono fw kf,op⟩)⟩

end GhNormTermData
#print axioms GhNormTermData.derive_leaf
#print axioms GhNormTermData.derive_fork
end UltimateL.Intro.RankMarker
