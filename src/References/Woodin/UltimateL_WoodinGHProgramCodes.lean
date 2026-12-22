import UltimateL_WoodinGHReachRows

/-! A single evaluation relation for all continuous responses and
four disjoint tags. The chart itself is independent of the payoff. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F U A : M.Domain} (real : Baire_d J ω R)

set_predicate GhRun / ghRun_m (P c x y) in M :=
  ⟪∃ q, kpair0_sat_l(q,c,x) ∧ rd_entry0_sat_l(q,y,P)⟫

def GhResponses (ω R P : M.Domain) : Prop :=
  ∀ f, Map (M := M) ω R f → ∃ c, M.mem c R ∧ ∀ x y, M.mem x R → M.mem y R →
    (GhRun (M := M) P c x y ↔ Rd_entry_d x y f)

include real in
theorem gh_responses : ∃ P, GhResponses (M := M) ω R P := by
  obtain ⟨b,h⟩ := basis_exists Z real
  have eq := h.reals.1.eq_l Z.1 real.1
  subst ω
  let w := b.w
  let T := b.T
  let B := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ X,prod := ⟪R × R⟫ using J
  obtainₛ W,rw := ⟪X ∪ R⟫
  obtainₛ P,_pr,read := ⟪q,y ∈ W | ∃ c ∈ R, ∃ x ∈ R,
    kpair0_sat_l(q,c,x) ∧ Decodes(w,T,B,V,E,d,c,x,y,x)⟫ using J
  refine ⟨P,fun f mf => ?_⟩
  have cf := (gh_continuous_iff_prefix_map Z h.reals h.finite).mpr mf
  obtain ⟨c,cr,code⟩ := continuous_baire_graph_real_code Z h cf
  refine ⟨c,cr,fun x y xr yr => ?_⟩
  constructor
  · rintro ⟨q,cx,qy⟩
    obtain ⟨_,_,_,_,_,_,p,hit⟩ := (read q y).mp qy
    obtain ⟨rfl,rfl⟩ := J.injective cx p
    exact (code _ xr y yr _ xr).mp hit
  · intro xy
    obtain ⟨q,cx⟩ := J.total c x
    exact ⟨q,cx,(read q y).mpr ⟨(rw q).mpr (.inl ((prod q).mpr ⟨c,cr,x,xr,cx⟩)),
      (rw y).mpr (.inr yr),c,cr,x,xr,cx,(code x xr y yr x xr).mpr xy⟩⟩

structure GhTags (R a b t u : M.Domain) : Prop where
  ar : M.mem a R
  br : M.mem b R
  tr : M.mem t R
  ur : M.mem u R
  ab : a ≠ b
  at' : a ≠ t
  au : a ≠ u
  bt : b ≠ t
  bu : b ≠ u
  tu : t ≠ u

include real in
theorem gh_tags : ∃ a b t u, GhTags (M := M) R a b t u := by
  obtain ⟨base,h⟩ := basis_exists Z real
  obtain ⟨v,vr,hv⟩ := gh_choose_flag Z h True
  obtain ⟨w,wr,hw⟩ := gh_choose_flag Z h False
  have ne : v ≠ w := fun e => hw.mp (e ▸ hv.mpr trivial)
  obtain ⟨a,ar,ha⟩ := gh_split_pair Z real vr vr
  obtain ⟨b,br,hb⟩ := gh_split_pair Z real vr wr
  obtain ⟨t,tr,ht⟩ := gh_split_pair Z real wr vr
  obtain ⟨u,ur,hu⟩ := gh_split_pair Z real wr wr
  exact ⟨a,b,t,u,ar,br,tr,ur,
    fun e => ne (gh_split_eq Z real.1 (e ▸ ha : GhSplit Z ω b v v) hb).2,
    fun e => ne (gh_split_eq Z real.1 (e ▸ ha : GhSplit Z ω t v v) ht).1,
    fun e => ne (gh_split_eq Z real.1 (e ▸ ha : GhSplit Z ω u v v) hu).1,
    fun e => ne (gh_split_eq Z real.1 (e ▸ hb : GhSplit Z ω t v w) ht).1,
    fun e => ne (gh_split_eq Z real.1 (e ▸ hb : GhSplit Z ω u v w) hu).1,
    fun e => ne (gh_split_eq Z real.1 (e ▸ ht : GhSplit Z ω u w v) hu).2⟩

#print axioms gh_responses
#print axioms gh_tags
end UltimateL.Intro.RankMarker
