import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingNodes
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! The native tagged quotient table can be read as a set by another
model. This is not the recomputed ordinal quotient of an ambient
ultrafilter: the copied measure need not decide ambient subsets.
The descent test nevertheless has exactly the same truth value. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a x, N.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x)

include Z W inj full in
private theorem checked_comp {X Y θ t f g : M.Domain} :
    Cp0_d X Y θ t f g ↔ Cp0_d (e X) (e Y) (e θ) (e t) (e f) (e g) := by
  let ξ : Env M 6 := ⟨fun i => [X,Y,θ,t,f,g].get i,fun _ => t⟩
  exact (cp0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e inj full (cp0_delta_l (.bound 0 : Term 6) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ξ).trans
      (cp0_sat_l W.1 (image_env_l e ξ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

include Z W inj full in
/-- Even an existentially quantified outer comparison value must be the
image of an original value. Pull its two representatives from the two
actual graph entries rather than from an ambient function space. -/
theorem steel_checked_lift_read {X Y θ t q r a : M.Domain} (z : N.Domain) :
    Rq_lift_value_d (e X) (e Y) (e θ) (e t) (e q) (e r) (e a) z ↔
      ∃ b, e b = z ∧ Rq_lift_value_d X Y θ t q r a b := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  constructor
  · rintro ⟨f,g,fa,gz,cp⟩
    obtain ⟨u,a',ua,rfl,aa⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e inj full fa
    obtain rfl := inj aa
    obtain ⟨v,b,vb,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) W.1 e inj full gz
    exact ⟨b,rfl,u,v,ua,vb,(checked_comp Z W e inj full).mpr cp⟩
  · rintro ⟨b,rfl,f,g,fa,gb,cp⟩
    exact ⟨e f,e g,(edge f a q).mp fa,(edge g b r).mp gb,(checked_comp Z W e inj full).mp cp⟩

include Z W inj full in
/-- Checked descent along the two numbered dimensions is absolute,
without requiring a reconstructed measure or chart in the outer model. -/
theorem steel_checked_table_step {θ U V D C J c d X Y A B δ γ q r n m P : M.Domain}
    (table : Fn0_d D C J) (uc : Rd_entry_d U c J) (vd : Rd_entry_d V d J)
    (cx : Rd_quad_d c X A δ q) (dy : Rd_quad_d d Y B γ r)
    (short : Rq_words_d n P X) (long : Rq_words_d m P Y) (nm : M.MemberSubset n m)
    (a b : M.Domain) :
    Rq_label_step_d θ J U V a b ↔ Rq_label_step_d (e θ) (e J) (e U) (e V) (e a) (e b) := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have quad {c X A δ q : M.Domain} (h : Rd_quad_d c X A δ q) :
      Rd_quad_d (e c) (e X) (e A) (e δ) (e q) := by
    obtain ⟨p,hp,s,hs,r⟩ := h
    exact ⟨e p,image_kpair_l e full hp,e s,image_kpair_l e full hs,image_kpair_l e full r⟩
  obtain ⟨t,ft,law⟩ := rq_prefix_map_l Z nm ((rq_words_l Z).mp short) ((rq_words_l Z).mp long)
  have newfn := (rq_fn_image_l Z W e inj full D C J).mp table
  have newft := (rq_fn_image_l Z W e inj full Y X t).mp ft
  have newlaw := rq_prefix_law_image_l Z W e inj full ft law
  refine (rq_label_step_at_l Z table uc vd cx dy ft law).trans (Iff.trans ?_
    (rq_label_step_at_l W newfn ((edge U c J).mp uc) ((edge V d J).mp vd)
      (quad cx) (quad dy) newft newlaw).symm)
  constructor
  · rintro ⟨z,lift,bz⟩
    exact ⟨e z,(steel_checked_lift_read Z W e inj full _).mpr ⟨z,rfl,lift⟩,
      (image_member_l e inj full).mpr bz⟩
  · rintro ⟨z,lift,bz⟩
    obtain ⟨z₀,rfl,old⟩ := (steel_checked_lift_read Z W e inj full _).mp lift
    exact ⟨z₀,old,(image_member_l e inj full).mp bz⟩

#print axioms steel_checked_lift_read
#print axioms steel_checked_table_step
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
