import UltimateL_WoodinGHThinSeed
import UltimateL_WoodinGHThinPull
import UltimateL_WoodinGHDisjointFailures

/-! Every failed real is omitted simultaneously by the relative
HOD inclusion. Compose this inclusion with any elementary comparison
of HC. Even a single countable upper cover of the test breaks the
omission. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

open UltimateL.Maximality
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
variable (cnt : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (tr : V.SatisfiesSentence traceSentence)
variable {w R O : V.Domain} (real : Baire_d (pairs C) w R) (fail : GhFailureSet C w R O)

include cnt pc tr real fail in
set_option maxHeartbeats 2200000 in
theorem gh_thin_omission :
    ∃ (P : Structure.{0}) (_ : P.Models ZF) (b : FullMap P V) (u : P.Domain),
      P.IsOmega u ∧ b.map u = w ∧ GhThinMap b u ∧ ∀ z, ¬ V.mem (b.map z) O := by
  obtain ⟨v,r,Γ,low,top,law⟩ := (satisfies_trace D).mp tr
  have sameW : v = w := low.1.eq_l C.1 real.1
  subst v
  have sameR : r = R := baire_unique_l (pairs C) C.1 low real
  subst r
  obtain ⟨A,ag,_,read,miss⟩ := gh_ambient_omission C cnt pc real top law
  have sameO : A = O := gh_failure_set_unique C read fail
  subst O
  obtain ⟨sub,ub⟩ := (top _).mp ag
  obtain ⟨S,s⟩ := seed_exists D A R
  let Y := ZFC.models_zf_l (hod_zfc (la_model_zf_l S D s.transitive))
  obtain ⟨u,hu,eq,h⟩ := gh_thin_seed C cnt pc tr real sub ub s
  refine ⟨_,Y,ghThinSeedMap C s,u,hu,eq,h,fun z az => ?_⟩
  exact ((miss _).mp az).2 ⟨A,S,ag,s,z,rfl⟩

def GhThinWide (w R x : M.Domain) : Prop :=
  ∀ (ψ : Kh_form_m 2) e, (∀ a, ¬ M.mem a e) → GhThinRead (M:=M) ψ w R e w x →
    ∀ L, M.CardinalLessOrEqual J L w →
      ∃ y, GhThinRead (M:=M) ψ w R e w y ∧ ¬ M.mem y L

include cnt pc tr real fail in
set_option maxHeartbeats 2000000 in
theorem gh_thin_failure (j : FullMap V M) {U : M.Domain} (upper : Baire_d J (j.map w) U)
    (elem : GhThinMap j w) {x : V.Domain} (ox : V.mem x O) :
    GhThinWide Z (j.map w) U (j.map x) := by
  obtain ⟨P,Y,b,u,hu,eq,h,out⟩ := gh_thin_omission C cnt pc tr real fail
  subst w
  let i := b.composed j
  have same := gh_thin_compose Y D b j h elem
  obtain ⟨d,ed⟩ := KP.exists_empty (ZF.modelsKP Y)
  intro ψ e empty hit L small
  have low := gh_thin_empty i ed
  have zero : e = i.map d := Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun ha => (empty _ ha).elim,fun ha => (low _ ha).elim⟩
  subst e
  apply gh_thin_escape Y Z i hu upper same ed (gh_counted_omega_reals Y hu).1 ψ hit _ small
  intro z _ eq
  have zx : b.map z = x := j.inj eq
  exact out z (zx.symm ▸ ox)

#print axioms gh_thin_omission
#print axioms gh_thin_failure
end UltimateL.Intro.RankMarker
