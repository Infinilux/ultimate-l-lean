import UltimateL_WoodinRealizedPrefixOrder
import UltimateL_WoodinRelativizedStageLift

/-! # The moved prefix and the outer probe names on one comparison

Identify the native elementary image filter with the very filter pulled
back from the original prefix through the realization. A change of the
order's irrelevant off-carrier data preserves the budget cover and the
ability to reach each named outer probe along the *moved* prefix. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.Prelim
universe u v

section GroundFilter
variable {M : Structure.{u}} {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T θ V : M.Domain} {j c : M.Domain → N.Domain} {s W π σ : N.Domain}
variable (seed : Seed C CN δ T j s) (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (crit : V_d I δ V)
    (rank : V_d I θ T) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
local_alias "D" => rt_model_l T nT
local_alias "A" => rt_model_l (j T) nJ
variable (a : FullMap A M) (all : ∀ x, M.mem x T → ∃ y : A.Domain, y.val = c x ∧ a.map y = x)

include cut sc crit rank vt all in
theorem realized_prefix_filter_push {P : M.Domain} (pv : M.mem P V)
    {H : M.Domain → Prop} (within : ∀ p, H p → M.mem p P) :
    let jt : D.Domain → A.Domain := fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    Em_generic_d jt (fun x => H x.val) = H ∘ a.map := by
  intro jt
  have tt := v_transitive_l I rank
  have pt := tt _ vt _ pv
  have fixed (x : D.Domain) (xv : M.mem x.val V) : a.map (jt x) = x.val := by
    obtain ⟨y,cy,ay⟩ := all x.val x.property
    have eq : y = jt x := Subtype.ext (cy.trans (cut.fixed seed sc crit vt xv))
    exact eq ▸ ay
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    change H (a.map (jt x))
    exact (fixed x (v_transitive_l I crit _ pv _ (within x.val hx))).symm ▸ hx
  · intro hy
    have xp := within (a.map y) hy
    let x : D.Domain := ⟨a.map y,tt P pt (a.map y) xp⟩
    have ay : a.map (jt x) = a.map y := fixed x (v_transitive_l I crit _ pv _ xp)
    exact ⟨x,hy,a.inj ay⟩
end GroundFilter

section Lift
variable {A M : Structure.{u}} (ZA : A.Models ZF) (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (a : FullMap A M) {P R S z w b : A.Domain}
    (O : Cond_order_d A P R z) {H : M.Domain → Prop}
    (g : Generic_d M (a.map P) (a.map R) (a.map z) H)
local_alias "G" => H ∘ a.map
local_alias "L" => extension_l A ZA P R z G
local_alias "K" => extension_l A ZA P S z G
local_alias "E" => extension_l M Z (a.map P) (a.map R) (a.map z) H

include O g in
/-- Only the copied relation R has to map to the original relation.
The label S may be its elementary image with unwanted extra junk. One
map on the S-extension covers the original budget and recovers each of
the original rank-bounded names in the outer prefix. -/
theorem realized_named_probe_lift_on_moved_order {η D : M.Domain}
    (rank : V_d I η D) (lim : M.IsLimitOrdinal η)
    (hit : ∀ x, M.mem x D → ∃ y, a.map y = x) (stage : SetCoveredStage a b)
    (hw : A.IsOmega w) (budget : A.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZA)) w b)
    (size : A.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZA)) P b)
    (edge : ∀ x y, A.mem x P → A.mem y P → (Entry_d A x y S ↔ Entry_d A x y R))
    (l : A.Domain → L.Domain) (lg : ∀ x, Gval_d A P R z G x (l x))
    (j : A.Domain → K.Domain) (jg : ∀ x, Gval_d A P S z G x (j x))
    (k : M.Domain → E.Domain) (kg : ∀ x, Gval_d M (a.map P) (a.map R) (a.map z) H x (k x)) :
    ∃ m : FullMap K E, SetCoveredStage m (j b) ∧ (∀ x, m.map (j x) = k (a.map x)) ∧
      ∀ t, M.mem t D → ∀ y, Qval_d M (a.map P) (a.map R) (a.map z) H t y → ∃ z', m.map z' = y := by
  obtain ⟨i,cov,checks,reads⟩ := realized_budget_named_probe_lift C ZA a O g rank lim hit stage hw
    budget size l lg k kg
  obtain ⟨f,mem,inj,onto,over⟩ := extension_order_congr_l (G := G) (z := z) ZA edge
  let h : FullMap K L := ⟨f,inj,fun x y => by
    obtain ⟨v,rfl⟩ := onto y
    exact (mem v x).symm.trans ⟨fun hx => ⟨v,hx,rfl⟩,fun ⟨v',hv,eq⟩ => inj eq ▸ hv⟩⟩
  let m := h.composed i
  have g₀ := g.ground_pull_l (ZF.modelsKP ZA) Z.1 a.map a.inj a.full
  have checked x : h.map (j x) = l x :=
    ((over x (j x)).mp (jg x)).unique_l O ZA g₀ (lg x)
  have mapped x : m.map (j x) = k (a.map x) := (congrArg i.map (checked x)).trans (checks x)
  have wrap (y : L.Domain) : ∃ x, h.map x = y := onto y
  obtain ⟨Y,rng⟩ := cov.setRange
  refine ⟨m,⟨⟨Y,fun z' => (rng z').trans ⟨?_,?_⟩⟩,?_⟩,mapped,?_⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := wrap v
    exact ⟨x,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨h.map q,rfl⟩
  · intro y sub
    have atb : m.map (j b) = i.map (l b) := congrArg i.map (checked b)
    obtain ⟨v,hv⟩ := cov.cover y (atb ▸ sub)
    obtain ⟨x,rfl⟩ := wrap v
    exact ⟨x,hv⟩
  · intro t dt y read
    obtain ⟨_,v,_,_,vr⟩ := reads t dt y read
    obtain ⟨x,rfl⟩ := wrap v
    exact ⟨x,vr⟩
end Lift

#print axioms realized_prefix_filter_push
#print axioms realized_named_probe_lift_on_moved_order
end UltimateL.Intro.WeakCollapse
