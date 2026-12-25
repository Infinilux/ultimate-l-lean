import UltimateL_WoodinIssue30SpliceJoint
/-!
# The actual R* under the lifted isomorphism

This is an equality of objects, not just a relation on ground reals.
The second ground needs no extra cofinality hypothesis for this step.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {B M N : Structure.{0}} (c : B.Models ZFC) (C : M.Models ZFC)
  (D : N.Models ZFC) (p : FullMap B M) (q : FullMap B N)
  {w κ Ω A P R K Q S U V : B.Domain} {f : M.Domain → Prop} {g : N.Domain → Prop}
local_alias "z" => ZFC.models_zf_l c
local_alias "Z" => ZFC.models_zf_l C
local_alias "W" => ZFC.models_zf_l D
local_alias "k₀" => ZF.modelsKP z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "E" => extension_l M Z (p.map P) (p.map R) (p.map P) f
local_alias "F" => extension_l N W (q.map P) (q.map R) (q.map P) g
open Symmetric

def unitMap (B : Structure.{0}) : FullMap B B :=
  ⟨fun x => x,fun _ _ h => h,fun _ _ =>
    ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨x,h,rfl⟩; exact h⟩⟩

def Matched (w Ω P R : B.Domain) (f : M.Domain → Prop) (g : N.Domain → Prop) : Prop :=
  ∃ (i : FullMap M E) (j : FullMap N F) (e : FullMap E F) (X : E.Domain),
    (∀ a, Gval_d M (p.map P) (p.map R) (p.map P) f a (i.map a)) ∧
    (∀ a, Gval_d N (q.map P) (q.map R) (q.map P) g a (j.map a)) ∧
    Function.Surjective e.map ∧
    (∀ a, e.map (i.map (p.map a)) = j.map (q.map a)) ∧
    ReadsStar C (p.map w) (p.map Ω) (p.map P) (p.map R) f X ∧
    ReadsStar D (q.map w) (q.map Ω) (q.map P) (q.map R) g (e.map X)

set_option maxHeartbeats 2600000 in
theorem same_star (hw : B.IsOmega w) (ord : B.IsOrdinal Ω) (ko : B.mem κ Ω)
    (high : Levy z w Ω A P R)
    (gen : Generic_d M (p.map P) (p.map R) (p.map P) f)
    (gen' : Generic_d N (q.map P) (q.map R) (q.map P) g)
    (iso : SameExtension Z W p q P R f g)
    (cof : CofinalCardinals C (p.map Ω))
    (left : Covers z W p q w Ω κ f g) (right : Covers z Z q p w Ω κ g f) :
    Matched C D p q w Ω P R f g := by
  have LP := levy_image z Z p hw high
  have LQ := levy_image z W q hw high
  have op := Levy.poset Z LP
  have oq := Levy.poset W LQ
  obtain ⟨i,gi⟩ := check_embedding Z op gen
  obtain ⟨j,gj⟩ := check_embedding W oq gen'
  obtain ⟨e,onto,over⟩ := full_iso iso
  have pe a : (i.composed e).map (p.map a) = j.map (q.map a) :=
    ((over a _).mp (gi _)).unique_l oq W gen' (gj _)
  have wp := image_omega_kp_l p.map p.inj p.full z k hw
  have wq := image_omega_kp_l q.map q.inj q.full z l hw
  have po := image_ordinal_l p.map p.inj p.full z.1 (fun _ => KP.mem_minimal_exists_d k) ord
  have qo := image_ordinal_l q.map q.inj q.full z.1 (fun _ => KP.mem_minimal_exists_d l) ord
  obtain ⟨o,empty⟩ := KP.exists_empty k
  obtain ⟨r,star⟩ := name_exists Z LP wp empty po
  obtain ⟨X,_,read⟩ := StarName.value C LP wp po cof empty star gen
  refine ⟨i,j,e,X,gi,gj,onto,pe,read,?_⟩
  have u := preserves_zf_l oq W gen'
  intro x
  have lft := star_image u (i.composed e) C LP wp po gen e
    (fun a _ h => congrArg e.map (h.unique_l op Z gen (gi a))) x
  have rgt := star_image u j D LQ wq qo gen' (unitMap F)
    (fun a _ h => h.unique_l oq W gen' (gj a)) x
  apply (e.full X x).trans
  apply Iff.trans (exists_congr fun y => and_congr_left' (read y))
  apply lft.symm.trans
  have rr : (∃ y, StandardRStar W (q.map w) (q.map Ω) (q.map P) (q.map R) g y ∧
      (unitMap F).map y = x) ↔ StandardRStar W (q.map w) (q.map Ω) (q.map P) (q.map R) g x :=
    ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun h => ⟨x,h,rfl⟩⟩
  apply Iff.trans _ (rgt.trans rr)
  rw [pe w]
  constructor
  · rintro ⟨fx,read'⟩
    exact ⟨fx,move_read z Z W u p q (i.composed e) j pe C hw ord ko left fx read'⟩
  · rintro ⟨fx,read'⟩
    have fx' := fx
    rw [←pe w] at fx'
    exact ⟨fx,move_read z W Z u q p j (i.composed e) (fun a => (pe a).symm)
      D hw ord ko right fx' read'⟩

theorem splice_star (hw : B.IsOmega w) (ord : B.IsOrdinal Ω) (ko : B.mem κ Ω)
    (base : Levy z w κ A P R) (high : Levy z w Ω K Q S)
    (gen : Generic_d M (p.map P) (p.map R) (p.map P) f)
    (gen' : Generic_d N (q.map P) (q.map R) (q.map P) g)
    (iso : SameExtension Z W p q P R f g)
    (cof : CofinalCardinals C (p.map Ω))
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ H G, Generic_d M (p.map Q) (p.map S) (p.map Q) H ∧
      Generic_d N (q.map Q) (q.map S) (q.map Q) G ∧ Matched C D p q w Ω Q S H G := by
  obtain ⟨H,G,gh,gg,same,lft,rgt⟩ := splice_joint c C D p q hw ord ko base high gen gen' iso count
  exact ⟨H,G,gh,gg,same_star c C D p q hw ord ko high gh gg same cof lft rgt⟩

#print axioms same_star
#print axioms splice_star
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
