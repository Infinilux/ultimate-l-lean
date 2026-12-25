import UltimateL_WoodinIssue30ExchangeInterval
/-!
# Restart the collapse over any fixed prefix without changing the original H
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
open OrdinaryTailProof
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric

variable {w α Ω A P R K Q S : M.Domain}
    (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Ω) (cof : Unbounded C Ω)
    (ao : M.mem α Ω)
    (base : Levy Z w α A P R) (high : Levy Z w Ω K Q S)
    {H f : M.Domain → Prop} (gen : Generic_d M Q S Q H)
    (gf : Generic_d M P R P f) (front : f = cut P H)
local_alias "F" => extension_l M Z P R P f
local_alias "zF" => preserves_zf_l (Levy.poset Z base) Z gf
local_alias "cF" => preserves_zfc_l (Levy.poset Z base) C gf
local_alias "T" => extension_l M Z Q S Q H
variable (j : FullMap M F) (checks : ∀ a, Gval_d M P R P f a (j.map a))

include hw lim cof ao base high gen front checks in
set_option maxHeartbeats 1350000 in
theorem restart :
    ∃ G, Generic_d F (j.map Q) (j.map S) (j.map Q) G ∧
      Matched C cF (unitMap M) j w Ω Q S H G := by
  obtain ⟨κ,ko,ak,v,_,hv,above,reg,_⟩ := cof α ao
  obtain ⟨β,bo,succ⟩ := next_prefix C lim ko
  have card : M.IsUncountableCardinal I w κ := ⟨reg.isCardinal,hv.eq_l Z.1 hw ▸ above⟩
  obtain ⟨L,U,V,mid⟩ := levy_exists Z w β
  have small := (levy_step C mid high (lim.1.mem bo) (lim.1.transitive _ bo) hw gen).1
  have le : M.MemberSubset α κ := (lim.1.mem ko).transitive _ ak
  have inc := included C base mid hw (lim.1.mem ao)
    (fun x hx => (succ x).mpr (.inl (le x hx)))
  have cut₂ : f = cut P (cut U H) := by
    apply front.trans
    funext a
    exact propext ⟨fun h => ⟨h.1,inc _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  obtain ⟨g,gg,iso⟩ :=
    new_front C hw card (lim.1.mem bo) succ le base mid gf small j checks (lim.1.mem ao) cut₂
  exact prescribed_splice C hw lim.1 bo mid high gen cF j gg iso (cofinal_of_woodins C cof)


section
variable {N L : Structure.{0}} (u : FullMap M N) (v d : FullMap N L)
   (over : ∀ a, v.map (u.map a) = d.map (u.map a))

include over in
theorem same_subset (ext : Extensional L) {a : M.Domain} {x : N.Domain}
    (sub : N.MemberSubset x (u.map a)) : v.map x = d.map x := by
  have agree y (hy : N.mem y x) : v.map y = d.map y := by
    obtain ⟨b,_,rfl⟩ := (u.full a y).mp (sub _ hy)
    exact over b
  apply ext.eq_of_same_members
  intro t
  rw [v.full,d.full]
  exact exists_congr fun y => and_congr_right fun hy => by rw [agree y hy]

include C over in
theorem same_real (zn : N.Models ZF) (ext : Extensional L) {x : N.Domain}
    (real : Fn0_d (M:=N) (u.map w) (u.map w) x) : v.map x = d.map x := by
  obtain ⟨A,sq⟩ := ZF.exists_cartesianProduct Z I w w
  exact same_subset u v d over ext (real_subset (ZF.modelsKP zn) k u sq real)
end

include hw lim cof ao base high gen front checks in
set_option maxHeartbeats 1450000 in
theorem fixed_restart (r : FullMap F T)
    (onBase : ∀ a, Gval_d M Q S Q H a (r.map (j.map a)))
    {X : T.Domain} (read : ReadsStar C w Ω Q S H X) :
    ∃ G, Generic_d F (j.map Q) (j.map S) (j.map Q) G ∧
      let U := extension_l F zF (j.map Q) (j.map S) (j.map Q) G
      ∃ (i : FullMap F U) (e : FullMap T U),
        (∀ a, Gval_d F (j.map Q) (j.map S) (j.map Q) G a (i.map a)) ∧
        Function.Surjective e.map ∧ (∀ a, e.map (r.map (j.map a)) = i.map (j.map a)) ∧
        (∀ y, Fn0_d (M:=F) (j.map w) (j.map w) y → e.map (r.map y) = i.map y) ∧
        ReadsStar cF (j.map w) (j.map Ω) (j.map Q) (j.map S) G (e.map X) := by
  obtain ⟨G,gg,p,i,e,Y,gp,gi,onto,over,read',yes⟩ := restart C hw lim cof ao base high gen gf front j checks
  have xt := preserves_zf_l (Levy.poset Z high) Z gen
  have ext := (preserves_zf_l (Levy.poset zF (levy_image Z zF j hw high)) zF gg).1
  obtain rfl : Y = X := xt.1.eq_of_same_members _ _ (fun z => (read' z).trans (read z).symm)
  have eq (a) : e.map (r.map (j.map a)) = i.map (j.map a) := by
    rw [(onBase a).unique_l (Levy.poset Z high) Z gen (gp a)]
    exact over a
  exact ⟨G,gg,i,e,gi,onto,eq,fun _ h => same_real C j (r.composed e) i eq zF ext h,yes⟩

#print axioms restart
#print axioms same_real
#print axioms fixed_restart
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
