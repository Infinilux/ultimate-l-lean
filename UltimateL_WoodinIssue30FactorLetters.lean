import UltimateL_WoodinIssue30ActualGroundPair
/-!
# A represented alphabet map inside the common model

The map on the alphabet is an actual set, obtained by restriction of
the represented elementary graph. Its product with the identity on
ω sends each checked letter to the corresponding factor letter.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric SmallStep
namespace TwinGround
variable {C} (F : TwinGround M w Λ pack)
local_alias "zN" => ZFC.models_zf_l F.cn
local_alias "zW" => ZFC.models_zf_l F.cw
local_alias "zK" => ZFC.models_zf_l F.ck
local_alias "kN" => ZF.modelsKP zN
local_alias "kW" => ZF.modelsKP zW
local_alias "kK" => ZF.modelsKP zK

open Measure
local_alias "Iw" => kp_pair_l kW
local_alias "In" => kp_pair_l kN
local_alias "Ik" => kp_pair_l kK
local_alias "lo" => F.u.map
local_alias "hi" => (F.v.map ∘ F.j)
variable {A R B Y D T S : F.W.Domain}


theorem elementary_inj : Function.Injective F.j := by
  intro a b h
  exact zW.1.eq_of_same_members a b fun t => (issue30_elem_mem F.elem t a).trans
    (h ▸ (issue30_elem_mem F.elem t b).symm)

theorem alphabet_injection (B : F.W.Domain) :
    ∃ r, F.N.IsSetInjectionFromTo In r (lo B) (hi B) ∧
      ∀ b, F.W.mem b B → F.N.PairMember In (lo b) (hi b) r := by
  obtain ⟨r,res⟩ := ZF.exists_restriction zN In F.J (lo B)
  have coded : ∀ a, F.W.mem a B → F.N.PairMember In (lo a) (hi a) r :=
    fun a h => (res.2 _ _).mpr ⟨F.u.mem.mpr h,F.graph a⟩
  have total : ∀ x, F.N.mem x (lo B) →
      ∃ y, F.N.mem y (hi B) ∧ F.N.PairMember In x y r := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := (F.u.full B x).mp h
    exact ⟨_,F.v.mem.mpr ((issue30_elem_mem F.elem a B).mp ha),coded a ha⟩
  have fn := res.isSetFunction F.fn
  refine ⟨r,⟨⟨fn,?_,total⟩,?_⟩,coded⟩
  · intro x
    exact ⟨fun h => (total x h).elim fun y e => ⟨y,e.2⟩,
      fun h => h.elim fun y p => ((res.2 _ _).mp p).1⟩
  · intro x y z xz yz
    obtain ⟨a,ha,rfl⟩ := (F.u.full B x).mp ((res.2 _ _).mp xz).1
    obtain ⟨b,hb,rfl⟩ := (F.u.full B y).mp ((res.2 _ _).mp yz).1
    have eq : hi a = hi b :=
      (fn.2 _ _ z (coded a ha) xz).trans (fn.2 _ z _ yz (coded b hb))
    exact congrArg F.u.map (F.elementary_inj (F.v.inj eq))

theorem letter_injection (nw : F.W.IsOmega F.n)
    (small : F.W.IsCartesianProduct Iw Y F.n B)
    (large : F.K.IsCartesianProduct Ik (F.j Y) (F.j F.n) (F.j B)) :
    ∃ r e, CoordInj zN (lo F.n) (lo B) (hi B) (lo Y) (hi Y) r e ∧
      ∀ t, F.W.mem t Y → F.N.PairMember In (lo t) (hi t) e := by
  have low := image_product_l (hEN:=zN.1) (hPN:=KP.exists_pair kN)
    F.u.map F.u.inj F.u.full small
  have high := image_product_l (hEN:=zN.1) (hPN:=KP.exists_pair kN)
    F.v.map F.v.inj F.v.full large
  rw [←issue30_common_omega zW zK zN F.u F.v F.elem nw] at high
  obtain ⟨r,inj,read⟩ := F.alphabet_injection B
  obtain ⟨e,coord⟩ := exists_coord_inj zN low high inj
  refine ⟨r,e,coord,?_⟩
  intro t ht
  obtain ⟨a,ha,b,hb,pair⟩ := (small t).mp ht
  have id := issue30_common_naturals zW zK zN F.u F.v F.elem nw F.fn (fun i _ => F.graph i)
  have copy := image_kpair_l F.v.map F.v.full (element_pair F.cw F.ck F.elem pair)
  rw [←id a ha] at copy
  exact (coord.graph _ _).mpr ⟨F.u.mem.mpr ht,F.v.mem.mpr ((issue30_elem_mem F.elem t Y).mp ht),
    lo a,lo b,hi b,image_kpair_l F.u.map F.u.full pair,copy,read b hb⟩

end TwinGround
#print axioms TwinGround.alphabet_injection
#print axioms TwinGround.letter_injection
end UltimateL.Intro.WeakCollapse.Steel66
