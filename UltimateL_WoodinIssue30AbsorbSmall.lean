import UltimateL_WoodinIssue30OrdinalCone
/-!
# The actual small extension, without an ambient-top or rank requirement

Lift through the isomorphism from the normalized cone *before* attaching
the common tail. Thus the given check map, not an isomorphic copy as a
final parameter, occurs in the conclusion.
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
variable {w κ α Ω A P R K Q S B V X T b : M.Domain}
  {g : M.Domain → Prop}
local_alias "L" => extension_l M Z X T X g

variable (O : Cond_order_d M X T X) (gen : Generic_d M X T X g)
   (j : FullMap M L) (own : ∀ x, Gval_d M X T X g x (j.map x))
local_alias "W₀" => preserves_zf_l O Z gen

include own in
set_option maxHeartbeats 2500000 in
theorem small_front (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (oa : M.IsOrdinal α) (succ : M.SuccessorOf α κ)
    (low : Levy Z w α A P R)
    (size : M.CardinalLessOrEqual I X κ)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ f t, Generic_d M P R P f ∧ Generic_d L (j.map P) (j.map R) (j.map P) t ∧
      SameExtension Z W₀ (unitMap M) j P R f t := by
  obtain ⟨Y,U,v,h,sub,_,ord,gh,hv,top,iso⟩ := normalized C O gen size
  let E := extension_l M Z Y U Y h
  let ze := preserves_zf_l ord Z gh
  obtain ⟨i,gi⟩ := check_embedding Z ord gh
  have fit : M.CardinalLessOrEqual I Y κ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨f,t,gf,gt,same⟩ := common_front C ord gh i gi hw card oa succ low fit hv top count
  obtain ⟨φ,onto,over⟩ := full_iso iso
  have eq a : φ.map (i.map a) = j.map a :=
    ((over a _).mp (gi a)).unique_l O Z gen (own a)
  have o := image_cond_order_l k ze.1 i.map i.inj i.full (Levy.poset Z low)
  obtain ⟨g',is⟩ := iso_extension_l ze W₀ φ.map onto (fun _ _ => φ.mem.symm) o gt
  have change := is.comp_l i.map
  rw [eq P,eq R] at g' change
  simp only [eq] at change
  exact ⟨f,_,gf,g',Miso_over_d.trans_l same change⟩

include own in
theorem absorb_small (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (ord : M.IsOrdinal Ω) (aΩ : M.mem α Ω) (succ : M.SuccessorOf α κ)
    (high : Levy Z w Ω K Q S)
    (size : M.CardinalLessOrEqual I X κ)
    (cof : CofinalCardinals C Ω) (count : ∃ e : Nat → M.Domain, Function.Surjective e) :
    ∃ H G, Generic_d M Q S Q H ∧ Generic_d L (j.map Q) (j.map S) (j.map Q) G ∧
      Matched C (preserves_zfc_l O C gen) (unitMap M) j w Ω Q S H G := by
  obtain ⟨A,P,R,low⟩ := levy_exists Z w α
  obtain ⟨f,t,gf,gt,iso⟩ :=
    small_front C O gen j own hw card (ord.mem aΩ) succ low size count
  exact splice_star C C (preserves_zfc_l O C gen) (unitMap M) j hw ord aΩ low high gf gt iso cof count

#print axioms small_front
#print axioms absorb_small
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
