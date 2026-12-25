import UltimateL_WoodinIssue30FiveToPair
/-!
# Split the prescribed whole filter and recover the very same two traces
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

variable {w α β K₀ P₀ U₀ K P R B S : M.Domain} {g : M.Domain → Prop}
   (base : Levy Z w α K₀ P₀ U₀) (high : Levy Z w β K P R)
   (tail : OrdinaryTail K₀ P B S) (gg : Generic_d M P R P g)
local_alias "f₀" => cut P₀ g
local_alias "L₀" => extension_l M Z P₀ U₀ P₀ f₀

include base high tail gg in
set_option maxHeartbeats 1350000 in
theorem prescribed_split (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ab : M.MemberSubset α β) :
    ∃ (gen : Generic_d M P₀ U₀ P₀ f₀) (j : FullMap M L₀) (t : M.Domain → Prop),
      (∀ x, Gval_d M P₀ U₀ P₀ f₀ x (j.map x)) ∧
      Generic_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t) ∧
      Split P₀ B f₀ t g ∧
      Miso_over_d (extension_l M Z P R P g)
        (extension_l L₀ (preserves_zf_l (Levy.poset Z base) Z gen)
          (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t))
        (Gval_d M P R P g)
        (fun x => Gval_d L₀ (j.map B) (j.map S) (j.map B) (Em_generic_d j.map t) (j.map x)) := by
  obtain ⟨J,V,F,prod,OP,d,graph,_⟩ := ordinary_tail_factor C base high tail oa ab hw
  obtain ⟨b,hb,top⟩ := Levy.top Z hw base
  obtain ⟨e,empty⟩ := KP.exists_empty k
  have he : M.mem e B := (tail.conditions e).mpr
    ⟨(high.conditions e).mpr ⟨ZF.fn_empty_l I Z hw empty,
      fun _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩,fun x hx => (empty x hx).elim⟩
  obtain ⟨f,gen,j,T,jg,genT,_,eq,iso⟩ := actual_factor_descent Z prod (Levy.poset Z base)
    (tail.poset C) OP (Levy.poset Z high) d hb top he
    (fun u hu => (tail.order u e).mpr ⟨hu,he,fun x hx => (empty x hx).elim⟩) gg
  have z := preserves_zf_l (Levy.poset Z base) Z gen
  let t := T ∘ j.map
  have back u (hu : t u) := j.mem.mp (genT.proper _ hu).1
  have sp : Split P₀ B f t g := by
    apply split_of_cover C base high tail oa gen back _ gg
    · intro r gr
      obtain ⟨q,u,hq,hu,join⟩ := ordinary_split C base high tail oa (gg.proper _ gr).1
      obtain ⟨z₁,pair⟩ := I.total q u
      have hz := (prod.pair z₁).mpr ⟨q,hq,u,hu,pair⟩
      have hit := (congrFun eq z₁).mp ⟨r,(graph z₁ r).mpr ⟨hz,q,u,pair,join⟩,gr⟩
      obtain ⟨_,q',u',pair',fq,tu⟩ := hit
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨q,u,r,fq,tu,join,fun _ h => h⟩
    · intro q u r hq hu join
      obtain ⟨z₁,pair⟩ := I.total q u
      have hz := (prod.pair z₁).mpr ⟨q,(gen.proper _ hq).1,u,back _ hu,pair⟩
      obtain ⟨r',entry,gr⟩ := (congrFun eq z₁).mpr ⟨hz,q,u,pair,hq,hu⟩
      have er := (graph z₁ r').mp entry
      obtain ⟨_,q',u',pair',join'⟩ := er
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact Z.1.eq_of_same_members r' r (fun x => (join' x).trans (join x).symm) ▸ gr
    · intro u v tu hv vu
      exact genT.upward _ _ tu (j.mem.mpr hv)
        ((link_entry k z.1 j u v S).mp ((tail.order u v).mpr ⟨back _ tu,hv,vu⟩))
  have ef : f = f₀ := funext fun u => propext (sp.front u)
  subst f
  have et : Em_generic_d j.map t = T := em_comap j (A:=B) (fun _ h => (genT.proper _ h).1)
  refine ⟨gen,j,t,jg,?_,sp,?_⟩ <;> rw [et]
  · exact genT
  · exact iso

#print axioms prescribed_split
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
