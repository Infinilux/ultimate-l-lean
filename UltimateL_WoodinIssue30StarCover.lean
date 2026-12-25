import UltimateL_WoodinIssue30OppositeSign
/-!
# Coverage at every R*-point by a single ground pair

Only a proper prefix is used at each real. The full collapse is
not required to have size less than its own height.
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
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))

open SmallStep
local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
local_alias "J" => kp_pair_l (ZF.modelsKP zT)
variable {R₀ A₀ B₀ Y₀ D₀ T₀ S₀ : M.Domain}
  (pair : GroundPair Z w R₀ A₀ B₀ Y₀ D₀ T₀ S₀)
  (all : ∀ P V, M.CardinalLess I P Λ → Cond_order_d M P V P →
    QComplements (M:=M) P V w Y₀ D₀ T₀ S₀)

include lim cof in
theorem bounded_cardinal {P : M.Domain} (size : ∃ μ, M.mem μ Λ ∧ M.CardinalLessOrEqual I P μ) :
    M.CardinalLess I P Λ := by
  obtain ⟨μ,ml,_,inj⟩ := size
  obtain ⟨_,i⟩ := ZF.exists_inclusionInjection Z I (lim.1.transitive.memberSubset ml)
  refine ⟨ZF.exists_compositionInjection Z I inj i,?_⟩
  intro same
  obtain ⟨γ,gl,card,mg⟩ := cofinal_of_woodins C cof μ ml
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (lim.1.transitive.memberSubset gl)
  obtain ⟨_,rev⟩ := same.symm Z I
  obtain ⟨_,back⟩ := ZF.exists_compositionInjection Z I inc rev.1
  exact ZF.cardinal_not_le_member_l I Z card mg (ZF.exists_compositionInjection Z I back inj)

include hw lim cof L orig ground pair all in
set_option maxHeartbeats 2300000 in
theorem rstar_cover {x : T.Domain} (old : StandardRStar Z w Λ B S H x) :
    ∃ bit : Bool, Tp_projection_d J (j.map w) (j.map w) (j.map Y₀) (j.map D₀)
      (j.map (side bit T₀ S₀)) x := by
  obtain ⟨α,A,P,R,al,low,_,born⟩ := old
  obtain ⟨gf,h,keep⟩ := levy_step C low L (lim.1.mem al) (lim.1.transitive _ al) hw orig
  let ze := preserves_zf_l (Levy.poset Z low) Z gf
  obtain ⟨y,u,cu,ry,rfl⟩ := (born_iff Z keep x).mp born
  obtain ⟨i,ci⟩ := check_embedding Z (Levy.poset Z low) gf
  obtain rfl := (ci w).unique_l (Levy.poset Z low) Z gf cu
  have sm := bounded_cardinal C lim cof (prefix_size C hw lim cof al low)
  have yes := (qComplements_iff ..).mp (all _ _ sm (Levy.poset Z low))
  have truth := checked_truth Z (Levy.poset Z low) gf complement_m_freeClosed yes i.map ci w
  have cmp : Tp_projection_d (kp_pair_l (ZF.modelsKP ze)) (i.map w) (i.map w) (i.map Y₀)
      (i.map D₀) (i.map T₀) y ↔ ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP ze))
      (i.map w) (i.map w) (i.map Y₀) (i.map D₀) (i.map S₀) y :=
    (complement_sat_l ze _).mp truth y ry
  have sideAt : ∃ b : Bool, Tp_projection_d (kp_pair_l (ZF.modelsKP ze)) (i.map w) (i.map w)
      (i.map Y₀) (i.map D₀) (i.map (side b T₀ S₀)) y := by
    by_cases no : Tp_projection_d (kp_pair_l (ZF.modelsKP ze)) (i.map w) (i.map w)
        (i.map Y₀) (i.map D₀) (i.map S₀) y
    · exact ⟨false,no⟩
    · exact ⟨true,cmp.mpr no⟩
  obtain ⟨b,branch⟩ := sideAt
  have eq a : h (i.map a) = j.map a := by
    obtain ⟨p,t,hp,ct,val⟩ := ci a
    have lifted : Gval_d M B S B H a (h (i.map a)) :=
      ⟨p,t,hp.2,ct,keep.values _ _ val⟩
    exact lifted.unique_l (Levy.poset Z L) Z orig (ground a)
  have prod := image_product_l (hEN:=ze.1) (hPN:=KP.exists_pair (ZF.modelsKP ze))
    i.map i.inj i.full pair.2.1
  have lift := Tp_projection_d.image_l ze zT h keep.inj keep.full prod branch
  rw [eq,eq,eq,eq] at lift
  exact ⟨b,lift⟩

#print axioms bounded_cardinal
#print axioms rstar_cover
end UltimateL.Intro.WeakCollapse.Steel66
