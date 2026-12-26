import UltimateL_WoodinGHWoodinProductActualFactor
import UltimateL_WoodinGHWoodinProductProjectionPull
import UltimateL_WoodinGHWoodinCapacity
import UltimateL_WoodinGHWoodinMarkedCollapseFormula
import UltimateL_WoodinGHWoodinMarkedTruth
import UltimateL_WoodinGHWoodinAbsorbProjection

/-! Woodin (4.1): the same two actual points give the first-stage marked
sentence with *all* nonzero conditions of every standard collapse.

No forcing witness, small quotient, generic in the original model for
the larger collapse, or indestructibility of Borel truth is postulated. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZFC)
local_alias "V" => ZFC.models_zf_l W
local_alias "I" => kp_pair_l (ZF.modelsKP V)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

theorem factored_marked (e : FullMap N M) (onto : ∀ o, M.IsOrdinal o → ∃ p, e.map p=o)
    (count : ∃ z : Nat → M.Domain, Function.Surjective z)
    {w S B O z C c f g d : N.Domain} {x y t : M.Domain} {A : N.Domain → Prop}
    (hw : N.IsOmega w) (idx : Kc_index_d J (e.map w) (e.map f) (e.map g))
    (xf : Fn0_d (e.map w) (e.map w) x) (yf : Fn0_d (e.map w) (e.map w) y)
    (pair : GhCodePair (e.map w) (e.map f) (e.map g) x y t)
    (read : GhWideCodeRead Z (e.map w) (e.map S) (e.map c) t)
    (capacity : GhWideCapacity V w B d) (ord : Cond_order_d N B O z)
    (factor : FactoredPoint V e B O z d x y A)
    (dec : ∀ F, M.MemberSubset F (e.map B) → (∀ p, M.mem (e.map p) F ↔ A p) → GhPrefixDecode (e.map S) (e.map C) F x) :
    MarkedTruth V B O z A (ghWoodinMarkedCollapseFormula ghWoodinProjectionFormula)
      (fun r => [w,S,C,c,f,g,d].get r) := by
  obtain ⟨F,sF,members,gen,k,first,fixed,Q,T,b,μ,K,bnd,order,size,_,top,hit,gen₂,l,adjoin,fix₂⟩ := factor
  let G := fun a => M.mem (e.map a) F
  let E := extension_l N V B O z G
  let W' := ZFC.models_zf_l first.zfc
  let G₂ := fun a => M.mem (k.map a) K
  let E₂ := extension_l E W' Q T Q G₂
  let W₂ := ZFC.models_zf_l adjoin.zfc
  obtain ⟨p,pg⟩ := gen.inhabited
  obtain ⟨i,checks,full,inj⟩ := check_map_l ord V gen pg
  let i' : FullMap N E := ⟨i,inj,full⟩
  have ch a : Gval_d N B O z G a (i a) := (gval_check_map_l ord V gen pg i checks a (i a)).mpr rfl
  have same a : k.map (i a)=e.map a := fixed a (i a) (ch a)
  have card := gh_wide_capacity_preserved V W hw capacity ord gen pg i' checks
  obtain ⟨γ,gn⟩ := gname_exists_l V (gen.proper _ pg).1
  obtain ⟨Y,yv⟩ := name_value_l (R:=O) (z:=z) (U:=G) gn.1
  have mems (s : E.Domain) := gname_value_l V ord gen gn yv i checks s
  have kY : k.map Y=F := by
    apply Z.1.eq_of_same_members
    intro a
    constructor
    · intro aY
      obtain ⟨r,rY,rfl⟩ := (k.full Y a).mp aY
      obtain ⟨a,ga,rfl⟩ := (mems r).mp rY
      exact (same a).symm ▸ ga
    · intro aF
      obtain ⟨q,_,rfl⟩ := (e.full B a).mp (sF a aF)
      exact (k.full Y _).mpr ⟨i q,(mems _).mpr ⟨q,aF,rfl⟩,same q⟩
  obtain ⟨X,dX⟩ := gh_prefix_decode_exists W' (i S) (i C) Y
  have kX : k.map X=x := by
    apply gh_prefix_decode_unique Z _ (dec F sF members)
    simpa only [same,kY] using gh_prefix_decode_image Z W' k dX
  have sameA : G=A := funext fun a => propext (members a)
  rw [← sameA]
  refine ⟨i,Y,ch,mems,(gh_woodin_marked_collapse_read W' _ gh_woodin_projection_formula_closed _).mpr ⟨X,dX,?_⟩⟩
  intro P R pr
  have iw : E.IsOmega (i w) := image_omega_kp_l i inj full V (ZF.modelsKP W') hw
  have eqμ : μ=i d := k.inj (bnd.trans (same d).symm)
  have size' : E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W')) Q (i d) := eqμ ▸ size
  obtain ⟨h,ck,full₂,inj₂⟩ := check_map_l order W' gen₂ hit
  have old a : l.map (h a)=k.map a := fix₂ a _ ((gval_check_map_l order W' gen₂ hit h ck a (h a)).mpr rfl)
  have allOrd (a : M.Domain) (oa : M.IsOrdinal a) : ∃ v, l.map v=a := by
    obtain ⟨v,rfl⟩ := onto a oa
    exact ⟨h (i v),(old _).trans (same _)⟩
  obtain ⟨y',ly⟩ := adjoin.contains
  have w₂ := image_omega_kp_l h inj₂ full₂ W' (ZF.modelsKP W₂) iw
  have pull := @witness_pull M E₂ Z W₂ l allOrd (h (i w)) (h (i S)) (h (i c))
    (h (i f)) (h (i g)) (h X) y' t w₂
  simp only [old,same,kX,ly] at pull
  have yes : Formula.satisfies
      (⟨fun r => h ([i w,i S,i c,i f,i g,X].get r),fun _ => h P⟩ : Env E₂ 6) ghWoodinProjectionFormula :=
    (gh_woodin_projection_formula_read W₂ _).mpr (pull idx xf yf pair read)
  exact gh_woodin_absorb_projection_of_small_generic first.zfc order (gh_native_collapse_cond W' pr) iw card size'
    pr.1 pr.2 top (gh_woodin_countable_of_injection k.map k.inj count) gen₂ hit h inj₂ full₂ ck yes

#print axioms factored_marked
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
