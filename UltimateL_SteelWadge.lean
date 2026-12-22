import UltimateL_SteelGraph
import UltimateL_SteelCountable

/-! The image of Γ is downward closed for *ambient* continuous
reductions. Neither a tree pair in the range nor forcing maximality
is needed for this statement. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Maximality
open Reduction
universe u v
section SharedReals
variable {N : Structure.{u}} {D : Structure.{v}} (Z : N.Models ZF) (W : D.Models ZF)
    (i : FullMap N D)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- The external preimage is both in the range and internally UB.
The source model does not need to contain the ambient map a priori. -/
theorem image_closed_preimage {w r γ : N.Domain} {A B : D.Domain}
    (small : Baire_d I w r) (big : Baire_d J (i.map w) (i.map r))
    (good : TopGamma (M := N) w r γ)
    (sub : D.MemberSubset A (i.map r)) (mem : D.mem B (i.map γ))
    (red : Reduces (M := D) (i.map w) (i.map r) A B) : D.mem A (i.map γ) := by
  obtain ⟨b,hb,rfl⟩ := (i.full γ B).mp mem
  obtain ⟨h,map,reduce⟩ := red
  obtain ⟨g,mg,graph⟩ := map_down W Z i small big map
  obtainₛ a,ha := ⟪x ∈ r | ∃ y ∈ r, rd_entry0_sat_l(x,y,g) ∧ y ∈ b⟫
  have sb : N.MemberSubset a r := fun x hx => ((ha x).mp hx).1
  have pull x (hx : N.mem x r) y (hy : N.mem y r) (xy : Rd_entry_d (M := N) x y g) :
      N.mem x a ↔ N.mem y b := by
    constructor
    · intro xa
      obtain ⟨_,z,hz,xz,zb⟩ := (ha x).mp xa
      exact mg.1.2.2 x hx z hz y hy xz xy ▸ zb
    · exact fun yb => (ha x).mpr ⟨hx,y,hy,xy,yb⟩
  have ub := ub_preimage Z small ((good b).mp hb).2 (A := a) ⟨g,mg,pull⟩
  have same x (hx : N.mem x r) : N.mem x a ↔ D.mem (i.map x) A := by
    obtain ⟨y,hy,xy⟩ := mg.1.2.1 x hx
    exact (pull x hx y hy xy).trans (i.mem.symm.trans
      (reduce _ (i.mem.mpr hx) _ (i.mem.mpr hy) ((graph x hx y hy).mp xy)).symm)
  have eq : i.map a = A := by
    apply W.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (i.full a z).mp hz
      exact (same x (sb x hx)).mp hx
    · intro hz
      obtain ⟨x,hx,rfl⟩ := (i.full r z).mp (sub z hz)
      exact i.mem.mpr ((same x hx).mpr hz)
  exact (i.full γ A).mpr ⟨a,(good a).mpr ⟨sb,ub⟩,eq⟩
end SharedReals

section Countable
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P) (a : CountablePresentation C order g)
local_alias "D" => extension_l M Z P U P J
local_alias "O" => ct_order_l Z carrier order
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order g

include hw wd rank carrier in
/-- Works for arbitrary first-order grounds. No external
well-foundedness, countability or UB hypothesis on A. -/
theorem countable_wadge {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) {A B : D.Domain}
    (sub : D.MemberSubset A (a.i.map (a.j R))) (mem : D.mem B (a.i.map (a.j Γ)))
    (red : Reduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A B) :
    D.mem A (a.i.map (a.j Γ)) := by
  have el : Elementary a.j := countable_elementary C order g hw rank carrier a
  have gamma := (topGamma_iff_gamma Z real (theorem32 C)).mp good
  let L := ZFC.models_zf_l CN
  obtain ⟨small,gn⟩ := gamma_elementary Z L a.j el real gamma
  have big := countable_reals C order g hw wd rank carrier a real
  exact image_closed_preimage L (preserves_zf_l O Z g) a.i small big
    ((topGamma_iff_gamma L small (theorem32 CN)).mpr gn) sub mem red

include hw wd rank carrier in
/-- A Wadge-cofinal subfamily of j(Γ) suffices. This theorem does
not assert cofinality of any particular family. -/
theorem countable_steel_of_cofinal {R Γ : M.Domain} (real : Baire_d I w R)
    (good : TopGamma (M := M) w R Γ) (family : D.Domain → Prop)
    (inside : ∀ B, family B → D.mem B (a.i.map (a.j Γ)))
    (cofinal : ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∃ B, family B ∧ Reduces (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A B) :
    SteelInclusion C order g a (w := w) R Γ := by
  intro A sub ub
  obtain ⟨B,hB,red⟩ := cofinal A sub ub
  exact countable_wadge C order g hw wd rank carrier a real good sub (inside B hB) red

end Countable
#print axioms countable_wadge
#print axioms countable_steel_of_cofinal
end UltimateL.Sealing
