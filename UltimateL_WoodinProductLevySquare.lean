import UltimateL_BoundedLevyRows
import YesMetaZFC.Model.Forcing.Boolean.DensePushExtension
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse

/-!
# The entire bounded-extension square, not just its checked elements

The product and the ordinary collapse use a single generic and its dense
image. At a bounded cut we **do not** assume the filters or extensions
match. Instead we check that the two maps of conditions are dense and the
lower map is the restriction of the upper one. This is a statement about
ground-model graphs. The resulting square commutes on every interpreted
name, even over a nonstandard ground. No inaccessible or regular cardinal
hypothesis occurs in this comparison.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Keep the actual name transformation as well as the isomorphism.
A bare isomorphism fixing the ground would not determine a square
on externally ill-founded extensions. -/
structure Relabel (P R Q S F : M.Domain) (G H : M.Domain → Prop)
    (f : (extension_l M Z P R P G).Domain → (extension_l M Z Q S Q H).Domain) : Prop where
  values : ∀ a s t, Qval_d M P R P G s a → Nmap_d M F s t → Qval_d M Q S Q H t (f a)
  mem : ∀ a b, (extension_l M Z P R P G).mem a b ↔ (extension_l M Z Q S Q H).mem (f a) (f b)
  inj : Function.Injective f
  onto : Function.Surjective f
  over : ∀ x a, Gval_d M P R P G x a ↔ Gval_d M Q S Q H x (f a)

variable {P R Q S F C T D V B : M.Domain} {G H : M.Domain → Prop}

theorem relabel_of_pull (op : Cond_order_d M P R P) (oq : Cond_order_d M Q S Q)
    (dense : Dmap_d P R P Q S Q F) (gen : Generic_d M Q S Q H)
    (pull : Pull_generic_d M F H = G) :
    Generic_d M P R P G ∧ ∃ f, Relabel Z P R Q S F G H f := by
  obtain ⟨b,hb⟩ := gen.inhabited
  have hits q (hq : Below_d M Q S Q q b) := dense.dense q hq.1 hq.2.1
  have r := dense.regular_l oq
  have src := reg_generic_l op oq Z r gen (r.dense_hit_l Z oq gen hb hits)
  have iso := r.dense_ground_values_l Z op oq dense.functional gen hb hits
  rw [pull] at src iso
  obtain ⟨f,vals,mem,inj,onto,over⟩ := iso
  exact ⟨src,f,vals,mem,inj,onto,over⟩

/-- Literal pullback commutes with cutting the two condition sets.
The graph on the low side is data in the ground, not a filter. -/
theorem cut_pull (low : Dmap_d C T C D V D B)
    (edges : ∀ p q, Entry_d M p q B ↔ M.mem p C ∧ Entry_d M p q F)
    (pull : Pull_generic_d M F H = G) :
    Pull_generic_d M B (fun q => M.mem q D ∧ H q) = (fun p => M.mem p C ∧ G p) := by
  rw [← pull]
  funext p
  apply propext
  constructor
  · rintro ⟨q,pq,_,hq⟩
    exact ⟨((edges p q).mp pq).1,q,((edges p q).mp pq).2,hq⟩
  · rintro ⟨pc,q,pq,hq⟩
    have pq' := (edges p q).mpr ⟨pc,pq⟩
    exact ⟨q,pq',(low.domain p q pq').2.1,hq⟩

/-- A canonical inclusion along a literal suborder. -/
structure Keep (C T P R : M.Domain) (U G : M.Domain → Prop)
    (i : (extension_l M Z C T C U).Domain → (extension_l M Z P R P G).Domain) : Prop where
  inj : Function.Injective i
  full : ∀ a y, (extension_l M Z P R P G).mem y (i a) ↔
    ∃ b, (extension_l M Z C T C U).mem b a ∧ i b = y
  values : ∀ a t, Qval_d M C T C U t a → Qval_d M P R P G t (i a)

variable {G₀ H₀ : M.Domain → Prop}
local_alias "PG" => extension_l M Z P R P G
local_alias "QH" => extension_l M Z Q S Q H
local_alias "CG" => extension_l M Z C T C G₀
local_alias "DH" => extension_l M Z D V D H₀

/-- Literal commutation on the **whole** bounded extension, proved by
transporting a representative of each object and using name uniqueness. -/
theorem commute {f : PG.Domain → QH.Domain} {g : CG.Domain → DH.Domain}
    {i : CG.Domain → PG.Domain} {j : DH.Domain → QH.Domain}
    (hi : Relabel Z P R Q S F G H f) (lo : Relabel Z C T D V B G₀ H₀ g)
    (left : Keep Z C T P R G₀ G i) (right : Keep Z D V Q S H₀ H j)
    (edges : ∀ p q, Entry_d M p q B ↔ M.mem p C ∧ Entry_d M p q F)
    (a : CG.Domain) : f (i a) = j (g a) := by
  obtain ⟨s,ns,sv⟩ := value_name_l a
  obtain ⟨t,st⟩ := nmap_exists_l M Z F s
  exact qval_unique_l (hi.values _ s t (left.values a s sv) st)
    (right.values _ t (lo.values a s t sv ((nmap_restriction_l Z edges ns).mp st)))

/-- An old real of an actual initial extension, read at the endpoint
using exactly the same forcing name as in that initial extension. -/
def Born (w C T P R : M.Domain) (U G : M.Domain → Prop)
    (x : (extension_l M Z P R P G).Domain) : Prop :=
  ∃ τ y ν, Qval_d M C T C U τ y ∧ Qval_d M P R P G τ x ∧
    Gval_d M C T C U w ν ∧ Fn0_d (M:=extension_l M Z C T C U) ν ν y

theorem born_iff {w : M.Domain} {i : CG.Domain → PG.Domain}
    (left : Keep Z C T P R G₀ G i) (x : PG.Domain) :
    Born Z w C T P R G₀ G x ↔
      ∃ a ν, Gval_d M C T C G₀ w ν ∧ Fn0_d (M:=CG) ν ν a ∧ i a = x := by
  constructor
  · rintro ⟨t,a,ν,ta,tx,hν,fn⟩
    exact ⟨a,ν,hν,fn,qval_unique_l (left.values _ _ ta) tx⟩
  · rintro ⟨a,ν,hν,fn,rfl⟩
    obtain ⟨t,_,ta⟩ := value_name_l a
    exact ⟨t,a,ν,ta,left.values _ _ ta,hν,fn⟩

theorem born_iff_relabel {w : M.Domain} {f : PG.Domain → QH.Domain} {g : CG.Domain → DH.Domain}
    {i : CG.Domain → PG.Domain} {j : DH.Domain → QH.Domain}
    (src : CG.Models ZF) (tgt : DH.Models ZF)
    (hi : Relabel Z P R Q S F G H f) (lo : Relabel Z C T D V B G₀ H₀ g)
    (left : Keep Z C T P R G₀ G i) (right : Keep Z D V Q S H₀ H j)
    (square : ∀ a, f (i a) = j (g a)) (x : PG.Domain) :
    Born Z w C T P R G₀ G x ↔ Born Z w D V Q S H₀ H (f x) := by
  have real (ν y : CG.Domain) : Fn0_d (M:=CG) ν ν y ↔ Fn0_d (M:=DH) (g ν) (g ν) (g y) := by
    let ρ : Env CG 2 := ⟨fun k => [ν,y].get k,fun _ => y⟩
    exact (fn0_sat_l src.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((formula_image_l g lo.onto lo.mem _ ρ).trans
        (fn0_sat_l tgt.1 (image_env_l g ρ) (.bound 0) (.bound 0) (.bound 1)))
  rw [born_iff Z left, born_iff Z right]
  constructor
  · rintro ⟨a,ν,hν,fn,rfl⟩
    exact ⟨g a,g ν,(lo.over w ν).mp hν,(real ν a).mp fn,(square a).symm⟩
  · rintro ⟨b,μ,hμ,fn,bx⟩
    obtain ⟨a,rfl⟩ := lo.onto b
    obtain ⟨ν,rfl⟩ := lo.onto μ
    exact ⟨a,ν,(lo.over w ν).mpr hμ,(real ν a).mpr fn,hi.inj ((square a).trans bx)⟩

#print axioms relabel_of_pull
#print axioms cut_pull
#print axioms commute
#print axioms born_iff_relabel

end UltimateL.Intro.WeakCollapse.ProductLevy
