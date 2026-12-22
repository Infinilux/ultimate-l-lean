import UltimateL_CountableSealing
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-!
# Poveda §3.7: the collapse poset and comparison of the ordinal indices

An internal condition is a finite partial function on δ × ω such that
p(α,n) < α wherever defined. The order is reverse inclusion. The existence
of a generic with the prescribed agreement on reals and Γ is *not* inferred
from the existence of the poset or of an arbitrary generic.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate LevyValues / levyValues_m (w δ p) in M using I, Z.1 :=
  ⟪∀ x y, entry_sat_l(x,y,p) → ∃ α ∈ δ, ∃ n ∈ w, kpair_sat_l(x,α,n) ∧ y ∈ α⟫

/-- Internal finite partial functions, including the empty graph.
P itself is used as the external-to-the-carrier zero marker. -/
structure Levy (w δ K P U : M.Domain) : Prop where
  positions : M.IsCartesianProduct I K δ w
  conditions : ∀ p, M.mem p P ↔ Fn_d I w K δ p ∧ LevyValues w δ p
  order : ∀ p q, Entry_d M p q U ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p

variable {w δ K P U : M.Domain}

/-- Construction inside the model by separation and partial function spaces. -/
theorem levy_exists (w δ : M.Domain) : ∃ K P U, Levy Z w δ K P U := by
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct Z I δ w
  obtain ⟨B,hB⟩ := ZF.fn_set_l I Z w K δ
  obtainₛ P,hP := ⟪p ∈ B | LevyValues(w,δ,p)⟫
  obtainₛ U, _rel, hU := ⟪p, q ∈ P | q ⊆ p⟫ using (I)
  refine ⟨K,P,U,hK,?_,hU⟩
  intro p
  exact (hP p).trans (and_congr (hB p) Iff.rfl)

theorem Levy.poset (l : Levy Z w δ K P U) : Cond_order_d M P U P where
  refl p hp := (l.order p p).mpr ⟨hp,hp,fun _ h => h⟩
  trans p q r hp _ hr pq qr := (l.order p r).mpr
    ⟨hp,hr,fun x hx => ((l.order p q).mp pq).2.2 x (((l.order q r).mp qr).2.2 x hx)⟩
  zero p _ rel := (KP.mem_irrefl_d (ZF.modelsKP Z) P ((l.order p P).mp rel).2.1).elim

theorem Levy.top (hw : M.IsOmega w) (l : Levy Z w δ K P U) :
    ∃ p, M.mem p P ∧ ∀ q, M.mem q P → Entry_d M q p U := by
  obtain ⟨o,ho⟩ := KP.exists_empty (ZF.modelsKP Z)
  have h : M.mem o P := (l.conditions o).mpr
    ⟨ZF.fn_empty_l I Z hw ho, fun _ _ ⟨x,_,hx⟩ => (ho x hx).elim⟩
  exact ⟨o,h,fun q hq => (l.order q o).mpr ⟨hq,h,fun x hx => (ho x hx).elim⟩⟩

/-- Countability supplies an arbitrary generic, not the particular matching
collapse from §3.7. -/
theorem Levy.generic (hw : M.IsOmega w) (l : Levy Z w δ K P U)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ H, Generic_d M P U P H := by
  obtain ⟨p,hp,_⟩ := Levy.top Z hw l
  obtain ⟨H,g,_⟩ := internal_generic_l (Levy.poset Z l) enum onto hp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp))
  exact ⟨H,g⟩

section Common
variable {B Q z : M.Domain} {J : M.Domain → Prop}
    (ord : Cond_order_d M B Q z) (g : Generic_d M B Q z J)
local_alias "E" => extension_l M Z B Q z J

include ord g in
/-- A full check map, including all internal ordinals of the extension,
without any external well-foundedness assumption. -/
theorem every_ordinal_old (k : FullMap M E)
    (ground : ∀ a, Gval_d M B Q z J a (k.map a))
    {x : E.Domain} (hx : E.IsOrdinal x) :
    ∃ α, M.IsOrdinal α ∧ k.map α = x := by
  obtain ⟨b,gb⟩ := g.inhabited
  have hb := (g.proper b gb).1
  have ck (a t) (h : Check_d M b a t) : Qval_d M B Q z J t (k.map a) := by
    have name := check_name_l M (check_range_l M Z) hb h
    obtain ⟨x,hx⟩ := name_value_l (R := Q) (z := z) (U := J) name
    exact ((ground _).unique_l ord Z g ⟨b,t,gb,h,hx⟩).symm ▸ hx
  exact no_new_ordinals_l ord Z g hb k.map ck k.full k.inj hx

include ord g in
/-- Matching the old ordinals in the outer comparison suffices for
matching the Jensen-level indices. The right model can even be a larger
ordinal extension. -/
theorem compare_ordinals {W : Structure.{u}} {O : Structure.{v}}
    (ZW : W.Models ZF)
    (k : FullMap M E) (ground : ∀ a, Gval_d M B Q z J a (k.map a))
    (l : FullMap M W) (e : FullMap E O) (f : FullMap W O)
    (agree : ∀ α, M.IsOrdinal α → e.map (k.map α) = f.map (l.map α))
    (x : E.Domain) (hx : E.IsOrdinal x) :
    ∃ y, W.IsOrdinal y ∧ e.map x = f.map y := by
  obtain ⟨α,hα,rfl⟩ := every_ordinal_old Z ord g k ground hx
  exact ⟨l.map α,(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZW) l.map l.inj l.full).mp hα,
    agree α hα⟩

end Common

end UltimateL.Sealing

