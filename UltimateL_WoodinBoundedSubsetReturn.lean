import UltimateL_WoodinBoundedFilterReturn

/-!
# Return every bounded-stage subset of a checked set

With the actual filter in the original model, an arbitrary subset of
a checked set is read from a ground relation of positive decisions.
The checked set itself need not be small. In particular the bound
concerns the stage, not the cardinality of a tree or of its labels.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u v z

section Decisions
variable {M : Structure.{u}} (Z : M.Models ZF) {P U : M.Domain} {G : M.Domain → Prop}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "D" => extension_l M Z P U P G

/-- A relation belonging to the ground, not an external assignment
of antichains. No chain condition is needed. -/
theorem ground_decisions (pos : Cond_order_d M P U P) (gen : Generic_d M P U P G)
    (j : FullMap M D) (base : ∀ a, Gval_d M P U P G a (j.map a))
    (B : M.Domain) (T : D.Domain) :
    ∃ D₀ : M.Domain, ∀ r, M.mem r B →
      (D.mem (j.map r) T ↔ ∃ p, G p ∧ Entry_d M r p D₀) := by
  obtain ⟨τ,_,val⟩ := value_name_l T
  obtain ⟨b,bg⟩ := gen.inhabited
  obtainₛ A,aa := ⟪B ∪ P⟫
  obtainₛ D₀,_rel,read := ⟪r,p ∈ A | ∃ t, check_sat_l(b,r,t) ∧ mem_force_sat_l(P,U,P,p,t,τ)⟫ using I
  have checked r t (rt : Check_d M b r t) : Qval_d M P U P G t (j.map r) := by
    obtain ⟨x,tx⟩ := name_value_l (R:=U) (z:=P) (U:=G)
      (check_name_l M (check_range_l M Z) (gen.proper b bg).1 rt)
    have v : Gval_d M P U P G r x := ⟨b,t,bg,rt,tx⟩
    exact v.unique_l pos Z gen (base r) ▸ tx
  refine ⟨D₀,?_⟩
  intro r rb
  constructor
  · intro hr
    obtain ⟨t,rt,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 r
    obtain ⟨p,pg,force⟩ := (qval_mem_forcing_l pos Z gen (checked r t rt) val).mpr hr
    exact ⟨p,pg,(read r p).mpr ⟨(aa r).mpr (.inl rb),(aa p).mpr (.inr (gen.proper p pg).1),
      t,rt,force⟩⟩
  · rintro ⟨p,pg,rp⟩
    obtain ⟨_,_,t,rt,force⟩ := (read r p).mp rp
    exact (qval_mem_forcing_l pos Z gen (checked r t rt) val).mp ⟨p,pg,force⟩

end Decisions

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e
variable {N : Structure.{v}} {V : Structure.{z}}
    (ZN : N.Models ZF) (ZV : V.Models ZF)
    (k : FullMap M N) (i : FullMap E V) (j : FullMap N V)
    (square : ∀ x, i.map (e.map x) = j.map (k.map x))
    {R : N.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w) R)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (k.map w))
    (reach : ∀ x, StandardRStar Z w δ P U G x → V.mem (i.map x) (j.map R))
include hi g eg ZV square real dc reach

/-- The same bounded-stage object, not merely an isomorphic copy
or an approximation with the same old-real answers. -/
theorem bounded_subset_return (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w δ) (s : Stage)
    {B : M.Domain} {T : s.model.Domain} (sub : s.model.MemberSubset T (s.j.map B)) :
    ∃ Y, N.MemberSubset Y (k.map B) ∧ j.map Y = i.map (s.i.map T) := by
  obtain ⟨H,bound,filter⟩ := bounded_filter_return C hi g eg ZN ZV k i j square real dc reach hw card s
  obtain ⟨D,graph⟩ := ground_decisions Z (Levy.poset Z s.low) s.gen s.j s.ground B T
  let X := k.map B
  let L := k.map D
  obtainₛ Y,read := ⟪r ∈ X | ∃ p ∈ H, entry_sat_l(r,p,L)⟫
  have ent := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have old (r : M.Domain) (rb : M.mem r B) : N.mem (k.map r) Y ↔ s.model.mem (s.j.map r) T := by
    rw [graph r rb]
    constructor
    · intro h
      obtain ⟨_,p,ph,rp⟩ := (read _).mp h
      obtain ⟨q,_,rfl⟩ := (k.full _ p).mp (bound p ph)
      exact ⟨q,(filter q).mp ph,(ent r q D).mpr rp⟩
    · rintro ⟨p,pg,rp⟩
      exact (read _).mpr ⟨k.mem.mpr rb,k.map p,(filter p).mpr pg,(ent r p D).mp rp⟩
  have sy : N.MemberSubset Y (k.map B) := fun r h => ((read r).mp h).1
  refine ⟨Y,sy,ZV.1.eq_of_same_members _ _ ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨r,hr,rfl⟩ := (j.full Y x).mp hx
    obtain ⟨b,hb,rfl⟩ := (k.full B r).mp (sy r hr)
    rw [← square,← s.square,i.mem,s.i.mem]
    exact (old b hb).mp hr
  · intro hx
    obtain ⟨r,hr,rfl⟩ := ((s.i.composed i).full T x).mp hx
    obtain ⟨b,hb,rfl⟩ := (s.j.full B r).mp (sub r hr)
    change V.mem (i.map (s.i.map (s.j.map b))) (j.map Y)
    rw [s.square,square,j.mem]
    exact (old b hb).mpr hr

#print axioms ground_decisions
#print axioms bounded_subset_return
end UltimateL.Intro.WeakCollapse.ProductLevy
