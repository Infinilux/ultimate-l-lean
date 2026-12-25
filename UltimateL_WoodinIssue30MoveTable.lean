import UltimateL_WoodinIssue30ActualExtension
/-!
# A bounded read moves across a realized cut

The ambient coordinate model T need not have either generic as a
parameter. Use the common square from B, interpreted in the *actual*
target prefix, to create its table for the same x.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {B M N T : Structure.{0}} (z : B.Models ZF) (Z : M.Models ZF)
  (W : N.Models ZF) (U : T.Models ZF)
  (p : FullMap B M) (q : FullMap B N) (d : FullMap M T) (e : FullMap N T)
  (over : ∀ a, d.map (p.map a) = e.map (q.map a))
  {w Ω : B.Domain} {P R : N.Domain} {f : M.Domain → Prop} {g : N.Domain → Prop}
  {x : T.Domain}
local_alias "k₀" => ZF.modelsKP z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
local_alias "E" => extension_l N W P R P g

include z Z U over in
theorem move_table (O : Cond_order_d N P R P) (gen : Generic_d N P R P g)
    (i : FullMap N E) (gi : ∀ a, Gval_d N P R P g a (i.map a))
    (m : FullMap M E) (agree : ∀ a, m.map (p.map a) = i.map (q.map a))
    (present : Realized m f)
    (real : Fn0_d (M:=T) (e.map (q.map w)) (e.map (q.map w)) x)
    {A : M.Domain} (sq : M.IsCartesianProduct I A (p.map w) (p.map w)) (read : Table d A f x) :
    ∃ D, N.IsCartesianProduct J D (q.map w) (q.map w) ∧ Table e D g x := by
  have zE := preserves_zf_l O W gen
  obtain ⟨D,box⟩ := ZF.exists_cartesianProduct z (kp_pair_l k₀) w w
  obtain rfl : A = p.map D := product_unique k sq
    (image_product_l p.map p.inj p.full box)
  have sq' : N.IsCartesianProduct J (q.map D) (q.map w) (q.map w) :=
    image_product_l q.map q.inj q.full box
  have sub := real_subset (ZF.modelsKP U) l e sq' real
  obtain ⟨F,val⟩ := present
  obtain ⟨table,bit⟩ := read
  let L := i.map (q.map D)
  let S := m.map table
  obtainₛ Y,rep := ⟪u ∈ L | ∃ b ∈ F, entry_sat_l(u,b,S)⟫
  refine ⟨q.map D,sq',(Table.subvalue W g e O gen (q.map D) x sub).mpr
    ⟨i,Y,gi,fun a ha => ((rep a).mp ha).1,?_⟩⟩
  intro a
  by_cases ha : N.mem a (q.map D)
  · obtain ⟨b,hb,rfl⟩ := (q.full D a).mp ha
    rw [rep,←over,bit _ (p.mem.mpr hb)]
    apply (and_iff_right (i.mem.mpr ha)).trans
    constructor
    · rintro ⟨u,hu,entry⟩
      obtain ⟨v,hv,rfl⟩ := (val u).mp hu
      rw [←agree] at entry
      exact ⟨v,hv,(link_entry k zE.1 m _ _ table).mpr entry⟩
    · rintro ⟨v,hv,entry⟩
      refine ⟨m.map v,(val _).mpr ⟨v,hv,rfl⟩,?_⟩
      rw [←agree]
      exact (link_entry k zE.1 m _ _ table).mp entry
  · exact iff_of_false (fun h => ha (i.mem.mp ((rep _).mp h).1)) (fun h => ha (e.mem.mp (sub _ h)))

#print axioms move_table
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
