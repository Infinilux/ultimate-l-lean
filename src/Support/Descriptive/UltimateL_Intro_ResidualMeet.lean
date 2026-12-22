import UltimateL_Intro_Shift

/-!
# Simultaneous residual agreement on an arbitrary topological space

Componentwise intersections suffice, so we do not need countable choice
or a Baire category hypothesis on the source space.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF) {w X T U V F G : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (top : Topology (M := M) X T)
include Z top

theorem open_union (hu : M.mem U T) (hv : M.mem V T) :
    ∃ W, M.mem W T ∧ ∀ x, M.mem x X → (M.mem x W ↔ M.mem x U ∨ M.mem x V) := by
  obtain ⟨S,hs⟩ := KP.exists_pair (ZF.modelsKP Z) U V
  have sub : M.MemberSubset S T := by
    intro A hA
    rcases (hs A).mp hA with rfl|rfl
    · exact hu
    · exact hv
  obtain ⟨W,hw,law⟩ := top.2 S sub
  refine ⟨W,hw,fun x hx => (law x hx).trans ?_⟩
  constructor
  · rintro ⟨A,ha,e⟩
    rcases (hs A).mp ha with rfl|rfl
    · exact .inl e
    · exact .inr e
  · exact fun h => h.elim (fun e => ⟨U,(hs U).mpr (.inl rfl),e⟩)
      (fun e => ⟨V,(hs V).mpr (.inr rfl),e⟩)

set_option maxHeartbeats 600000 in
theorem simultaneous (hf : DenseSequence (M := M) w T F) (hg : DenseSequence (M := M) w T G) :
    ∃ H, DenseSequence (M := M) w T H ∧ ∀ x, M.mem x X → ResidualPoint (M := M) w T H x →
      ResidualPoint (M := M) w T F x ∧ ResidualPoint (M := M) w T G x := by
  have ff := fn0_function_l (ZF.modelsKP Z) hf.1
  have fg := fn0_function_l (ZF.modelsKP Z) hg.1
  obtainₛ H,hH,law := ⟪i ∈ w ↦ D ∈ T | D ∈ T ∧ ∃ A ∈ T, ∃ B ∈ T,
    Rd_entry_d(i,A,F) ∧ Rd_entry_d(i,B,G) ∧ (∀ x ∈ X, x ∈ D ↔ x ∈ A ∧ x ∈ B)⟫ using I
  case total =>
    intro i hi
    obtain ⟨A,ha,ea⟩ := ff.2.2 i hi
    obtain ⟨B,hb,eb⟩ := fg.2.2 i hi
    obtain ⟨D,hd,h⟩ := top.1.2.2 A ha B hb
    exact ⟨D,hd,A,ha,B,hb,ea,eb,h⟩
  case unique =>
    rintro i _ D E ⟨hd,A,_,B,_,ea,eb,d⟩ ⟨he,A',_,B',_,ea',eb',e⟩
    obtain rfl := ff.1.2 i A A' ea ea'
    obtain rfl := fg.1.2 i B B' eb eb'
    refine Z.1.eq_of_same_members D E fun x => ⟨fun hx => ?_,fun hx => ?_⟩
    · have xX := top.1.2.1 D hd x hx
      exact (e x xX).mpr ((d x xX).mp hx)
    · have xX := top.1.2.1 E he x hx
      exact (d x xX).mpr ((e x xX).mp hx)
  refine ⟨H,⟨fn0_of_function_l _ hH,?_⟩,?_⟩
  · intro i hi D _ eD U hu x hx
    obtain ⟨_,_,A,ha,B,hb,ea,eb,h⟩ := (law i D).mp eD
    obtain ⟨y,yu,ya⟩ := hf.2 i hi A ha ea U hu x hx
    obtain ⟨V,hv,v⟩ := top.1.2.2 U hu A ha
    obtain ⟨z,zv,zb⟩ := hg.2 i hi B hb eb V hv y ((v y (top.1.2.1 U hu y yu)).mpr ⟨yu,ya⟩)
    have zX := top.1.2.1 V hv z zv
    obtain ⟨zu,za⟩ := (v z zX).mp zv
    exact ⟨z,zu,(h z zX).mpr ⟨za,zb⟩⟩
  · intro x hx res
    constructor
    · intro i hi A _ ea
      obtain ⟨D,hd,eD⟩ := hH.2.2 i hi
      obtain ⟨_,_,A',_,_,_,ea',_,h⟩ := (law i D).mp eD
      exact ff.1.2 i A' A ea' ea ▸ ((h x hx).mp (res i hi D hd eD)).1
    · intro i hi B _ eb
      obtain ⟨D,hd,eD⟩ := hH.2.2 i hi
      obtain ⟨_,_,_,_,B',_,_,eb',h⟩ := (law i D).mp eD
      exact fg.1.2 i B' B eb' eb ▸ ((h x hx).mp (res i hi D hd eD)).2

end UltimateL.Intro.Wadge
