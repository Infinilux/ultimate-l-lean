import UltimateL_WoodinGHNativeDeltaTest
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Graph
/-! Bounded original-language test for membership in each of the thirteen
rudimentary outputs, before the output has a name in the old carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable (hE : Extensional M) (k : Ri_sym) in
set_predicate GhRudImageMember / ghRudImageMember_m (x y t) in M using hE satisfies ghRudImageMemberRead :=
  ⟪∃ a ∈ (if (ri_left_l k true false) then x else y),
    ∃ b ∈ (if (ri_right_l k true false) then x else y), ri_value_sat_l[k] (x,a,b,t)⟫

theorem gh_rud_image_member_delta {n} (k : Ri_sym) (x y t : Term n) :
    (ghRudImageMember_m k x y t).IsDelta0 := by
  cases k <;> exact .existsMem _ (.existsMem _ (ri_value_delta_l ..))

include Z in
theorem gh_rud_image_member_read {n} (ρ : Env M n) (k : Ri_sym) (x y z t : Term n) :
    Formula.satisfies ρ (ghRudImageMember_m k x y t) ↔ Rd_mem_d (ri_symbol_l k) (x.eval ρ) (y.eval ρ) (z.eval ρ) (t.eval ρ) := by
  obtain ⟨u,hu⟩ := rd_fun_exists_l K (ri_symbol_l k) (x.eval ρ) (y.eval ρ) (z.eval ρ)
  have h := ((ri_image_value_l k _ _ _ u).mpr hu (t.eval ρ)).symm.trans (hu (t.eval ρ))
  rw [ghRudImageMemberRead Z.1 k, GhRudImageMember]
  cases k <;> exact h

set_predicate GhRudTripleMember / ghRudTripleMember_m (x y z t) in M :=
  ⟪pair0_sat_l(t,x,x) ∨ ∃ p ∈ t, kpair0_sat_l(p,y,z) ∧ pair0_sat_l(t,x,p)⟫

set_predicate GhRudUnionMem / ghRudUnionMem_m (x t) in M := ⟪∃ a ∈ x, t ∈ a⟫
set_predicate GhRudOpairMem / ghRudOpairMem_m (x y t) in M := ⟪pair0_sat_l(t,x,x) ∨ pair0_sat_l(t,x,y)⟫
set_predicate GhRudAdjMem / ghRudAdjMem_m (x y z t) in M := ⟪GhEqual(t,x) ∨ kpair0_sat_l(t,y,z)⟫
set_predicate GhRudDiffMem / ghRudDiffMem_m (x y t) in M := ⟪t ∈ x ∧ t ∉ y⟫
set_predicate GhRudPairMem / ghRudPairMem_m (x y t) in M := ⟪GhEqual(t,x) ∨ GhEqual(t,y)⟫

noncomputable def ghRudBoundMember_m {n} : Rd_sym → Term n → Term n → Term n → Term n → Formula 1 n
  | .pair,x,y,_,t => ghRudPairMem_m x y t
  | .diff,x,y,_,t => ghRudDiffMem_m x y t
  | .prod,x,y,_,t => ghRudImageMember_m .prod x y t
  | .mid,x,y,_,t => ghRudImageMember_m .mid x y t
  | .last,x,y,_,t => ghRudImageMember_m .last x y t
  | .union,x,_,_,t => ghRudUnionMem_m x t
  | .range,x,y,_,t => ghRudImageMember_m .range x y t
  | .mem,x,y,_,t => ghRudImageMember_m .mem x y t
  | .fibers,x,y,_,t => ghRudImageMember_m .fibers x y t
  | .opair,x,y,_,t => ghRudOpairMem_m x y t
  | .triple,x,y,z,t => ghRudTripleMember_m x y z t
  | .adj,x,y,z,t => ghRudAdjMem_m x y z t
  | .fiber,x,y,_,t => rd_entry0_m t y x

theorem gh_rud_mem_delta {n} (k : Rd_sym) (x y z t : Term n) :
    (ghRudBoundMember_m k x y z t).IsDelta0 := by
  cases k
  · exact .disj (.atom _ _ _) (.atom _ _ _)
  · exact .conj (.mem _ _) (.neg (.mem _ _))
  · exact gh_rud_image_member_delta ..
  · exact gh_rud_image_member_delta ..
  · exact gh_rud_image_member_delta ..
  · exact .existsMem _ (.mem _ _)
  · exact gh_rud_image_member_delta ..
  · exact gh_rud_image_member_delta ..
  · exact gh_rud_image_member_delta ..
  · exact .disj (pair0_delta_l ..) (pair0_delta_l ..)
  · exact .disj (pair0_delta_l ..) (.existsMem _ (.conj (kpair0_delta_l ..) (pair0_delta_l ..)))
  · exact .disj (.atom _ _ _) (kpair0_delta_l ..)
  · exact rd_entry0_delta_l ..

include Z in
theorem gh_rud_mem_read {n} (ρ : Env M n) (k : Rd_sym) (x y z t : Term n) :
    Formula.satisfies ρ (ghRudBoundMember_m k x y z t) ↔ Rd_mem_d k (x.eval ρ) (y.eval ρ) (z.eval ρ) (t.eval ρ) := by
  have sg {a s : M.Domain} : Pair_d M s a a ↔ (∀ v, M.mem v s ↔ v=a) :=
    ⟨fun h v => (h v).trans ⟨fun q => q.elim id id,Or.inl⟩,
     fun h v => (h v).trans ⟨Or.inl,fun q => q.elim id id⟩⟩
  cases k with
  | pair => exact ghRudPairMem_sat_l Z.1 ..
  | diff => exact ghRudDiffMem_sat_l ..
  | prod => exact gh_rud_image_member_read Z ρ .prod x y z t
  | mid => exact gh_rud_image_member_read Z ρ .mid x y z t
  | last => exact gh_rud_image_member_read Z ρ .last x y z t
  | union => exact ghRudUnionMem_sat_l ..
  | range => exact gh_rud_image_member_read Z ρ .range x y z t
  | mem => exact gh_rud_image_member_read Z ρ .mem x y z t
  | fibers => exact gh_rud_image_member_read Z ρ .fibers x y z t
  | opair => exact (ghRudOpairMem_sat_l Z.1 ..).trans (or_congr sg Iff.rfl)
  | triple =>
    apply (ghRudTripleMember_sat_l Z.1 ..).trans
    refine or_congr sg ⟨fun ⟨p,_,yp,tp⟩ => ⟨p,yp,tp⟩,?_⟩
    rintro ⟨p,yp,tp⟩
    exact ⟨p,(tp p).mpr (.inr rfl),yp,tp⟩
  | adj => exact ghRudAdjMem_sat_l Z.1 ..
  | fiber => exact rd_entry0_sat_l Z.1 ..

#print axioms gh_rud_mem_delta
#print axioms gh_rud_mem_read
end UltimateL.Intro.RankMarker
