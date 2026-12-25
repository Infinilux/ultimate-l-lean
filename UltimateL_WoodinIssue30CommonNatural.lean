import UltimateL_WoodinIssue30LetterLift
/-!
# Issue 30: agreement on natural numbers from one represented elementary map

No external standardness of either natural-number system is used.
The graph of the map on these arguments in the common structure
allows induction *there*, including for nonstandard naturals.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Omega / issue30Omega_m (w) in M :=
  ⟪Formula.satisfies_isOmega_iff(w)⟫

set_predicate Issue30Zero / issue30Zero_m (w) in M :=
  ⟪Formula.satisfies_isEmpty_iff(w)⟫

set_predicate Issue30Succ / issue30Succ_m (a b) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(a,b)⟫

variable {V N : Structure.{0}} (ZV : V.Models ZF) (ZN : N.Models ZF)
  (u : FullMap M N) (v : FullMap V N) {j : M.Domain → V.Domain} (el : Elementary j)
include el

theorem issue30_elem_mem (a b : M.Domain) : M.mem a b ↔ V.mem (j a) (j b) := by
  let ρ : Env M 2 := ⟨fun i => [a,b].get i, fun _ => a⟩
  exact el (.mem (.bound 0) (.bound 1)) (by simp [Definitional.Formula.FreeClosed]) ρ

include Z ZV in
theorem issue30_elem_entry (a b t : M.Domain) : Entry_d M a b t ↔ Entry_d V (j a) (j b) (j t) := by
  let ρ : Env M 3 := ⟨fun i => [a,b,t].get i, fun _ => a⟩
  apply (entry_sat_l M Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply (el _ (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ).trans
  exact entry_sat_l V ZV.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)

theorem issue30_elem_omega {w : M.Domain} (hw : M.IsOmega w) : V.IsOmega (j w) := by
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  apply (issue30Omega_sat_l (image_env_l j ρ) (.bound 0)).mp
  apply (el _ ?_ ρ).mp
  · exact (issue30Omega_sat_l ρ (.bound 0)).mpr hw
  · exact issue30Omega_m_freeClosed _ rfl

theorem issue30_elem_zero {e : M.Domain} (empty : ∀ a, ¬ M.mem a e) : ∀ a, ¬ V.mem a (j e) := by
  let ρ : Env M 1 := ⟨fun _ => e,fun _ => e⟩
  apply (issue30Zero_sat_l (image_env_l j ρ) (.bound 0)).mp
  apply (el _ ?_ ρ).mp
  · exact (issue30Zero_sat_l ρ (.bound 0)).mpr empty
  · exact issue30Zero_m_freeClosed _ rfl

theorem issue30_elem_succ {a b : M.Domain} (su : M.SuccessorOf b a) :
    V.SuccessorOf (j b) (j a) := by
  let ρ : Env M 2 := ⟨fun i => [a,b].get i,fun _ => a⟩
  apply (issue30Succ_sat_l (image_env_l j ρ) (.bound 1) (.bound 0)).mp
  apply (el _ ?_ ρ).mp
  · exact (issue30Succ_sat_l ρ (.bound 1) (.bound 0)).mpr su
  · exact issue30Succ_m_freeClosed _ _ rfl rfl

include Z ZV ZN in
theorem issue30_common_omega {w : M.Domain} (hw : M.IsOmega w) : u.map w = v.map (j w) :=
  (image_omega_kp_l u.map u.inj u.full Z (ZF.modelsKP ZN) hw).eq_l ZN.1
    (image_omega_kp_l v.map v.inj v.full ZV (ZF.modelsKP ZN) (issue30_elem_omega el hw))

include Z ZV ZN in
theorem issue30_common_naturals {w : M.Domain} {J : N.Domain} (hw : M.IsOmega w)
    (fn : Structure.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) J)
    (represented : ∀ i, M.mem i w → Entry_d N (u.map i) (v.map (j i)) J) :
    ∀ i, M.mem i w → u.map i = v.map (j i) := by
  have kw := image_omega_kp_l u.map u.inj u.full Z (ZF.modelsKP ZN) hw
  have diag : ∀ a, N.mem a (u.map w) → Entry_d N a a J := by
    apply kw.induction
    · obtainₛ D, sub := ⟪a ∈ u.map w | entry_sat_l(a,a,J)⟫
      exact ⟨D,sub⟩
    · intro a empty
      obtain ⟨b,hb,bw⟩ := hw.1.1
      have zero : ∀ t, ¬ N.mem t (v.map (j b)) := by
        intro t ht
        obtain ⟨r,rb,_⟩ := (v.full _ _).mp ht
        exact issue30_elem_zero el hb r rb
      have eu := ZN.1.eq_of_same_members (u.map b) a (by
        intro t
        constructor
        · intro h
          obtain ⟨r,rb,_⟩ := (u.full _ _).mp h
          exact (hb r rb).elim
        · intro h
          exact (empty t h).elim)
      have ev := ZN.1.eq_of_same_members (v.map (j b)) a
        (fun t => ⟨fun ht => (zero t ht).elim,fun ht => (empty t ht).elim⟩)
      have hh := represented b bw
      rw [eu,ev] at hh
      exact hh
    · intro a aw ih b su
      obtain ⟨r,rw,rfl⟩ := (u.full _ _).mp aw
      have eq := fn.2 _ _ _ ih (represented r rw)
      obtain ⟨s,rs,sw⟩ := hw.1.2 r rw
      have us := image_successor_l u.map u.inj u.full (hEN:=ZN.1) Z.1 rs
      have vs := image_successor_l v.map v.inj v.full (hEN:=ZN.1) ZV.1 (issue30_elem_succ el rs)
      rw [← eq] at vs
      have eu := us.eq ZN.1 su
      have ev := vs.eq ZN.1 su
      have hh := represented s sw
      rw [eu,ev] at hh
      exact hh
  exact fun i iw => fn.2 _ _ _ (diag _ (u.mem.mpr iw)) (represented i iw)

#print axioms issue30_common_naturals
end UltimateL.Intro.WeakCollapse
