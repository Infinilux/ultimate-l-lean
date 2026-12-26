import UltimateL_WoodinGHCriticalPoint

/-! Pressing down for all regressive relations coded in the source, with no choice of a section. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (seed : GhSeedPoint (M:=M) C f κ κ H)

include hw map tt seed in
set_option maxHeartbeats 2500000 in
theorem gh_critical_regressive (ah : M.mem A H) (gg : Rd_entry_d g g' f)
    (reg : ∀ i, M.mem i A → ∃ j, M.mem j i ∧ Rd_entry_d i j g) :
    ∃ j, M.mem j κ ∧ Rd_entry_d κ j g' := by
  obtain ⟨_,_,_,_,_,tr⟩ := seed
  obtain ⟨_,_,A',aa,ka⟩ := (tr A).mp ah
  let ρ (A g : M.Domain) : Env M 2 := ⟨fun i => [A,g].get i,fun _ => A⟩
  let ψ : Formula 1 3 := .existsMem .newest (rd_entry0_m (.bound 1) .newest (.bound 3))
  have reg' := gh_seed_all Z hw map tt ψ
    ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
    (.existsMem _ (rd_entry0_delta_l ..)) (ρ A g) (ρ A' g')
    (Fin.cases aa (Fin.cases gg (fun i => i.elim0))) 0
  simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1] at reg'
  exact reg'.mp reg κ ka

include hw map rc tt seed in
set_option maxHeartbeats 2600000 in
theorem gh_critical_fiber (ah : M.mem A H) (gg : Rd_entry_d g g' f)
    (jj : Rd_entry_d j j f) (hit : Rd_entry_d κ j g') :
    ∃ D, M.mem D H ∧ ∀ i, M.mem i D ↔ M.mem i A ∧ Rd_entry_d i j g := by
  obtain ⟨_,_,_,_,_,tr⟩ := seed
  obtain ⟨ac,ak,A',aa,ka⟩ := (tr A).mp ah
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have gc := fn.input_mem_of_pairMember gg
  obtain ⟨X,xc,fib⟩ := rc.exists_l K .fiber gc (fn.input_mem_of_pairMember jj) gc
  obtain ⟨Y,yc,diff⟩ := rc.exists_l K .diff ac xc ac
  obtain ⟨D,dc',cut⟩ := rc.exists_l K .diff ac yc ac
  have read i : M.mem i D ↔ M.mem i A ∧ Rd_entry_d i j g := by
    refine (cut i).trans ⟨fun ⟨ia,no⟩ => ⟨ia,?_⟩,fun ⟨ia,ij⟩ => ⟨ia,?_⟩⟩
    · exact Classical.byContradiction fun bad => no ((diff i).mpr ⟨ia,fun ix => bad ((fib i).mp ix)⟩)
    exact fun iy => ((diff i).mp iy).2 ((fib i).mpr ij)
  obtain ⟨D',_,dd⟩ := fn.2.2 D dc'
  let ρ (A j g D : M.Domain) : Env M 4 := ⟨fun i => [A,j,g,D].get i,fun _ => A⟩
  let ψ : Formula 1 5 := .imp (rd_entry0_m .newest (.bound 2) (.bound 3)) (.mem .newest (.bound 4))
  have law := gh_seed_all Z hw map tt ψ ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩⟩
    (.imp (rd_entry0_delta_l ..) (.mem ..)) (ρ A j g D) (ρ A' j g' D')
    (Fin.cases aa (Fin.cases jj (Fin.cases gg (Fin.cases dd (fun i => i.elim0))))) 0
  simp only [ψ,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1] at law
  exact ⟨D,(tr D).mpr ⟨dc',fun i id' => ak i ((read i).mp id').1,D',dd,
    law.mp (fun i ia ij => (read i).mpr ⟨ia,ij⟩) κ ka hit⟩,read⟩

#print axioms gh_critical_regressive
#print axioms gh_critical_fiber
end UltimateL.Intro.RankMarker
