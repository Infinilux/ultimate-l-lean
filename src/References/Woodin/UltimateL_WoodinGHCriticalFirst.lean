import UltimateL_WoodinGHCriticalNormal

/-! The first ordinal without a source-coded injection into omega is independent of the response map. -/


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

set_predicate GhCriticalFirst / ghCriticalFirst_m (C w κ) in M using Z.1, J :=
  ⟪κ ∈ C ∧ Formula.satisfies_isOrdinal_iff(κ) ∧
    (∀ e ∈ C, ¬Formula.satisfies_isInjectionFromTo_iff(e,κ,w)) ∧
    ∀ i ∈ κ, ∃ e ∈ C, Formula.satisfies_isInjectionFromTo_iff(e,i,w)⟫

include Z in
theorem gh_critical_first_unique (p : GhCriticalFirst Z C w κ)
    (q : GhCriticalFirst Z C w γ) : κ = γ := by
  rcases KP.ordinal_trichotomy_l K p.2.1 q.2.1 with eq|kg|gk
  · exact eq
  · obtain ⟨e,ec,inj⟩ := q.2.2.2 κ kg
    exact (p.2.2.1 e ec inj).elim
  obtain ⟨e,ec,inj⟩ := p.2.2.2 γ gk
  exact (q.2.2.1 e ec inj).elim

include hw map tt in
set_option maxHeartbeats 2800000 in
theorem gh_critical_first (tb : M.TransitiveSet B) (wb : M.mem w B)
    (ord : M.IsOrdinal r) (rs : Rd_entry_d r s f) (lt : M.mem r s) :
    ∃ κ, (κ = r ∨ M.mem κ r) ∧ GhCriticalFirst Z C w κ := by
  obtain ⟨τ,bound,ot,⟨τ',ht,gain⟩,fix⟩ := gh_critical_point Z hw map tt ord rs lt
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have tc := fn.input_mem_of_pairMember ht
  obtainₛ X,cut := ⟪i ∈ C | (i = r ∨ i ∈ r) ∧
    ∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,i,w)⟫ using J
  have tx : M.mem τ X := by
    refine (cut τ).mpr ⟨tc,bound,?_⟩
    intro e ec inj
    obtain ⟨a,at',entry⟩ := gh_step_onto Z hw map tt ht (map.2.2.2.1 w wb)
      (fun i iw => map.2.2.2.1 i (tb w wb i iw)) ec inj τ gain
    exact KP.mem_irrefl_d K τ ((fn.1.2 a a τ (fix a at') entry) ▸ at')
  obtain ⟨κ,kx,least⟩ := KP.mem_minimal_exists_d K ⟨τ,tx⟩
  obtain ⟨kc,low,no⟩ := (cut κ).mp kx
  have ok : M.IsOrdinal κ := low.elim (fun e => e.symm ▸ ord) ord.mem
  refine ⟨κ,low,kc,ok,no,?_⟩
  intro i ik
  apply Classical.byContradiction
  intro bad
  have ir : M.mem i r := low.elim (fun e => e ▸ ik) (fun p => ord.transitive κ p i ik)
  exact least i ((cut i).mpr ⟨map.1 κ kc i ik,.inr ir,fun e ec inj => bad ⟨e,ec,inj⟩⟩) ik

#print axioms gh_critical_first_unique
#print axioms gh_critical_first
end UltimateL.Intro.RankMarker
