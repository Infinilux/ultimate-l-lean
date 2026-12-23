import UltimateL_WoodinGHSeedSpace
import UltimateL_WoodinGHStepCritical
import UltimateL_WoodinGHMovingRank

/-! Least moved ordinal and its canonical seed. The minimum is internal to the model. -/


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

set_predicate GhCriticalPoint / ghCriticalPoint_m (f κ) in M using Z.1, J :=
  ⟪Formula.satisfies_isOrdinal_iff(κ) ∧ (∃ β, rd_entry0_sat_l(κ,β,f) ∧ κ ∈ β) ∧
    ∀ i ∈ κ, rd_entry0_sat_l(i,i,f)⟫

include hw map tt in
set_option maxHeartbeats 2800000 in
theorem gh_critical_point (ord : M.IsOrdinal r) (rs : Rd_entry_d r s f) (lt : M.mem r s) :
    ∃ κ, (κ = r ∨ M.mem κ r) ∧ GhCriticalPoint (M:=M) f κ := by
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
  have cr := emb.1.1.input_mem_of_pairMember rs
  obtainₛ X,read := ⟪i ∈ C | (i = r ∨ i ∈ r) ∧ ¬rd_entry0_sat_l(i,i,f)⟫
  have rx : M.mem r X := (read r).mpr ⟨cr,.inl rfl,
    fun rr => KP.mem_irrefl_d K r ((emb.1.1.1.2 r s r rs rr) ▸ lt)⟩
  obtain ⟨κ,kx,least⟩ := KP.mem_minimal_exists_d K ⟨r,rx⟩
  obtain ⟨kc,bound,moved⟩ := (read κ).mp kx
  have low : κ = r ∨ M.mem κ r := bound
  have ok : M.IsOrdinal κ := low.elim (fun e => e.symm ▸ ord) ord.mem
  obtain ⟨κ',_,kk⟩ := emb.1.1.2.2 κ kc
  have point i (ik : M.mem i κ) : Rd_entry_d i i f := by
    apply Classical.byContradiction
    intro bad
    have ir : M.mem i r := low.elim (fun e => e ▸ ik) (fun p => ord.transitive κ p i ik)
    exact least i ((read i).mpr ⟨map.1 κ kc i ik,.inr ir,bad⟩) ik
  obtain ok' := emb.ordinal_l Z hw map.1 tt mc mt kk ok
  refine ⟨κ,low,ok,⟨κ',kk,?_⟩,point⟩
  rcases KP.ordinal_trichotomy_l K ok ok' with rfl|up|down
  · exact (moved kk).elim
  · exact up
  exact (KP.mem_irrefl_d K κ' ((emb.member_l J Z hw mc mt (point κ' down) kk).mp down)).elim

include Z in
theorem gh_critical_unique (fn : M.IsSetFunctionFromTo J f C T)
    (p : GhCriticalPoint (M:=M) f κ) (q : GhCriticalPoint (M:=M) f τ) : κ = τ := by
  obtain ⟨ok,⟨a,ka,lt⟩,low⟩ := p
  obtain ⟨ot,⟨b,tb,gt⟩,early⟩ := q
  rcases KP.ordinal_trichotomy_l K ok ot with eq|kt|tk
  · exact eq
  · exact (KP.mem_irrefl_d K κ ((fn.1.2 κ a κ ka (early κ kt)) ▸ lt)).elim
  exact (KP.mem_irrefl_d K τ ((fn.1.2 τ b τ tb (low τ tk)) ▸ gt)).elim

#print axioms gh_critical_point
#print axioms gh_critical_unique
end UltimateL.Intro.RankMarker
