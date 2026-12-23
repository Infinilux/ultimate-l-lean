import UltimateL_WoodinGHCriticalHeight

/-! Growth of the transported first uncountable ordinal above a whole transitive support. -/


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

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include rc in
theorem gh_critical_dominates (first : GhCriticalFirst Z C w κ) (wc : M.mem w C)
    (td : M.TransitiveSet D) (ec : M.mem e C) (inj : M.IsSetInjectionFromTo J e D w) :
    ∀ i, M.mem i D → M.IsOrdinal i → M.mem i κ := by
  have out : ¬M.mem κ D := by
    intro kd
    obtain ⟨g,gc,gi⟩ := gh_critical_restrict Z rc ec first.1 wc inj (td κ kd)
    exact first.2.2.1 g gc gi
  intro i id' oi
  rcases KP.ordinal_trichotomy_l K oi first.2.1 with rfl|lt|gt
  · exact (out id').elim
  · exact lt
  exact (out (td i id' κ gt)).elim

include hw cl in
set_option maxHeartbeats 3500000 in
theorem gh_critical_growth (ta : M.TransitiveSet a) (wa : M.mem w a)
    (bh : Kh_counted_d w B) (tb : M.TransitiveSet B) (ab : M.mem a B)
    (start : GhMovePoint (M:=M) (ghRichOriginal φ) B r x)
    (first : GhCriticalFirst Z B w κ) (td : M.TransitiveSet D) (bd : M.mem B D)
    (inj : M.IsSetInjectionFromTo J e D w)
    (arrow : GhEchoArrow Z false w x a B r A N s h) (en : M.mem e N) :
    GhMovePoint (M:=M) (ghRichOriginal φ) N s x ∧
      ∃ τ H, Rd_entry_d κ τ h ∧ GhCriticalFirst Z N w τ ∧ GhCriticalMeasure Z w B h κ H ∧
        ∀ i, M.mem i D → M.IsOrdinal i → M.mem i τ := by
  have rb := ((gh_move_with_rud Z (.conj decode φ) tb).mp start).1
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have point := gh_echo_image Z hw _ closed false bh tb ab arrow start
  obtain ⟨tn,bn,_,_,_,el,_,_,ww,_,fix⟩ := arrow
  have lift : GhHullMap Z w N a B h := ⟨tb,gh_thin_small Z hw bh,tb a ab,fix,el⟩
  have rn := ((gh_move_with_rud Z (.conj decode φ) tn).mp point).1
  have fn := (gh_echo_elem_inj Z el).1
  have wn := fn.output_mem_of_pairMember ww
  obtain ⟨τ,_,kt⟩ := fn.2.2 κ first.1
  have first' := gh_critical_transport Z hw lift tn ww kt first
  obtain ⟨g,gn,gi⟩ := gh_critical_restrict Z rn en (tn B bn κ first.1) wn inj
    (td κ (td B bd κ first.1))
  obtain ⟨H,cert⟩ := gh_critical_measure Z hw lift rb tn ta wa
    (gh_critical_stable Z hw lift tn ta wa first gn gi)
  exact ⟨point,τ,H,kt,first',cert,gh_critical_dominates Z rn first' wn td en inj⟩

#print axioms gh_critical_dominates
#print axioms gh_critical_growth
end UltimateL.Intro.RankMarker
