import UltimateL_WoodinGHSeedEvaluate

/-! A membership edge holding on a trace-large set gives a literal edge between
values in the transitive target. No external choice of representatives is needed. -/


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

variable (seed : GhSeedPoint (M:=M) C f p s H)

include hw map rc tt seed in
set_option maxHeartbeats 3600000 in
theorem gh_seed_relation (gc : M.mem g C) (fg : Fn0_d p C g)
    (hc : M.mem h C) (fh : Fn0_d p C h)
    (val : GhSeedValue (M:=M) f s g a) (val' : GhSeedValue (M:=M) f s h b)
    (ah : M.mem A H) (edge : ∀ i, M.mem i A →
      ∃ x y, Rd_entry_d i x g ∧ Rd_entry_d i y h ∧ M.mem x y) : M.mem a b := by
  have copy := seed
  obtain ⟨_,_,pp,_,_,tr⟩ := copy
  obtain ⟨_,_,A',aa,sa⟩ := (tr A).mp ah
  obtain ⟨X,X',g',gg,xx,_,gx,_⟩ := gh_seed_move_function Z hw map rc tt pp gc fg
  obtain ⟨Y,Y',h',hh,yy,_,hy,_⟩ := gh_seed_move_function Z hw map rc tt pp hc fh
  let ρ (A X Y g h : M.Domain) : Env M 5 := ⟨fun i => [A,X,Y,g,h].get i,fun _ => A⟩
  let ψ : Formula 1 6 := .existsMem (.bound 2) (Formula.existsMem (.bound 4)
    (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 6))
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (.mem (.bound 1) .newest))))
  have law := gh_seed_all Z hw map tt ψ (by
      simp -implicitDefEqProofs [ψ]
      exact ⟨by simp -implicitDefEqProofs,by simp -implicitDefEqProofs,rfl,rfl⟩)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..))))) (ρ A X Y g h) (ρ A' X' Y' g' h')
    (Fin.cases aa (Fin.cases xx (Fin.cases yy (Fin.cases gg (Fin.cases hh
      (fun i => i.elim0)))))) 0
  simp only [ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1] at law
  obtain ⟨x,_,y,_,sx,sy,xy⟩ := law.mp (by
    intro i ia
    obtain ⟨x,y,ix,iy,xy⟩ := edge i ia
    exact ⟨x,(gx.bound_l ix).2,y,(hy.bound_l iy).2,ix,iy,xy⟩) s sa
  obtain rfl := gh_seed_value_unique Z hw map rc tt seed gc fg val ⟨g',gg,sx⟩
  obtain rfl := gh_seed_value_unique Z hw map rc tt seed hc fh val' ⟨h',hh,sy⟩
  exact xy

#print axioms gh_seed_relation
end UltimateL.Intro.RankMarker
