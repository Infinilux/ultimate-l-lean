import UltimateL_WoodinGHBallotFine
import UltimateL_WoodinGHStableSequence
import UltimateL_WoodinGHPlayChoice

/-! A sample covering the real values of any partial ordinal list. Use the given fine measure throughout, selecting only missing indices. -/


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

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)


include dc real fine in
set_option maxHeartbeats 2000000 in
theorem gh_ballot_small (ord : M.IsOrdinal η)
    (single : ∀ i x y, Rd_entry_d i x F → Rd_entry_d i y F → x = y) :
    ∃ S, M.CardinalLessOrEqual J S w ∧
      ∀ i, M.mem i η → ∀ x, M.mem x R → Rd_entry_d i x F → M.mem x S := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,ultra,cc,dense,A,au,small⟩ := fine
  obtainₛ W,un := ⟪A ∪ η⟫
  obtainₛ L,_rel,read := ⟪S,i ∈ W | ∃ x ∈ R, x ∉ S ∧ rd_entry0_sat_l(i,x,F)⟫ using J
  have total S (sa : M.mem S A) : ∃ i, M.mem i η ∧ Rd_entry_d S i L := by
    obtain ⟨g,gf,onto⟩ := (small S sa).2
    obtain ⟨G,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z J
      (real.1.isOrdinal K) (fn0_function_l K gf) onto
    apply Classical.byContradiction
    intro all
    exact no ⟨S,⟨G,inj⟩,fun i ie x xr ix => Classical.byContradiction (fun miss =>
      all ⟨i,ie,(read S i).mpr ⟨(un S).mpr (.inl sa),(un i).mpr (.inr ie),x,xr,miss,ix⟩⟩)⟩
  obtain ⟨S,sa⟩ := ultra.2.1 A au
  obtain ⟨i,ie,_⟩ := total S sa
  obtain ⟨p,pf,pick⟩ := gh_play_choice Z ord ⟨i,ie⟩ A total
  obtainₛ V,both := ⟪A ∪ R⟫
  obtainₛ G,_rel',atG := ⟪S,x ∈ V | x ∈ R ∧ x ∉ S ∧
    ∃ i, rd_entry0_sat_l(S,i,p) ∧ rd_entry0_sat_l(i,x,F)⟫ using J
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection Z J w
  have pool : GhCountedPool (M := M) w w := ⟨id,fn0_of_function_l K inj.1,inj.2⟩
  have seq S (sa : M.mem S A) : ∃ x, Rd_entry_d S x G ∧ Fn0_d w w x := by
    obtain ⟨j,_,sj⟩ := pf.2.1 S sa
    obtain ⟨_,_,x,xr,miss,jx⟩ := (read S j).mp (pick S sa j sj)
    exact ⟨x,(atG S x).mpr ⟨(both S).mpr (.inl sa),(both x).mpr (.inr xr),xr,miss,j,sj,jx⟩,
      fn0_of_function_l K ((real.2 x).mp xr)⟩
  obtain ⟨B,x,bu,_,hit⟩ := gh_stable_sequence Z real.1 dc ultra cc au pool seq (by
    intro S x y sx sy
    obtain ⟨_,_,_,_,i,si,ix⟩ := (atG S x).mp sx
    obtain ⟨_,_,_,_,j,sj,jy⟩ := (atG S y).mp sy
    obtain rfl := (fn0_function_l K pf).1.2 _ _ _ si sj
    exact single i x y ix jy)
  obtain ⟨T,tb⟩ := ultra.2.1 B bu
  obtain ⟨C,cu,inside⟩ := dense x ((atG T x).mp (hit T tb)).2.2.1
  obtain ⟨E,eu,eb,ec⟩ := ultra.1.2.2.2 B C bu cu
  obtain ⟨t,te⟩ := ultra.2.1 E eu
  exact ((atG t x).mp (hit t (eb t te))).2.2.2.1 (inside t (ec t te))

#print axioms gh_ballot_small
end UltimateL.Intro.RankMarker
