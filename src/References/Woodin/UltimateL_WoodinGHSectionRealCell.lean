import UltimateL_WoodinGHSectionDigits
import UltimateL_WoodinGHFiniteModulus

/-! Any internally finite collection of membership probes on a
Baire real reads only a bounded set of digits. Malformed pairs
and pairs outside the domain do not test any digit. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

include hw in
theorem gh_section_probe_bound (fin : Finite_d J w Q) :
    ∃ n, M.mem n w ∧ ∀ p k u, M.mem p Q → M.mem k w → KPair_d M p k u → M.mem k n := by
  obtainₛ S,sr := ⟪p ∈ Q | ∃ k ∈ w, ∃ u, kpair0_sat_l(p,k,u)⟫
  obtainₛ A,ar,F,ff,fr := ⟪p ∈ S ↦ k | k ∈ w ∧ ∃ u, kpair0_sat_l(p,k,u)⟫ using J
  case unique =>
    rintro p _ i j ⟨_,_,hi⟩ ⟨_,_,hj⟩
    exact (kpair_injective_l M hi hj).1
  have fs := ZF.finite_subset_l J Z fin (fun p ps => ((sr p).mp ps).1)
  have fa := ZF.finite_image_l J Z hw fs ff (fun k ka => by
    obtain ⟨p,ps,h⟩ := (ar k).mp ka
    exact ⟨p,ps,(fr p k).mpr ⟨ps,h⟩⟩)
  obtain ⟨n,nw,bound⟩ := ZF.finite_nat_bound_l J Z hw fa (fun k ka => ((ar k).mp ka).elim fun _ h => h.2.1)
  exact ⟨n,nw,fun p k u pq kw pair =>
    bound k ((ar k).mpr ⟨p,(sr p).mpr ⟨pq,k,kw,u,pair⟩,kw,u,pair⟩)⟩

theorem gh_section_probe_match (real : Baire_d J w R) (vr : M.mem v R) (tr : M.mem t R)
    (bound : ∀ p k u, M.mem p Q → M.mem k w → KPair_d M p k u → M.mem k n)
    (digits : GhSectionDigits (M:=M) n v t) (pq : M.mem p Q) :
    M.mem p v ↔ M.mem p t := by
  constructor
  · intro pv
    obtain ⟨k,kw,u,_,pair⟩ := (fn0_of_function_l K ((real.2 v).mp vr)).1 p pv
    obtain ⟨p',pair',pt⟩ := (digits k (bound p k u pq kw pair) u).mp ⟨p,pair,pv⟩
    exact kpair_unique_l M Z.1 pair' pair ▸ pt
  intro pt
  obtain ⟨k,kw,u,_,pair⟩ := (fn0_of_function_l K ((real.2 t).mp tr)).1 p pt
  obtain ⟨p',pair',pv⟩ := (digits k (bound p k u pq kw pair) u).mpr ⟨p,pair,pt⟩
  exact kpair_unique_l M Z.1 pair' pair ▸ pv

set_option maxHeartbeats 2800000 in
/-- Preserve both an arbitrary specified prefix and the exact
membership trace. The representative has a full old tail. -/
theorem gh_section_real_cell (real : Baire_d J w R)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (wc : M.mem w C)
    (xc : M.mem x C) (xr : M.mem x R) (vr : M.mem v R)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (rank : Vr_d T α W) (wt : M.mem W T)
    (fin : Finite_d J w Q) (cell : GhFiniteProbeCell (M:=M) W Q B v) (nw : M.mem n w) :
    ∃ t, M.mem t C ∧ M.mem t R ∧ GhSectionDigits (M:=M) n v t ∧
      GhFiniteProbeCell (M:=M) W Q B t ∧
      ∃ l, M.mem l w ∧ ∀ k, ¬ M.mem k l → ∀ u, Rd_entry_d k u x ↔ Rd_entry_d k u t := by
  obtain ⟨m,mw,bound⟩ := gh_section_probe_bound Z real.1 fin
  obtain ⟨l,lw,nl,ml⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
  obtain ⟨t,ct,tr,digits,tail⟩ := gh_section_prefix Z real tc rc wc xc xr vr l lw
  have tT := inside t ((gh_counted_omega_reals Z real.1).2 t (fn0_of_function_l K ((real.2 t).mp tr)))
  have tw := gh_section_real_rank Z real tt rt rank wt vr cell.1 tr tT
  refine ⟨t,ct,tr,fun k kn => digits k (nl k kn),⟨tw,fun p => ?_⟩,l,lw,tail⟩
  exact (cell.2 p).trans (and_congr_right fun pq =>
    gh_section_probe_match Z real vr tr bound (fun k km => digits k (ml k km)) pq)

#print axioms gh_section_probe_bound
#print axioms gh_section_probe_match
#print axioms gh_section_real_cell
end UltimateL.Intro.RankMarker
