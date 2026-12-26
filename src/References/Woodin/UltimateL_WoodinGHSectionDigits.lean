import UltimateL_WoodinGHSectionReply
import UltimateL_WoodinGHRealHitHeight

/-! Complete Baire representatives, with the prefix supplied by the
actual witness and the remaining digits by an arbitrary old real.
The prefix length can be nonstandard. -/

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

set_predicate GhSectionDigits / ghSectionDigits_m (n v t) in M :=
  ⟪∀ k ∈ n, ∀ u, rd_entry0_sat_l(k,u,v) ↔ rd_entry0_sat_l(k,u,t)⟫

set_option maxHeartbeats 2700000 in
theorem gh_section_prefix (real : Baire_d J w R) (tc : M.TransitiveSet C)
    (rc : Rd_closed_d C) (wc : M.mem w C) (xc : M.mem x C) (xr : M.mem x R) (vr : M.mem v R) :
    ∀ n, M.mem n w → ∃ t, M.mem t C ∧ M.mem t R ∧ GhSectionDigits (M:=M) n v t ∧
      ∀ k, ¬ M.mem k n → ∀ u, Rd_entry_d k u x ↔ Rd_entry_d k u t := by
  have hw := real.1
  apply hw.induction (fun n => ∃ t, M.mem t C ∧ M.mem t R ∧ GhSectionDigits (M:=M) n v t ∧
    ∀ k, ¬ M.mem k n → ∀ u, Rd_entry_d k u x ↔ Rd_entry_d k u t)
  · obtainₛ B,b := ⟪n ∈ w | ∃ t ∈ C, t ∈ R ∧ GhSectionDigits(n,v,t) ∧
      ∀ k, ¬ k ∈ n → ∀ u, rd_entry0_sat_l(k,u,x) ↔ rd_entry0_sat_l(k,u,t)⟫ using J
    exact ⟨B,b⟩
  · intro n empty
    exact ⟨x,xc,xr,fun k kn => (empty k kn).elim,fun _ _ _ => Iff.rfl⟩
  rintro n nw ⟨t,ct,rt,digits,tail⟩ l suc
  have ft := (real.2 t).mp rt
  have fv := (real.2 v).mp vr
  obtain ⟨a,aw,na⟩ := fv.2.2 n nw
  obtain ⟨s,up,fs⟩ := senv_update_exists_l J Z ft nw aw
  have sc := gh_short_update Z rc wc ct (tc w wc n nw) (tc w wc a aw) ft up
  have keep (k) (ne : k ≠ n) (u) : Rd_entry_d k u t ↔ Rd_entry_d k u s := by
    refine Iff.trans ?_ (up.2 k u).symm
    exact ⟨fun h => .inr ⟨ne,h⟩,fun h => (h.resolve_left fun eq => ne eq.1).2⟩
  refine ⟨s,sc,(real.2 s).mpr fs,?_,?_⟩
  · intro k kl u
    rcases (suc k).mp kl with kn|eq
    · exact (digits k kn u).trans (keep k (fun e => KP.mem_irrefl_d K n (e ▸ kn)) u)
    obtain rfl := Z.1.eq_of_same_members _ _ eq
    have ns := (up.2 _ a).mpr (.inl ⟨rfl,rfl⟩)
    exact ⟨fun h => (fv.1.2 _ _ _ na h) ▸ ns,fun h => (fs.1.2 _ _ _ ns h) ▸ na⟩
  intro k kl u
  exact (tail k (fun kn => kl ((suc k).mpr (.inl kn))) u).trans
    (keep k (fun e => kl (e.symm ▸ suc.predecessor_mem)) u)

/-- At any height admitting the successful real, the *whole*
new function belongs to the top rank, including at successor heights. -/
theorem gh_section_real_rank (real : Baire_d J w R) (tt : M.TransitiveSet T)
    (rt : Rd_closed_d T) (rank : Vr_d T α W) (wt : M.mem W T)
    (vr : M.mem v R) (vw : M.mem v W) (tr : M.mem t R) (tT : M.mem t T) :
    M.mem t W := by
  have wa := gh_real_rank_above_omega Z real tt rt wt rank vr vw
  obtain ⟨D,F,dt,ft,cert⟩ := rank
  obtain ⟨V,vd,wv⟩ := (cert W wt).2.1.2.1 w wa
  have vt := tt D dt V vd
  have rv := (gh_rank_history_value Z tt rt wt dt ft cert wv).2
  have nums := rv.ordinal_subset_l Z tt vt
  apply ((cert t tT).2.2.2).mpr
  refine ⟨w,wa,V,vd,wv,fun p pt => ?_⟩
  obtain ⟨i,iw,j,jw,pair⟩ := (fn0_of_function_l K ((real.2 t).mp tr)).1 p pt
  exact rv.kpair_mem_l Z tt vt (real.1.isLimitOrdinal K) (nums i iw) (nums j jw) (tt t tT p pt) pair

#print axioms gh_section_prefix
#print axioms gh_section_real_rank
end UltimateL.Intro.RankMarker
