import UltimateL_WoodinGHClubValues
import UltimateL_WoodinGHSelectedLimit

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}

/-- Ordinal content of an arbitrary transitive set; computed by one
bounded filter in any transitive rud-closed set containing it. -/
set_predicate GhNestedCut / ghNestedCut_m (X h) in M using K :=
  ⟪∀ u, u ∈ h ↔ u ∈ X ∧ KP.ord0_sat_l(u)⟫

/-- The ordinal part of the next relative level.  No transfinite recursion
is carried out externally; this relation is in the original set language. -/
set_predicate GhNestedHeight / ghNestedHeight_m (T i h) in M using K, Z.1 :=
  ⟪∃ s X, KP.succ0_sat_l(s,i) ∧ Relative.ja_value_sat_l(T,s,X) ∧ GhNestedCut(X,h)⟫

include Z

theorem gh_nested_cut (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (xc : M.mem X C) (tx : M.TransitiveSet X) : ∃ h, M.mem h C ∧ GhNestedCut (M:=M) X h := by
  let ψ : Delta0UnarySchema 0 := {
    code := closedₛ KP.ord0_m .newest
    delta0 := deltaₛ KP.ord0_delta_l .. }
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => X⟩
  obtain ⟨h,hc,read⟩ := rd_bounded_filter_l K rc tc xc tx ψ ρ (fun i => Fin.elim0 i)
  refine ⟨h,hc,fun u => (read u).trans ?_⟩
  simp only [ψ,schema_eval,KP.ord0_sat_l K]
  rfl

theorem gh_nested_cut_ord (tx : M.TransitiveSet X) (cut : GhNestedCut (M:=M) X h) :
    M.IsOrdinal h :=
  KP.ordinal_of_transitive_l K
    (fun i hi j ij => (cut j).mpr ⟨tx i ((cut i).mp hi).1 j ij,((cut i).mp hi).2.mem ij⟩)
    (fun i hi => ((cut i).mp hi).2)

theorem gh_nested_cut_unique (a : GhNestedCut (M:=M) X h) (b : GhNestedCut (M:=M) X k) : h = k :=
  Z.1.eq_of_same_members _ _ (fun u => (a u).trans (b u).symm)

theorem gh_nested_seed_bound (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (xc : M.mem X C) (tx : M.TransitiveSet X) (ob : M.IsOrdinal b)
    (bX : M.MemberSubset b X) : M.mem b C := by
  obtain ⟨h,hc,cut⟩ := gh_nested_cut Z tc rc xc tx
  rcases KP.ordinal_trichotomy_l K ob (gh_nested_cut_ord Z tx cut) with rfl|lt|gt
  · exact hc
  · exact tc h hc b lt
  exact (KP.mem_irrefl_d K h ((cut h).mpr ⟨bX h gt,ob.mem gt⟩)).elim

theorem gh_nested_successor (oi : M.IsOrdinal i) (si : M.SuccessorOf s i)
    (jx : Relative.Ja_value_d T s X) :
    Rd_closed_d X ∧ M.mem T X := by
  obtain ⟨U,ju⟩ := ja_value_exists_l T P₀ i
  have cs := jh_step_spec_l P₀ (Relative.ja_successor_l T P₀ oi si ju jx)
  obtain ⟨e,es,first⟩ := KP.mem_minimal_exists_d K ⟨i,si.predecessor_mem⟩
  obtain ⟨V,jv⟩ := ja_value_exists_l T P₀ e
  have os := KP.successor_isOrdinal K oi si
  have eq := ja_zero_l T P₀ (fun u ue => first u (os.transitive e es u ue) ue) jv
  exact ⟨cs.1,eq ▸ ja_mem_l T P₀ es jv jx⟩

theorem gh_nested_height_strict (tr : M.TransitiveSet T) (oj : M.IsOrdinal j)
    (ij : M.mem i j) (a : GhNestedHeight (M:=M) T i h) (b : GhNestedHeight (M:=M) T j k) :
    M.mem h k := by
  obtain ⟨s,X,si,jx,cut⟩ := a
  obtain ⟨t,Y,tj,jy,part⟩ := b
  have st : M.mem s t := by
    rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (oj.mem ij) si) oj with eq|lt|gt
    · exact eq.symm ▸ tj.predecessor_mem
    · exact (tj s).mpr (Or.inl lt)
    rcases (si j).mp gt with ji|eq
    · exact (KP.mem_irrefl_d K j (oj.transitive i ij j ji)).elim
    · exact (KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ij)).elim
  have tx := ja_transitive_l T P₀ tr jx
  have ty := ja_transitive_l T P₀ tr jy
  obtain ⟨a,ay,u⟩ := gh_nested_cut Z ty (gh_nested_successor Z oj tj jy).1 (ja_mem_l T P₀ st jx jy) tx
  obtain rfl := gh_nested_cut_unique Z u cut
  exact (part a).mpr ⟨ay,gh_nested_cut_ord Z tx u⟩

theorem gh_nested_height_lim (tr : M.TransitiveSet T) (oi : M.IsOrdinal i)
    (a : GhNestedHeight (M:=M) T i h) : M.IsLimitOrdinal h ∧ M.mem i h := by
  obtain ⟨s,X,si,jx,cut⟩ := a
  have oh := gh_nested_cut_ord Z (ja_transitive_l T P₀ tr jx) cut
  have ih := (cut i).mpr ⟨ja_ordinal_subset_l P₀ tr (KP.successor_isOrdinal K oi si) jx i si.predecessor_mem,oi⟩
  refine ⟨⟨oh,⟨i,ih⟩,fun u uh => ?_⟩,ih⟩
  have ux := ((cut u).mp uh).1
  obtain ⟨v,vx,hs⟩ := rd_insert_closed_l K (gh_nested_successor Z oi si jx).1 ux ux
  have vu : M.SuccessorOf v u := fun t => (hs t).trans (or_congr_right
    ⟨fun e => e ▸ (fun _ => Iff.rfl),Z.1.eq_of_same_members _ _⟩)
  exact ⟨v,(cut v).mpr ⟨vx,KP.successor_isOrdinal K (oh.mem uh) vu⟩,vu.predecessor_mem⟩

theorem gh_nested_height_base (tr : M.TransitiveSet T) (ob : M.IsOrdinal b)
    (bt : M.MemberSubset b T) (oi : M.IsOrdinal i) (a : GhNestedHeight (M:=M) T i h) : M.mem b h := by
  obtain ⟨s,X,si,jx,cut⟩ := a
  obtain ⟨rc,tx⟩ := gh_nested_successor Z oi si jx
  exact (cut b).mpr ⟨gh_nested_seed_bound Z (ja_transitive_l T P₀ tr jx) rc tx tr ob bt,ob⟩

theorem gh_nested_height_ready (tr : M.TransitiveSet T) (lim : M.IsLimitOrdinal β)
    (lev : Ja_d (M:=M) S β C) (tc : M.TransitiveSet C)
    (ord : ∀ i, M.mem i β ↔ M.mem i C ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β C) (tC : M.mem T C) (ib : M.mem i β) :
    ∃ h, M.mem h β ∧ GhNestedHeight (M:=M) T i h := by
  obtain ⟨s,si⟩ := KP.exists_successor K i
  obtain ⟨X,xc,jx⟩ := cross T tC s (Pmax.Prep.succ_mem_limit_l Z lim ib si)
  have tx := ja_transitive_l T P₀ tr jx
  obtain ⟨h,hc,cut⟩ := gh_nested_cut Z tc (plain_jensen_limit_rud Z lim lev) xc tx
  exact ⟨h,(ord h).mpr ⟨hc,gh_nested_cut_ord Z tx cut⟩,s,X,si,jx,cut⟩

#print axioms gh_nested_height_ready
#print axioms gh_nested_height_base
#print axioms gh_nested_height_lim
#print axioms gh_nested_height_strict
end UltimateL.Intro.RankMarker
