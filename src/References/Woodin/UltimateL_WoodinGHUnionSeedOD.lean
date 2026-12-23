import UltimateL_WoodinGHUnionPrincipalRank
import UltimateL_WoodinGHLowDefinition

/-! Recover a real-set seed model from its ordinal-definable real power set. This uses the whole power set in the inner model, not ordinal definability of its individual members. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R)

set_predicate GhUnionSeedCode / ghUnionSeedCode_m (P T) in M using Z.1, J :=
  ⟪∃ w R p, baire_sat_l(w,R) ∧ pair_sat_l(p,P,R) ∧ tc_sat_l(p,T)⟫

include real in
theorem gh_union_od_code (op : Od_d P) (s : Seed (M:=M) P R T) : Od_d T := by
  let φ : UnarySchema 1 := ⟨closedₛ ghUnionSeedCode_m (.bound 1) .newest⟩
  apply od_unique_parameter_l Z op φ
  intro Y
  have read : φ.denote (⟨fun _ => P,fun _ => P⟩ : Env M 1) Y ↔ GhUnionSeedCode Z P Y := by
    simp only [φ,schema_eval,ghUnionSeedCode_sat_l Z]
    rfl
  rw [read]
  constructor
  · rintro ⟨v,U,p,rv,pair,tc⟩
    have ev := rv.1.eq_l Z.1 real.1
    subst v
    have er := baire_unique_l J Z.1 rv real
    subst U
    exact (show Seed (M:=M) P R Y from ⟨p,pair,tc⟩).unique Z s
  rintro rfl
  obtain ⟨p,pair,tc⟩ := s
  exact ⟨w,R,p,real,pair,tc⟩

include Z seed in
theorem gh_union_native_power (trace : ∀ B, M.mem B P ↔ M.MemberSubset B R ∧ La_d S B) :
    La_d S P := by
  let W := la_model_zf_l S Z seed.transitive
  let L := relativeModel Z S
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨D,pow⟩ := ZF.exists_powerSet W (seed.real Z)
  have eq : P = D.val := by
    apply Z.1.eq_of_same_members
    intro B
    rw [trace]
    constructor
    · rintro ⟨br,bs⟩
      let b : L.Domain := ⟨B,bs⟩
      exact (e.full _ _).mpr ⟨b,(pow b).mpr ((image_subset_iff_l e.map e.inj e.full).mp br),rfl⟩
    intro h
    obtain ⟨b,bd,rfl⟩ := (e.full D B).mp h
    exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr ((pow b).mp bd),b.property⟩
  exact eq.symm ▸ D.property

include real ad seed ar in
theorem gh_union_native_od_parameter (rw : RankedWadge (D:=M) w R Q α G) :
    ∃ T, M.TransitiveSet T ∧ Od_d T ∧ ∀ z, La_d S z ↔ La_d T z := by
  obtain ⟨b,tb⟩ := theta_exists (la_model_zf_l S Z seed.transitive) (seed.real Z)
  obtain ⟨P,trace,_,od⟩ := gh_union_seed_ordinal_cut Z real rw (unary_wadge_semilinearity_of_ad Z real ad)
    seed (β:=b.val) ⟨b,rfl,tb⟩
  obtain ⟨T,t⟩ := seed_exists Z P R
  have ps := gh_union_native_power Z seed trace
  have mem := la_transitive_l T (ZF.models_kpi_l Z) t.transitive (t.contains_left Z)
    ((trace A).mpr ⟨ar,seed.contains_left Z⟩)
  exact ⟨T,t.transitive,gh_union_od_code Z real od t,fun _ =>
    ⟨gh_real_seed_monotone_param Z t mem seed,gh_real_seed_monotone_param Z seed ps t⟩⟩

#print axioms gh_union_od_code
#print axioms gh_union_native_power
#print axioms gh_union_native_od_parameter
end UltimateL.Intro.RankMarker
