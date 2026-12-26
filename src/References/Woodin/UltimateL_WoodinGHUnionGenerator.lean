import UltimateL_WoodinGHUnionSeedImage

/-! In the principal model every successful decoder generates the whole model over the reals. This is a consequence of the least seed, not an assumption on a successful graph. -/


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

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S)

def GhGeneratingTests (R x f g : M.Domain) : Prop :=
  ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E, M.MemberSubset E R →
    Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x,f,g].get j) →
      ∀ T, Seed (M:=M) E R T → ∀ z, La_d T z

include gap point in
theorem gh_union_graph_contains_principal (φ : Formula 1 2) (cl : φ.FreeClosed)
    (er : M.MemberSubset E R)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun j => [x,f,g].get j))
    (seed : Seed (M:=M) E R T) : La_d T A := by
  have hit := gh_actual_named_original_root Z gap.real gap.dc gap.theta er seed gap.xr gap.idx
    er (seed.contains_left Z) φ cl yes
  exact (point.2.2.2 E T er seed).2.2.1.mpr ⟨φ,cl,hit⟩

include gap point in
theorem gh_union_principal_generates
    (y i j : (relativeModel Z S).Domain) (hx : y.val=x) (hf : i.val=f) (hg : j.val=g) :
    GhGeneratingTests (M:=relativeModel Z S) (point.2.1.real Z) y i j := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z point.2.1.transitive
  let incl := la_inner_l Z point.2.1.transitive
  let e : FullMap L M := ⟨Subtype.val,incl.inj,incl.full⟩
  intro φ cl E er yes T seed z
  have hit := (gh_union_decoder_iff e φ cl E (point.2.1.real Z) y i j).mp yes
  change Rt_truth_d E.val R (ghTraceReal φ cl) (fun k => [y.val,i.val,j.val].get k) at hit
  rw [hx,hf,hg] at hit
  have up : Seed (M:=M) E.val R T.val := seed.image Z W incl
  have sub : M.MemberSubset E.val R := (image_subset_iff_l e.map e.inj e.full).mpr er
  have mem := gh_union_graph_contains_principal Z gap point φ cl sub hit up
  exact (gh_union_inner_la Z W e incl T z).mpr
    (gh_real_seed_monotone_param Z up mem point.2.1 z.property)

include gap point in
theorem gh_union_generating_iff (gen : GhGeneratingTests (M:=M) R x f g) (s : Seed (M:=M) B R T) :
    GhInternalMarkedWitness Z s x f g ↔ ∀ z, La_d T z := by
  rw [gh_old_marked_iff_principal_mem Z gap point s]
  refine ⟨fun mem => ?_,fun all => all A⟩
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨E,er,es,yes,_⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  have et := gh_real_seed_monotone_param Z s mem point.2.1 es
  obtain ⟨V,v⟩ := seed_exists Z E R
  exact fun z => gh_real_seed_monotone_param Z s et v (gen decode decode_closed E er yes V v z)

#print axioms gh_union_graph_contains_principal
#print axioms gh_union_principal_generates
#print axioms gh_union_generating_iff
end UltimateL.Intro.RankMarker
