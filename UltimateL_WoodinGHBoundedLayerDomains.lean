import UltimateL_WoodinGHBoundedLayerCommon

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


include Z in
set_option maxHeartbeats 1800000 in
/-- Transfer one whole ω-assignment. Its packed membership tape lives
on ω × P, not on the (possibly much larger) space ω × X. -/
theorem gh_layer_common_row
    (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁))
    (bu : M.mem B U) (bu₁ : M.mem B U₁) (prod : M.IsCartesianProduct J B w P)
    (charts : GhLayerCharts (M:=M) R B U U₁ G G₁)
    (xu : M.mem X U) (xu₁ : M.mem X U₁)
    (bound : ∀ y, M.mem y X → M.MemberSubset y P)
    (tx : M.TransitiveSet X) (fu : M.mem F U) (fn : M.IsSetFunctionFromTo J F w X) :
    M.mem F U₁ := by
  have wu := ja_ordinal_subset_l P₀ tr lim.1 up.2 w wb
  have wu₁ := ja_ordinal_subset_l P₀ tr₁ lim₁.1 up₁.2 w wb₁
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ ghPackEntry_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ gh_pack_entry_delta .. }
  let ρ : Env M 3 := ⟨fun i => [w,X,F].get i,fun _ => w⟩
  obtain ⟨H,hu,read⟩ := plain_jensen_limit_separation Z lim tr up bu ψ ρ
    (Fin.cases wu (Fin.cases xu (Fin.cases fu (fun i => i.elim0))))
  have law p : M.mem p H ↔ M.mem p B ∧ GhPackEntry (M:=M) w X F p := by
    rw [read]
    simp only [ψ,schema_eval,ghPackEntry_sat_l Z.1]
    rfl
  have exactCode p : M.mem p H ↔ GhPackEntry (M:=M) w X F p := by
    rw [law]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,iw,v,_,pair,y,yx,_,vy⟩ := h
    exact (prod p).mpr ⟨i,iw,v,bound y yx v vy,pair⟩
  have hu₁ := gh_layer_common_subset Z lim tr up ru lim₁ tr₁ up₁ agree charts bu₁ hu
    (fun p ph => ((law p).mp ph).1)
  obtain ⟨C,cu,prod'⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim₁ up₁) wu₁ xu₁
  exact gh_pack_unpack Z tx lim₁ tr₁ up₁ wu₁ xu₁ cu prod' fn exactCode hu₁

include Z in
set_option maxHeartbeats 2200000 in
/-- At ω+2 the real part of a genuine limit layer determines its
entire rank and assignment domains. No inclusion, common seed,
regular cardinal, or prescribed real chart is assumed. -/
theorem gh_layer_low_domains
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁))
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (xu : M.mem X U) (rank : Vr_d U α X) (rows : GhRelativeAssignments Z U w X D)
    (xu₁ : M.mem X₁ U₁) (rank₁ : Vr_d U₁ α X₁) (rows₁ : GhRelativeAssignments Z U₁ w X₁ D₁) :
    X = X₁ ∧ D = D₁ := by
  obtain ⟨P,pp⟩ := ZF.v_exists_l J Z (KP.successor_isOrdinal K (real.1.isOrdinal K) sw)
  obtain ⟨pu,eq⟩ := gh_layer_true_previous Z real lim wb tr up ru sw st pp xu rank
  obtain ⟨pu₁,eq₁⟩ := gh_layer_true_previous Z real lim₁ wb₁ tr₁ up₁ ru₁ sw st pp xu₁ rank₁
  obtain ⟨G,G₁,charts⟩ := gh_layer_hf_charts Z real lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ sw pp pu pu₁
  have tu := ja_transitive_l S P₀ tr up.2
  have tu₁ := ja_transitive_l S₁ P₀ tr₁ up₁.2
  have rev := fun B h => (agree B h).symm
  have same : X = X₁ := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yx
      have yu := tu X xu y yx
      have yp := (eq y yu).mp yx
      have yu₁ := gh_layer_common_subset Z lim tr up ru lim₁ tr₁ up₁ agree charts pu₁ yu yp
      exact (eq₁ y yu₁).mpr yp
    · intro yx
      have yu₁ := tu₁ X₁ xu₁ y yx
      have yp := (eq₁ y yu₁).mp yx
      have yu := gh_layer_common_subset Z lim₁ tr₁ up₁ ru₁ lim tr up rev charts.flip pu yu₁ yp
      exact (eq y yu).mpr yp
  subst X₁
  obtain ⟨B,F,F₁,bu,bu₁,product,pc⟩ := gh_layer_product_charts Z real lim wb tr up ru
    lim₁ wb₁ tr₁ up₁ ru₁ pu pu₁ charts
  have bound y (yx : M.mem y X) := (eq y (tu X xu y yx)).mp yx
  have tx := rank.transitive_l tu xu
  refine ⟨rfl,Z.1.eq_of_same_members D D₁ (fun y => ⟨?_,?_⟩)⟩
  · intro yd
    have yu := tu D rows.1 y yd
    have ff := (rows.2 y yu).mp yd
    have yu₁ := gh_layer_common_row Z lim wb tr up ru lim₁ wb₁ tr₁ up₁ agree bu bu₁ product pc
      xu xu₁ bound tx yu ff
    exact (rows₁.2 y yu₁).mpr ff
  · intro yd
    have yu₁ := tu₁ D₁ rows₁.1 y yd
    have ff := (rows₁.2 y yu₁).mp yd
    have yu := gh_layer_common_row Z lim₁ wb₁ tr₁ up₁ ru₁ lim wb tr up rev bu₁ bu product pc.flip
      xu₁ xu bound tx yu₁ ff
    exact (rows.2 y yu).mpr ff

#print axioms gh_layer_common_row
#print axioms gh_layer_low_domains
end UltimateL.Intro.RankMarker
