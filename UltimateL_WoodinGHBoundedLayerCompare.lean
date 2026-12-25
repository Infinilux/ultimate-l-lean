import UltimateL_WoodinGHBoundedLayerActual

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
/-- Strict rank separation of a missing real subset at an arbitrary
genuine Jensen limit, without requiring Ready for that limit. -/
theorem gh_layer_separates (real : Baire_d J w R) (ad : AD_d J)
    (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β L) (rl : M.mem R L)
    (br : M.MemberSubset B R) (bl : M.mem B L)
    (ar : M.MemberSubset A R) (out : ¬ M.mem A L) :
    WadgeStrict (D:=M) w R B A := by
  obtain ⟨T,U,V,E,d,tl,ul,vl,el,dl,b0⟩ := gh_club_basis_data Z real lim tr up wb rl
  have v := (gh_basis0_iff Z real).mp b0
  have wl := ja_ordinal_subset_l P₀ tr lim.1 up.2 w wb
  apply gh_wadge_strict_of_not_reverse Z real v.finite (unary_wadge_semilinearity_of_ad Z real ad) br ar
  have inside : ∀ C f, M.mem C L → Cont_d J T R f → Ip_d J R f C A → M.mem A L := by
    intro C f cl cont pre
    obtain ⟨D,dl',read⟩ := gh_limit_continuous_preimage Z lim tr up rl cl
      ⟨wl,tl,ul,vl,el,dl⟩ v cont
    have eq := Z.1.eq_of_same_members D A (fun x => (read x).trans (pre x).symm)
    exact eq ▸ dl'
  rintro (⟨f,cont,pre⟩|⟨B',f,hB,cont,pre⟩)
  · exact out (inside B f bl cont pre)
  · obtain ⟨C,cl,hC⟩ := (plain_jensen_limit_rud Z lim up).exists_l K .diff rl bl rl
    have comp : Cm_d R B C := hC
    have eq := cm_unique_l Z.1 comp hB
    exact out (inside B' f (eq ▸ cl) cont pre)

include Z in
/-- An order embedding of two internal length certificates cannot
decrease ordinal ranks. Internal minimality is essential here. -/
theorem gh_layer_rank_compare
    (r₀ : GhLayerRank (M:=M) w R L P η H) (r₁ : GhLayerRank (M:=M) w R U P₁ ζ F)
    (sub : M.MemberSubset P P₁) (bp : M.mem B P) (ie : M.mem i η) (jz : M.mem j ζ)
    (bi : Rd_entry_d B i H) (bj : Rd_entry_d B j F) : ¬ M.mem j i := by
  intro ji
  obtainₛ D,bad := ⟪a ∈ η | ∃ A ∈ P, ∃ b ∈ ζ, rd_entry0_sat_l(A,a,H) ∧ rd_entry0_sat_l(A,b,F) ∧ b ∈ a⟫
  obtain ⟨a,ad,first⟩ := KP.mem_minimal_exists_d K ⟨i,(bad i).mpr ⟨ie,B,bp,j,jz,bi,bj,ji⟩⟩
  obtain ⟨ae,A,ap,b,bz,aa,ab,ba⟩ := (bad a).mp ad
  have be := r₀.2.1.transitive a ae b ba
  obtain ⟨C,cp,cb⟩ := r₀.2.2.2.1 b be
  obtain ⟨k,kz,ck⟩ := r₁.2.2.1 C (sub C cp)
  have ca := (r₀.2.2.2.2 C A b a cp ap be ae cb aa).mpr ba
  have kb := (r₁.2.2.2.2 C A k b (sub C cp) (sub A ap) kz bz ck ab).mp ca
  exact first b ((bad b).mpr ⟨be,C,cp,k,kz,cb,ck,kb⟩) ba

variable (real : Baire_d J w R) (ad : AD_d J)
    (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)

include Z real ad lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ in
theorem gh_layer_index_mono
    (idx : GhLayerIndex (M:=M) w R U P η H) (idx₁ : GhLayerIndex (M:=M) w R U₁ P₁ ζ F)
    (le : M.MemberSubset ζ η) : M.MemberSubset P₁ P := by
  have r₀ := gh_layer_index_sound Z real idx
  have r₁ := gh_layer_index_sound Z real idx₁
  intro A ap
  apply Classical.byContradiction
  intro miss
  obtain ⟨au,ar⟩ := (r₁.1 A).mp ap
  have out : ¬ M.mem A U := fun h => miss ((r₀.1 A).mpr ⟨h,ar⟩)
  have strict B (bp : M.mem B P) : WadgeStrict (D:=M) w R B A :=
    gh_layer_separates Z real ad lim wb tr up ru ((r₀.1 B).mp bp).2 ((r₀.1 B).mp bp).1 ar out
  have sub : M.MemberSubset P P₁ := by
    intro B bp
    have br := ((r₀.1 B).mp bp).2
    refine (r₁.1 B).mpr ⟨?_,br⟩
    exact Classical.byContradiction fun no =>
      (gh_layer_separates Z real ad lim₁ wb₁ tr₁ up₁ ru₁ ar au br no).2 (strict B bp).1
  obtain ⟨j,jz,aj⟩ := r₁.2.2.1 A ap
  obtain ⟨B,bp,bj⟩ := r₀.2.2.2.1 j (le j jz)
  obtain ⟨k,kz,bk⟩ := r₁.2.2.1 B (sub B bp)
  exact gh_layer_rank_compare Z r₀ r₁ sub bp (le j jz) kz bj bk
    ((r₁.2.2.2.2 B A k j (sub B bp) ap kz jz bk aj).mp (strict B bp))

include Z real ad lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ in
/-- Equal certified lengths force *equality* of full real parts.
No nesting or equality of the two seeds is hypothesized. -/
theorem gh_layer_index_agree
    (idx : GhLayerIndex (M:=M) w R U P η H) (idx₁ : GhLayerIndex (M:=M) w R U₁ P₁ η F) :
    P = P₁ ∧ ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁) := by
  have sub : M.MemberSubset η η := fun _ h => h
  have be := gh_layer_index_mono Z real ad lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ idx idx₁ sub
  have eb := gh_layer_index_mono Z real ad lim₁ wb₁ tr₁ up₁ ru₁ lim wb tr up ru idx₁ idx sub
  refine ⟨Z.1.eq_of_same_members _ _ (fun B => ⟨eb B,be B⟩),?_⟩
  have pow := (gh_layer_index_sound Z real idx).1
  have pow₁ := (gh_layer_index_sound Z real idx₁).1
  exact fun B br => ⟨fun bu => ((pow₁ B).mp (eb B ((pow B).mpr ⟨bu,br⟩))).1,
    fun bu => ((pow B).mp (be B ((pow₁ B).mpr ⟨bu,br⟩))).1⟩

include Z real ad lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ in
theorem gh_layer_low_index_hits_agree
    (idx : GhLayerIndex (M:=M) w R U P η H) (idx₁ : GhLayerIndex (M:=M) w R U₁ P₁ η F)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (frame : GhCutFrame Z U w q x α X D) (hit : GhFixedHit (M:=M) U₁ q y) : y = x :=
  gh_layer_low_hits_agree Z real lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁
    (gh_layer_index_agree Z real ad lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁ idx idx₁).2 sw st frame hit

#print axioms gh_layer_separates
#print axioms gh_layer_rank_compare
#print axioms gh_layer_index_mono
#print axioms gh_layer_index_agree
#print axioms gh_layer_low_index_hits_agree
end UltimateL.Intro.RankMarker
