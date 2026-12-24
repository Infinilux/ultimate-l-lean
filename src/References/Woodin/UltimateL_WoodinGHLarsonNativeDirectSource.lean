import UltimateL_WoodinGHLarsonDirectRow
import UltimateL_WoodinGHLarsonNormalizeImage
import UltimateL_WoodinGHLarsonArithmeticCone

/-! Normalize a genuine direct Boolean row in the common model
L[S]. This uses neither generic local choices nor a new parameter in
the degree scale. The normalized diagram reads the original E on all
ambient reals and every field belongs to that very same L[S]. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_option maxHeartbeats 2400000 in
theorem gh_larson_native_source_of_direct_row
    {w R E S A₀ δ Words T H L F q : M.Domain}
    (hw : M.IsOmega w) (base : Seed (M:=M) S S A₀)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhBooleanRowHit Z T H L F q x w)) :
    ∃ ν U C A B r, GhLarsonBooleanSource Z w R E ν Words U C A B r ∧
      La_d A₀ Words ∧ La_d A₀ U ∧ La_d A₀ C ∧ La_d A₀ A ∧ La_d A₀ B ∧ La_d A₀ r := by
  let N := relativeModel Z A₀
  let W := la_model_zf_l A₀ Z base.transitive
  let K₀ := ZF.modelsKP W
  let J₀ := kp_pair_l K₀
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z base.transitive).inj,(la_inner_l Z base.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A₀ Kpi base.transitive (hw.isOrdinal K)⟩
  let δ₀ : N.Domain := ⟨δ,la_ordinal_l A₀ Kpi base.transitive ord⟩
  let T₀ : N.Domain := ⟨T,fields.1⟩
  let H₀ : N.Domain := ⟨H,fields.2.1⟩
  let L₀ : N.Domain := ⟨L,fields.2.2.1⟩
  let F₀ : N.Domain := ⟨F,fields.2.2.2.1⟩
  let q₀ : N.Domain := ⟨q,fields.2.2.2.2⟩
  have wo : N.IsOmega w₀ := la_omega_l A₀ Z base.transitive hw
  have od : N.IsOrdinal δ₀ := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr ord
  obtain ⟨S₀,sp⟩ := ZF.fseq_space_exists_l J₀ W wo w₀
  have im := image_fseq_l W Z e.map e.inj e.full wo hw sp
  have seqEq : e.map S₀ = Words := Z.1.eq_of_same_members _ _ fun s =>
    (im s).trans (words s).symm
  have row₁ : GhLocalBooleanRow (M:=M) (e.map δ₀) (e.map S₀) (e.map T₀) (e.map H₀)
      (e.map L₀) (e.map F₀) (e.map q₀) := seqEq.symm ▸ row
  have row₀ := gh_larson_boolean_row_pull Z W e row₁
  obtain ⟨r₀,rt,wr,_⟩ := gh_larson_direct_row_root W row₀ (show N.mem w₀ δ₀ from wd)
  have wra := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 w₀ r₀ q₀).mp wr
  have root x (xr : M.mem x R) :
      M.mem x E ↔ GhLarsonNodeSat Z (e.map T₀) (e.map H₀) (e.map L₀) (e.map F₀) (e.map r₀) x := by
    refine (read x xr).trans ⟨?_,?_⟩
    · rintro ⟨V,v,h,hv,wh⟩
      exact ⟨V,v,row₁.single _ _ _ wh wra ▸ hv⟩
    · rintro ⟨V,v,rr⟩
      exact ⟨V,v,e.map r₀,rr,wra⟩
  have lab : ∀ a s, M.mem a (e.map T₀) → Rd_entry_d a s (e.map F₀) → M.mem s (e.map S₀) := by
    rintro a s _ ⟨p,ap,pp⟩
    obtain ⟨u,_,v,vs,uv⟩ := row₁.graph.labels p pp
    obtain ⟨rfl,rfl⟩ := J.injective ap uv
    exact vs
  obtain ⟨ν,U,C,A,B,r,src⟩ := gh_larson_normal_source_in_fibre Z W e wo sp od row₀.graph.nodes row₁.graph.wf lab rt root
  exact ⟨ν.val,U.val,C.val,A.val,B.val,r.val,seqEq ▸ src,seqEq ▸ S₀.property,
    U.property,C.property,A.property,B.property,r.property⟩

/-- Exact projection for the genuine direct source. The remaining
mathematical premises are the local arithmetic cone and the genuine
low S-degree ordinal product. No extra coded parameter is used. -/
theorem gh_larson_direct_row_projection_of_actual_low_product
    {w R D U E θ S A₀ ξ δ Words T H L F q κ z W V Hwide δwide qwide : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (ord : M.IsOrdinal δ) (wd : M.mem w δ) (words : Fseq_space_d J w w Words)
    (row : GhLocalBooleanRow (M:=M) δ Words T H L F q)
    (fields : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ q)
    (read : ∀ x, M.mem x R → (M.mem x E ↔ GhBooleanRowHit Z T H L F q x w))
    (arith : ∃ G, M.mem G U ∧ ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d)
    (product : GhLarsonOmegaTwoProduct Z w S R D U κ z W V Hwide δwide qwide)
    (inf : M.IsInfiniteCardinal J w θ) (low : M.mem δwide θ)
    (det : GhOrdinalDeterminacy Z w R θ) (ne : ∃ x, Fn0_d w w x ∧ M.mem x E) :
    GhOrdinaryProjection Z w θ E := by
  obtain ⟨ν,U₀,C,A,B,r,src,available⟩ :=
    gh_larson_native_source_of_direct_row Z real.1 base ord wd words row fields read
  exact gh_larson_projection_of_actual_low_product Z real dc degrees mu ultra cc oξ sξ base
    src available arith product inf low det ne

#print axioms gh_larson_native_source_of_direct_row
#print axioms gh_larson_direct_row_projection_of_actual_low_product
end UltimateL.Intro.RankMarker
