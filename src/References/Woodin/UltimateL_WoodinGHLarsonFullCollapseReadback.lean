import UltimateL_WoodinGHLarsonWellorderRealCode

/-! The first collapse need not be a partial-bijection forcing.
Encode every edge of its actual generic union by an old tag for its
ordinal argument. When the real codes this whole relation, repeated
values are retained and the exact original union can be recovered. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- An already existing old injection tags the source ordinal by
values in A. No first-appearance numbering is used. -/
theorem gh_larson_tag_entire_function {Ω A h F : M.Domain}
    (tag : M.IsSetInjectionFromTo J h Ω A) (ff : M.IsSetFunctionFromTo J F Ω A) :
    ∃ W, M.IsSetRelationOn J W A ∧
      (∀ a b, Rd_entry_d a b W ↔ M.mem a A ∧ M.mem b A ∧
        ∃ i, Rd_entry_d i a h ∧ Rd_entry_d i b F) ∧
      ∀ i b, Rd_entry_d i b F ↔ ∃ a, Rd_entry_d i a h ∧ Rd_entry_d a b W := by
  obtainₛ W,rel,read := ⟪a,b ∈ A |
    ∃ i, rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(i,b,F)⟫ using J
  refine ⟨W,rel,read,fun i b => ⟨?_,?_⟩⟩
  · intro ib
    obtain ⟨a,aa,ia⟩ := tag.1.2.2 i (ff.input_mem_of_pairMember ib)
    exact ⟨a,ia,(read a b).mpr ⟨aa,ff.output_mem_of_pairMember ib,i,ia,ib⟩⟩
  · rintro ⟨a,ia,ab⟩
    obtain ⟨_,_,j,ja,jb⟩ := (read a b).mp ab
    exact tag.2 j i a ja ia ▸ jb

include Z in
/-- Read the complete function graph in an inner model containing the
old tagging map and the decoded relation. The returned graph equals
the original full graph under the genuine full map. -/
theorem gh_larson_read_entire_function {N : Structure.{v}} (V : N.Models ZF)
    (e : FullMap M N) {Ω A h W₀ : M.Domain} {W F : N.Domain}
    (tag : M.IsSetInjectionFromTo J h Ω A)
    (ff : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F (e.map Ω) (e.map A))
    (recover : ∀ i b, Rd_entry_d i b F ↔ ∃ a,
      Rd_entry_d i a (e.map h) ∧ Rd_entry_d a b W)
    (same : e.map W₀ = W) :
    ∃ F₀, e.map F₀ = F ∧ M.IsSetFunctionFromTo J F₀ Ω A ∧
      ∀ i b, Rd_entry_d i b F₀ ↔ M.mem i Ω ∧ ∃ a, Rd_entry_d i a h ∧ Rd_entry_d a b W₀ := by
  have en i a R := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) V.1 i a R
  have hi := image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair (ZF.modelsKP V))
    e.map e.inj e.full tag
  have raw i b : Rd_entry_d (e.map i) (e.map b) F ↔
      ∃ a, Rd_entry_d i a h ∧ Rd_entry_d a b W₀ := by
    refine (recover (e.map i) (e.map b)).trans ⟨?_,?_⟩
    · rintro ⟨a,ia,ab⟩
      obtain ⟨a',_,rfl⟩ := (e.full A a).mp (hi.1.output_mem_of_pairMember ia)
      exact ⟨a',(en i a' h).mpr ia,(en a' b W₀).mpr (same.symm ▸ ab)⟩
    · rintro ⟨a,ia,ab⟩
      exact ⟨e.map a,(en i a h).mp ia,same ▸ (en a b W₀).mp ab⟩
  obtainₛ (point) F₀,ff₀,read := ⟪i ∈ Ω ↦ b ∈ A |
    ∃ a, rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(a,b,W₀)⟫ using J
  case value =>
    intro i iΩ
    obtain ⟨b,bA,ib⟩ := ff.2.2 (e.map i) (e.mem.mpr iΩ)
    obtain ⟨b',ba,rfl⟩ := (e.full A b).mp bA
    refine ⟨b',ba,(raw i b').mp ib,fun c v => ?_⟩
    exact e.inj (ff.1.2 _ _ _ ib ((raw i c).mpr v))
  have ffE := image_function_l (hEN:=V.1) (hPN:=KP.exists_pair (ZF.modelsKP V))
    e.map e.inj e.full ff₀
  refine ⟨F₀,ffE.1.1.eq_of_pairMember_iff V.1 ff.1.1 (fun i b => ⟨?_,?_⟩),ff₀,read⟩
  · intro ib
    obtain ⟨i',_,rfl⟩ := (e.full Ω i).mp (ffE.input_mem_of_pairMember ib)
    obtain ⟨b',_,rfl⟩ := (e.full A b).mp (ffE.output_mem_of_pairMember ib)
    exact (raw i' b').mpr ((read i' b').mp ((en i' b' F₀).mpr ib)).2
  · intro ib
    obtain ⟨i',iΩ,rfl⟩ := (e.full Ω i).mp (ff.input_mem_of_pairMember ib)
    obtain ⟨b',_,rfl⟩ := (e.full A b).mp (ff.output_mem_of_pairMember ib)
    exact (en i' b' F₀).mp ((read i' b').mpr ⟨iΩ,(raw i' b').mp ib⟩)

include Z in
/-- The real code recovers the entire first generic union inside the
full submodel containing the old chart, columns, and ordinal tagging
map. In particular the canonical enumeration need not be a parameter. -/
theorem gh_larson_decode_full_collapse_from_ad_real
    {N : Structure.{v}} (V : N.Models ZF) (e : FullMap M N)
    {w κ Ω A P C Y T y h : M.Domain} {B W F : N.Domain}
    (tag : M.IsSetInjectionFromTo J h Ω A)
    (ff : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F (e.map Ω) (e.map A))
    (recover : ∀ i b, Rd_entry_d i b F ↔ ∃ a,
      Rd_entry_d i a (e.map h) ∧ Rd_entry_d a b W)
    (typed : N.IsSetRelationOn (kp_pair_l (ZF.modelsKP V)) W (e.map A))
    (oldcode : ∀ a b, N.mem a (e.map A) → N.mem b (e.map A) →
      (Rd_entry_d a b W ↔ ∃ i, N.mem i (e.map κ) ∧ ∃ p, N.mem p (e.map P) ∧
        Rd_entry_d i p (e.map C) ∧ KPair_d N p a b ∧ N.mem i B))
    (columns : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) (e.map T) (e.map κ) (e.map Y))
    (code : ∀ i z, Rd_entry_d i z (e.map T) →
      (N.mem i B ↔ GhLarsonADCodeCofinal (e.map w) (e.map y) z)) :
    ∃ F₀, e.map F₀ = F ∧ M.IsSetFunctionFromTo J F₀ Ω A := by
  obtain ⟨W₀,same,_⟩ := gh_larson_decode_old_relation_from_ad_real Z V e typed oldcode columns code
  obtain ⟨F₀,eq,func,_⟩ := gh_larson_read_entire_function Z V e tag ff recover same
  exact ⟨F₀,eq,func⟩

#print axioms gh_larson_tag_entire_function
#print axioms gh_larson_read_entire_function
#print axioms gh_larson_decode_full_collapse_from_ad_real
end UltimateL.Intro.RankMarker
