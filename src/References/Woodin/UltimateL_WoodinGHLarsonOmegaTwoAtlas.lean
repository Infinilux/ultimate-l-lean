import UltimateL_WoodinGHLarsonAtlasFromDegrees
import UltimateL_WoodinGHLarsonSuccessorFibreBound

/-! The wide ordinal table is the actual second cardinal successor in
each degree model, regardless of local CH, and every value is countable
in the surrounding AD model. No representative or cardinal injection
is chosen uniformly. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_predicate GhLarsonOmegaTwoValue / ghLarsonOmegaTwoValue_m (w δ) in M using Z, Z.1, J :=
  ⟪∃ κ, Formula.satisfies_isCardinalSuccessor_iff(κ,w) ∧ Formula.satisfies_isCardinalSuccessor_iff(δ,κ)⟫

noncomputable def ghLarsonOmegaTwoSchema : UnarySchema 1 :=
  ⟨closedₛ ghLarsonOmegaTwoValue_m (.bound 1) .newest⟩

theorem gh_larson_omega_two_schema_sat (w δ : M.Domain) (free : Nat → M.Domain) :
    ghLarsonOmegaTwoSchema.denote ⟨fun _ => w,free⟩ δ ↔ GhLarsonOmegaTwoValue Z w δ := by
  simp only [ghLarsonOmegaTwoSchema,schema_eval]
  exact ghLarsonOmegaTwoValue_sat_l Z _ _ _

theorem gh_larson_omega_two_value_exists_unique {w : M.Domain} (ow : M.IsOrdinal w) :
    ∃ δ, GhLarsonOmegaTwoValue Z w δ ∧ ∀ s, GhLarsonOmegaTwoValue Z w s → s=δ := by
  obtain ⟨κ,kc,kUni⟩ := ZF.cardinalSuccessor_existsUnique Z J ow
  obtain ⟨δ,dc,dUni⟩ := ZF.cardinalSuccessor_existsUnique Z J kc.1.1
  refine ⟨δ,⟨κ,kc,dc⟩,?_⟩
  rintro s ⟨κ',kc',sc⟩
  obtain rfl := kUni κ' kc'
  exact dUni s sc

theorem gh_larson_omega_two_read {w S R x d A δ : M.Domain}
    (ow : M.IsOmega w) (xr : M.mem x R) (dx : GhSDegree S R x d) (seed : Seed (M:=M) S x A) :
    GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d δ ↔
    ∃ h : La_d A δ, GhLarsonOmegaTwoValue (la_model_zf_l A Z seed.transitive)
      ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩ ⟨δ,h⟩ := by
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  exact (gh_larson_degree_value_iff Z ghLarsonOmegaTwoSchema ρ xr dx seed).trans
    ((gh_larson_class_value_iff Z ghLarsonOmegaTwoSchema ρ seed.transitive (fun _ => w₀.property)).trans
      (exists_congr fun h => gh_larson_omega_two_schema_sat W w₀ ⟨δ,h⟩ _))

include Z in
theorem gh_larson_collect_omega_two {w S R D : M.Domain}
    (ow : M.IsOmega w) (degrees : GhSDegrees S R D) :
    ∃ Y V, Fn0_d D Y V ∧ ∀ d δ, Rd_entry_d d δ V ↔ M.mem d D ∧
      GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d δ := by
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  refine gh_larson_collect_degree_values Z ghLarsonOmegaTwoSchema ρ ?_
  intro d dd
  obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
  obtain ⟨A,seed⟩ := seed_exists Z S x
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  have hw : N.IsOmega w₀ := la_omega_l A Z seed.transitive ow
  obtain ⟨δ,val,unique⟩ := gh_larson_omega_two_value_exists_unique W (hw.isOrdinal (ZF.modelsKP W))
  let read (t : M.Domain) := (gh_larson_class_value_iff Z ghLarsonOmegaTwoSchema ρ (t:=t) seed.transitive
    (fun _ => w₀.property)).trans
      (exists_congr fun h => gh_larson_omega_two_schema_sat W w₀ ⟨t,h⟩ _)
  refine ⟨x,A,xr,dx,seed,δ.val,(read _).mpr ⟨δ.property,val⟩,?_⟩
  intro t ht
  obtain ⟨h,v⟩ := (read t).mp ht
  exact congrArg Subtype.val (unique ⟨t,h⟩ v)

include Z in
theorem gh_larson_good_omega_two_is_omega_two
    {w S R x d A δ : M.Domain} (ow : M.IsOmega w) (xr : M.mem x R)
    (dx : GhSDegree S R x d) (seed : Seed (M:=M) S x A)
    (v : GhLarsonDegreeValue ghLarsonArithmeticSchema ⟨fun _ => w,fun _ => w⟩ S R d δ) :
    GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d δ := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  obtain ⟨h,actual⟩ := (gh_larson_class_value_iff Z ghLarsonArithmeticSchema ρ
    seed.transitive (fun _ => w₀.property)).mp
    ((gh_larson_degree_value_iff Z ghLarsonArithmeticSchema ρ xr dx seed).mp v)
  obtain ⟨_,κ,_,kc,dc,_,_⟩ := (gh_larson_arithmetic_schema_sat W w₀ ⟨δ,h⟩ _).mp actual
  exact (gh_larson_omega_two_read Z ow xr dx seed).mpr ⟨h,κ,kc,dc⟩

theorem gh_larson_hartogs_of_cardinal_successor {w κ : M.Domain}
    (wo : M.IsOrdinal w) (kc : M.IsCardinalSuccessor J κ w) : M.IsHartogsNumber J κ w := by
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber Z J w
  have wh := (hh.2 w wo).mpr (ZF.exists_inclusionInjection Z J (fun _ t => t))
  rcases kc.2.2 h (hh.isCardinal Z J) wh with eq | lt
  · exact eq ▸ hh
  · have fw := (hh.2 κ kc.1.1).mp lt
    have wf := ZF.exists_inclusionInjection Z J (kc.1.1.transitive.memberSubset kc.2.1)
    exact (kc.1.2 w kc.2.1 (ZF.equinumerous_of_cardinalLessOrEqual Z J wf fw)).elim

theorem gh_larson_omega_two_degree_countable
    {w S R x d A δ ξ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (xr : M.mem x R) (dx : GhSDegree S R x d) (seed : Seed (M:=M) S x A)
    (v : GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d δ) :
    M.IsOrdinal δ ∧ M.CardinalLessOrEqual J δ w ∧ M.mem w δ := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let J₀ := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (real.1.isOrdinal K)⟩
  obtain ⟨hd,κ,kc,dd⟩ := (gh_larson_omega_two_read Z real.1 xr dx seed).mp v
  let δ₀ : N.Domain := ⟨δ,hd⟩
  have zfc := gh_larson_local_model_zfc Z real.1 oξ sξ
    (fn0_of_function_l K ((real.2 x).mp xr)) seed
  obtain ⟨R₀,real₀⟩ := baire_exists_l J₀ W (la_omega_l A Z seed.transitive real.1)
  have fibre := gh_larson_baire_full_subset Z W e real₀ real
  have hj := gh_larson_hartogs_of_cardinal_successor W (real₀.1.isOrdinal (ZF.modelsKP W)) kc
  exact ⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp dd.1.1,
    gh_larson_inner_omega_two_countable Z W e zfc real ad dc real₀ fibre hj dd,
    e.mem.mpr (dd.1.1.transitive _ dd.2.1 _ kc.2.1)⟩

private set_predicate GhLarsonInverseDefault / ghLarsonInverseDefault_m (p a) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(p,a)⟫

theorem gh_larson_countable_nonempty_onto {w A : M.Domain}
    (nz : ∃ a, M.mem a A) (inj : M.CardinalLessOrEqual J A w) :
    ∃ e, Fn0_d w A e ∧ M.IsSetSurjectiveOnto J e w A := by
  obtain ⟨a,aa⟩ := nz
  obtain ⟨f,fi⟩ := inj
  obtainₛ (point) e,ef,read := ⟪n ∈ w ↦ p ∈ A |
    rd_entry0_sat_l(p,n,f) ∨ ((∀ q ∈ A, ¬ rd_entry0_sat_l(q,n,f)) ∧
      GhLarsonInverseDefault(p,a))⟫ using J
  case value =>
    intro n nw
    by_cases hit : ∃ p, M.mem p A ∧ Rd_entry_d p n f
    · obtain ⟨p,pa,pn⟩ := hit
      exact ⟨p,pa,.inl pn,fun q h => fi.2 p q n pn (h.resolve_right (fun t => t.1 p pa pn))⟩
    · exact ⟨a,aa,.inr ⟨fun q qa qn => hit ⟨q,qa,qn⟩,rfl⟩,fun q h =>
        (h.resolve_left (fun qn => hit ⟨q,fi.1.input_mem_of_pairMember qn,qn⟩)).2.symm⟩
  refine ⟨e,fn0_of_function_l K ef,?_⟩
  intro p pa
  obtain ⟨n,nw,pn⟩ := fi.1.2.2 p pa
  exact ⟨n,nw,(read n p).mpr ⟨nw,.inl pn⟩⟩

#print axioms gh_larson_collect_omega_two
#print axioms gh_larson_omega_two_degree_countable
#print axioms gh_larson_countable_nonempty_onto
end UltimateL.Intro.RankMarker
