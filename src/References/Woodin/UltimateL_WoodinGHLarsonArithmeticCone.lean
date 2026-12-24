import UltimateL_WoodinGHLarsonAtlasProjectionNative
import UltimateL_WoodinGHLarsonGoodCone

/-! Separate the two attainability arguments in Larson 7.7.
Cofinally attainable CH is first turned into a genuine S-cone.
The second argument can then use CH in every S-extension of the
current real, not just CH in the current model. Both conclusions
are evaluated in the same actual L[S,x]. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_predicate GhLarsonCHValue / ghLarsonCHValue_m (w κ) in M using Z, Z.1, J :=
  ⟪∃ R, baire_sat_l(w,R) ∧ Formula.satisfies_isCardinalSuccessor_iff(κ,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(R,κ)⟫

noncomputable def ghLarsonCHSchema : UnarySchema 1 :=
  ⟨closedₛ ghLarsonCHValue_m (.bound 1) .newest⟩

theorem gh_larson_ch_schema_sat (w κ : M.Domain) (free : Nat → M.Domain) :
    ghLarsonCHSchema.denote ⟨fun _ => w,free⟩ κ ↔ GhLarsonCHValue Z w κ := by
  simp only [ghLarsonCHSchema,schema_eval]
  exact ghLarsonCHValue_sat_l Z _ _ _

def GhLarsonFibreCH (w A : M.Domain) (trans : M.TransitiveSet A) : Prop :=
  ∃ h : La_d A w, ∃ κ : (relativeModel Z A).Domain,
    GhLarsonCHValue (la_model_zf_l A Z trans) ⟨w,h⟩ κ

def GhLarsonFibreGCH (w A : M.Domain) (trans : M.TransitiveSet A) : Prop :=
  ∃ h : La_d A w, ∃ κ δ P : (relativeModel Z A).Domain,
    let N := relativeModel Z A
    let J₀ := kp_pair_l (ZF.modelsKP (la_model_zf_l A Z trans))
    N.IsCardinalSuccessor J₀ κ ⟨w,h⟩ ∧ N.IsCardinalSuccessor J₀ δ κ ∧
    N.IsPowerSetOf P κ ∧ N.CardinalLessOrEqual J₀ P δ

def GhLarsonCHDegree (w S R d : M.Domain) : Prop :=
  ∃ κ, GhLarsonDegreeValue ghLarsonCHSchema ⟨fun _ => w,fun _ => w⟩ S R d κ

noncomputable def ghLarsonCHDegreeSchema : UnarySchema 3 :=
  ⟨closedₛ[by
    simp only [Definitional.Formula.FreeClosed]
    exact ghLarsonDegreeValue_m_freeClosed _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl]
    .existsE (ghLarsonDegreeValue_m ghLarsonCHSchema (fun _ => .bound 2)
      (.bound 3) (.bound 4) (.bound 1) .newest)⟩

include Z in
theorem gh_larson_ch_degree_schema_sat (w S R d : M.Domain) :
    ghLarsonCHDegreeSchema.denote ⟨fun i => [w,S,R].get i,fun _ => w⟩ d ↔
      GhLarsonCHDegree (M:=M) w S R d := by
  simp only [ghLarsonCHDegreeSchema,schema_eval,Formula.satisfies_exists_iff]
  exact exists_congr fun κ => ghLarsonDegreeValue_sat_l Z ghLarsonCHSchema Z _ _ _ _ _ _

theorem gh_larson_ch_degree_iff {w S R x d A : M.Domain}
    (ow : M.IsOmega w) (xr : M.mem x R) (dx : GhSDegree S R x d)
    (seed : Seed (M:=M) S x A) :
    GhLarsonCHDegree (M:=M) w S R d ↔ GhLarsonFibreCH Z w A seed.transitive := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  have read κ : GhLarsonDegreeValue ghLarsonCHSchema ρ S R d κ ↔
      ∃ h : La_d A κ, GhLarsonCHValue W w₀ ⟨κ,h⟩ :=
    (gh_larson_degree_value_iff Z ghLarsonCHSchema ρ xr dx seed).trans
      ((gh_larson_class_value_iff Z ghLarsonCHSchema ρ seed.transitive (fun _ => w₀.property)).trans
        (exists_congr fun h => gh_larson_ch_schema_sat W w₀ ⟨κ,h⟩ _))
  constructor
  · rintro ⟨κ,v⟩
    obtain ⟨h,v⟩ := (read κ).mp v
    exact ⟨w₀.property,⟨κ,h⟩,v⟩
  · rintro ⟨_,κ,v⟩
    exact ⟨κ.val,(read κ.val).mpr ⟨κ.property,v⟩⟩

theorem gh_larson_good_of_ch_gch {w S R x d A : M.Domain}
    (ow : M.IsOmega w) (xr : M.mem x R) (dx : GhSDegree S R x d)
    (seed : Seed (M:=M) S x A)
    (ch : GhLarsonFibreCH Z w A seed.transitive)
    (gch : GhLarsonFibreGCH Z w A seed.transitive) :
    GhLarsonGoodArithmetic (M:=M) w S R d := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let J₀ := kp_pair_l (ZF.modelsKP W)
  obtain ⟨hw,κ,R₀,real₀,kc,rc⟩ := ch
  obtain ⟨hw',κ',δ,P,kc',ds,pow,pc⟩ := gch
  obtain ⟨a,_,unique⟩ := ZF.cardinalSuccessor_existsUnique W J₀ (real₀.1.isOrdinal (ZF.modelsKP W))
  have eq := (unique κ' kc').trans (unique κ kc).symm
  subst κ'
  exact (gh_larson_good_arithmetic_iff Z ow xr dx seed).mpr
    ⟨⟨w,hw⟩,rfl,δ,R₀,κ,real₀,kc,ds,rc,P,pow,pc⟩

theorem gh_larson_ch_cone_of_cofinal
    {w S R D U : M.Domain} (ow : M.IsOmega w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (ch : ∀ c, M.mem c R → ∃ x A, M.mem x R ∧ GhSIn S x c ∧
      ∃ seed : Seed (M:=M) S x A, GhLarsonFibreCH Z w A seed.transitive) :
    ∃ b, M.mem b R ∧ ∀ x A (seed : Seed (M:=M) S x A),
      M.mem x R → GhSIn S x b → GhLarsonFibreCH Z w A seed.transitive := by
  obtain ⟨G,gg⟩ := ZF.separation_exists_d Z ghLarsonCHDegreeSchema
    ⟨fun i => [w,S,R].get i,fun _ => w⟩ D
  have read d := (gg d).trans (and_congr_right fun _ => gh_larson_ch_degree_schema_sat Z w S R d)
  have gu := gh_larson_cofinal_fibres_large Z mu ultra (A:=G) (fun d dg => ((read d).mp dg).1) ?_
  · obtain ⟨_,b,br,cone⟩ := (mu G).mp gu
    refine ⟨b,br,?_⟩
    intro x A seed xr xb
    obtain ⟨d,dx⟩ := gh_s_degree_exists Z S R x
    have dd := (degrees d).mpr ⟨x,xr,dx⟩
    exact (gh_larson_ch_degree_iff Z ow xr dx seed).mp
      (((read d).mp (cone d dd ((dx b).mpr ⟨br,xb⟩))).2)
  · intro c cr
    obtain ⟨x,A,xr,xc,seed,ch⟩ := ch c cr
    obtain ⟨d,dx⟩ := gh_s_degree_exists Z S R x
    exact ⟨d,(read d).mpr ⟨(degrees d).mpr ⟨x,xr,dx⟩,
      (gh_larson_ch_degree_iff Z ow xr dx seed).mpr ch⟩,(dx c).mpr ⟨cr,xc⟩⟩

/-- The second attainability proof is allowed to use the CH-cone
property when finding lower-stage generics and encoding them by an
actual new real. In particular this does not assume that extending a
single CH-model preserves CH. -/
theorem gh_larson_good_arithmetic_large_of_routes
    {w S R D U : M.Domain} (ow : M.IsOmega w)
    (degrees : GhSDegrees S R D) (mu : GhSCone (M:=M) R D U)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (ch : ∀ c, M.mem c R → ∃ x A, M.mem x R ∧ GhSIn S x c ∧
      ∃ seed : Seed (M:=M) S x A, GhLarsonFibreCH Z w A seed.transitive)
    (gch : ∀ x A (seed : Seed (M:=M) S x A), M.mem x R →
      (∀ y B (other : Seed (M:=M) S y B), M.mem y R → GhSIn S y x →
        GhLarsonFibreCH Z w B other.transitive) → GhLarsonFibreGCH Z w A seed.transitive) :
    ∃ G, M.mem G U ∧ ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d := by
  obtain ⟨G,gg⟩ := gh_larson_good_arithmetic_set Z w S R D
  obtain ⟨b,br,allCH⟩ := gh_larson_ch_cone_of_cofinal Z ow degrees mu ultra ch
  refine ⟨G,gh_larson_cofinal_fibres_large Z mu ultra (fun d dg => ((gg d).mp dg).1) ?_,
    fun d dg => (gg d).mp dg⟩
  intro c cr
  obtain ⟨C,cu,cread⟩ := gh_s_cone_basic Z mu cr
  obtain ⟨B,bu,bread⟩ := gh_s_cone_basic Z mu br
  obtain ⟨I,iu,ic,ib⟩ := ultra.1.base_l.meet C B cu bu
  obtain ⟨_,y,yr,icone⟩ := (mu I).mp iu
  obtain ⟨d,dy⟩ := gh_s_degree_exists Z S R y
  have dd := (degrees d).mpr ⟨y,yr,dy⟩
  have di := icone d dd ((dy y).mpr ⟨yr,gh_s_in_refl Z S y⟩)
  have yc := ((cread d).mp (ic d di)).2
  have yb := ((dy b).mp ((bread d).mp (ib d di)).2).2
  obtain ⟨A,seed⟩ := seed_exists Z S y
  have chHere := allCH y A seed yr yb
  have gchHere := gch y A seed yr (fun z U₀ other zr zy =>
    allCH z U₀ other zr (gh_s_in_trans Z yb zy))
  exact ⟨d,(gg d).mpr ⟨dd,gh_larson_good_of_ch_gch Z ow yr dy seed chHere gchHere⟩,yc⟩

#print axioms gh_larson_ch_cone_of_cofinal
#print axioms gh_larson_good_arithmetic_large_of_routes
end UltimateL.Intro.RankMarker
