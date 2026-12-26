import UltimateL_WoodinHomStarEquality
import UltimateL_Intro_WeakQuery
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # One internal, bounded query catalog for the Wilson derived model

The identity with the actual ambient pointclass is used only to locate
one transitive seed and its exact real parameters. Internal ZF Collection
then bounds the ordinal codes needed for all represented sets of reals.
This does not assert that any of those outputs is universally Baire. -/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
section General
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate OutputIndex / outputIndex_m (R Γ A q) in M using Z, Z.1, (ZF.modelsKP Z) :=
  ⟪KP.ord0_sat_l(q) ∧ ∃ b ∈ Γ, output_sat_l(R,Γ,b,q,A)⟫

private noncomputable def outputIndexSchema : BinarySchema 2 :=
  ⟨closedₛ outputIndex_m (.bound 2) (.bound 3) (.bound 1) .newest⟩

private def outputIndexEnv (R Γ : M.Domain) : Env M 2 :=
  ⟨fun i => [R,Γ].get i,fun _ => R⟩

private theorem outputIndex_read (R Γ A q : M.Domain) :
    outputIndexSchema.denote (outputIndexEnv R Γ) A q ↔ OutputIndex Z R Γ A q := by
  simp only [outputIndexSchema,schema_eval,outputIndex_sat_l Z]
  rfl

include Z in
private theorem ordinal_collection_bound {n : Nat}
    (φ : BinarySchema n) (ρ : Env M n) (P : M.Domain)
    (each : ∀ A, M.mem A P → ∃ q, φ.denote ρ A q)
    (ord : ∀ A q, φ.denote ρ A q → M.IsOrdinal q) :
    ∃ β, M.IsOrdinal β ∧ ∀ A, M.mem A P → ∃ q, M.mem q β ∧ φ.denote ρ A q := by
  obtain ⟨C,collect⟩ := ZF.collection_exists_d Z φ ρ P each
  obtain ⟨β,V,v,cv⟩ := ZF.v_cover_l I Z C
  refine ⟨β,v_ordinal_l I v,?_⟩
  intro A ar
  obtain ⟨q,qc,h⟩ := collect A ar
  exact ⟨q,ZF.v_ordinal_height_l Z v (ord A q h) (v_transitive_l I v C cv q qc),h⟩

/-- Bound one good ordinal code per set. Codes not selected by
Collection may be arbitrarily large. No external or internal choice
of one parameter for all sets is used. -/
theorem bounded_output_indices {R Γ : M.Domain}
    (each : ∀ A, M.MemberSubset A R → ∃ q, OutputIndex Z R Γ A q) :
    ∃ β, M.IsOrdinal β ∧ ∀ A, M.MemberSubset A R →
      ∃ q, M.mem q β ∧ M.IsOrdinal q ∧ ∃ b, M.mem b Γ ∧ Output Z R Γ b q A := by
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z R
  have total A (ap : M.mem A P) : ∃ q, outputIndexSchema.denote (outputIndexEnv R Γ) A q := by
    obtain ⟨q,hq⟩ := each A ((power A).mp ap)
    exact ⟨q,(outputIndex_read Z R Γ A q).mpr hq⟩
  have ord A q (h : outputIndexSchema.denote (outputIndexEnv R Γ) A q) : M.IsOrdinal q :=
    ((outputIndex_read Z R Γ A q).mp h).1
  obtain ⟨β,ob,bound⟩ := ordinal_collection_bound Z outputIndexSchema (outputIndexEnv R Γ) P total ord
  refine ⟨β,ob,?_⟩
  intro A ar
  obtain ⟨q,qβ,hq⟩ := bound A ((power A).mpr ar)
  exact ⟨q,qβ,(outputIndex_read Z R Γ A q).mp hq⟩

/-- There is an actual internal answer table on `Γ × β`. A row in
this table returns exactly the set from the pre-existing internal
membership query. This collects sets, not any chosen representations
of them by trees. -/
theorem bounded_output_graph {R Γ β : M.Domain} :
    ∃ Q D F : M.Domain, M.IsCartesianProduct I Q Γ β ∧ M.IsPowerSetOf D R ∧
      M.IsSetFunctionFromTo I F Q D ∧
      ∀ b q t A, M.mem b Γ → M.mem q β → KPair_d M t b q →
        (Rd_entry_d t A F ↔ Output Z R Γ b q A) := by
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I Γ β
  obtain ⟨D,pow⟩ := ZF.exists_powerSet Z R
  obtainₛ (point) F,fn,read := ⟪t ∈ Q ↦ A ∈ D |
    ∃ b q, kpair0_sat_l(t,b,q) ∧ output_sat_l(R,Γ,b,q,A)⟫ using I
  case value =>
    intro t ht
    obtain ⟨b,_,q,_,p⟩ := (prod t).mp ht
    obtain ⟨A,out⟩ := output_exists Z R Γ b q
    refine ⟨A,(pow A).mpr (fun y hy => ((out y).mp hy).1),⟨b,q,p,out⟩,?_⟩
    rintro B ⟨b',q',p',g⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    exact Z.1.eq_of_same_members A B fun y => (out y).trans (g y).symm
  refine ⟨Q,D,F,prod,pow,fn,fun b q t A hb hq p => ?_⟩
  have ht : M.mem t Q := (prod t).mpr ⟨b,hb,q,hq,p⟩
  constructor
  · intro h
    obtain ⟨_,b',q',p',out⟩ := (read t A).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    exact out
  · intro out
    exact (read t A).mpr ⟨ht,b,q,p,out⟩


variable {w R Γ S : M.Domain}

/-- Every represented subset of reals can be addressed in one bounded
catalog, using the exact internal seed and membership query. -/
theorem bounded_relative_output_indices
    (baire : Baire_d I w R) (top : TopGamma (M:=M) w R Γ)
    (s : Seed (M:=M) Γ R S) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    ∃ β : L.Domain, L.IsOrdinal β ∧
      ∀ A : L.Domain, L.MemberSubset A (s.real Z) →
        ∃ q : L.Domain, L.mem q β ∧ L.IsOrdinal q ∧
          ∃ b : L.Domain, L.mem b (gamma Z s) ∧ Output W (s.real Z) (gamma Z s) b q A := by
  let W := la_model_zf_l S Z s.transitive
  apply bounded_output_indices W
  intro A sub
  obtain ⟨b,bg,q,oq,code⟩ := internal_single Z baire top s A
  exact ⟨q,oq,b,bg,output_of_code W code sub⟩

/-- One actual function in the relative model covers its whole
internal powerset of reals. The domain is one bounded ordinal times
the designated pointclass, not the proper class of all ordinal codes. -/
theorem bounded_relative_output_graph
    (baire : Baire_d I w R) (top : TopGamma (M:=M) w R Γ)
    (s : Seed (M:=M) Γ R S) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    let J := kp_pair_l (ZF.modelsKP W)
    ∃ β Q D F : L.Domain, L.IsOrdinal β ∧ L.IsCartesianProduct J Q (gamma Z s) β ∧
      L.IsPowerSetOf D (s.real Z) ∧ L.IsSetFunctionFromTo J F Q D ∧ L.IsSetSurjectiveOnto J F Q D ∧
      ∀ b q t A, L.mem b (gamma Z s) → L.mem q β → KPair_d L t b q →
        (Rd_entry_d t A F ↔ Output W (s.real Z) (gamma Z s) b q A) := by
  let W := la_model_zf_l S Z s.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨β,ord,each⟩ := bounded_relative_output_indices Z baire top s
  obtain ⟨Q,D,F,prod,pow,fn,read⟩ := bounded_output_graph W
    (R:=s.real Z) (Γ:=gamma Z s) (β:=β)
  refine ⟨β,Q,D,F,ord,prod,pow,fn,?_,read⟩
  intro A ad
  obtain ⟨q,qβ,_,b,bg,out⟩ := each A ((pow A).mp ad)
  obtain ⟨t,tbq⟩ := J.total b q
  exact ⟨t,(prod t).mpr ⟨b,bg,q,qβ,tbq⟩,(read b q t A bg qβ tbq).mpr out⟩


end General
namespace OrdinaryMeasures
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P U P G x (e.map x))

/-- These are objects of the actual ordinary collapse. `rep` records
that the predicate computed from birth stages is literally this set. -/
structure HomStarCatalog (R H S : E.Domain) : Prop where
  rep : ∀ A, E.mem A H ↔ HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A
  seed : Seed (M:=E) H R S

include hi gen in
/-- Two representations identify both the pointclass parameter and its
transitive seed, hence all subsequent internal hierarchy objects. -/
theorem HomStarCatalog.eq {R H H' S S' : E.Domain}
    (a : HomStarCatalog C (w:=w) (δ:=δ) e R H S)
    (b : HomStarCatalog C (w:=w) (δ:=δ) e R H' S') : H = H' ∧ S = S' := by
  have eq := ZE.1.eq_of_same_members H H' fun A => (a.rep A).trans ((b.rep A).symm)
  exact ⟨eq,a.seed.unique ZE (eq.symm ▸ b.seed)⟩

include hi gen in
/-- Exact equality of designated Jensen layers; no identification of
only their old real subsets is being used. -/
theorem HomStarCatalog.same_layer {R H H' S S' α A B : E.Domain}
    (a : HomStarCatalog C (w:=w) (δ:=δ) e R H S)
    (b : HomStarCatalog C (w:=w) (δ:=δ) e R H' S')
    (Aα : Ja_d S α A) (Bα : Ja_d S' α B) : A = B :=
  ja_value_unique_l S (ZF.models_kpi_l ZE) Aα.2 ((a.eq C hi gen e b).2.symm ▸ Bα).2

include hi gen eg in
theorem hom_star_catalog
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ : E.Domain} (baire : Baire_d J (e.map w) R) (top : TopGamma (M:=E) (e.map w) R Γ) :
    ∃ S, HomStarCatalog C (w:=w) (δ:=δ) e R Γ S := by
  obtain ⟨S,s⟩ := seed_exists ZE Γ R
  exact ⟨S,⟨fun A => (hom_star_iff_mem_gamma C hi gen e eg count pc sc hw wd baire top A).symm,s⟩⟩

include hi gen eg in
/-- Use an arbitrary designated internal representative of the Wilson
class, rather than reselecting a parameter. Every set of reals in that
model is the output of one bounded ordinal query whose other parameter
has a genuine Wilson birth witness in the full ordinary collapse. -/
theorem HomStarCatalog.bounded_queries
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R H S : E.Domain} (baire : Baire_d J (e.map w) R)
    (a : HomStarCatalog C (w:=w) (δ:=δ) e R H S) :
    let L := relativeModel ZE S
    let W := la_model_zf_l S ZE a.seed.transitive
    ∃ β : L.Domain, L.IsOrdinal β ∧
      ∀ A : E.Domain, E.MemberSubset A R → ∀ la : La_d S A,
        ∃ q : L.Domain, L.mem q β ∧ L.IsOrdinal q ∧
          ∃ b : L.Domain, HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) b.val ∧
            Output W (a.seed.real ZE) (gamma ZE a.seed) b q ⟨A,la⟩ := by
  obtain ⟨Γ,top,rep,_⟩ := exists_unique_hom_star_set C hi gen e eg count pc sc hw wd baire
  have eq := ZE.1.eq_of_same_members H Γ fun A => (a.rep A).trans (rep A).symm
  have good : TopGamma (M:=E) (e.map w) R H := eq.symm ▸ top
  obtain ⟨β,ord,each⟩ := bounded_relative_output_indices ZE baire good a.seed
  refine ⟨β,ord,?_⟩
  intro A sub la
  let x : (relativeModel ZE S).Domain := ⟨A,la⟩
  have inside : (relativeModel ZE S).MemberSubset x (a.seed.real ZE) := fun r rr => sub _ rr
  obtain ⟨q,qβ,oq,b,bb,out⟩ := each x inside
  exact ⟨q,qβ,oq,b,(a.rep b.val).mp bb,out⟩

include hi gen eg in
/-- The entire remaining closure can be tested on one actual internal
table, for any property of full-collapse sets. In particular one may
take the property to be `HomStarWitness`. The graph entries evaluate
the original formula in the fixed relative model, not in the ambient
collapse, and the table does not presuppose closure. -/
theorem HomStarCatalog.bounded_closure_table
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R H S : E.Domain} (baire : Baire_d J (e.map w) R)
    (a : HomStarCatalog C (w:=w) (δ:=δ) e R H S) :
    let L := relativeModel ZE S
    let W := la_model_zf_l S ZE a.seed.transitive
    let I' := kp_pair_l (ZF.modelsKP W)
    ∃ β Q D F : L.Domain, L.IsOrdinal β ∧ L.IsCartesianProduct I' Q (gamma ZE a.seed) β ∧
      L.IsPowerSetOf D (a.seed.real ZE) ∧ L.IsSetFunctionFromTo I' F Q D ∧ L.IsSetSurjectiveOnto I' F Q D ∧
      (∀ b q t A, L.mem b (gamma ZE a.seed) → L.mem q β → KPair_d L t b q →
        (Rd_entry_d t A F ↔ Output W (a.seed.real ZE) (gamma ZE a.seed) b q A)) ∧
      ∀ Property : E.Domain → Prop, (∀ t A, Rd_entry_d t A F → Property A.val) ↔
        ∀ A : E.Domain, E.MemberSubset A R → La_d S A → Property A := by
  let L := relativeModel ZE S
  obtain ⟨Γ,top,rep,_⟩ := exists_unique_hom_star_set C hi gen e eg count pc sc hw wd baire
  have eq := ZE.1.eq_of_same_members H Γ fun A => (a.rep A).trans (rep A).symm
  have good : TopGamma (M:=E) (e.map w) R H := eq.symm ▸ top
  obtain ⟨β,Q,D,F,ob,prod,pow,fn,onto,graph⟩ := bounded_relative_output_graph ZE baire good a.seed
  refine ⟨β,Q,D,F,ob,prod,pow,fn,onto,graph,?_⟩
  intro Property
  constructor
  · intro test A sub la
    let B : L.Domain := ⟨A,la⟩
    have bp : L.mem B D := (pow B).mpr (fun x hx => sub _ hx)
    obtain ⟨t,_,r⟩ := onto B bp
    exact test t B r
  · intro closed t A row
    have sub := (pow A).mp (fn.output_mem_of_pairMember row)
    let j := la_inner_l ZE a.seed.transitive
    exact closed _ ((image_subset_iff_l _ j.inj j.full).mpr sub) A.property


end OrdinaryMeasures
#print axioms bounded_relative_output_graph
#print axioms bounded_output_graph
#print axioms bounded_output_indices
#print axioms bounded_relative_output_indices
#print axioms OrdinaryMeasures.HomStarCatalog.eq
#print axioms OrdinaryMeasures.HomStarCatalog.same_layer
#print axioms OrdinaryMeasures.hom_star_catalog
#print axioms OrdinaryMeasures.HomStarCatalog.bounded_queries
#print axioms OrdinaryMeasures.HomStarCatalog.bounded_closure_table

end UltimateL.Intro.WeakCollapse
