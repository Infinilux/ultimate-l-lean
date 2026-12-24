import UltimateL_WoodinGHLarsonNativeCoordinate
import UltimateL_WoodinGHLarsonNativeGeneratorImage

/-! Run the fixed native coordinate formula in the actual degree
model L[S,x]. The real generator is obtained from its true seed.
The only local arithmetic premise is the two concrete size bounds. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "Kpi" => ZF.models_kpi_l Z

set_predicate GhLarsonArithmeticCode / ghLarsonArithmeticCode_m (w R κ δ) in M using Z, Z.1, J :=
  ⟪baire_sat_l(w,R) ∧ Formula.satisfies_isCardinalSuccessor_iff(κ,w) ∧
    Formula.satisfies_isCardinalSuccessor_iff(δ,κ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R,κ) ∧
    (∃ V, (∀ x, x ∈ V ↔ x ⊆ κ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(V,δ))⟫

set_predicate GhLarsonArithmeticValue / ghLarsonArithmeticValue_m (w δ) in M using Z :=
  ⟪∃ R κ, GhLarsonArithmeticCode(w,R,κ,δ)⟫

noncomputable def ghLarsonArithmeticSchema : UnarySchema 1 :=
  ⟨closedₛ ghLarsonArithmeticValue_m (.bound 1) .newest⟩

theorem gh_larson_arithmetic_schema_sat (w δ : M.Domain) (free : Nat → M.Domain) :
    ghLarsonArithmeticSchema.denote ⟨fun _ => w,free⟩ δ ↔ GhLarsonArithmeticValue Z w δ := by
  simp only [ghLarsonArithmeticSchema,schema_eval]
  exact ghLarsonArithmeticValue_sat_l Z _ _ _

theorem gh_larson_arithmetic_value_unique {w δ δ' : M.Domain} (hw : M.IsOmega w)
    (l : GhLarsonArithmeticValue Z w δ) (r : GhLarsonArithmeticValue Z w δ') : δ=δ' := by
  obtain ⟨R,κ,_,κc,δc,_,_⟩ := l
  obtain ⟨R',κ',_,κc',δc',_,_⟩ := r
  obtain ⟨_,_,eqκ⟩ := ZF.cardinalSuccessor_existsUnique Z J (hw.isOrdinal K)
  obtain rfl := (eqκ _ κc').trans (eqκ _ κc).symm
  obtain ⟨_,_,eqδ⟩ := ZF.cardinalSuccessor_existsUnique Z J κc.1.1
  exact (eqδ _ δc).trans (eqδ _ δc').symm

def ghLarsonCoordinatesEnv (w S T H L F r : M.Domain) : Env M 7 :=
  ⟨fun i => [w,S,T,H,L,F,r].get i,fun _ => w⟩

theorem gh_larson_atlas_tuple_full_push {N : Structure.{0}} {e : FullMap N M}
    {t A P Q B τ ep : N.Domain} (h : GhLarsonAtlasTuple (M:=N) t A P Q B τ ep) :
    GhLarsonAtlasTuple (M:=M) (e.map t) (e.map A) (e.map P) (e.map Q) (e.map B) (e.map τ) (e.map ep) := by
  obtain ⟨a,b,c,d,ta,ab,bc,cd,de⟩ := h
  exact ⟨e.map a,e.map b,e.map c,e.map d,
    image_kpair_l e.map e.full ta,image_kpair_l e.map e.full ab,image_kpair_l e.map e.full bc,
    image_kpair_l e.map e.full cd,image_kpair_l e.map e.full de⟩

set_option maxHeartbeats 2000000 in
theorem gh_larson_class_native_coordinate
    {w R S x A T H L F r ξ ν : M.Domain} (real : Baire_d J w R) (xr : M.mem x R)
    (seed : Seed (M:=M) S x A)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (oν : M.IsOrdinal ν) (nodes : M.MemberSubset T ν)
    (graph : La_d A T ∧ La_d A H ∧ La_d A L ∧ La_d A F ∧ La_d A r)
    (arith : ∃ w₀ : (relativeModel Z A).Domain, w₀.val=w ∧
      ∃ δ₀, GhLarsonArithmeticValue (la_model_zf_l A Z seed.transitive) w₀ δ₀) :
    ∃ t, (ghLarsonAtClassSchema ghLarsonNativeCoordinateSchema).denote
        (ghLarsonCoordinatesEnv w S T H L F r) A t ∧
      (∀ t', (ghLarsonAtClassSchema ghLarsonNativeCoordinateSchema).denote
        (ghLarsonCoordinatesEnv w S T H L F r) A t' → t'=t) ∧
      ∃ v : Fin 6 → M.Domain, GhLarsonAtlasTuple (M:=M) t (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (real.1.isOrdinal K)⟩
  obtain ⟨sA,xA⟩ := gh_s_seed_names Z seed
  obtain ⟨tA,hA,lA,fA,rA⟩ := graph
  let S₀ : N.Domain := ⟨S,sA⟩
  let x₀ : N.Domain := ⟨x,xA⟩
  let T₀ : N.Domain := ⟨T,tA⟩
  let H₀ : N.Domain := ⟨H,hA⟩
  let L₀ : N.Domain := ⟨L,lA⟩
  let F₀ : N.Domain := ⟨F,fA⟩
  let r₀ : N.Domain := ⟨r,rA⟩
  let ξ₀ : N.Domain := ⟨ξ,la_ordinal_l A Kpi seed.transitive oξ⟩
  let ν₀ : N.Domain := ⟨ν,la_ordinal_l A Kpi seed.transitive oν⟩
  have wo : N.IsOmega w₀ := la_omega_l A Z seed.transitive real.1
  have ξo : N.IsOrdinal ξ₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oξ
  have νo : N.IsOrdinal ν₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oν
  obtain ⟨v₀,vw,δ,arith⟩ := arith
  have eqw : v₀=w₀ := Subtype.ext vw
  obtain rfl := eqw
  obtain ⟨R₀,κ,real₀,kc,dc,reals,powers⟩ := arith
  have xr₀ : N.mem x₀ R₀ := (real₀.2 x₀).mpr
    ((la_function_l A Z seed.transitive w₀ w₀ x₀).mpr ((real.2 x).mp xr))
  have inf : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w₀ κ :=
    ⟨kc.1,ZF.exists_inclusionInjection W _ (kc.1.1.transitive.memberSubset kc.2.1)⟩
  obtain ⟨t,code,unique⟩ := gh_larson_native_coordinate_exists_unique W
    (S:=S₀) (T:=T₀) (H:=H₀) (L:=L₀) (F:=F₀) (r:=r₀) real₀ ξo
    (fun y h => sξ y.val h) νo (fun y h => nodes y.val h) inf kc dc reals powers
    ⟨x₀,xr₀,gh_larson_native_model_generates Z seed S₀ x₀ rfl rfl⟩
  let ρ := ghLarsonCoordinatesEnv w S T H L F r
  have inc : ∀ i, La_d A (ρ.bound i) :=
    Fin.cases w₀.property (Fin.cases sA (Fin.cases tA (Fin.cases hA (Fin.cases lA
      (Fin.cases fA (Fin.cases rA (fun j => j.elim0)))))))
  have decode (b : N.Domain) :
      ghLarsonNativeCoordinateSchema.denote
        (⟨fun i => ⟨ρ.bound i,inc i⟩,fun _ => ⟨A,la_seed_l A Kpi⟩⟩ : Env N 7) b ↔
      GhLarsonNativeCoordinate W w₀ S₀ T₀ H₀ L₀ F₀ r₀ b := by
    simp only [ghLarsonNativeCoordinateSchema,schema_eval]
    exact ghLarsonNativeCoordinate_sat_l W _ _ _ _ _ _ _ _ _
  have pick {s : M.Domain} :
      (ghLarsonAtClassSchema ghLarsonNativeCoordinateSchema).denote ρ A s ↔
      ∃ hs : La_d A s, GhLarsonNativeCoordinate W w₀ S₀ T₀ H₀ L₀ F₀ r₀ ⟨s,hs⟩ :=
    (gh_larson_class_value_iff Z ghLarsonNativeCoordinateSchema ρ seed.transitive inc).trans
      (exists_congr fun hs => decode ⟨s,hs⟩)
  refine ⟨t.val,pick.mpr ⟨t.property,code⟩,?_,?_⟩
  · intro t' ok
    obtain ⟨h,c⟩ := pick.mp ok
    exact congrArg Subtype.val (unique ⟨t',h⟩ c)
  · obtain ⟨s,κ',δ',_,_,_,X,C,U,P,Q,B,τ,_,Qp,Qc,_,_,tp,tc,α,β,ep,er,_,_,_,_,A',O,B',N',_,_,pack⟩ := code
    let v : Fin 6 → N.Domain := fun i => [A',α,O,B',N',ep].get i
    exact ⟨fun i => (v i).val,gh_larson_atlas_tuple_full_push (e:=e) pack⟩

#print axioms gh_larson_class_native_coordinate

def GhLarsonGoodArithmetic (w S R d : M.Domain) : Prop :=
  ∃ δ, GhLarsonDegreeValue ghLarsonArithmeticSchema ⟨fun _ => w,fun _ => w⟩ S R d δ

noncomputable def ghLarsonGoodArithmeticSchema : UnarySchema 3 :=
  ⟨closedₛ[by
    simp only [Definitional.Formula.FreeClosed]
    exact ghLarsonDegreeValue_m_freeClosed _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl]
    .existsE (ghLarsonDegreeValue_m ghLarsonArithmeticSchema (fun _ => .bound 2)
      (.bound 3) (.bound 4) (.bound 1) .newest)⟩

include Z in
theorem gh_larson_good_arithmetic_schema_sat (w S R d : M.Domain) :
    ghLarsonGoodArithmeticSchema.denote ⟨fun i => [w,S,R].get i,fun _ => w⟩ d ↔
      GhLarsonGoodArithmetic (M:=M) w S R d := by
  simp only [ghLarsonGoodArithmeticSchema,schema_eval,Formula.satisfies_exists_iff]
  exact exists_congr fun δ => ghLarsonDegreeValue_sat_l Z ghLarsonArithmeticSchema Z _ _ _ _ _ _

include Z in
theorem gh_larson_good_arithmetic_set (w S R D : M.Domain) :
    ∃ G, ∀ d, M.mem d G ↔ M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d := by
  obtain ⟨G,gg⟩ := ZF.separation_exists_d Z ghLarsonGoodArithmeticSchema
    ⟨fun i => [w,S,R].get i,fun _ => w⟩ D
  exact ⟨G,fun d => (gg d).trans (and_congr_right fun _ => gh_larson_good_arithmetic_schema_sat Z w S R d)⟩

theorem gh_larson_good_arithmetic_iff {w S R x A d : M.Domain}
    (ow : M.IsOmega w) (xr : M.mem x R) (dx : GhSDegree S R x d)
    (seed : Seed (M:=M) S x A) :
    GhLarsonGoodArithmetic (M:=M) w S R d ↔
      ∃ w₀ : (relativeModel Z A).Domain, w₀.val=w ∧
      ∃ δ₀, GhLarsonArithmeticValue (la_model_zf_l A Z seed.transitive) w₀ δ₀ := by
  let W := la_model_zf_l A Z seed.transitive
  let w₀ : (relativeModel Z A).Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  have inc : ∀ i, La_d A (ρ.bound i) := fun _ => w₀.property
  have read δ : GhLarsonDegreeValue ghLarsonArithmeticSchema ρ S R d δ ↔
      ∃ h : La_d A δ, GhLarsonArithmeticValue W w₀ ⟨δ,h⟩ :=
    (gh_larson_degree_value_iff Z ghLarsonArithmeticSchema ρ xr dx seed).trans
      ((gh_larson_class_value_iff Z ghLarsonArithmeticSchema ρ seed.transitive inc).trans
        (exists_congr fun h => gh_larson_arithmetic_schema_sat W w₀ ⟨δ,h⟩ _))
  constructor
  · rintro ⟨δ,ok⟩
    obtain ⟨h,proof⟩ := (read δ).mp ok
    exact ⟨w₀,rfl,⟨δ,h⟩,proof⟩
  · rintro ⟨v,hv,δ,proof⟩
    obtain rfl : v=w₀ := Subtype.ext hv
    exact ⟨δ.val,(read δ.val).mpr ⟨δ.property,proof⟩⟩

include Z in
theorem gh_larson_collect_good_omega_two
    {w S R D G : M.Domain} (ow : M.IsOmega w) (degrees : GhSDegrees S R D)
    (good : ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d) :
    ∃ Y V, Fn0_d G Y V ∧ ∀ d δ, Rd_entry_d d δ V ↔ M.mem d G ∧
      GhLarsonDegreeValue ghLarsonArithmeticSchema ⟨fun _ => w,fun _ => w⟩ S R d δ := by
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  refine gh_larson_collect_degree_values Z ghLarsonArithmeticSchema ρ ?_
  intro d dg
  obtain ⟨dd,arith⟩ := good d dg
  obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
  obtain ⟨A,seed⟩ := seed_exists Z S x
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let w₀ : N.Domain := ⟨w,la_ordinal_l A Kpi seed.transitive (ow.isOrdinal K)⟩
  have inc : ∀ i, La_d A (ρ.bound i) := fun _ => w₀.property
  have ow₀ : N.IsOmega w₀ := la_omega_l A Z seed.transitive ow
  obtain ⟨v,hv,δ,hδ⟩ := (gh_larson_good_arithmetic_iff Z ow xr dx seed).mp arith
  obtain rfl : v=w₀ := Subtype.ext hv
  have read s := (gh_larson_class_value_iff Z ghLarsonArithmeticSchema ρ (t:=s) seed.transitive inc).trans
      (exists_congr fun h => gh_larson_arithmetic_schema_sat W w₀ ⟨s,h⟩ _)
  refine ⟨x,A,xr,dx,seed,δ.val,(read _).mpr ⟨δ.property,hδ⟩,?_⟩
  intro s hs
  obtain ⟨h,a⟩ := (read s).mp hs
  exact congrArg Subtype.val (gh_larson_arithmetic_value_unique W ow₀ a hδ)

set_option maxHeartbeats 1500000 in
/-- The six actual degree-indexed charts over the good-degree set.
The source graph is common to the fibres because it is already in
L[S], represented by the seed of (S,S). The one remaining measure
assertion is that these arithmetic-good degrees form a large set. -/
theorem gh_larson_collect_atlas_on_good_arithmetic
    {w S R D G A₀ T H L F r ξ ν : M.Domain}
    (real : Baire_d J w R) (degrees : GhSDegrees S R D)
    (good : ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (oν : M.IsOrdinal ν) (nodes : M.MemberSubset T ν)
    (graph : La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r) :
    ∃ Y Code VSpace PSpace QSpace BSpace TSpace ESpace V PL QL BL TL EL,
      Fn0_d G Y Code ∧ (∀ d t, Rd_entry_d d t Code ↔
        M.mem d G ∧ GhLarsonDegreeValue ghLarsonNativeCoordinateSchema
          (ghLarsonCoordinatesEnv w S T H L F r) S R d t) ∧
      GhLarsonAtlasField G Code VSpace V 0 ∧ GhLarsonAtlasField G Code PSpace PL 1 ∧
      GhLarsonAtlasField G Code QSpace QL 2 ∧ GhLarsonAtlasField G Code BSpace BL 3 ∧
      GhLarsonAtlasField G Code TSpace TL 4 ∧ GhLarsonAtlasField G Code ESpace EL 5 ∧
      ∀ d A P Q B N ep,
        Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
        Rd_entry_d d B BL → Rd_entry_d d N TL → Rd_entry_d d ep EL →
        ∃ t, Rd_entry_d d t Code ∧ GhLarsonAtlasTuple (M:=M) t A P Q B N ep := by
  refine gh_larson_collect_degree_atlas Z ghLarsonNativeCoordinateSchema
    (ghLarsonCoordinatesEnv w S T H L F r) ?_
  intro d dg
  obtain ⟨dd,arith⟩ := good d dg
  obtain ⟨x,xr,dx⟩ := (degrees d).mp dd
  obtain ⟨A,seed⟩ := seed_exists Z S x
  have move : ∀ s, La_d A₀ s → La_d A s := fun _ h => gh_s_common_mem Z base seed h
  obtain ⟨gT,gH,gL,gF,gRoot⟩ := graph
  exact ⟨x,A,xr,dx,seed,gh_larson_class_native_coordinate Z real xr seed oξ sξ oν nodes
    ⟨move T gT,move H gH,move L gL,move F gF,move r gRoot⟩
    ((gh_larson_good_arithmetic_iff Z real.1 xr dx seed).mp arith)⟩

#print axioms gh_larson_good_arithmetic_set
#print axioms gh_larson_collect_good_omega_two
#print axioms gh_larson_collect_atlas_on_good_arithmetic

end UltimateL.Intro.RankMarker
