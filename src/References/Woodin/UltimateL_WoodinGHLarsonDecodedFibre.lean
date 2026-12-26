import UltimateL_WoodinGHLarsonClassCoordinate
import UltimateL_WoodinGHLarsonRelabelImage
import UltimateL_WoodinGHLarsonRawToNumbered

/-! Read the uniquely collected coordinate in the ambient model.
The point membership table is pulled from its own inverse condition
graph, not from a separately chosen numbering. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

theorem gh_larson_baire_full_subset {w R₀ : N.Domain} {R : M.Domain}
    (small : Baire_d J w R₀) (real : Baire_d I (e.map w) R) :
    M.MemberSubset (e.map R₀) R := by
  intro x xr
  obtain ⟨x',x'r,rfl⟩ := (e.full R₀ x).mp xr
  exact (real.2 _).mpr (KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full ((small.2 x').mp x'r))

theorem gh_larson_readable_of_raw_fields
    {w R₀ ν S T H L F r X C U P Q B τ : N.Domain} {R D : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R D (e.map ν) (e.map S) (e.map T)
      (e.map H) (e.map L) (e.map F) (e.map r))
    (real : Baire_d I (e.map w) R) (localReal : Baire_d J w R₀)
    (raw : GhLarsonRawFields W w R₀ T H L F r X C U P Q B τ)
    (fam : GhLarsonLocalFamily W w X T H L F C) (force : GhLarsonPartitionForcing W w X C U P Q B) :
    ∃ Y : N.Domain, N.MemberSubset P Y ∧ N.MemberSubset C Y ∧
      (∀ x, M.mem x (e.map X) ↔ M.mem x (e.map R₀) ∧ M.mem x D) ∧
      GhLarsonReadableChart (e.map w) (e.map X) D (e.map P) (e.map Q) (e.map B) (e.map τ) (e.map Y) ∧
      ∀ x, M.mem x (e.map X) → ∃ G, GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) (e.map Y) G ∧
        GhLarsonValueOn (e.map w) (e.map τ) G x ∧
        ∀ p, M.mem p G ↔ M.mem p (e.map P) ∧ M.mem x p := by
  have name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a := raw.2.2.2.2.2.2.1
  have fibre : M.MemberSubset (e.map R₀) R := gh_larson_baire_full_subset Z W e localReal real
  have trace x : M.mem x (e.map X) ↔ M.mem x (e.map R₀) ∧ M.mem x D := by
    constructor
    · intro xx
      obtain ⟨x',xx',rfl⟩ := (e.full X x).mp xx
      obtain ⟨xr,hit⟩ := (raw.1 x').mp xx'
      exact ⟨e.mem.mpr xr,(src.read _ (fibre _ (e.mem.mpr xr))).mpr
        ((gh_larson_node_sat_full_iff Z W e src.graph.wf).mp hit)⟩
    · rintro ⟨xr,xd⟩
      obtain ⟨x',xr',rfl⟩ := (e.full R₀ x).mp xr
      exact e.mem.mpr ((raw.1 x').mpr ⟨xr',(gh_larson_node_sat_full_iff Z W e src.graph.wf).mpr
        ((src.read _ (fibre _ xr)).mp xd)⟩)
  obtainₛ Y,yy := ⟪P ∪ C⟫
  have py : N.MemberSubset P Y := fun p pp => (yy p).mpr (.inl pp)
  have cy : N.MemberSubset C Y := fun c cc => (yy c).mpr (.inr cc)
  have point x (xx : M.mem x (e.map X)) :
      ∃ G, GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) (e.map Y) G ∧
        GhLarsonValueOn (e.map w) (e.map τ) G x ∧
        ∀ p, M.mem p G ↔ M.mem p (e.map P) ∧ M.mem x p := by
    obtain ⟨x',xx',rfl⟩ := (e.full X x).mp xx
    have xf := fn0_of_function_l K₀ ((localReal.2 x').mp ((raw.1 x').mp xx').1)
    obtain ⟨G,gg,byPoint⟩ := gh_larson_partition_point_filter W force localReal.1 fam.parts xx' py
    have value := gh_larson_local_point_value W localReal.1 xf xx' fam force name byPoint
    refine ⟨e.map G,gh_larson_filter_full_push Z W e gg,gh_larson_value_full_push Z W e value,?_⟩
    intro p
    constructor
    · intro pg
      obtain ⟨p',pg',rfl⟩ := (e.full G p).mp pg
      exact ⟨e.mem.mpr ((byPoint p').mp pg').1,e.mem.mpr ((byPoint p').mp pg').2⟩
    · rintro ⟨pp,xp⟩
      obtain ⟨p',pp',rfl⟩ := (e.full P p).mp pp
      exact e.mem.mpr ((byPoint p').mpr ⟨pp',e.mem.mp xp⟩)
  refine ⟨Y,py,cy,trace,⟨gh_larson_lifted_row_dense_open Z W e localReal.1 fam force,
    gh_larson_lifted_digit_rows Z W e fam force name,gh_larson_lift_name_iff Z W e name,?_,?_⟩,point⟩
  · intro x xx
    obtain ⟨G,gg,v,_⟩ := point x xx
    exact ⟨G,gg,v⟩
  · intro G gg
    exact gh_larson_lifted_generic_sound Z W e src real
      (fun x xx => fibre x ((trace x).mp xx).1) (fun x xx => ((trace x).mp xx).2)
      fam force name ((image_subset_iff_l e.map e.inj e.full).mpr cy) gg

set_option maxHeartbeats 3000000 in
theorem gh_larson_native_numbered_in_full_model
    {w S T H L F r s ν t : N.Domain} {R E : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map ν) (e.map s)
      (e.map T) (e.map H) (e.map L) (e.map F) (e.map r))
    (real : Baire_d I (e.map w) R)
    (native : GhLarsonNativeCoordinate W w S T H L F r t) :
    ∃ R₀ κ δ A α Q B τ ep : N.Domain,
      Baire_d J w R₀ ∧ N.IsCardinalSuccessor J κ w ∧ N.IsCardinalSuccessor J δ κ ∧
      N.IsOrdinal A ∧ N.MemberSubset A δ ∧ (∃ a, N.mem a A) ∧
      GhLarsonAtlasTuple (M:=N) t A α Q B τ ep ∧
      GhLarsonNumberedLocal Z (e.map w) (e.map A) (e.map α) (e.map Q) (e.map B) (e.map τ) E ∧
      (∀ i p, Rd_entry_d i p (e.map ep) → M.mem i (e.map A)) ∧
      ∀ x, M.mem x (e.map R₀) → M.mem x E → ∀ ZPts d,
        (∀ i : M.Domain, Rd_entry_d d i ZPts ↔ ∃ p, Rd_entry_d i p (e.map ep) ∧ M.mem x p) →
        GhLarsonLocalCodePoint (M:=M) (e.map A) (e.map α) (e.map Q) (e.map B) (e.map τ) ZPts x d := by
  have oν := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr src.ordinal
  have nodes := (image_subset_iff_l e.map e.inj e.full).mp src.nodes
  obtain ⟨R₀,κ,δ,X,C,U,P,Q,B,τ,α,β,ep,er,A,Q',B',τ',
    real₀,kc,dc,raw,fam,force,oa,ob,epBi,erBi,aA,ordA,bound,nz,rel,bFn,bDom,pack⟩ :=
      gh_larson_native_coordinate_decode W oν nodes native
  obtain ⟨Y,py,cy,trace,read,point⟩ := gh_larson_readable_of_raw_fields Z W e src real real₀ raw fam force
  have pBi := KP.kp_bijection_image_l K₀ K e.map e.inj e.full epBi
  have rBi := KP.kp_bijection_image_l K₀ K e.map e.inj e.full erBi
  have wide := gh_larson_ordinal_relabel_full Z W e rel
  have py' := (image_subset_iff_l e.map e.inj e.full).mpr py
  have cy' := (image_subset_iff_l e.map e.inj e.full).mpr cy
  have aA' := gh_larson_union_full e aA
  have numbered := gh_larson_numbered_of_readable Z read wide (fn0_of_function_l K pBi.1.1)
    pBi.2 pBi.1.2 rBi.2 (gh_larson_domain_full Z W e force.rowDomain)
    (KP.kp_function_image_l K₀ K e.map e.inj e.full bFn) (gh_larson_domain_full Z W e bDom) aA' py'
  refine ⟨R₀,κ,δ,A,α,Q',B',τ',ep,real₀,kc,dc,ordA,bound,nz,pack,numbered,?_,?_⟩
  · intro i p h
    exact numbered.conditions _ (pBi.1.1.input_mem_of_pairMember h)
  intro x xr xe ZPts d incidence
  obtain ⟨G,gg,value,byPoint⟩ := point x ((trace x).mpr ⟨xr,xe⟩)
  exact gh_larson_numbered_point_of_raw_incidence Z wide (fn0_of_function_l K pBi.1.1) pBi.2
    (fn0_of_function_l K rBi.1.1) numbered.conditions py' cy' gg value byPoint incidence
    (fun p i a h => ((read.name p i a).mp h).2.1)

#print axioms gh_larson_native_numbered_in_full_model

open InnerModel.Relative in
set_option maxHeartbeats 2700000 in
/-- Decode a single row of the actual ambient atlas, using any
representative of its S-degree. The narrower arena and the wider
`ω₂` are compared inside that same model. Every point of the degree
trace which belongs to E uses the original collected inverse map. -/
theorem gh_larson_read_numbered_degree
    {w S R E x A₀ ν Words T H L F r d t δ A P Q B τ ep : M.Domain}
    (real : Baire_d I w R)
    (src : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (base : Seed (M:=M) S S A₀)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (xr : M.mem x R) (dx : GhSDegree S R x d)
    (value : GhLarsonDegreeValue ghLarsonNativeCoordinateSchema
      (ghLarsonCoordinatesEnv w S T H L F r) S R d t)
    (wide : GhLarsonDegreeValue ghLarsonArithmeticSchema ⟨fun _ => w,fun _ => w⟩ S R d δ)
    (pack : GhLarsonAtlasTuple (M:=M) t A P Q B τ ep) :
    M.IsOrdinal A ∧ M.MemberSubset A δ ∧ (∃ a, M.mem a A) ∧
    GhLarsonNumberedLocal Z w A P Q B τ E ∧
    (∀ i p, Rd_entry_d i p ep → M.mem i A) ∧
    ∀ y, M.mem y d → M.mem y E → ∀ ZPts,
      (∀ i : M.Domain, Rd_entry_d d i ZPts ↔ ∃ p, Rd_entry_d i p ep ∧ M.mem y p) →
      GhLarsonLocalCodePoint (M:=M) A P Q B τ ZPts y d := by
  obtain ⟨D,seed⟩ := seed_exists Z S x
  let N := relativeModel Z D
  let W := la_model_zf_l D Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w₀ : N.Domain := ⟨w,la_ordinal_l D (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let ν₀ : N.Domain := ⟨ν,la_ordinal_l D (ZF.models_kpi_l Z) seed.transitive src.ordinal⟩
  let S₀ : N.Domain := ⟨S,(gh_s_seed_names Z seed).1⟩
  have move b (h : La_d A₀ b) : La_d D b := gh_s_common_mem Z base seed h
  obtain ⟨Wds,T₀',H₀',L₀',F₀',r₀'⟩ := fields
  let Words₀ : N.Domain := ⟨Words,move Words Wds⟩
  let T₀ : N.Domain := ⟨T,move T T₀'⟩
  let H₀ : N.Domain := ⟨H,move H H₀'⟩
  let L₀ : N.Domain := ⟨L,move L L₀'⟩
  let F₀ : N.Domain := ⟨F,move F F₀'⟩
  let r₀ : N.Domain := ⟨r,move r r₀'⟩
  let ρ := ghLarsonCoordinatesEnv w S T H L F r
  have inc : ∀ i, La_d D (ρ.bound i) :=
    Fin.cases w₀.property (Fin.cases S₀.property (Fin.cases T₀.property (Fin.cases H₀.property
      (Fin.cases L₀.property (Fin.cases F₀.property (Fin.cases r₀.property (fun j => j.elim0)))))))
  obtain ⟨ht,sem⟩ := (gh_larson_class_value_iff Z ghLarsonNativeCoordinateSchema ρ seed.transitive inc).mp
    ((gh_larson_degree_value_iff Z ghLarsonNativeCoordinateSchema ρ xr dx seed).mp value)
  let t₀ : N.Domain := ⟨t,ht⟩
  have decode (b : N.Domain) :
      ghLarsonNativeCoordinateSchema.denote
        (⟨fun i => ⟨ρ.bound i,inc i⟩,fun _ => ⟨D,la_seed_l D (ZF.models_kpi_l Z)⟩⟩ : Env N 7) b ↔
      GhLarsonNativeCoordinate W w₀ S₀ T₀ H₀ L₀ F₀ r₀ b := by
    simp only [ghLarsonNativeCoordinateSchema,schema_eval]
    exact ghLarsonNativeCoordinate_sat_l W _ _ _ _ _ _ _ _ _
  have native := (decode t₀).mp sem
  have src₀ : GhLarsonBooleanSource Z (e.map w₀) R E (e.map ν₀) (e.map Words₀)
      (e.map T₀) (e.map H₀) (e.map L₀) (e.map F₀) (e.map r₀) := src
  obtain ⟨R₀,κ,δ₀,A',P',Q',B',τ',ep',r₀real,kc,dc,ordA,narrow,nz,p',numbered,epDomain,point⟩ :=
    gh_larson_native_numbered_in_full_model Z W e src₀ real native
  let ρw : Env M 1 := ⟨fun _ => w,fun _ => w⟩
  obtain ⟨hδ,semδ⟩ := (gh_larson_class_value_iff Z ghLarsonArithmeticSchema ρw seed.transitive
    (fun _ => w₀.property)).mp
    ((gh_larson_degree_value_iff Z ghLarsonArithmeticSchema ρw xr dx seed).mp wide)
  obtain ⟨R',κ',_,kc',dc',_,_⟩ :=
    (gh_larson_arithmetic_schema_sat W w₀ ⟨δ,hδ⟩ _).mp semδ
  obtain ⟨_,_,k⟩ := ZF.cardinalSuccessor_existsUnique W (kp_pair_l (ZF.modelsKP W))
    (r₀real.1.isOrdinal (ZF.modelsKP W))
  have kk : κ'=κ := (k κ' kc').trans (k κ kc).symm
  subst κ'
  obtain ⟨_,_,de⟩ := ZF.cardinalSuccessor_existsUnique W (kp_pair_l (ZF.modelsKP W)) kc.1.1
  have δeq : e.map δ₀=δ := congrArg Subtype.val
    ((de δ₀ dc).trans (de ⟨δ,hδ⟩ dc').symm)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    gh_larson_atlas_tuple_inj Z pack (gh_larson_atlas_tuple_full_push (e:=e) p')
  have ord : M.IsOrdinal (e.map A') :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp ordA
  have ne : ∃ a, M.mem a (e.map A') := by
    obtain ⟨a,aa⟩ := nz
    exact ⟨e.map a,e.mem.mpr aa⟩
  refine ⟨ord,δeq ▸ (image_subset_iff_l e.map e.inj e.full).mpr narrow,ne,numbered,epDomain,?_⟩
  intro y yd ye ZPts incidence
  obtain ⟨yr,ya⟩ := (dx y).mp yd
  let y₀ : N.Domain := ⟨y,(gh_s_in_iff Z seed).mp ya⟩
  have yR₀ : N.mem y₀ R₀ := (r₀real.2 _).mpr
    ((la_function_l D Z seed.transitive w₀ w₀ y₀).mpr ((real.2 y).mp yr))
  exact point y (e.mem.mpr yR₀) ye ZPts d incidence

#print axioms gh_larson_read_numbered_degree

end UltimateL.Intro.RankMarker
