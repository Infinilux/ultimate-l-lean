import UltimateL_WoodinGHLarsonDecodedFibre
import UltimateL_WoodinGHLarsonFullGenericValid

/-! Exact §9.1 laws of the actual numbered coordinate, with the
genuine restricted fibre as their source. Nonemptiness comes only
from a point of that particular degree in the original E. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

set_option maxHeartbeats 3000000 in
theorem gh_larson_native_valid_in_full_model
    {w S T H L F r s ν t : N.Domain} {R E : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map ν) (e.map s)
      (e.map T) (e.map H) (e.map L) (e.map F) (e.map r))
    (real : Baire_d I (e.map w) R)
    (native : GhLarsonNativeCoordinate W w S T H L F r t)
    (positive : ∃ y : N.Domain, N.IsSetFunctionFromTo J y w w ∧ M.mem (e.map y) E) :
    ∃ A α Q B τ ep : N.Domain,
      GhLarsonAtlasTuple (M:=N) t A α Q B τ ep ∧
      GhLarsonGenericStructure Z (e.map w) (e.map A) (e.map α) (e.map Q) (e.map B) (e.map τ) ∧
      GhLarsonDigitSeparation (e.map w) (e.map α) (e.map Q) (e.map τ) ∧
      ∃ p, M.mem p (e.map α) := by
  have oν := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mpr src.ordinal
  have nodes := (image_subset_iff_l e.map e.inj e.full).mp src.nodes
  obtain ⟨R₀,_,_,X,C,U,P,Q,B,τ,α,β,ep,er,A,Q',B',τ',
    real₀,_,_,raw,fam,force,_,_,epBi,erBi,aA,_,_,_,rel,bFn,_,pack⟩ :=
      gh_larson_native_coordinate_decode W oν nodes native
  obtain ⟨Y,py,cy,trace,_,_⟩ := gh_larson_readable_of_raw_fields Z W e src real real₀ raw fam force
  have name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a :=
    raw.2.2.2.2.2.2.1
  have realX x (xx : N.mem x X) : Fn0_d w w x :=
    fn0_of_function_l K₀ ((real₀.2 x).mp ((raw.1 x).mp xx).1)
  have pA : N.MemberSubset α A := fun i ia => (aA i).mpr (.inl ia)
  have rA : N.MemberSubset β A := fun i ib => (aA i).mpr (.inr ib)
  obtain ⟨c,rows⟩ := gh_larson_partition_forcing_shape W real₀.1 realX fam force name py cy
  have epFn := fn0_of_function_l K₀ epBi.1.1
  obtain ⟨c',rows'⟩ := gh_larson_ordinal_relabel_forcing_shape W rel epFn epBi.2 epBi.1.2
    (fn0_of_function_l K₀ erBi.1.1) erBi.2 force.rowDomain pA rA c rows
  have code : GhLarsonGenericStructure W w A α Q' B' τ' :=
    ⟨c',bFn,rows',fun _ g => gh_larson_generic_reads_real W c' rows' g⟩
  have sep := gh_larson_ordinal_relabel_digit_separation W rel epFn epBi.2
    (gh_larson_partition_digit_separation W real₀.1 fam force name)
  obtain ⟨y,yf,ye⟩ := positive
  have yr : N.mem y R₀ := (real₀.2 y).mpr yf
  have yx : N.mem y X := e.mem.mp ((trace (e.map y)).mpr ⟨e.mem.mpr yr,ye⟩)
  have xp := gh_larson_partition_forcing_top W force real₀.1 ⟨y,yx⟩
  obtain ⟨p,pP,_⟩ := epBi.2 X xp
  exact ⟨A,α,Q',B',τ',ep,pack,gh_larson_generic_structure_full_push Z W e code,
    gh_larson_digit_separation_full_push Z W e sep,e.map p,e.mem.mpr pP⟩

open InnerModel.Relative in
set_option maxHeartbeats 3300000 in
/-- Read the exact structure of the stored code, not another abstract
isomorphic code. The degree can only supply a nonempty poset when its
own Baire fibre actually meets the original payoff E. -/
theorem gh_larson_read_numbered_degree_exact
    {w S R E x A₀ ν Words T H L F r d t A P Q B τ ep : M.Domain}
    (real : Baire_d I w R)
    (src : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (base : Seed (M:=M) S S A₀)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r)
    (xr : M.mem x R) (dx : GhSDegree S R x d)
    (positive : ∃ y, M.mem y d ∧ M.mem y E)
    (value : GhLarsonDegreeValue ghLarsonNativeCoordinateSchema
      (ghLarsonCoordinatesEnv w S T H L F r) S R d t)
    (pack : GhLarsonAtlasTuple (M:=M) t A P Q B τ ep) :
    GhLarsonGenericStructure Z w A P Q B τ ∧ GhLarsonDigitSeparation w P Q τ ∧
      ∃ p, M.mem p P := by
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
  have positive₀ : ∃ y : N.Domain, N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) y w₀ w₀ ∧
      M.mem (e.map y) E := by
    obtain ⟨y,yd,ye⟩ := positive
    obtain ⟨yr,ya⟩ := (dx y).mp yd
    let y₀ : N.Domain := ⟨y,(gh_s_in_iff Z seed).mp ya⟩
    exact ⟨y₀,(la_function_l D Z seed.transitive w₀ w₀ y₀).mpr ((real.2 y).mp yr),ye⟩
  obtain ⟨A',P',Q',B',τ',ep',pack',code,sep,ne⟩ :=
    gh_larson_native_valid_in_full_model Z W e src₀ real native positive₀
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    gh_larson_atlas_tuple_inj Z pack (gh_larson_atlas_tuple_full_push (e:=e) pack')
  exact ⟨code,sep,ne⟩

#print axioms gh_larson_native_valid_in_full_model
#print axioms gh_larson_read_numbered_degree_exact
end UltimateL.Intro.RankMarker
