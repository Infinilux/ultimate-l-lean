import ColumnFixedJaCert
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree UltimateL.Sealing UltimateL.Intro
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem fixed_local_ja_certificate {S x U t a : M.Domain} (seed : Seed (M:=M) S x U)
    (tU : La_d U t) (oa : M.IsOrdinal a) :
    ∃ y C,La_d U y ∧ La_d U C ∧ FixedJaCert (M:=M) t a y C := by
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let t' : N.Domain := ⟨t,tU⟩
  let a' : N.Domain := ⟨a,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive oa⟩
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  have oa' : N.IsOrdinal a' := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a:=a')).mpr oa
  obtain ⟨y,C,cert⟩ := fixedJaCert_exists W oa' (s:=t')
  let ρ : Env N 4 := ⟨fun i=>[t',a',y,C].get i,fun _=>t'⟩
  have h := (fixedJaCert_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr cert
  have h' := (delta0_image_l e.map e.inj e.full (fixedJaCert_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp h
  exact ⟨y.val,C.val,y.property,C.property,(fixedJaCert_sat_l Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp h'⟩

include Z in
theorem fixed_carrier_cover {w S x U p D : M.Domain}
    (hw : M.IsOmega w) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x U) (pair : KPair_d M p S x) :
    ∃ V,M.TransitiveSet V ∧ (∀a,M.mem a V→La_d U a) ∧
      (∀a,M.mem a V→Ob_d p a) ∧ (∀a,M.mem a D→La_d U a→M.mem a V) := by
  obtain ⟨η,W,lev,dW⟩ := ZF.v_cover_l J Z D
  have tr := v_transitive_l J lev
  obtainₛ V,vr := ⟪a∈W | la_sat_l(U,a)⟫
  refine ⟨V,?_,fun a av=>((vr a).mp av).2,fun a av=>relative_factor_all_ob Z hw ord xf seed pair a ((vr a).mp av).2,
    fun a ad au=>(vr a).mpr ⟨tr D dW a ad,au⟩⟩
  intro a av b ba
  obtain ⟨aw,au⟩ := (vr a).mp av
  exact (vr b).mpr ⟨tr a aw b ba,la_transitive_l U (ZF.models_kpi_l Z) seed.transitive au ba⟩

set_predicate FixedLevelData / fixedLevelData_m (U t a p) in M using K,Z.1 :=
  ⟪la_sat_l(U,p) ∧ ∃ y b,kpair0_sat_l(p,y,b)∧FixedJaCert(t,a,y,b)⟫

include Z in
theorem fixed_level_carrier {w S x U p t γ D : M.Domain}
    (hw : M.IsOmega w) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xf : Fn0_d w w x) (seed : Seed (M:=M) S x U) (pair : KPair_d M p S x)
    (tU : La_d U t) (og : M.IsOrdinal γ) :
    ∃ V,M.TransitiveSet V ∧ (∀a,M.mem a V→La_d U a) ∧
      (∀a,M.mem a V→Ob_d p a) ∧ (∀a,M.mem a D→La_d U a→M.mem a V) ∧
      ∀a,M.mem a γ→∃y b,M.mem y V∧M.mem b V∧FixedJaCert (M:=M) t a y b := by
  let φ : BinarySchema 2 := ⟨closedₛ fixedLevelData_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[t,U].get i,fun _=>t⟩
  have sat a b : φ.denote ρ a b ↔ FixedLevelData (M:=M) U t a b := by
    simp only [φ,schema_eval,fixedLevelData_sat_l Z Z]; rfl
  obtain ⟨C,cv⟩ := ZF.collection_exists_d Z φ ρ γ (fun a ag=>by
    obtain ⟨y,b,yU,bU,cert⟩ := fixed_local_ja_certificate Z seed tU (og.mem ag)
    let N := relativeModel Z U
    let W := la_model_zf_l U Z seed.transitive
    let y' : N.Domain := ⟨y,yU⟩
    let b' : N.Domain := ⟨b,bU⟩
    obtain ⟨c,cp⟩ := (kp_pair_l (ZF.modelsKP W)).total y' b'
    let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
    exact ⟨c.val,(sat a c.val).mpr ⟨c.property,y,b,image_kpair_l e.map e.full cp,cert⟩⟩)
  obtain ⟨D',dr⟩ := KP.exists_unionOfTwo K C D
  obtain ⟨V,tr,vu,vo,dv⟩ := fixed_carrier_cover Z hw ord xf seed pair (D:=D')
  refine ⟨V,tr,vu,vo,fun a ad au=>dv a ((dr a).mpr (.inr ad)) au,?_⟩
  intro a ag
  obtain ⟨c,cC,data⟩ := cv a ag
  obtain ⟨cu,y,b,cp,cert⟩ := (sat a c).mp data
  have cV := dv c ((dr c).mpr (.inl cC)) cu
  obtain ⟨q,r,qp,rp,cqr⟩ := cp
  have qv := tr c cV q ((cqr q).mpr (.inl rfl))
  have rv := tr c cV r ((cqr r).mpr (.inr rfl))
  exact ⟨y,b,tr q qv y ((qp y).mpr rfl),tr r rv b ((rp b).mpr (.inr rfl)),cert⟩

#print axioms fixed_local_ja_certificate
#print axioms fixed_level_carrier
end UltimateL.RouteCol
