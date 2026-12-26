import ColumnZhuClassIdentify
import UBDerivedRelativeTruthFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

/-- Actual class-valued ultrapower and the literal relative model
are isomorphic, with every value retained unchanged. -/
noncomputable def zhuClassRelativeMap {e:FullMap M E}
    {w R S D b C μ P L o:M.Domain}{H T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (id:∀a,ZhuClassHas Z e R S o H a↔La_d T a):
    FullMap (zhuClassModel Z ZE base) (relativeModel ZE T) where
  map a:=⟨a.val,(id a.val).mp a.property⟩
  inj a b eq:=Subtype.ext (congrArg (fun u:(relativeModel ZE T).Domain=>u.val) eq)
  full a b:=by
    constructor
    · intro ba
      exact ⟨⟨b.val,(id b.val).mpr b.property⟩,ba,Subtype.ext rfl⟩
    · rintro ⟨c,ca,eq⟩
      exact eq▸ca

theorem zhuClassRelativeMap_onto {e:FullMap M E}
    {w R S D b C μ P L o:M.Domain}{H T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (id:∀a,ZhuClassHas Z e R S o H a↔La_d T a):
    Function.Surjective (zhuClassRelativeMap Z ZE base id).map :=by
  intro a
  exact ⟨⟨a.val,(id a.val).mpr a.property⟩,Subtype.ext rfl⟩

include Z ZE in
/-- Transfer any fixed finite formula, with fixed literal class-value
parameters, into the ACTUAL relative L(U,r), rather than merely
some abstract elementary quotient. In particular the formula may
assert a whole true ordinal ranking of a finite BAD-tree construction. -/
theorem zhu_class_relative_truth {e:FullMap M E}
    {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS)(fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T)
    {n:Nat} (φ:Formula 1 n)(cl:φ.FreeClosed)
    (fs:Fin n→M.Domain)(ss:Fin n→E.Domain)
    (vals:∀i,ZhuClassValue Z e R S o H (fs i) (ss i)):
    Seed (M:=E) U r T∧
    (GroundLarge (fun p=>E.mem (e.map p) H) (VpLocalTruth φ tsec fs)↔
      ∃u:Fin n→(relativeModel ZE T).Domain,(∀i,(u i).val=ss i)∧
        Formula.satisfies (⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l ZE)⟩⟩:
          Env (relativeModel ZE T) n) φ):=by
  obtain ⟨seed,id⟩:=zhu_class_identify Z ZE base frm all fc fic cv xv tv
  let N:=zhuClassModel Z ZE base
  let L:=relativeModel ZE T
  let j:=zhuClassRelativeMap Z ZE base id
  let s:Fin n→N.Domain:=fun i=>⟨ss i,fs i,vals i⟩
  let t:N.Domain:=⟨T,tsec,tv⟩
  let env:Env N n:=⟨s,fun _=>t⟩
  have hv:∀i,ZhuClassValue Z e R S o H (fs i) (s i).val:=vals
  have los:=zhu_class_full_los Z ZE base frm φ cl fs s hv (fun _=>t)
  have eq:=vp_surj_full_truth j (zhuClassRelativeMap_onto Z ZE base id) φ env
  let E₀:Env L n:=⟨fun i=>j.map (s i),fun _=>⟨T,la_seed_l T (ZF.models_kpi_l ZE)⟩⟩
  have truth:Formula.satisfies (image_env_l j.map env) φ↔Formula.satisfies E₀ φ:=
    Formula.closed_env_l φ cl rfl
  refine ⟨seed,los.trans (eq.trans (truth.trans ?_))⟩
  constructor
  · intro yes
    exact ⟨fun i=>j.map (s i),fun _=>rfl,yes⟩
  · rintro ⟨u,ur,yes⟩
    have align:(⟨u,fun _=>⟨T,la_seed_l T (ZF.models_kpi_l ZE)⟩⟩:Env L n).bound=E₀.bound:=
      funext fun i=>Subtype.ext (ur i)
    exact (Formula.closed_env_l φ cl align).mp yes

#print axioms zhuClassRelativeMap_onto
#print axioms zhu_class_relative_truth
end UltimateL.RouteCol
