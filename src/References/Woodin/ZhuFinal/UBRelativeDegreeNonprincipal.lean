import UBRelativeDegreeMeasure
import UltimateL_WoodinRemarkGame
import YesMetaZFC.SetTheory.InnerModel.HOD.Schemas
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- For an ordinal-set parameter S and a real x, every object in the
actual L(S,x) is ordinal definable from a single ordered-pair parameter.
This uses no AC in the ambient AD model. -/
theorem relative_degree_in_parameter_hod {w R S x T : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (seed : Seed (M:=M) S x T) :
    ∃ p,∀ y,La_d T y → Ob_d p y := by
  obtain ⟨p,pair⟩ := J.total S x
  let ρ : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  let φ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) (.bound 1) .newest)⟩
  let ψ : UnarySchema 1 := ⟨closedₛ .existsE (kpair0_m (.bound 2) .newest (.bound 1))⟩
  have sOD : Ob_d p S := by
    apply ob_closed_l Z p φ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : φ.denote ρ y ↔ ∃ a,KPair_d M p y a := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨a,h⟩ => (J.injective h pair).1,
      fun eq => ⟨x,eq.symm ▸ pair⟩⟩
  have xOD : Ob_d p x := by
    apply ob_closed_l Z p ψ ρ (fun _ => ob_parameter_l Z p)
    intro y
    have read : ψ.denote ρ y ↔ ∃ a,KPair_d M p a y := by
      simp only [ψ,schema_eval,Formula.satisfies_exists_iff,kpair0_sat_l Z.1]; rfl
    exact read.trans ⟨fun ⟨a,h⟩ => (J.injective h pair).2,
      fun eq => ⟨S,eq.symm ▸ pair⟩⟩
  have so : Hb_d p S := ha_of_members_l Z (oa_bracket_l.mpr sOD)
    (fun a as => ha_ordinal_l Z false p (ord a as))
  have xo : Hb_d p x := by
    apply ha_of_members_l Z (oa_bracket_l.mpr xOD)
    intro a ax
    obtain ⟨i,iw,j,jw,code⟩ := (fn0_of_function_l K ((real.2 x).mp xr)).1 a ax
    exact ha_kpair_l Z (ha_ordinal_l Z false p ((real.1.isOrdinal K).mem iw))
      (ha_ordinal_l Z false p ((real.1.isOrdinal K).mem jw)) code
  let H := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  let im : Im_d (M:=M) (N:=H) e.map := ⟨e.inj,e.full,fun α oa => ⟨⟨α,ha_ordinal_l Z false p oa⟩,rfl⟩⟩
  let S' : H.Domain := ⟨S,so⟩
  let x' : H.Domain := ⟨x,xo⟩
  obtain ⟨U,u⟩ := seed_exists W S' x'
  have eq := seed.unique Z (u.image Z W im)
  refine ⟨p,fun y hy => ?_⟩
  obtain ⟨b,_,eqy⟩ := relative_member (ZF.models_kpi_l Z) (ZF.models_kpi_l W)
    (ZF.models_kpi_l Z) (FullMap.identity M) e (fun α oa => by
      let c : H.Domain := ⟨α,ha_ordinal_l Z false p oa⟩
      exact ⟨c,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a:=c)).mpr oa,rfl⟩)
    eq hy
  have eqb : b.val=y := eqy.symm
  exact eqb ▸ oa_bracket_l.mp (ha_oa_l b.property)

/-- On ordinal-set relative constructibility degrees no degree contains
all reals. We use the existing AD ordinal-definability omission theorem,
not an imported assertion about well orders of L[S,x]. -/
theorem relative_degree_not_top {w R S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (xr : M.mem x R)
    (ord : ∀ a,M.mem a S → M.IsOrdinal a) :
    ∃ y,M.mem y R ∧ ¬ RelLe S y x := by
  obtain ⟨T,t⟩ := seed_exists Z S x
  obtain ⟨p,inside⟩ := relative_degree_in_parameter_hod Z real xr ord t
  obtain ⟨y,yr,missing⟩ := UltimateL.Intro.Remark44.ad_missing Z real ad p
  exact ⟨y,yr,fun le => missing (inside y ((rel_le_seed Z t).mp le))⟩

/-- Full normality is not asserted: this is the actual nonprincipal
countably complete cone ultrafilter for ordinal-set parameters. -/
theorem relative_martin_nonprincipal {w R S D U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (law : RelMartin R S D U) : Ed_nonprincipal_d U := by
  intro d s sing su
  obtain ⟨_,c,cr,cone⟩ := (law s).mp su
  obtain ⟨q,cq⟩ := relative_degree Z R S c
  have qd := (sing q).mp (cone c cr q (rel_le_refl Z S c) cq)
  obtain ⟨y,yr,missing⟩ := relative_degree_not_top Z real ad cr ord
  obtain ⟨p,pr,cp,yp⟩ := rel_le_canonical_pair Z real cr yr (S:=S)
  obtain ⟨z,pz⟩ := relative_degree Z R S p
  have zd := (sing z).mp (cone p pr z cp pz)
  have pc := ((relative_degree_eq Z pr cr pz cq).mp (zd.trans qd.symm)).1
  exact missing (rel_le_trans Z yp pc)

#print axioms relative_degree_in_parameter_hod
#print axioms relative_degree_not_top
#print axioms relative_martin_nonprincipal
end UltimateL.HODSeat.RelativeDegree
