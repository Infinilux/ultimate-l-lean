import UBStrongCodeQuotientSystem
import UBStrongCodeCutoffRange
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

/- Co-final reals yield a truly measure-one saturation of their
actual relative constructibility degrees. -/
include Z in
theorem vp_positive_degrees_large {R S D U G : M.Domain}
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (ultra : Maximal_d (ℳ:=M) D U)
    (sub : M.MemberSubset G R) (positive : RelPositive R S G) :
    ∃ B,M.mem B U ∧ ∀ d,M.mem d B ↔ ∃ x,M.mem x G ∧ RelDegree R S x d := by
  obtainₛ B,bl := ⟪d ∈ D | ∃ x ∈ G,RelDegree(R,S,x,d)⟫
  have br d : M.mem d B ↔ ∃ x,M.mem x G ∧ RelDegree R S x d :=
    (bl d).trans ⟨And.right,fun ⟨x,xg,degree⟩=>⟨(space d).mpr ⟨x,sub x xg,degree⟩,x,xg,degree⟩⟩
  obtainₛ E,el := ⟪d ∈ D | d ∉ B⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  rcases maximal_decides_d K pow ultra (fun d db=>((bl d).mp db).1) el with bu|eu
  · exact ⟨B,bu,br⟩
  obtain ⟨_,c,cr,cone⟩ := (law E).mp eu
  obtain ⟨x,xr,xg,cx⟩ := positive c cr
  obtain ⟨d,degree⟩ := relative_degree Z R S x
  exact (((el d).mp (cone x xr d cx degree)).2 ((br d).mpr ⟨x,xg,degree⟩)).elim

/- Every fixed real belongs to the real domain of a measure-one
set of the factors. -/
include Z in
theorem vp_degree_contains_real_large {R S D U y : M.Domain}
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U) (yr : M.mem y R) :
    ∃ B,M.mem B U ∧ ∀ d,M.mem d B ↔ M.mem d D ∧ M.mem y d := by
  obtainₛ B,bl := ⟪d ∈ D | y ∈ d⟫
  refine ⟨B,(law B).mpr ⟨fun d db=>((bl d).mp db).1,y,yr,?_⟩,bl⟩
  intro x xr d yx degree
  exact (bl d).mpr ⟨(space d).mpr ⟨x,xr,degree⟩,(degree y).mpr ⟨yr,yx⟩⟩

/-- The precise cutoff quotient source, with the actual union
certificate and a *measure-one* set of genuinely countable cuts. -/
theorem vp_actual_cutoff_source {w R θ o S P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) :
    ∃ D U B F V X Q L δ Good,
      RelDegreeSpace R S D ∧ RelMartin R S D U ∧ VpCutGraph Z S D B F ∧
      M.IsUnionOf V B ∧ RelSectionSet D F V X ∧ RelQuotient U X Q ∧
      M.IsSetCodedWellOrder J L Q ∧ M.IsWellOrderType J L Q δ ∧ M.mem δ θ ∧
      M.mem Good U ∧ (∀ d a,M.mem d Good → Rd_entry_d d a F →
        ∃ e,M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a) := by
  obtain ⟨G,sub,pos,col⟩ := strong_columns_positive Z real ad dc empty sord pord no
  obtain ⟨D,space⟩ := relative_degree_space Z R S
  obtain ⟨U,law⟩ := relative_martin_exists Z R S D
  obtain ⟨F,B,cut⟩ := vp_relative_cut_graph Z (S:=S) (D:=D)
  have loc x (xG : M.mem x G) := vp_relative_cut_enumerable Z real (sub x xG) space cut
    (fun d degree=>strong_column_degree_factor Z real (sub x xG) degree (col x xG))
  obtain ⟨V,X,Q,L,δ,range,secs,quo,orderLaw,well,otp,δθ⟩ := relative_ordinal_ultraproduct_bound_range Z
    real ad dc theta space law pord cut.1
    (fun d a da=>(vp_relative_cut_ordinal Z cut da).1)
    (fun d a da=>(vp_relative_cut_ordinal Z cut da).2)
    sub pos loc
  have ultra := relative_martin_maximal Z real ad space law
  obtain ⟨Good,gu,lawG⟩ := vp_positive_degrees_large Z space law ultra sub pos
  refine ⟨D,U,B,F,V,X,Q,L,δ,Good,space,law,cut,range,secs,quo,well,otp,δθ,gu,fun d a dg da=>?_⟩
  obtain ⟨x,xG,degree⟩ := (lawG d).mp dg
  obtain ⟨e,er⟩ := loc x xG
  obtain ⟨le,d',a',deg',da',ef,eo⟩ := er
  have eqd := (relative_degree_eq Z (sub x xG) (sub x xG) degree deg').mpr
    ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
  subst d'
  have eq := cut.1.1.2 d a' a da' da
  subst a'
  exact ⟨e,ef,eo⟩

#print axioms vp_actual_cutoff_source
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
