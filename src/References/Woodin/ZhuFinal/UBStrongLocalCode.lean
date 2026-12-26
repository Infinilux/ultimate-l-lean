import UBStrongCodeSuslin
import PrincipalActualADPlus
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.HODSeat.UBScaleSource UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

/-- Use exactly the two reader formulas from the local infinity-Borel
certificate. No new ordinal code or parameter is introduced. -/
theorem vp_actual_local_code {R A : M.Domain}
    (inf : LocalInfinityClause Z R) (sub : M.MemberSubset A R) :
    ∃ S, (∀ a,M.mem a S → M.IsOrdinal a) ∧
      ∃ φ : Formula 1 2,φ.FreeClosed ∧
        ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
          (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)) := by
  obtain ⟨τ,S,oτ,ss,read⟩ := inf A sub
  refine ⟨S,fun a ha=>oτ.mem (ss a ha),?_⟩
  rcases read with root|rank
  · let φ := packedRootRead_m (.bound 0 : Term 2) (.bound 1)
    have closed : φ.FreeClosed := packedRootRead_m_freeClosed _ _ rfl rfl
    refine ⟨φ,closed,fun y yr=>?_⟩
    obtain ⟨T,seed⟩ := seed_exists Z S y
    let ρ : Env M 2 := ⟨fun i=>[S,y].get i,fun _=>S⟩
    let W := la_model_zf_l T Z seed.transitive
    let η : Env (relativeModel Z T) 2 := ⟨fun i=>Fin.cases
      ⟨S,seed.contains_left Z⟩ (fun _=>⟨y,seed.contains_right Z⟩) i,
      fun _=>⟨S,seed.contains_left Z⟩⟩
    have h : Formula.satisfies η φ ↔ LocalRootRead Z seed :=
      packedRootRead_sat_l W η (.bound 0) (.bound 1)
    exact (root y yr T seed).trans (h.symm.trans (vpPay_read Z φ closed ρ seed).symm)
  · let φ := packedRankRead_m (.bound 0 : Term 2) (.bound 1)
    have closed : φ.FreeClosed := packedRankRead_m_freeClosed _ _ rfl rfl
    refine ⟨φ,closed,fun y yr=>?_⟩
    obtain ⟨T,seed⟩ := seed_exists Z S y
    let ρ : Env M 2 := ⟨fun i=>[S,y].get i,fun _=>S⟩
    let W := la_model_zf_l T Z seed.transitive
    let η : Env (relativeModel Z T) 2 := ⟨fun i=>Fin.cases
      ⟨S,seed.contains_left Z⟩ (fun _=>⟨y,seed.contains_right Z⟩) i,
      fun _=>⟨S,seed.contains_left Z⟩⟩
    have h : Formula.satisfies η φ ↔ LocalRankRead Z seed :=
      packedRankRead_sat_l W η (.bound 0) (.bound 1)
    exact (rank y yr T seed).trans (h.symm.trans (vpPay_read Z φ closed ρ seed).symm)

/-- Exact maximal-code residual for any actual real subset failing SCS
in a principal AD+ model. The conclusion is one concrete ordinal set
S and simultaneous comparison with all actual ordinal subsets P. -/
theorem vp_non_scs_has_maximal_code {R A : M.Domain}
    (adplus : PrincipalADPlus Z R) (sub : M.MemberSubset A R)
    (miss : ∀ w, Baire_d J w R → ¬ GhTwoSuslin Z w R A) :
    ∃ o S,(∀ a,¬ M.mem a o) ∧ (∀ a,M.mem a S → M.IsOrdinal a) ∧
      (∃ φ : Formula 1 2,φ.FreeClosed ∧
        ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
          (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) ∧
      ∀ P,(∀ a,M.mem a P → M.IsOrdinal a) →
        ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x := by
  obtain ⟨w,θ,real,th,ad,dc,inf,det⟩ := adplus
  obtain ⟨S,so,φ,cl,pay⟩ := vp_actual_local_code Z inf sub
  obtain ⟨o,eo⟩ := KP.exists_empty K
  refine ⟨o,S,eo,so,⟨φ,cl,pay⟩,fun P po=>?_⟩
  apply Classical.byContradiction
  intro no
  exact miss w real (vp_nonmaximal_code_scs Z real ad dc th det eo so po no sub φ cl pay)

#print axioms vp_actual_local_code
#print axioms vp_non_scs_has_maximal_code
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
