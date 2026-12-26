import ColumnZhuFixedWitnessDefinition
import UBDerivedRelativeTruthFull
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

/-- A real parameter tuple may be necessary. In the actual ordinal-seed
model, it is a finite sequence in R ∪ {S}; the real universe is not
silently treated as a bounded-stage parameter. -/
theorem zhu_mixed_least_source {w R S T x f g E:M.Domain}
    (hw:M.IsOmega w) (reals:∀ y,M.mem y R→Fn0_d w w y)
    (ordS:∀ a,M.mem a S→M.IsOrdinal a) (seed:Seed (M:=M) S R T)
    (alive:La_d T E) (hit:ZhuFixedWitness E R x f g) :
    ∃ B n s p q Y,(∀ a,M.mem a B↔M.mem a R∨a=S)∧M.mem n w∧
      Fn0_d n B s∧KPair_d M p B s∧ZhuLeastWitness Z p R x f g q Y := by
  obtain ⟨B,mix⟩ := KP.exists_insert K R S
  obtain ⟨n,s,p,q,nw,sf,pp,_,eval⟩ :=
    vp_mixed_parameters Z hw reals ordS mix seed alive
  obtain ⟨r,Y,h⟩:=zhu_least_witness Z ((ob_code_l J Z).mpr ⟨q,eval⟩) hit
  exact ⟨B,n,s,p,r,Y,mix,nw,sf,pp,h⟩

/-- This is actual first-order transport between identified models, not
a claim of elementarity for an arbitrary same-real inclusion. -/
theorem zhu_witness_bit_full {N:Structure.{0}} (W:N.Models ZF)
    (j:FullMap M N) (onto:Function.Surjective j.map)
    (p R x f g u:M.Domain) :
    ZhuWitnessBit Z p R x f g u↔
      ZhuWitnessBit W (j.map p) (j.map R) (j.map x) (j.map f) (j.map g) (j.map u) :=by
  let ρ:Env M 6:=⟨fun i=>[p,R,x,f,g,u].get i,fun _=>R⟩
  let φ:Formula 1 6:=zhuWitnessBit_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have read : Formula.satisfies ρ φ ↔ ZhuWitnessBit Z p R x f g u := by
    simp only [φ,zhuWitnessBit_sat_l Z]
    rfl
  have read' : Formula.satisfies (image_env_l j.map ρ) φ ↔
      ZhuWitnessBit W (j.map p) (j.map R) (j.map x) (j.map f) (j.map g) (j.map u) := by
    simp only [φ,zhuWitnessBit_sat_l W]
    rfl
  exact read.symm.trans ((vp_surj_full_truth j onto φ ρ).trans read')

#print axioms zhu_mixed_least_source
#print axioms zhu_witness_bit_full
end UltimateL.RouteCol
