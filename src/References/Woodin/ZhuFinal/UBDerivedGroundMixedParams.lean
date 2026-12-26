import UBDerivedInverseL
import YesMetaZFC.Model.Forcing.Collapse.ProductQueryTop
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- Relative constructible elements of L(S,R*) are OD from the
mixed family R* ∪ {S} and an actual finite sequence of its elements.
The entire R* is never inserted into a bounded prefix. -/
theorem vp_mixed_parameters {w R S B T x:M.Domain}
    (hw:M.IsOmega w) (reals:∀ y,M.mem y R→Fn0_d w w y)
    (ordS:∀ a,M.mem a S→M.IsOrdinal a)
    (mix:∀ y,M.mem y B↔M.mem y R∨y=S)
    (seed:Seed (M:=M) S R T) (alive:La_d T x) :
    ∃ n s p q,M.mem n w∧Fn0_d n B s∧KPair_d M p B s∧
      M.IsOrdinal q∧Ob_eval_d J q p x := by
  have haS : Hp_d B S := by
    apply ha_of_members_l Z (op_member_l Z ((mix S).mpr (.inr rfl)))
    exact fun a aS=>ha_ordinal_l Z true B (ordS a aS)
  have haR' y (yR:M.mem y R) : Hp_d B y := by
    apply ha_of_members_l Z (op_member_l Z ((mix y).mpr (.inl yR)))
    intro p py
    obtain ⟨i,iw,j,jw,ij⟩ := (reals y yR).1 p py
    exact ha_kpair_l Z (ha_ordinal_l Z true B ((hw.isOrdinal K).mem iw))
      (ha_ordinal_l Z true B ((hw.isOrdinal K).mem jw)) ij
  have haR : Hp_d B R := by
    apply ha_of_members_l Z ?_ haR'
    by_cases sR : M.mem S R
    · have eq:B=R := Z.1.eq_of_same_members _ _ fun y=>(mix y).trans
        ⟨fun h=>h.elim id (fun e=>e.symm ▸ sR),Or.inl⟩
      exact eq ▸ oa_parameter_l Z true B
    · let φ:UnarySchema 2 := ⟨closedₛ set[3] ⟪∀ y,y∈⌜(.newest:Term 3)⌝ₛ↔
          y∈⌜(.bound (1:Fin 3))⌝ₛ∧y≠⌜(.bound (2:Fin 3))⌝ₛ⟫⟩
      let ρ:Env M 2 := ⟨fun i=>[B,S].get i,fun _=>B⟩
      refine oa_unique_l Z true B φ ρ (Fin.cases (oa_parameter_l Z true B)
        (Fin.cases (ha_oa_l haS) (fun i=>i.elim0))) ?_
      intro y
      have sat : φ.denote ρ y ↔ ∀ a,M.mem a y↔M.mem a B∧a≠S := by
        simp only [φ,schema_eval,Formula.satisfies_forall_iff,
          Formula.satisfies_iff_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
          Formula.extensionalNe,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]; rfl
      have law a : M.mem a R↔M.mem a B∧a≠S := ⟨fun ar=>⟨(mix a).mpr (.inl ar),fun eq=>sR (eq ▸ ar)⟩,
        fun ⟨aB,ne⟩=>((mix a).mp aB).elim id (fun e=>(ne e).elim)⟩
      exact sat.trans ⟨fun h=>Z.1.eq_of_same_members _ _ fun a=>(h a).trans (law a).symm,
        fun e=>e.symm ▸ law⟩
  obtain ⟨p,pp,tc⟩ := seed
  obtain ⟨q,hq,read⟩ := ha_pair_l Z haS haR
  have eq : q=p := Z.1.eq_of_same_members _ _ fun a=>(read a).trans (pp a).symm
  have defn := ha_oa_l (la_hereditary_l Z (ha_tc_closed_l Z (eq ▸ hq) tc) alive)
  obtain ⟨n,s,p',nw,sf,pp',ob⟩ := (op_statement_l Z hw).mp defn
  obtain ⟨a,ae⟩ := (ob_code_l J Z).mp ob
  exact ⟨n,s,p',a,nw,fn0_of_function_l K sf,pp',ae.elim (fun _ h=>od_eval_ordinal_l J Z h.1),ae⟩

#print axioms vp_mixed_parameters
end UltimateL.HODSeat.RelativeDegree.Vopenka
