import UltimateL_WoodinSteelFixedOrdinalPair
import YesMetaZFC.Model.SetTheory.ProjectReflection

/-! # Forcing the same complement with an internally collected family

All original negative trees here have one common support. Their range
is obtained by separation from a power set, not by taking an external
choice function on the different probes. The generic argument may be
carried out in a countable ground and its first-order conclusion
transferred back to an arbitrary ground, with all small posets still
quantified inside that ground.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Steel_local_family_d / steel_local_family_m (a:8) bound in M
    using Z, Z.1, I satisfies steel_local_family_sat_l :=
  ⟪ KP.ord0_sat_l(a[4]) ∧ (∃ S, groundPair_sat_l(a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,a[7] ,S)) ∧
    (∀ P U, Formula.satisfies_cardinalLess_iff(P,a[0]) → cond_order_sat_l(P,U,P) →
     ∃ S, groundPair_sat_l(a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,a[7] ,S) ∧
      qComplements_sat_l(P,U,a[1] ,a[5] ,a[6] ,a[7] ,S))⟫

set_predicate Steel_uniform_pair_d / steel_uniform_pair_m (a:8) bound in M
    using Z, Z.1, I satisfies steel_uniform_pair_sat_l :=
  ⟪∃ H Y F T S, KP.ord0_sat_l(H) ∧ groundPair_sat_l(a[1] ,a[2] ,a[3] ,H,Y,F,T,S) ∧
    (∀ P U, Formula.satisfies_cardinalLess_iff(P,a[0]) → cond_order_sat_l(P,U,P) →
      qComplements_sat_l(P,U,a[1] ,Y,F,T,S))⟫

private theorem countable_uniform (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (a : Fin 8 → M.Domain) (input : Steel_local_family_d C a) : Steel_uniform_pair_d C a := by
  obtain ⟨ord,S₀,loc⟩ := input
  obtain ⟨S₀,ground⟩ := S₀
  let δ := a 0
  let w := a 1
  let R := a 2
  let A := a 3
  let H := a 4
  let Y := a 5
  let F := a 6
  let T := a 7
  change GroundPair Z w R A H Y F T S₀ at ground
  have real := ground.1
  obtainₛ power, hp := ⟪𝒫(F)⟫
  obtainₛ old, pool := ⟪s ∈ power | GroundPair(w,R,A,H,Y,F,T,s)⟫ using I
  have actual s : M.mem s old ↔ GroundPair Z w R A H Y F T s :=
    (pool s).trans ⟨And.right,fun h => ⟨(hp s).mpr h.2.2.2.2.1.1,h⟩⟩
  have sep s (hs : M.mem s old) x (xp : Tp_projection_d I w w Y F T x) :
      ¬ Tp_projection_d I w w Y F s x := by
    have fx := xp.elim (fun _ h => fn0_of_function_l (ZF.modelsKP Z) h.2.2.1)
    have pair := ((actual s).mp hs).2.2.2.2.2 x fx
    exact fun ns => (pair.2.mp ns) (pair.1.mp xp)
  obtain ⟨H',B,K,V,W,oh,letters,words,tV,tW,stable⟩ := steel_fixed_ordinal_pair C real.1 ord
    ground.2.1 ground.2.1 ground.2.2.1 ground.2.2.1 ground.2.2.2.1
    (fun s hs => ((actual s).mp hs).2.2.2.2.1) sep
  let self : FullMap M M := ⟨id,fun _ _ h => h,fun X y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨z,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨pos,neg,_⟩ := stable Z self
  refine ⟨H',B,K,V,W,oh,⟨real,letters,words,tV,tW,?_⟩,?_⟩
  · intro x fx
    have g := ground.2.2.2.2.2 x fx
    refine ⟨(pos x).trans g.1,(neg x).trans ⟨?_,?_⟩⟩
    · rintro ⟨s,hs,q⟩
      exact (((actual s).mp hs).2.2.2.2.2 x fx).2.mp q
    · intro h
      exact ⟨S₀,(actual _).mpr ground,g.2.mpr h⟩
  · intro P U less O
    obtain ⟨S,gs,small⟩ := loc P U less O
    refine (qComplements_iff P U w B K V W).mpr ?_
    intro b hb _
    let args : Fin 5 → M.Domain := fun i => [w,B,K,V,W].get i
    obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
      (zf_check_l M Z hb (args i)).imp fun _ h => h.1)
    refine ⟨τ,ck,forces_countable C O count complement_m complement_m_freeClosed τ
      (fun i => check_name_l M (check_range_l M Z) hb (ck i)) hb ?_⟩
    intro G g gb ξ val
    let ZE := preserves_zf_l O Z g
    obtain ⟨j,check,full,inj⟩ := check_map_l O Z g gb
    let e : FullMap M (extension_l M Z P U P G) := ⟨j,inj,full⟩
    have cg x := (gval_check_map_l O Z g gb j check x (j x)).mpr rfl
    have oldTruth := checked_truth Z O g complement_m_freeClosed ((qComplements_iff P U w Y F T S).mp small) j cg w
    have before := (complement_sat_l ZE _).mp oldTruth
    have cover : ∀ x, Fn0_d (j w) (j w) x →
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (j w) (j w) (j Y) (j F) (j T) x ∨
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (j w) (j w) (j Y) (j F) (j S) x := by
      intro x fx
      classical
      exact Classical.em _ |>.elim Or.inl (fun no => Or.inr (Classical.byContradiction fun ns => no ((before x fx).mpr ns)))
    have now := (stable ZE e).2.2 ⟨S,(actual S).mpr gs,cover⟩
    have same : ξ.bound = fun i => [j w,j B,j K,j V,j W].get i :=
      funext (Fin.cases (qval_unique_l (val 0) (check _ _ (ck 0)))
        (Fin.cases (qval_unique_l (val 1) (check _ _ (ck 1)))
        (Fin.cases (qval_unique_l (val 2) (check _ _ (ck 2)))
        (Fin.cases (qval_unique_l (val 3) (check _ _ (ck 3)))
        (Fin.cases (qval_unique_l (val 4) (check _ _ (ck 4))) (fun i => i.elim0))))))
    apply (complement_sat_l ZE ξ).mpr
    change Complement ZE ξ.bound
    rw [same]
    intro x fx
    exact ⟨fun px nx => (now x fx).mp nx px, fun notN =>
      Classical.byContradiction fun notP => notN ((now x fx).mpr notP)⟩

/-- No external countability assumption on the given ZFC model. The
choice of the fixed pair is before the universal small-poset test. -/
theorem steel_fixed_pair_for_all_small_forcings (a : Fin 8 → M.Domain)
    (input : Steel_local_family_d C a) : Steel_uniform_pair_d C a := by
  let ρ : Env M 8 := ⟨a,fun _ => a 0⟩
  obtain ⟨N,_,th,η,transfer,f,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  let CN := (th ZFC).mpr C
  have prem := (steel_local_family_sat_l C (ZF.modelsKP Z) ρ).mpr input
  have np := (steel_local_family_sat_l CN (ZF.modelsKP (ZFC.models_zf_l CN)) η).mp
    ((transfer _ steel_local_family_m_freeClosed).mp prem)
  have out := countable_uniform CN ⟨f,onto⟩ η.bound np
  exact (steel_uniform_pair_sat_l C (ZF.modelsKP Z) ρ).mp ((transfer _ steel_uniform_pair_m_freeClosed).mpr
    ((steel_uniform_pair_sat_l CN (ZF.modelsKP (ZFC.models_zf_l CN)) η).mpr out))

#print axioms steel_fixed_pair_for_all_small_forcings
end UltimateL.Intro.WeakCollapse
