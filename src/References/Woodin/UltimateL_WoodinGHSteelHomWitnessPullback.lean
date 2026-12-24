import UltimateL_SteelOldSupport
import UltimateL_TdRejectionSupport
import UltimateL_WoodinDerivedHCWitnessExistence
import UltimateL_WoodinGHSteelStationaryProjection
import YesMetaZFC.SetTheory.Card.PowerBound

/-! The countable-tower step of Steel 5.1 for the native cofinal
measure-representation pointclass. A source witness is recovered
before reflecting its HC statement, not assumed to be in the
image of the ground predicate. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C ord gen)
local_alias "N" => ft_structure_l Z ord gen
local_alias "E" => extension_l M Z P U P G
local_alias "CN" => ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) ord gen
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l Z car ord
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

set_predicate SteelOmegaCofinal / steelOmegaCofinal_m (w L f) in M :=
  ⟪fn0_sat_l(w,L,f) ∧ ∀ α ∈ L, ∃ n ∈ w, ∃ β ∈ L, rd_entry0_sat_l(n,β,f) ∧ α ⊆ β⟫

set_predicate SteelMeasuredBelow / steelMeasuredBelow_m (w R L A) in M :=
  ⟪A ⊆ R ∧ ∀ κ ∈ L, RepFormula(w,R,A,κ)⟫

/-- The ground family is an actual set. Its definition uses the
repository's internal rejection-by-descent measure representation. -/
set_predicate SteelMeasuredClass / steelMeasuredClass_m (w R L Γ) in M :=
  ⟪∀ A, A ∈ Γ ↔ SteelMeasuredBelow(w,R,L,A)⟫

include C in
theorem steel_measured_class_exists (w R L : M.Domain) :
    ∃ Γ, SteelMeasuredClass (M:=M) w R L Γ := by
  obtainₛ S,pow := ⟪𝒫(R)⟫
  obtainₛ Γ,rd := ⟪A ∈ S | SteelMeasuredBelow(w,R,L,A)⟫
  exact ⟨Γ,fun A => (rd A).trans (and_iff_right_of_imp fun h => (pow A).mpr h.1)⟩

include C hw wd rank car in
private theorem tower_budget {L : M.Domain} (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L) :
    ∃ Pset μ, M.IsPowerSetOf Pset P ∧ M.mem μ L ∧
      M.CardinalLessOrEqual I P μ ∧ M.CardinalLessOrEqual I Pset μ ∧
      ∀ p, M.mem p P → M.CardinalLessOrEqual I p μ := by
  obtain ⟨w',_,h',wd',reg,strong,_,_⟩ := wd
  have wδ := (h'.eq_l Z.1 hw) ▸ wd'
  obtain ⟨F,fe⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ B,bb := ⟪invₛ(F)⟫ via fe
  have pV : M.MemberSubset P V := fun p hp => ((car p).mp hp).1.1
  obtain ⟨m,mp⟩ := ZF.exists_inclusionInjection Z I pV
  have pδ := ZF.exists_compositionInjection Z I mp bb.1
  obtain ⟨Pset,pow⟩ := ZF.exists_powerSet Z P
  obtain ⟨ν,nL,Lν⟩ := ZF.strong_power_bound_l I Z sl dL pδ pow
  obtain ⟨μ,mL,dμ,nμ⟩ : ∃ μ, M.mem μ L ∧ M.MemberSubset δ μ ∧ M.MemberSubset ν μ := by
    rcases KP.ordinal_trichotomy_l K (sl.1.1.mem dL) (sl.1.1.mem nL) with rfl | lt | gt
    · exact ⟨δ,dL,fun _ h => h,fun _ h => h⟩
    · exact ⟨ν,nL,(sl.1.1.mem nL).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨δ,dL,fun _ h => h,(sl.1.1.mem dL).transitive.memberSubset gt⟩
  obtain ⟨c,ci⟩ := ZF.exists_inclusionInjection Z I dμ
  obtain ⟨d,di⟩ := ZF.exists_inclusionInjection Z I nμ
  obtain ⟨k,ki⟩ := pδ
  obtain ⟨l,li⟩ := Lν
  refine ⟨Pset,μ,pow,mL,ZF.exists_compositionInjection Z I ki ci,ZF.exists_compositionInjection Z I li di,?_⟩
  intro p hp
  obtain ⟨V₀,inc⟩ := ZF.exists_inclusionInjection Z I ((v_transitive_l I rank).memberSubset (pV p hp))
  obtain ⟨f,fi⟩ := ZF.exists_compositionInjection Z I inc bb.1
  exact ZF.exists_compositionInjection Z I fi ci

include C ord gen hw wd rank car a in
/-- Produce the old-support source used by the actual tower transport
at a bound below the chosen strong limit. No representation above
that limit is needed for the forcing-condition and Boolean budgets. -/
theorem steel_bounded_sources_from_measured {R L : M.Domain} {B : E.Domain}
    (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L)
    (rep : ∀ κ, M.mem κ L → Represents (M:=E) (e w) (i (j R)) B (e κ)) :
    ∀ κ, M.mem κ L → Source C ord gen a w R κ B := by
  obtain ⟨Pset,μ,pow,mL,pμ,Lμ,rows⟩ := tower_budget C hw wd rank car sl dL
  intro κ kL
  obtain ⟨τ,tL,kτ,mτ⟩ : ∃ τ, M.mem τ L ∧ M.MemberSubset κ τ ∧ M.MemberSubset μ τ := by
    rcases KP.ordinal_trichotomy_l K (sl.1.1.mem kL) (sl.1.1.mem mL) with rfl | lt | gt
    · exact ⟨κ,kL,fun _ h => h,fun _ h => h⟩
    · exact ⟨μ,mL,(sl.1.1.mem mL).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨κ,kL,fun _ h => h,(sl.1.1.mem kL).transitive.memberSubset gt⟩
  obtain ⟨X,p,Q,S,F,fp,labels,ff,good,proj,test⟩ :=
    (normalized_iff_represents C ord gen hw rank car a (R:=R) (T:=τ)).mpr (rep τ tL)
  refine ⟨X,p,Q,S,F,Pset,fp,labels,pow,ff,fun n ν nν => ?_,proj,test⟩
  obtain ⟨ultra,complete⟩ := good n ν nν
  have cμ := complete.restrict ZE (mapped_sub a.e mτ) ultra.1.2.1
  have down {Y : M.Domain} (bounded : M.CardinalLessOrEqual I Y μ) : CompleteOn (M:=E) (e Y) ν := by
    obtain ⟨h,inj⟩ := bounded
    exact CompleteOn.of_index_injection ZE ultra.1.2.1 cμ
      (image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e a.e.inj a.e.full inj)
  exact ⟨ultra,complete.restrict ZE (mapped_sub a.e kτ) ultra.1.2.1,
    down Lμ,down pμ,fun q gq => down (rows q (gen.proper q gq).1)⟩

include C ord gen hw wd rank car a in
private theorem steel_ordinal_image_cofinal {L f : M.Domain}
    (cof : SteelOmegaCofinal (M:=M) w L f) :
    ∀ κ, N.mem κ (j L) → ∃ T, M.mem T L ∧ N.MemberSubset κ (j T) := by
  let r : Env M 3 := ⟨fun k => [w,L,f].get k,fun _ => w⟩
  let η := image_env_l j r
  have el : UltimateL.Sealing.Elementary j := countable_elementary C ord gen hw rank car a
  have upper : SteelOmegaCofinal (M:=N) (j w) (j L) (j f) :=
    (steelOmegaCofinal_sat_l ZN.1 η (.bound 0) (.bound 1) (.bound 2)).mp
      ((el _ (steelOmegaCofinal_m_freeClosed _ _ _ rfl rfl rfl) r).mp
        ((steelOmegaCofinal_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr cof))
  intro κ kL
  obtain ⟨n,nw,t,tL,nt,kT⟩ := upper.2 κ kL
  obtain ⟨m,rfl⟩ := index_cover C ord gen hw wd rank car a n nw
  obtain ⟨T,TL,mT⟩ := cof.1.2.1 m.val m.property
  have jmT := lift_edge Z ZN j el mT
  have eq := (fn0_function_l (ZF.modelsKP ZN) upper.1).1.2 _ _ _ nt jmT
  exact ⟨T,TL,eq ▸ kT⟩

include C ord gen hw wd rank car a in
/-- The analogue of the membership part of 4.6 for the actual
cofinal measure-representation class. Lift each actual representation
below the checked bounds and use the same recovered real set. -/
theorem steel_ct_measured_witness_mem {R L F Γ : M.Domain} {B : E.Domain}
    (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L)
    (cof : SteelOmegaCofinal (M:=M) w L F)
    (family : SteelMeasuredClass (M:=M) w R L Γ)
    (br : E.MemberSubset B (i (j R)))
    (rep : ∀ κ, M.mem κ L → Represents (M:=E) (e w) (i (j R)) B (e κ)) :
    ∃ B₀, i B₀ = B ∧ N.mem B₀ (j Γ) := by
  have src := steel_bounded_sources_from_measured C ord gen hw wd rank car a sl dL rep
  obtain ⟨B₀,eq,sub,_⟩ := recover_system C ord gen hw wd rank car a br (src δ dL)
  have every κ (kL : N.mem κ (j L)) : Represents (M:=N) (j w) (j R) B₀ κ := by
    obtain ⟨T,tL,bound⟩ := steel_ordinal_image_cofinal C ord gen hw wd rank car a cof κ kL
    obtain ⟨B₁,eq',_,rep'⟩ := recover_system C ord gen hw wd rank car a br (src T tL)
    have eq₀ : B₁ = B₀ := a.i.inj (eq'.trans eq.symm)
    exact eq₀ ▸ rep'.restrict ZN bound
  let r : Env M 4 := ⟨fun k => [w,R,L,Γ].get k,fun _ => w⟩
  let η := image_env_l j r
  have el : UltimateL.Sealing.Elementary j := countable_elementary C ord gen hw rank car a
  have up : SteelMeasuredClass (M:=N) (j w) (j R) (j L) (j Γ) :=
    (steelMeasuredClass_sat_l ZN.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((el _ (steelMeasuredClass_m_freeClosed _ _ _ _ rfl rfl rfl rfl) r).mp
        ((steelMeasuredClass_sat_l Z.1 r (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr family))
  exact ⟨B₀,eq,(up B₀).mpr ⟨sub,every⟩⟩


private def witnessSlots {n : Nat} (k : Fin n) : Term (n+3) :=
  .bound k.succ.succ.succ

private noncomputable def witness_m {n : Nat} (φ : HcTwoFormula n) : Formula 1 (n+3) :=
  .existsE (.conj (.mem .newest (.bound 1))
    (φ.native (fun k => (witnessSlots k).weaken) (.bound 2) (.bound 3) .newest))

private theorem witness_closed {n} (φ : HcTwoFormula n) : (witness_m φ).FreeClosed :=
  ⟨⟨rfl,rfl⟩,φ.native_closed _ _ _ _ (fun _ => rfl) rfl rfl rfl⟩

private theorem witness_truth {X : Structure.{u}} (ZX : X.Models ZF)
    {n} (φ : HcTwoFormula n) (ρ : Env X (n+3)) :
    Formula.satisfies ρ (witness_m φ) ↔
      ∃ B, X.mem B (ρ.bound 0) ∧ φ.truth (Kh_counted_d (ρ.bound 1))
        (ρ.bound 2) B (fun k => (witnessSlots k).eval ρ) := by
  simp only [witness_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine exists_congr fun B => and_congr (Formula.satisfies_mem_iff (ρ.push B) .newest (.bound 1)) ?_
  have ww : (Term.bound 2 : Term (n+3+1)).eval (ρ.push B) = ρ.bound 1 := rfl
  have aa : (Term.bound 3 : Term (n+3+1)).eval (ρ.push B) = ρ.bound 2 := rfl
  simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest,ww,aa]
    using φ.native_truth ZX.1 (ρ.push B) (fun k => (witnessSlots k).weaken) (.bound 2) (.bound 3) .newest

include C in
/-- Łoś for the actual HC sentence whose witness ranges over one
native set of real predicates, with all literal parameters retained. -/
theorem steel_hom_hc_witness_lower {X : Structure.{u}} (ZX : X.Models ZF)
    (j₀ : M.Domain → X.Domain) (el : UltimateL.Sealing.Elementary j₀)
    {Γ A : M.Domain} {n} (φ : HcTwoFormula n) (v : Fin n → M.Domain)
    (hit : ∃ B, X.mem B (j₀ Γ) ∧ φ.truth (Kh_counted_d (j₀ w)) (j₀ A) B (j₀ ∘ v)) :
    ∃ B, M.mem B Γ ∧ φ.truth (Kh_counted_d w) A B v := by
  let ρ : Env M (n+3) :=
    ⟨Fin.cases Γ (Fin.cases w (Fin.cases A v)), fun _ => w⟩
  let η := image_env_l j₀ ρ
  have rv : (fun k => (witnessSlots k).eval ρ) = v := by
    funext k
    change Fin.cases Γ (Fin.cases w (Fin.cases A v)) k.succ.succ.succ = v k
    simp only [Fin.cases_succ]
  have ev : (fun k => (witnessSlots k).eval η) = j₀ ∘ v := by
    funext k
    change j₀ ((witnessSlots k).eval ρ) = j₀ (v k)
    exact congrArg j₀ (congrFun rv k)
  have upper : Formula.satisfies η (witness_m φ) :=
    (witness_truth ZX φ η).mpr (by rw [ev]; exact hit)
  have lo := (el _ (witness_closed φ) ρ).mpr upper
  have result := (witness_truth Z φ ρ).mp lo
  rw [rv] at result
  exact result

include C ord gen hw wd rank car a in
/-- The reverse half of Steel 5.1 at the actual stationary extension,
for the native measured class at an internally countably cofinal
strong limit. The candidate's membership and HC truth are both
recovered, rather than imposed as elementary comparison assumptions. -/
theorem steel_ct_measured_hc_witness_of_outer {R L F Γ A : M.Domain}
    {Astar Bstar : E.Domain} (ba : Baire_d I w R)
    (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L)
    (cof : SteelOmegaCofinal (M:=M) w L F)
    (family : SteelMeasuredClass (M:=M) w R L Γ)
    (aRead : i (j A) = Astar)
    (br : E.MemberSubset Bstar (i (j R)))
    (rep : ∀ κ, M.mem κ L → Represents (M:=E) (e w) (i (j R)) Bstar (e κ))
    {n} (φ : HcTwoFormula n) (v : Fin n → M.Domain)
    (hit : φ.truth (Kh_counted_d (i (j w))) Astar Bstar (i ∘ j ∘ v)) :
    ∃ B, M.mem B Γ ∧ φ.truth (Kh_counted_d w) A B v := by
  obtain ⟨B₀,bRead,hB⟩ := steel_ct_measured_witness_mem C ord gen hw wd rank car a sl dL cof family br rep
  have el : UltimateL.Sealing.Elementary j := countable_elementary C ord gen hw rank car a
  let r : Env M 2 := ⟨fun k => [w,R].get k,fun _ => w⟩
  let η := image_env_l j r
  have inner : Baire_d IN (j w) (j R) :=
    (baire_sat_l IN ZN.1 η (.bound 0) (.bound 1)).mp
      ((el _ (baire_m_freeClosed _ _ rfl rfl) r).mp
        ((baire_sat_l I Z.1 r (.bound 0) (.bound 1)).mpr ba))
  have outer := countable_reals C ord gen hw wd rank car a ba
  have d := ZFC.dc_l IN CN inner.1
  have ih : φ.truth (Kh_counted_d (j w)) (j A) B₀ (j ∘ v) :=
    (hc_two_truth_of_full_real_set a.i ZN ZE inner outer d φ (j ∘ v) (A:=j A) (B:=B₀)).mpr
      (by rwa [aRead,bRead])
  exact steel_hom_hc_witness_lower C ZN j el φ v ⟨B₀,hB,ih⟩


include C ord gen hw wd rank car a in
/-- The literal checked parameter tree and the recovered measure
witness can be used together. For the first predicate no preservation
of projection or membership for new reals is assumed. -/
theorem steel_ct_measured_hc_witness_of_named_pair {R L F Γ A κ Q S T H : M.Domain}
    {Astar Bstar : E.Domain}
    (pair : GroundPair Z w R A κ Q H T S) (aSub : M.MemberSubset A R)
    (cover : Cr_force_cover_d (M:=M) P U w Q H T S)
    (read : ∀ z, E.mem z Astar ↔ Tp_projection_d IE (e w) (e w) (e Q) (e H) (e T) z)
    (sl : M.IsStrongLimitCardinal I L) (dL : M.mem δ L)
    (cof : SteelOmegaCofinal (M:=M) w L F)
    (family : SteelMeasuredClass (M:=M) w R L Γ)
    (br : E.MemberSubset Bstar (i (j R)))
    (rep : ∀ η, M.mem η L → Represents (M:=E) (e w) (i (j R)) Bstar (e η))
    {n} (φ : HcTwoFormula n) (v : Fin n → M.Domain)
    (hit : φ.truth (Kh_counted_d (i (j w))) Astar Bstar (i ∘ j ∘ v)) :
    ∃ B, M.mem B Γ ∧ φ.truth (Kh_counted_d w) A B v := by
  have reals := countable_reals C ord gen hw wd rank car a pair.1
  have same := (copy_omega C ord gen hw wd rank car a).1
  have brA : N.MemberSubset (j A) (j R) := by
    have el : UltimateL.Sealing.Elementary j := countable_elementary C ord gen hw rank car a
    let r : Env M 2 := ⟨fun k => [A,R].get k,fun _ => w⟩
    exact (Formula.satisfies_subset_iff (image_env_l j r) (.bound 0) (.bound 1)).mp
      ((el _ (by decide) r).mp ((Formula.satisfies_subset_iff r (.bound 0) (.bound 1)).mpr aSub))
  have aRead : i (j A) = Astar := by
    apply ZE.1.eq_of_same_members
    intro z
    constructor
    · intro hz
      have hR := mapped_sub a.i brA z hz
      have f : Fn0_d (e w) (e w) z := same ▸ fn0_of_function_l (ZF.modelsKP ZE) ((reals.2 z).mp hR)
      exact (read z).mpr ((gh_steel_ct_pair_parameter_read C ord gen hw wd rank car a pair cover z f).1.mpr hz)
    · intro hz
      have pj := (read z).mp hz
      obtain ⟨_,_,_,left⟩ := pj
      exact (gh_steel_ct_pair_parameter_read C ord gen hw wd rank car a pair cover z
        (fn0_of_function_l (ZF.modelsKP ZE) left.1)).1.mp ((read z).mp hz)
  exact steel_ct_measured_hc_witness_of_outer C ord gen hw wd rank car a pair.1 sl dL cof family aRead br rep φ v hit

#print axioms steel_measured_class_exists
#print axioms steel_bounded_sources_from_measured
#print axioms steel_ct_measured_witness_mem
#print axioms steel_ct_measured_hc_witness_of_outer
#print axioms steel_ct_measured_hc_witness_of_named_pair
end UltimateL.Sealing.Measure
