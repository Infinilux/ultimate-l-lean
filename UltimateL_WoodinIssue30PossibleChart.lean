import UltimateL_WoodinIssue30ChartCompare
import UltimateL_WoodinIssue30ChooseCondition

/-!
# Issue 30: one possible chart suffices

The hypothesis does not force the chart, the marked position, or
a successful-position test. It says that a fixed condition cannot
force the absence of a chart for the checked set D with initial
comparisons and correct bits on every computation yielding an old
real. The old addresses are obtained separately by density.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

open Relative

variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ

set_predicate Issue30Dense / issue30Dense_m (w L R P) in M using Z :=
  ⟪∀ y ∈ R, ∀ p ∈ P, ∃ q e, q ∈ P ∧ q ⊆ p ∧ Issue30Uniform[τ] (w,L,q,e,y)⟫

set_predicate Issue30Try / issue30Try_m (S H R D) in M using Z, I, Z.1 :=
  ⟪∃ w L h, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Path(w,L,H,h) ∧ Issue30Comparable(S,w,h) ∧ Issue30ChartHit[τ] (w,L,S,h,R,D)⟫

noncomputable def issue30TrySchema : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Try_m ψ (.bound 1) .newest (.bound 2) (.bound 3))
    (issue30Try_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl)⟩

set_predicate Issue30Can / issue30Can_m (P V p S R D) in M using (Extensional M) :=
  ⟪∃ ν s r d, name_sat_l(P,ν) ∧
    (∀ v q, entry_sat_l(v,q,ν) ↔ q ∈ P ∧ check_sat_l(p,q,v)) ∧
    check_sat_l(p,S,s) ∧ check_sat_l(p,R,r) ∧ check_sat_l(p,D,d) ∧
    ¬ force_closed_read_l[⟨.neg (issue30TrySchema ψ).code.erase,
      (issue30TrySchema ψ).code.closed⟩] (rowₛ[ν,s,r,d] ,P,V,P,p,p)⟫

theorem issue30_can_of_filter {P V p S R D : M.Domain}
    (order : Issue30Order σ P V) {G : M.Domain → Prop}
    (gen : Generic_d M P V P G) (gp : G p) :
    let E := extension_l M Z P V P G
    let ZE := preserves_zf_l order.1 Z gen
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
    Issue30Try ZE ψ (k S) H (k R) (k D) → Issue30Can ψ P V p S R D := by
  intro E ZE k kg H read hit
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  obtain ⟨t,ν,names⟩ := issue30_names Z a (gen.proper p gp).1
  refine ⟨ν,t.bound 0,t.bound 1,t.bound 2,names.1,names.2.1,
    names.2.2 0,names.2.2 1,names.2.2 2,fun force => ?_⟩
  have vals := issue30_names_value Z names order.1 gen gp k kg H read
  have denied := (forcing_closed_truth_l Z order.1 gen (.neg (issue30TrySchema ψ).code.erase)
    (issue30TrySchema ψ).code.closed (t.push ν) _ vals).mp ⟨p,gp,?_⟩
  · apply (Formula.satisfies_neg_iff _ _).mp denied
    apply (UnarySchema.denote_iff (issue30TrySchema ψ) _ _).mp
    simp only [issue30TrySchema,schema_eval,issue30Try_sat_l ZE ψ]
    exact hit
  · apply (forces_env_l Z.1 (.neg (issue30TrySchema ψ).code.erase) (issue30TrySchema ψ).code.closed _ _ _ p).mp force
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

set_option maxHeartbeats 1400000 in
theorem issue30_can_countable {P V p S R D : M.Domain}
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (order : Issue30Order σ P V) (hp : M.mem p P) (can : Issue30Can ψ P V p S R D) :
    ∃ (G : M.Domain → Prop) (gen : Generic_d M P V P G) (_ : G p),
      let E := extension_l M Z P V P G
      let ZE := preserves_zf_l order.1 Z gen
      ∃ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) ∧
      ∃ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) ∧
        Issue30Try ZE ψ (k S) H (k R) (k D) := by
  obtain ⟨ν,s,r,d,name,law,cs,cr,cd,possible⟩ := can
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  let t : Env M 3 := ⟨fun i => [s,r,d].get i,fun _ => p⟩
  have canon : Issue30Canonical P p a t ν :=
    ⟨name,law,Fin.cases cs (Fin.cases cr (Fin.cases cd (fun i => i.elim0)))⟩
  obtain ⟨u,onto⟩ := count
  apply Classical.byContradiction
  intro none
  apply possible
  apply (forces_env_l Z.1 (.neg (issue30TrySchema ψ).code.erase)
    (issue30TrySchema ψ).code.closed _ (t.push ν) _ p).mpr
  · apply forces_countable_l order.1 Z u onto (.neg (issue30TrySchema ψ).code.erase) (issue30TrySchema ψ).code.closed _
      (issue30_names_typed Z hp canon) hp (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
    intro G gen gp η hv
    obtain ⟨k,ck,_,_⟩ := check_map_l order.1 Z gen gp
    have kg x := (gval_check_map_l order.1 Z gen gp k ck x (k x)).mpr rfl
    obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z order.1 gen k kg
    have vals := issue30_names_value Z canon order.1 gen gp k kg H read
    apply (Formula.satisfies_neg_iff _ _).mpr
    intro hit
    apply none
    refine ⟨G,gen,gp,k,kg,H,read,?_⟩
    have same := (Formula.closed_env_l _ (issue30TrySchema ψ).code.closed
      (funext fun i => qval_unique_l (hv i) (vals i))).mp hit
    have ok := (UnarySchema.denote_iff (issue30TrySchema ψ) _ _).mpr same
    simp only [issue30TrySchema,schema_eval,issue30Try_sat_l (preserves_zf_l order.1 Z gen) ψ] at ok
    exact ok
  · exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))


set_option maxHeartbeats 1700000 in
theorem issue30_chart_decides_position {w L P V p S R D : M.Domain}
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (sub : M.MemberSubset D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (can : Issue30Can ψ P V p S R D) :
    ∃ q, M.mem q P ∧ Entry_d M q p V ∧
      Issue30ForcesPosition issue30MarkSchema addr P V q S R D := by
  obtain ⟨G,gen,gp,k,kg,H,read,tryHit⟩ := issue30_can_countable Z ψ count order hp can
  let E := extension_l M Z P V P G
  let ZE := preserves_zf_l order.1 Z gen
  obtain ⟨j,jc,kf,ki⟩ := check_map_l order.1 Z gen gp
  have eq : j = k := funext fun d => (gval_check_map_l order.1 Z gen gp j jc _ _).mp (kg d)
  subst j
  have kw := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
  have ks := image_fseq_l Z ZE k ki kf hw kw space
  have inc : E.MemberSubset (k D) (k R) := by
    intro y yd
    obtain ⟨a,ad,rfl⟩ := (kf D y).mp yd
    exact (image_member_l k ki kf).mpr (sub a ad)
  obtain ⟨h,path,only⟩ := issue30_generic_path Z hw space order gen k kg H read
  obtain ⟨v,T,u,hv,fs,pu,comp,hit⟩ := tryHit
  obtain rfl := kw.eq_l ZE.1 hv
  obtain rfl := ZE.1.eq_of_same_members (k L) T (fun t => (ks t).trans (fs t).symm)
  obtain rfl := only u pu
  have total := issue30_old_addresses Z hw space ψ order gen dense k kg H read
  have good := issue30_position_from_chart ZE τ kw ks path only inc total comp hit
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  have sat : (issue30SomePositionSchema issue30MarkSchema addr).denote (image_env_l k a) H := by
    simp only [issue30SomePositionSchema,schema_eval,issue30SomePosition_sat_l ZE]
    exact good
  obtain ⟨q,t,ν,gq,qp,names,force⟩ := issue30_decide Z
    (issue30SomePositionSchema issue30MarkSchema addr) a order.1 count gen gp k kg read sat
  refine ⟨q,(gen.proper q gq).1,qp,ν,t.bound 0,t.bound 1,t.bound 2,names.1,names.2.1,
    names.2.2 0,names.2.2 1,names.2.2 2,?_⟩
  apply (forces_env_l Z.1 _ (issue30SomePositionSchema issue30MarkSchema addr).code.closed
    _ _ _ q).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

#print axioms issue30_can_of_filter
#print axioms issue30_can_countable
#print axioms issue30_chart_decides_position
end UltimateL.Intro.WeakCollapse
