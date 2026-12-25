import UltimateL_WoodinIssue30GroundFence
/-!
# Issue 30: the unforced absence of one observation

Generic truth at a single filter is sufficient. Only for the
converse do we use an external enumeration of the source model.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative

variable (π : UnarySchema 3) {σ : UnarySchema 1}

set_predicate Issue30CanSee / issue30CanSee_m (P V p S R D) in M using (Extensional M) :=
  ⟪∃ ν s r d, name_sat_l(P,ν) ∧
    (∀ v q, entry_sat_l(v,q,ν) ↔ q ∈ P ∧ check_sat_l(p,q,v)) ∧
    check_sat_l(p,S,s) ∧ check_sat_l(p,R,r) ∧ check_sat_l(p,D,d) ∧
    ¬ force_closed_read_l[⟨.neg π.code.erase,
      π.code.closed⟩] (rowₛ[ν,s,r,d] ,P,V,P,p,p)⟫

theorem issue30_can_see_of_filter {P V p S R D : M.Domain}
    (order : Issue30Order σ P V) {G : M.Domain → Prop}
    (gen : Generic_d M P V P G) (gp : G p) :
    let E := extension_l M Z P V P G
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
    π.denote (image_env_l k (⟨fun i => [S,R,D].get i,fun _ => S⟩ : Env M 3)) H → Issue30CanSee π P V p S R D := by
  intro E k kg H read hit
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  obtain ⟨t,ν,names⟩ := issue30_names Z a (gen.proper p gp).1
  refine ⟨ν,t.bound 0,t.bound 1,t.bound 2,names.1,names.2.1,
    names.2.2 0,names.2.2 1,names.2.2 2,fun force => ?_⟩
  have vals := issue30_names_value Z names order.1 gen gp k kg H read
  have denied := (forcing_closed_truth_l Z order.1 gen (.neg π.code.erase)
    π.code.closed (t.push ν) _ vals).mp ⟨p,gp,?_⟩
  · apply (Formula.satisfies_neg_iff _ _).mp denied
    apply (UnarySchema.denote_iff π _ _).mp
    exact hit
  · apply (forces_env_l Z.1 (.neg π.code.erase) π.code.closed _ _ _ p).mp force
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

set_option maxHeartbeats 1400000 in
theorem issue30_can_see_countable {P V p S R D : M.Domain}
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (order : Issue30Order σ P V) (hp : M.mem p P) (can : Issue30CanSee π P V p S R D) :
    ∃ (G : M.Domain → Prop) (_gen : Generic_d M P V P G) (_ : G p),
      let E := extension_l M Z P V P G
        ∃ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) ∧
      ∃ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) ∧
        π.denote (image_env_l k (⟨fun i => [S,R,D].get i,fun _ => S⟩ : Env M 3)) H := by
  obtain ⟨ν,s,r,d,name,law,cs,cr,cd,possible⟩ := can
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  let t : Env M 3 := ⟨fun i => [s,r,d].get i,fun _ => p⟩
  have canon : Issue30Canonical P p a t ν :=
    ⟨name,law,Fin.cases cs (Fin.cases cr (Fin.cases cd (fun i => i.elim0)))⟩
  obtain ⟨u,onto⟩ := count
  apply Classical.byContradiction
  intro none
  apply possible
  apply (forces_env_l Z.1 (.neg π.code.erase)
    π.code.closed _ (t.push ν) _ p).mpr
  · apply forces_countable_l order.1 Z u onto (.neg π.code.erase) π.code.closed _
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
    have same := (Formula.closed_env_l _ π.code.closed
      (funext fun i => qval_unique_l (hv i) (vals i))).mp hit
    have ok := (UnarySchema.denote_iff π _ _).mpr same
    exact ok
  · exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))



#print axioms issue30_can_see_of_filter
#print axioms issue30_can_see_countable
end UltimateL.Intro.WeakCollapse
