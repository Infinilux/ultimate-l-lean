import UltimateL_WoodinGHFourTests
import UltimateL_WoodinGHMartinTwoSuslin
import UltimateL_WoodinGHPoolOrder

/-! Steel DMT §7.8 on all genuinely variable real arguments. The matrix
operator is one actual OD graph over the whole bounded family, not a
different transformation chosen for each input or each tuple. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ P I D X : M.Domain}

/-- Fixed OD continuous names for a code of a whole finite tuple.
No coordinate of the tuple is required to be OD. -/
def GhJointNames (w R : M.Domain) {n : Nat}
    (v : M.Domain → Fin n → M.Domain) : Prop :=
  GhVariables (M := M) w v ∧
    ∀ a : Fin n → M.Domain, (∀ i, M.mem (a i) R) →
      ∃ z, M.mem z R ∧ v z = a

theorem gh_joint_names (real : Baire_d J w R) (n : Nat) :
    ∃ v : M.Domain → Fin n → M.Domain, GhJointNames w R v := by
  obtain ⟨l,r,coords⟩ := gh_coordinates Z real
  induction n with
  | zero =>
    refine ⟨fun _ i => i.elim0,fun i => i.elim0,?_⟩
    intro a _
    obtain ⟨d,_,dw⟩ := real.1.1.1
    obtain ⟨z,f,_⟩ := ZF.exists_constantFunction Z J (source := w) dw
    exact ⟨z,(real.2 z).mpr f,funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v,names,onto⟩ := ih
    refine ⟨fun z => Fin.cases (r z) (v (l z)),gh_variables_push Z real coords names,?_⟩
    intro a ar
    obtain ⟨t,tr,te⟩ := onto (fun i => a i.succ) (fun i => ar i.succ)
    have tf := fn0_of_function_l K ((real.2 t).mp tr)
    have af := fn0_of_function_l K ((real.2 (a 0)).mp (ar 0))
    obtain ⟨z,zf,hl,hr⟩ := coords.2.2 t (a 0) tf af
    refine ⟨z,(real.2 z).mpr (fn0_function_l K zf),funext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i =>
      change v (l z) i = a i.succ
      exact hl.symm ▸ congrFun te i

/-- Simultaneous matrix evaluation on the actual family of input systems.
The output graph, its numbered image pool and finite-read property come
from the verified template recursion. -/
theorem gh_family_matrix
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pt : M.mem P θ) (index : Fseq_space_d J w w I) (ox : Od_d X)
    (cover : GhPoolCover Z R X) (fam : GhFamily (M := M) w P I D X)
    {n : Nat} (φ : Rt_form_m n) {v : M.Domain → Fin n → M.Domain}
    (names : GhVariables (M := M) w v) :
    ∃ p T E, GhContinuousMap Z w θ I X p T E ∧
      ∀ F Y, M.mem F X → GhAcceptedSet (M := M) w R P F Y →
        ∀ z, M.mem z R → (GhEvaluates (M := M) w p T F z ↔
          Rt_truth_d Y R φ (v z)) := by
  obtain ⟨Y,read⟩ := gh_accepted_sets Z w R P
  have input : GhComputes Z w θ I X (fun F z => M.mem z (Y F)) := by
    apply gh_compute_congr Z (gh_input_test Z real ad dc th pt index ox cover fam)
    intro F _ z zf
    exact (Iff.trans (show GhAccept (M := M) w P F z ↔ M.mem z R ∧
      GhAccept (M := M) w P F z from
      ⟨fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩,And.right⟩) (read F z).symm)
  obtain ⟨a,b,coords⟩ := gh_coordinates Z real
  obtain ⟨C,t,range,labels⟩ := gh_labels Z real
  obtain ⟨p,T,E,tr,law⟩ := gh_template_tests Z real ad dc th index ox cover coords
    range labels input φ v names
  refine ⟨p,T,E,tr,?_⟩
  intro F B fx h z zr
  obtain rfl := Z.1.eq_of_same_members B (Y F) fun u => (h u).trans (read F u).symm
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  exact (gh_evaluates_iff Z tr fa).trans (law F A fa z (fn0_of_function_l K ((real.2 z).mp zr)))

/-- Start from an actual SCS witness B, not a supplied pool or
transformation. The input presentation for B occurs in the single OD
bounded family; all family members receive the same matrix operator. -/
theorem gh_joint_matrix_of_scs {A S B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x)
    (minimum : ∀ I, Fseq_space_d J w w I → GhDegreeMinimum Z R I)
    (two : GhTwoSuslin Z w R B) {n : Nat} (φ : Rt_form_m n) :
    ∃ (v : M.Domain → Fin n → M.Domain), ∃ P I D X F p T E,
      GhJointNames w R v ∧ M.mem P θ ∧ Fseq_space_d J w w I ∧
      GhNumbered Z θ D ∧ Od_d X ∧ GhFamily (M := M) w P I D X ∧
      GhPoolCover Z R X ∧ M.mem F X ∧ GhAcceptedSet (M := M) w R P F B ∧
      GhContinuousMap Z w θ I X p T E ∧
      ∀ G Y, M.mem G X → GhAcceptedSet (M := M) w R P G Y →
        ∀ z, M.mem z R → (GhEvaluates (M := M) w p T G z ↔ Rt_truth_d Y R φ (v z)) := by
  obtain ⟨P,pt,I,F,idx,pres,read⟩ := (gh_martin_two_suslin Z real ad dc th two).1
  obtain ⟨C,tab⟩ := pres.1
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z real sub seed all th idx
    minimum ad dc pt tab pres.2.1
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z real.1 od
    (fun x hx => (each x hx).2) th gf onto
  have num : GhNumbered Z θ D := ⟨od,β,bt,H,oh,bij⟩
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) idx
  obtain ⟨X,ox,fam⟩ := gh_family Z real.1 (th.1.mem pt) oi od
  have cover := gh_family_cover Z real ad th idx num fam
  obtain ⟨v,packed⟩ := gh_joint_names Z real n
  obtain ⟨p,T,E,tr,law⟩ := gh_family_matrix Z real ad dc th pt idx ox cover fam φ packed.1
  exact ⟨v,P,I,D,X,F,p,T,E,packed,pt,idx,num,ox,fam,cover,
    gh_in_family Z fam pres pool,read,tr,law⟩

/-- The exact relative model of the trace supplies the generator, DC,
AD and the Wadge minimum. The four inputs are the original ordered
(z,x,f,g) tuple. This theorem needs an actual SCS witness as input, but
does not require any of its real arguments to be OD. -/
theorem gh_traced_joint_four_matrix (φ : Rt_form_m 4) :
    GhTraced fun {M} Z R =>
      let J := kp_pair_l (ZF.modelsKP Z)
      ∀ w θ B, Baire_d J w R → Theta J R θ → GhTwoSuslin Z w R B →
        ∃ (v : M.Domain → Fin 4 → M.Domain), ∃ P I D X F p T E,
          GhJointNames w R v ∧ M.mem P θ ∧ Fseq_space_d J w w I ∧
          GhNumbered Z θ D ∧ Od_d X ∧ GhFamily (M := M) w P I D X ∧
          GhPoolCover Z R X ∧ M.mem F X ∧ GhAcceptedSet (M := M) w R P F B ∧
          GhContinuousMap Z w θ I X p T E ∧
          ∀ G Y, M.mem G X → GhAcceptedSet (M := M) w R P G Y →
            ∀ z x f g, M.mem z R → M.mem x R → M.mem f R → M.mem g R →
              ∃ c, M.mem c R ∧ v c = (fun i => [z,x,f,g].get i) ∧
                (GhEvaluates (M := M) w p T G c ↔ GhRTFour φ Y R z x f g) := by
  intro V C cnt pc tr ω R A S full sub ub seed W J w θ B real th two
  let Z := la_model_zf_l S W seed.transitive
  let N := relativeModel W S
  let U := seed.real W
  let a : N.Domain := ⟨A,seed.contains_left W⟩
  have ad := gh_trace_ad V C cnt pc tr full sub ub seed
  have dc := gh_relative_dc C full sub seed w real.1
  have mn := gh_minimum_in_of_trace C cnt pc tr full sub ub seed w
  obtain ⟨s,ss⟩ := seed_exists Z a U
  have all : ∀ y : N.Domain, La_d s y := by
    have eq : s.val = S := (ss.image W Z (la_inner_l W seed.transitive)).unique W seed
    have seq : s = (⟨S,la_seed_l S (ZF.models_kpi_l W)⟩ : N.Domain) := Subtype.ext eq
    rw [seq]
    exact la_model_all_l W seed.transitive
  have au : N.MemberSubset a U := fun y hy => sub y.val hy
  obtain ⟨v,P,I,D,X,F,p,T,E,packed,pt,idx,num,ox,fam,cover,fx,read,op,law⟩ :=
    gh_joint_matrix_of_scs Z real ad dc th au ss all (fun I idx => mn I real idx) two φ
  refine ⟨v,P,I,D,X,F,p,T,E,packed,pt,idx,num,ox,fam,cover,fx,read,op,?_⟩
  intro G Y gx gy z x f g zr xr fr gr
  obtain ⟨c,cr,eq⟩ := packed.2 (fun i => [z,x,f,g].get i) (by
    intro i
    cases i using Fin.cases with
    | zero => exact zr
    | succ i =>
      cases i using Fin.cases with
      | zero => exact xr
      | succ i =>
        cases i using Fin.cases with
        | zero => exact fr
        | succ i =>
          cases i using Fin.cases with
          | zero => exact gr
          | succ i => exact i.elim0)
  exact ⟨c,cr,eq,(law G Y gx gy c cr).trans (Iff.of_eq (congrArg (Rt_truth_d Y U φ) eq))⟩

#print axioms gh_joint_names
#print axioms gh_family_matrix
#print axioms gh_joint_matrix_of_scs
#print axioms gh_traced_joint_four_matrix
end UltimateL.Intro.RankMarker
