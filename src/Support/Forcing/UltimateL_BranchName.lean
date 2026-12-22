import UltimateL_OpenForcing

/-!
# A uniform name for a branch over the continuous image of the generic

Internal covering of the two trees is sufficient for the maximum principle
to choose *one* forcing name. It evaluates to a branch in T or in S in every
generic extension of the ground model, and has the required first projection.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R X τ P U f Y F T S : M.Domain}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate GoodBranch / goodBranch_m (a:9) bound in M using Z.1, I, Z
    satisfies goodBranch_sat_l :=
  ⟪fn0_sat_l(a[2] ,a[5] ,a[0]) ∧
    (branch_sat_l(a[6] ,a[7] ,a[0]) ∨ branch_sat_l(a[6] ,a[8] ,a[0])) ∧
    ∃ b, Selected(a[2] ,a[3] ,a[4] ,a[1] ,b) ∧
      Formula.satisfies_isLeftFunctionProjection_iff(b,a[0] ,a[2] ,a[2])⟫

noncomputable def branchSchema : UnarySchema 8 :=
  { code := closedₛ[goodBranch_m_freeClosed] goodBranch_m }

end Syntax

section Branch
variable (Z : M.Models ZF) (o : OpenPoset (M := M) X τ P U)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A single name, with its interpretation in each quotient. We keep
the generic and the check map as explicit witnesses so that decisions
made using other checked parameters can be read in this same extension. -/
def UniformBranch (w R f Y F T S μ : M.Domain) : Prop :=
  ∀ G (g : Generic_d M P U P G),
  let E := extension_l M Z P U P G
  let W := preserves_zf_l (o.cond Z) Z g
  ∃ (e : FullMap M E) (H q : E.Domain),
    (∀ a t, Check_d M X a t → Qval_d M P U P G t (e.map a)) ∧
    (∀ y, E.mem y H ↔ ∃ p, G p ∧ e.map p = y) ∧ Qval_d M P U P G μ q ∧
    GoodBranch W (fun i => [q,H,e.map w,e.map R,e.map f,e.map Y,e.map F,e.map T,e.map S].get i)

include o in
theorem branch_name
    (C : M.Models ZFC)
    (nonempty : ∃ x, M.mem x X)
    (cont : Continuous (M := M) w R X τ f) (reals : Baire_d I w R)
    (cover : Cr_force_cover_d (M := M) P U w Y F T S) :
    ∃ μ, Name_d M P μ ∧ UniformBranch Z o w R f Y F T S μ := by
  have hx := (o.carrier X).mpr ⟨o.top.1.1,nonempty⟩
  obtain ⟨n,hn,gn⟩ := generic_name_l Z hx
  let as : Fin 7 → M.Domain := fun i => [w,R,f,Y,F,T,S].get i
  have ck (i : Fin 7) : ∃ t, Check_d M X (as i) t ∧ Name_d M P t := by
    obtain ⟨t,ht,nt,_⟩ := zf_check_l M Z hx (as i)
    exact ⟨t,ht,nt⟩
  let t i := Classical.choose (ck i)
  have specs i := Classical.choose_spec (ck i)
  let ρ : Env M 8 := (⟨t,fun _ => X⟩ : Env M 7).push n
  have names : ∀ i, Name_d M P (ρ.bound i) := Fin.cases hn (fun i => (specs i).2)
  obtain ⟨μ,nμ,_,max⟩ := maximum_l (o.cond Z) C branchSchema ρ names
  refine ⟨μ,nμ,?_⟩
  intro G g
  let E := extension_l M Z P U P G
  let W := preserves_zf_l (o.cond Z) Z g
  have gx := o.maximum g
  obtain ⟨j,checks,full,inj⟩ := check_map_l (o.cond Z) Z g gx
  let e : FullMap M E := ⟨j,inj,full⟩
  have ground x := (gval_check_map_l (o.cond Z) Z g gx j checks x (j x)).mpr rfl
  obtain ⟨H,hH⟩ := name_value_l (R := U) (z := P) (U := G) hn
  have gh y : E.mem y H ↔ ∃ p, G p ∧ e.map p = y := by
    constructor
    · intro hy
      obtain ⟨s,a,sa,ga,sy⟩ := (qval_mem_l (o.cond Z) Z g hH).mp hy
      exact ⟨a,ga,qval_unique_l (checks a s ((gn s a).mp sa).2) sy⟩
    · rintro ⟨a,ga,rfl⟩
      obtain ⟨s,check,_,_⟩ := zf_check_l M Z hx a
      exact (qval_mem_l (o.cond Z) Z g hH).mpr
        ⟨s,a,(gn s a).mpr ⟨(g.proper a ga).1,check⟩,ga,checks a s check⟩
  let η : Env E 8 := (⟨fun i => j (as i),fun _ => j X⟩ : Env E 7).push H
  have vals : ∀ i, Qval_d M P U P G (ρ.bound i) (η.bound i) :=
    Fin.cases hH (fun i => checks _ (t i) (specs i).1)
  obtain ⟨b,sel⟩ := selected_generic Z W e o cont reals g H gh
  have yes : Formula.satisfies η (.existsE goodBranch_m) := by
    rw [Formula.satisfies_exists_iff]
    rcases Cr_force_cover_d.truth_l C cover (o.cond Z) g j ground b sel.1 with
      ⟨u,hu,br,pr⟩ | ⟨u,hu,br,pr⟩
    · exact ⟨u,(goodBranch_sat_l W (η.push u)).mpr
        ⟨fn0_of_function_l (ZF.modelsKP W) hu,.inl br,b,sel,pr⟩⟩
    · exact ⟨u,(goodBranch_sat_l W (η.push u)).mpr
        ⟨fn0_of_function_l (ZF.modelsKP W) hu,.inr br,b,sel,pr⟩⟩
  obtain ⟨a,ga,yes'⟩ := (forcing_closed_truth_l Z (o.cond Z) g
    (.existsE goodBranch_m) goodBranch_m_freeClosed ρ η vals).mpr yes
  obtain ⟨q,hq⟩ := name_value_l (R := U) (z := P) (U := G) nμ
  have valq : ∀ i, Qval_d M P U P G ((ρ.push μ).bound i) ((η.push q).bound i) :=
    Fin.cases hq vals
  have ok := (forcing_closed_truth_l Z (o.cond Z) g goodBranch_m goodBranch_m_freeClosed
      (ρ.push μ) (η.push q) valq).mp
    ⟨a,ga,(max a (g.proper a ga).1 (g.proper a ga).2).mp yes'⟩
  have read := (goodBranch_sat_l W (η.push q)).mp ok
  refine ⟨e,H,q,checks,gh,hq,?_⟩
  exact ⟨read.1,read.2.1,read.2.2⟩

end Branch

end UltimateL.Sealing

