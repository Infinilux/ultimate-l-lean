import UltimateL_WoodinLocalUB

/-! For a fixed continuous map it suffices to see a branch over the
selected real in one generic extension through each nonempty open.
No assertion about any other real in those extensions is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Maximality
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w R X τ P U f Y F T S : M.Domain} (o : OpenPoset (M := M) X τ P U)

/-- A branch at one generic through each condition. The witnesses can
vary with the condition. -/
def GhDenseBranch (w R f Y F T S : M.Domain) : Prop :=
  ∀ p, M.mem p P → ∃ G, ∃ g : Generic_d M P U P G, G p ∧
    let E := extension_l M Z P U P G
    let W := preserves_zf_l (o.cond Z) Z g
    ∃ (e : FullMap M E) (H q : E.Domain),
      (∀ a t, Check_d M X a t → Qval_d M P U P G t (e.map a)) ∧
      (∀ y, E.mem y H ↔ ∃ b, G b ∧ e.map b = y) ∧
      GoodBranch W (fun i => [q,H,e.map w,e.map R,e.map f,e.map Y,e.map F,e.map T,e.map S].get i)

theorem gh_dense_of_uniform (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {μ} (uniform : UniformBranch Z o w R f Y F T S μ) :
    GhDenseBranch Z o w R f Y F T S := by
  intro p hp
  obtain ⟨l,onto⟩ := count
  obtain ⟨G,g,gp⟩ := internal_generic_l (o.cond Z) l onto hp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp))
  obtain ⟨e,H,q,ck,gh,_,br⟩ := uniform G g
  exact ⟨G,g,gp,e,H,q,ck,gh,br⟩

include o in
private theorem gh_generic_value {G} (g : Generic_d M P U P G) {n}
    (hx : M.mem X P) (gn : ∀ s p, Entry_d M s p n ↔ M.mem p P ∧ Check_d M X p s)
    (e : FullMap M (extension_l M Z P U P G))
    (checks : ∀ a t, Check_d M X a t → Qval_d M P U P G t (e.map a))
    {H} (hH : Qval_d M P U P G n H) :
    ∀ y, (extension_l M Z P U P G).mem y H ↔ ∃ p, G p ∧ e.map p = y := by
  intro y
  constructor
  · intro hy
    obtain ⟨s,a,sa,ga,sy⟩ := (qval_mem_l (o.cond Z) Z g hH).mp hy
    exact ⟨a,ga,qval_unique_l (checks a s ((gn s a).mp sa).2) sy⟩
  · rintro ⟨a,ga,rfl⟩
    obtain ⟨s,check,_,_⟩ := zf_check_l M Z hx a
    exact (qval_mem_l (o.cond Z) Z g hH).mpr
      ⟨s,a,(gn s a).mpr ⟨(g.proper a ga).1,check⟩,ga,checks a s check⟩

set_option maxHeartbeats 800000 in
theorem gh_uniform_of_dense (C : M.Models ZFC) (ne : ∃ a, M.mem a X)
    (dense : GhDenseBranch Z o w R f Y F T S) :
    ∃ μ, Name_d M P μ ∧ UniformBranch Z o w R f Y F T S μ := by
  have hx := (o.carrier X).mpr ⟨o.top.1.1,ne⟩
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
  have forced := (max X hx (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hx)))
  refine (fun witness => ?_) (forced.mp ?_)
  · intro G g
    let E := extension_l M Z P U P G
    let W := preserves_zf_l (o.cond Z) Z g
    have gx := o.maximum g
    obtain ⟨j,checks,full,inj⟩ := check_map_l (o.cond Z) Z g gx
    let e : FullMap M E := ⟨j,inj,full⟩
    obtain ⟨H,hH⟩ := name_value_l (R := U) (z := P) (U := G) hn
    have gh := gh_generic_value Z o g hx gn e checks hH
    let η : Env E 8 := (⟨fun i => j (as i),fun _ => j X⟩ : Env E 7).push H
    obtain ⟨q,hq⟩ := name_value_l (R := U) (z := P) (U := G) nμ
    have vals : ∀ i, Qval_d M P U P G ((ρ.push μ).bound i) ((η.push q).bound i) :=
      Fin.cases hq (Fin.cases hH (fun i => checks _ (t i) (specs i).1))
    have ok := (forcing_closed_truth_l Z (o.cond Z) g goodBranch_m goodBranch_m_freeClosed
      (ρ.push μ) (η.push q) vals).mp ⟨X,gx,witness⟩
    have read := (goodBranch_sat_l W (η.push q)).mp ok
    exact ⟨e,H,q,checks,gh,hq,read.1,read.2.1,read.2.2⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp,pn⟩ := regular_neg_witness_l
    (forces_closed_regular_l (o.cond Z) Z (.existsE goodBranch_m) goodBranch_m_freeClosed ρ names)
    hx (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hx)) no
  obtain ⟨G,g,gp,e,H,q,checks,gh,br⟩ := dense p hp.1
  let E := extension_l M Z P U P G
  let W := preserves_zf_l (o.cond Z) Z g
  have hH : Qval_d M P U P G n H := by
    obtain ⟨H',hH'⟩ := name_value_l (R := U) (z := P) (U := G) hn
    suffices H' = H by exact this ▸ hH'
    apply W.1.eq_of_same_members
    intro y
    exact (gh_generic_value Z o g hx gn e checks hH' y).trans (gh y).symm
  let η : Env E 8 := (⟨fun i => e.map (as i),fun _ => e.map X⟩ : Env E 7).push H
  have vals : ∀ i, Qval_d M P U P G (ρ.bound i) (η.bound i) :=
    Fin.cases hH (fun i => checks _ (t i) (specs i).1)
  have bad := (forcing_closed_truth_l Z (o.cond Z) g (.neg (.existsE goodBranch_m))
    goodBranch_m_freeClosed ρ η vals).mp
    ⟨p,gp,(forces_neg_l Z.1 (.existsE goodBranch_m) ρ p).mpr pn⟩
  exact (Formula.satisfies_neg_iff η _).mp bad ((Formula.satisfies_exists_iff η _).mpr
    ⟨q,(goodBranch_sat_l W (η.push q)).mpr ⟨br.1,br.2.1,br.2.2⟩⟩)

/-- Only soundness on values actually attained by f is required.
The generic branches yield all the coverage used on the residual set. -/
theorem gh_residual_of_dense (C : M.Models ZFC)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    (ne : ∃ a, M.mem a X) {A L} (real : Baire_d I w R)
    (cont : Continuous (M := M) w R X τ f)
    (alphabet : M.IsCartesianProduct I Y w L) (words : Fseq_space_d I w Y F)
    (dense : GhDenseBranch Z o w R f Y F T S)
    (sound : ∀ a r, M.mem a X → M.mem r R → Rd_entry_d a r f →
      (Tp_projection_d I w w Y F T r → M.mem r A) ∧
      (Tp_projection_d I w w Y F S r → ¬ M.mem r A)) :
    ∃ B, BaireCertificate (M := M) w R A X τ f B := by
  obtain ⟨μ,_,unif⟩ := gh_uniform_of_dense Z o C ne dense
  obtain ⟨D,hD,pos⟩ := left_open Z o μ F T
  obtain ⟨B,ds,seq⟩ := residual_sequence Z o count real.1 words unif
  refine ⟨B,ds,D,hD,?_⟩
  intro a ha res
  have cuts := seq a res
  obtain ⟨h,fn,read⟩ := join_values Z o count real.1 unif cuts
  constructor
  · intro ad
    obtain ⟨r,hr,ar⟩ := cont.1.2.1 a ha
    have left := joined_left Z o count real.1 words unif cuts fn read pos ad
    have proj := joined_projection Z o count unif fn read real cont alphabet hr ar
    exact ⟨r,hr,ar,(sound a r ha hr ar).1 ⟨h,fn,left,proj⟩⟩
  · rintro ⟨r,hr,ar,ra⟩
    apply Classical.byContradiction
    intro ad
    have right := joined_right Z o count real.1 words unif cuts fn read pos ad
    have proj := joined_projection Z o count unif fn read real cont alphabet hr ar
    exact (sound a r ha hr ar).2 ⟨h,fn,right,proj⟩ ra

#print axioms gh_dense_of_uniform
#print axioms gh_uniform_of_dense
#print axioms gh_residual_of_dense
end UltimateL.Intro.RankMarker
