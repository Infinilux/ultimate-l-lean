import UltimateL_WoodinIssue30FixedPsi

/-!
# Issue 30: uniqueness at the same condition and ground success

The two instances of Ψ are compared inside the same generic with the
same old power set. Neither minimality nor success is inferred from
separate existential statements. The countable proof is transferred
to any ZF structure, including an externally ill-founded one.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (σ : UnarySchema 1) (θ : UnarySchema 4)

attribute [local simp] ghDigitTrace_m_freeClosed

set_predicate Issue30Double / issue30Double_m (a:9) bound in M using Z, (ZF.modelsKP Z) :=
  ⟪Issue30Psi[σ,θ] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ) ∧
    Issue30Psi[σ,θ] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[7] ,a[8] )⟫

set_predicate Issue30Identified / issue30Identified_m (a:9) bound in M using I, Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(a[5] ,a[7] ) ∧
    Formula.satisfies_extensionalEq_iff_eq(a[6] ,a[8] ) ∧
    ∀ w R, Baire_d(w,R) → (∀ v ∈ a[6] , v ∈ R) ∧ ghDigitTrace_sat_l(a[6] ,R,a[2] ,a[3] ,a[4] )⟫

set_option maxHeartbeats 900000 in
private theorem issue30_psi_countable
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    {p S x f g ξ B η D : M.Domain}
    (h : Issue30Psi Z σ θ p S x f g ξ B) (l : Issue30Psi Z σ θ p S x f g η D) :
    ξ = η ∧ B = D ∧ ∀ w R, Baire_d I w R →
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R := by
  obtain ⟨P,V,w,R,U,ord,hp,real,pow,ox,left⟩ := h
  obtain ⟨Q,T,w',R',U',ord',_,real',pow',oy,right⟩ := l
  obtain ⟨rfl,rfl⟩ := issue30Order_unique σ Z.1 ord ord'
  obtain rfl := real.1.eq_l Z.1 real'.1
  obtain rfl := real.2.eq Z.1 real'.2
  have eu := Z.1.eq_of_same_members U U' (fun d => (pow d).trans (pow' d).symm)
  subst U'
  obtain ⟨e,onto⟩ := count
  obtain ⟨G,gen,gp⟩ := internal_generic_l ord.1 e onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  let E := extension_l M Z P V P G
  have ZE := preserves_zf_l ord.1 Z gen
  obtain ⟨k,ck,kf,ki⟩ := check_map_l ord.1 Z gen gp
  have kg x := (gval_check_map_l ord.1 Z gen gp k ck x (k x)).mpr rfl
  obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z ord.1 gen k kg
  have lwin := issue30_forced_win Z θ ord.1 gen gp k kg (H:=H) read left
  have rwin := issue30_forced_win Z θ ord.1 gen gp k kg (H:=H) read right
  have xx := image_ordinal_l k ki kf Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE)) ox
  have yy := image_ordinal_l k ki kf Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP ZE)) oy
  have both := issue30Win_unique θ ZE xx yy lwin rwin
  refine ⟨ki both.1,ki both.2,?_⟩
  intro w₀ R₀ sp
  obtain rfl := real.1.eq_l Z.1 sp.1
  obtain rfl := real.2.eq Z.1 sp.2
  refine ⟨(pow B).mp ((image_member_l k ki kf).mp lwin.1),?_⟩
  let j : FullMap M E := ⟨k,ki,kf⟩
  apply (rt_truth_of_full_real_set j (A:=B) (R:=R)
    (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i)).mpr
  have eq : j.map ∘ (fun i : Fin 3 => [x,f,g].get i) = fun i => [k x,k f,k g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  rw [eq]
  exact lwin.2.2.1


theorem issue30_psi_identified {p S x f g ξ B η D : M.Domain}
    (h : Issue30Psi Z σ θ p S x f g ξ B) (l : Issue30Psi Z σ θ p S x f g η D) :
    ξ = η ∧ B = D ∧ ∀ w R, Baire_d I w R →
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R := by
  let ρ : Env M 9 := ⟨fun i => [p,S,x,f,g,ξ,B,η,D].get i,fun _ => S⟩
  apply (issue30Identified_sat_l Z ρ).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF) (issue30Double_m σ θ)
    issue30Identified_m (issue30Double_m_freeClosed _ _) issue30Identified_m_freeClosed
    _ Z ρ ((issue30Double_sat_l Z σ θ ρ).mpr ⟨h,l⟩)
  intro N ZN e onto τ prem
  obtain ⟨left,right⟩ := (issue30Double_sat_l ZN σ θ τ).mp prem
  exact (issue30Identified_sat_l ZN τ).mpr (issue30_psi_countable ZN σ θ ⟨e,onto⟩ left right)

/-- The forced minimum and the selected set are both existentially
bound in the predicate. At a successful condition, the predicate
returns exactly the same set, with the same original success test. -/
theorem issue30_fixed_read {p S x f g ξ B w R : M.Domain}
    (real : Baire_d I w R)
    (h : Issue30Psi Z σ θ p S x f g ξ B) :
    Issue30Exact (issue30ReadSchema σ θ) (issue30Args p S x f g) w B ∧
      GhFixedGoal (M:=M) x f g B R := by
  obtain ⟨sub,yes⟩ := (issue30_psi_identified Z σ θ h h).2.2 w R real
  refine ⟨fun y => ?_,yes⟩
  rw [issue30Read_denote Z σ θ]
  constructor
  · intro yb
    exact ⟨fn0_of_function_l (ZF.modelsKP Z) ((real.2 y).mp (sub y yb)),ξ,B,h,yb⟩
  · rintro ⟨_,η,D,l,yd⟩
    exact (issue30_psi_identified Z σ θ l h).2.1 ▸ yd

#print axioms issue30_psi_identified
#print axioms issue30_fixed_read
end UltimateL.Intro.WeakCollapse
