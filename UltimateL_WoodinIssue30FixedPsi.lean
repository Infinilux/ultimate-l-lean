import UltimateL_WoodinIssue30FixedWin

/-!
# Issue 30: the actual first-order Ψ

The single forcing judgment has all three clauses simultaneously:
the actual code succeeds, every strictly earlier position fails for
every OLD subset of the reals, and no second OLD set is coded at
this position. The generic filter name is genuine. All other slots
are the checked old inputs; in particular R and U are not recomputed
in the pointed extension.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (σ : UnarySchema 1) (θ : UnarySchema 4)

set_predicate Issue30ForcesWin / issue30ForcesWin_m (P V p S R U x f g ξ B) in M
    using (Extensional M) :=
  ⟪∃ τ s r u i j k a b, name_sat_l(P,τ) ∧
    (∀ v q, entry_sat_l(v,q,τ) ↔ q ∈ P ∧ check_sat_l(p,q,v)) ∧
    check_sat_l(p,S,s) ∧ check_sat_l(p,R,r) ∧ check_sat_l(p,U,u) ∧
    check_sat_l(p,x,i) ∧ check_sat_l(p,f,j) ∧ check_sat_l(p,g,k) ∧
    check_sat_l(p,ξ,a) ∧ check_sat_l(p,B,b) ∧
    force_closed_read_l[⟨(issue30WinSchema θ).code.erase,(issue30WinSchema θ).code.closed⟩]
      (rowₛ[τ,s,r,u,i,j,k,a,b] , P,V,P,p,p)⟫


set_predicate Issue30Psi / issue30Psi_m (p S x f g ξ B) in M using I, Z.1 :=
  ⟪∃ P V w R U, Issue30Order[σ] (P,V) ∧ p ∈ P ∧ Baire_d(w,R) ∧
    Formula.satisfies_isPowerSet_iff(U,R) ∧ KP.ord0_sat_l(ξ) ∧
    Issue30ForcesWin[θ] (P,V,p,S,R,U,x,f,g,ξ,B)⟫

set_predicate Issue30Read / issue30Read_m (p S x f g y) in M using Z :=
  ⟪∃ ξ B, Issue30Psi[σ,θ] (p,S,x,f,g,ξ,B) ∧ y ∈ B⟫


/-- The five parameters in order: the old condition p, the
single ground tree S, and the original three real parameters. -/
noncomputable def issue30ReadSchema : UnarySchema 5 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Read_m σ θ (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
    (issue30Read_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)⟩

def issue30Args (p S x f g : M.Domain) : Env M 5 :=
  ⟨fun i => [p,S,x,f,g].get i,fun _ => p⟩

theorem issue30Read_denote (p S x f g y : M.Domain) :
    (issue30ReadSchema σ θ).denote (issue30Args p S x f g) y ↔
      ∃ ξ B, Issue30Psi Z σ θ p S x f g ξ B ∧ M.mem y B := by
  simp only [issue30ReadSchema,schema_eval,issue30Read_sat_l Z σ θ (ZF.modelsKP Z)]
  rfl

section
variable {P V p S R U x f g ξ B : M.Domain} (O : Cond_order_d M P V P)
  {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
local_alias "E" => extension_l M Z P V P G

include O gp gen in
set_option maxHeartbeats 1300000 in
theorem issue30_forced_win
    (k : M.Domain → (E).Domain) (kg : ∀ d, Gval_d M P V P G d (k d))
    {H : (E).Domain} (filter : ∀ t, (E).mem t H ↔ ∃ q, G q ∧ k q = t)
    (proof : Issue30ForcesWin θ P V p S R U x f g ξ B) :
    Issue30Win θ (k S) H (k R) (k U) (k x) (k f) (k g) (k ξ) (k B) := by
  obtain ⟨τ,s,r,u,i,j,l,a,b,name,entries,cs,cr,cu,ci,cj,cl,ca,cb,forced⟩ := proof
  have ZE := preserves_zf_l O Z gen
  obtain ⟨k',check,_,_⟩ := check_map_l O Z gen gp
  have eq : k' = k := funext fun d => (gval_check_map_l O Z gen gp k' check d _).mp (kg d)
  subst k'
  obtain ⟨v,hv⟩ := name_value_l (R:=V) (z:=P) (U:=G) name
  have same : v = H := by
    apply ZE.1.eq_of_same_members
    intro t
    apply (qval_mem_l (y:=t) O Z gen hv).trans
    apply Iff.trans _ (filter t).symm
    constructor
    · rintro ⟨d,q,edge,gq,vq⟩
      exact ⟨q,gq,qval_unique_l (check q d ((entries d q).mp edge).2) vq⟩
    · rintro ⟨q,gq,rfl⟩
      obtain ⟨d,cd,_,_⟩ := zf_check_l M Z (gen.proper p gp).1 q
      exact ⟨d,q,(entries d q).mpr ⟨(gen.proper q gq).1,cd⟩,gq,check _ _ cd⟩
  subst v
  apply (issue30Win_denote θ ZE.1 _ _ _ _ _ _ _ _ _).mp
  apply (UnarySchema.denote_iff _ _ _).mpr
  refine (forcing_closed_truth_l Z O gen _ (issue30WinSchema θ).code.closed _ _ ?_).mp
    ⟨p,gp,forced⟩
  exact Fin.cases hv (Fin.cases (check _ _ cs) (Fin.cases (check _ _ cr)
    (Fin.cases (check _ _ cu) (Fin.cases (check _ _ ci) (Fin.cases (check _ _ cj)
      (Fin.cases (check _ _ cl) (Fin.cases (check _ _ ca) (Fin.cases (check _ _ cb)
        (fun h => h.elim0)))))))))

end

#print axioms issue30Read_denote
#print axioms issue30_forced_win
end UltimateL.Intro.WeakCollapse
