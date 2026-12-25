import UltimateL_WoodinIssue30Decide
/-!
# Issue 30: the starting condition and the decided condition

The premise asks for an old successful D with *some* position in
the pointed extension. The name of the ordinal is not given; neither
is a name for a least successful set. The conclusion uses a genuine
strengthening q of the original condition and checks all its data
at q itself.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (σ : UnarySchema 1) (mark : UnarySchema 3) (addr : UnarySchema 2)
attribute [local simp] ghDigitTrace_m_freeClosed

set_predicate Issue30SomePosition / issue30SomePosition_m (S G R D) in M
    using (ZF.modelsKP Z), Z.1 :=
  ⟪∃ α, KP.ord0_sat_l(α) ∧ Issue30Position[mark,addr] (S,G,R,α,D)⟫

noncomputable def issue30SomePositionSchema : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30SomePosition_m mark addr (.bound 1) .newest (.bound 2) (.bound 3))
    (issue30SomePosition_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl)⟩

set_predicate Issue30ForcesPosition / issue30ForcesPosition_m (P V p S R D) in M
    using (Extensional M) :=
  ⟪∃ τ s r d, name_sat_l(P,τ) ∧
    (∀ v q, entry_sat_l(v,q,τ) ↔ q ∈ P ∧ check_sat_l(p,q,v)) ∧
    check_sat_l(p,S,s) ∧ check_sat_l(p,R,r) ∧ check_sat_l(p,D,d) ∧
    force_closed_read_l[⟨(issue30SomePositionSchema mark addr).code.erase,
      (issue30SomePositionSchema mark addr).code.closed⟩] (rowₛ[τ,s,r,d] ,P,V,P,p,p)⟫

set_predicate Issue30Start / issue30Start_m (a:7) bound in M using I, Z.1 :=
  ⟪Issue30Order[σ] (a[0] ,a[1] ) ∧ a[2] ∈ a[0] ∧ ∃ w R D,
    Baire_d(w,R) ∧ (∀ y ∈ D, y ∈ R) ∧ ghDigitTrace_sat_l(D,R,a[4] ,a[5] ,a[6] ) ∧
    Issue30ForcesPosition[mark,addr] (a[0] ,a[1] ,a[2] ,a[3] ,R,D)⟫

set_predicate Issue30Decided / issue30Decided_m (a:7) bound in M using Z, (ZF.modelsKP Z), Z.1 :=
  ⟪∃ q ξ B, q ∈ a[0] ∧ entry_sat_l(q,a[2] ,a[1] ) ∧
    Issue30Psi[σ,issue30PositionSchema mark addr] (q,a[3] ,a[4] ,a[5] ,a[6] ,ξ,B)⟫


theorem issue30_forced_position {P V p S R D : M.Domain}
    (proof : Issue30ForcesPosition mark addr P V p S R D)
    (O : Cond_order_d M P V P) {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p) :
    let E := extension_l M Z P V P G
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H : E.Domain, (∀ y, E.mem y H ↔ ∃ d, G d ∧ k d = y) →
      ∃ α, E.IsOrdinal α ∧ Issue30Position mark addr (k S) H (k R) α (k D) := by
  intro E k kg H read
  obtain ⟨τ,s,r,d,name,law,cs,cr,cd,force⟩ := proof
  let a : Env M 3 := ⟨fun i => [S,R,D].get i,fun _ => S⟩
  let t : Env M 3 := ⟨fun i => [s,r,d].get i,fun _ => p⟩
  have canon : Issue30Canonical P p a t τ :=
    ⟨name,law,Fin.cases cs (Fin.cases cr (Fin.cases cd (fun i => i.elim0)))⟩
  have val := issue30_names_value Z canon O gen gp k kg H read
  have hit := (forcing_closed_truth_l Z O gen _ (issue30SomePositionSchema mark addr).code.closed
    (t.push τ) _ val).mp ⟨p,gp,?_⟩
  · have ok := (UnarySchema.denote_iff (issue30SomePositionSchema mark addr) _ _).mpr hit
    simp only [issue30SomePositionSchema,schema_eval,
      issue30SomePosition_sat_l (preserves_zf_l O Z gen) mark addr] at ok
    exact ok
  · apply (forces_env_l Z.1 _ (issue30SomePositionSchema mark addr).code.closed _ _ _ p).mp force
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

include Z in
theorem issue30_decided_win (θ : UnarySchema 4) {P V p S R U x f g ξ B ν : M.Domain}
    {t : Env M 8}
    (canonical : Issue30Canonical P p (issue30WinArgs S R U x f g ξ B) t ν)
    (force : Forces_d M P V P (issue30WinSchema θ).code.erase (t.push ν) p) :
    Issue30ForcesWin θ P V p S R U x f g ξ B := by
  refine ⟨ν,t.bound 0,t.bound 1,t.bound 2,t.bound 3,t.bound 4,t.bound 5,t.bound 6,t.bound 7,
    canonical.1,canonical.2.1,canonical.2.2 0,canonical.2.2 1,canonical.2.2 2,canonical.2.2 3,
    canonical.2.2 4,canonical.2.2 5,canonical.2.2 6,canonical.2.2 7,?_⟩
  apply (forces_env_l Z.1 _ (issue30WinSchema θ).code.closed _ _ _ p).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))

set_option maxHeartbeats 1200000 in
private theorem issue30_min_countable (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (a : Fin 7 → M.Domain)
    (start : Issue30Start Z σ mark addr a) : Issue30Decided Z σ mark addr a := by
  let P := a 0
  let V := a 1
  let p := a 2
  let S := a 3
  let x := a 4
  let f := a 5
  let g := a 6
  obtain ⟨order,hp,w,R,D,space,sub,yes,position⟩ := start
  change M.mem p P at hp
  change Issue30Order σ P V at order
  change Issue30ForcesPosition mark addr P V p S R D at position
  obtain ⟨e,onto⟩ := count
  obtain ⟨G,gen,gp⟩ := internal_generic_l order.1 e onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  let E := extension_l M Z P V P G
  have ZE := preserves_zf_l order.1 Z gen
  obtain ⟨k,ck,kf,ki⟩ := check_map_l order.1 Z gen gp
  let j : FullMap M E := ⟨k,ki,kf⟩
  have kg d := (gval_check_map_l order.1 Z gen gp k ck d (k d)).mpr rfl
  obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z order.1 gen k kg
  obtain ⟨α,ord,hit⟩ := issue30_forced_position Z mark addr position order.1 gen gp k kg H read
  obtainₛ U,power := ⟪𝒫(R)⟫
  have du := (image_member_l k ki kf).mpr ((power D).mpr sub)
  have test : GhFixedGoal (M:=E) (k x) (k f) (k g) (k D) (k R) := by
    have h := (rt_truth_of_full_real_set j (A:=D) (R:=R)
      (ghTraceReal decode decode_closed) (fun i => [x,f,g].get i)).mp yes
    have eq : j.map ∘ (fun i : Fin 3 => [x,f,g].get i) = fun i => [k x,k f,k g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    rw [eq] at h
    exact h
  obtain ⟨η,Y,oy,win⟩ := issue30_least_position ZE mark addr ord du hit test
  obtain ⟨ξ,ox,eq⟩ := every_ordinal_old Z order.1 gen j kg oy
  change k ξ = η at eq
  subst η
  obtain ⟨B,_,rfl⟩ := (kf U Y).mp win.1
  let θ := issue30PositionSchema mark addr
  have won := (issue30Win_denote θ ZE.1 _ _ _ _ _ _ _ _ _).mpr win
  have same : issue30WinArgs (M:=E) (k S) (k R) (k U) (k x) (k f) (k g) (k ξ) (k B) =
      image_env_l (N:=E) k (issue30WinArgs S R U x f g ξ B) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))),rfl⟩
  rw [same] at won
  obtain ⟨q,t,ν,gq,qp,canonical,force⟩ := issue30_decide Z (issue30WinSchema θ)
    (issue30WinArgs S R U x f g ξ B) order.1 ⟨e,onto⟩ gen gp k kg read won
  exact ⟨q,ξ,B,(gen.proper q gq).1,qp,P,V,w,R,U,order,(gen.proper q gq).1,space,power,ox,
    issue30_decided_win Z θ canonical force⟩

/-- The input has neither a chosen ordinal nor any minimality.
The output q is a single stronger condition, and B may differ
from D. The three original parameters and S do not change. -/
theorem issue30_choose_at_condition {P V p S w R x f g D : M.Domain}
    (order : Issue30Order σ P V) (hp : M.mem p P) (space : Baire_d I w R)
    (sub : M.MemberSubset D R) (yes : GhFixedGoal (M:=M) x f g D R)
    (position : Issue30ForcesPosition mark addr P V p S R D) :
    ∃ q ξ B, M.mem q P ∧ Entry_d M q p V ∧
      Issue30Psi Z σ (issue30PositionSchema mark addr) q S x f g ξ B ∧
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R ∧
      Issue30Exact (issue30ReadSchema σ (issue30PositionSchema mark addr))
        (issue30Args q S x f g) w B := by
  let a : Env M 7 := ⟨fun i => [P,V,p,S,x,f,g].get i,fun _ => S⟩
  have start := (issue30Start_sat_l Z σ mark addr a).mpr
    ⟨order,hp,w,R,D,space,sub,yes,position⟩
  have out : Issue30Decided Z σ mark addr a.bound := by
    apply (issue30Decided_sat_l Z σ mark addr a).mp
    apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF) (issue30Start_m σ mark addr)
      (issue30Decided_m σ mark addr) (issue30Start_m_freeClosed _ _ _)
      (issue30Decided_m_freeClosed _ _ _) _ Z a start
    intro N ZN e onto η h
    exact (issue30Decided_sat_l ZN σ mark addr η).mpr
      (issue30_min_countable ZN σ mark addr ⟨e,onto⟩ η.bound
        ((issue30Start_sat_l ZN σ mark addr η).mp h))
  obtain ⟨q,ξ,B,hq,qp,chosen⟩ := out
  obtain ⟨br,passed⟩ := (issue30_psi_identified Z σ _ chosen chosen).2.2 w R space
  exact ⟨q,ξ,B,hq,qp,chosen,br,passed,(issue30_fixed_read Z σ _ space chosen).1⟩

#print axioms issue30_forced_position
#print axioms issue30_choose_at_condition
end UltimateL.Intro.WeakCollapse
