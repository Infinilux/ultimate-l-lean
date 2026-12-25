import UltimateL_WoodinIssue30CanSee
/-!
# Issue 30: one new marked code, no new comparison

This is the same five-parameter reading as issue30_chart_choice,
but compatibility and well-orders are now entirely ground facts.
A single possible marked code is enough, irrespective of the
existence of other new codes.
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

set_predicate Issue30Bare / issue30Bare_m (S H R D) in M using Z, I, Z.1 :=
  ⟪∃ w L h, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Path(w,L,H,h) ∧ Issue30ChartHit[τ] (w,L,S,h,R,D)⟫

noncomputable def issue30BareSchema : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Bare_m ψ (.bound 1) .newest (.bound 2) (.bound 3))
    (issue30Bare_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl)⟩


theorem issue30_bare_of_filter {P V p S R D : M.Domain}
    (order : Issue30Order σ P V) {G : M.Domain → Prop}
    (gen : Generic_d M P V P G) (gp : G p) :
    let E := extension_l M Z P V P G
    let ZE := preserves_zf_l order.1 Z gen
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
    Issue30Bare ZE ψ (k S) H (k R) (k D) → Issue30CanSee (issue30BareSchema ψ) P V p S R D := by
  intro E ZE k kg H read hit
  apply issue30_can_see_of_filter Z (issue30BareSchema ψ) order gen gp k kg H read
  simp only [issue30BareSchema,schema_eval,issue30Bare_sat_l ZE ψ]
  exact hit

set_option maxHeartbeats 1700000 in
theorem issue30_fenced_decides_position {w L P V p S R D : M.Domain}
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (sub : M.MemberSubset D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (safe : Issue30Fence (M:=M) w S L)
    (can : Issue30CanSee (issue30BareSchema ψ) P V p S R D) :
    ∃ q, M.mem q P ∧ Entry_d M q p V ∧
      Issue30ForcesPosition issue30MarkSchema addr P V q S R D := by
  obtain ⟨G,gen,gp,k,kg,H,read,tryHit⟩ := issue30_can_see_countable Z (issue30BareSchema ψ) count order hp can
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
  simp only [issue30BareSchema,schema_eval,issue30Bare_sat_l ZE ψ] at tryHit
  obtain ⟨v,T,u,hv,fs,pu,hit⟩ := tryHit
  obtain rfl := kw.eq_l ZE.1 hv
  obtain rfl := ZE.1.eq_of_same_members (k L) T (fun t => (ks t).trans (fs t).symm)
  obtain rfl := only u pu
  have total := issue30_old_addresses Z hw space ψ order gen dense k kg H read
  have safe' := issue30_fence_image Z ZE (⟨k,ki,kf⟩ : FullMap M E) safe
  have good := issue30_fence_position ZE τ kw ks path only inc total safe' hit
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

set_predicate Issue30FencedInput / issue30FencedInput_m (a:6) bound in M using Z, I, Z.1 :=
  ⟪Issue30Order[σ] (a[0] ,a[1] ) ∧ a[2] ∈ a[0] ∧
    (∀ y ∈ a[5] , y ∈ a[4] ) ∧ Issue30CanSee[issue30BareSchema ψ] (a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ) ∧
    ∃ w L, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
      Issue30Dense[ψ] (w,L,a[4] ,a[0] ) ∧ Issue30Fence(w,a[3] ,L)⟫

theorem issue30_fenced_position {w L P V p S R D : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w w L) (sub : M.MemberSubset D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (safe : Issue30Fence (M:=M) w S L)
    (can : Issue30CanSee (issue30BareSchema ψ) P V p S R D) :
    ∃ q, M.mem q P ∧ Entry_d M q p V ∧
      Issue30ForcesPosition issue30MarkSchema addr P V q S R D := by
  let a : Env M 6 := ⟨fun i => [P,V,p,S,R,D].get i,fun _ => S⟩
  have start := (issue30FencedInput_sat_l Z ψ a).mpr ⟨order,hp,sub,can,w,L,hw,space,dense,safe⟩
  change Issue30ChartOutput ψ a.bound
  apply (issue30ChartOutput_sat_l ψ Z.1 a).mp
  apply FirstOrderSemantics.countable_consequence_l (Γ:=ZF)
    (issue30FencedInput_m ψ) (issue30ChartOutput_m ψ)
    (issue30FencedInput_m_freeClosed _) (issue30ChartOutput_m_freeClosed _) _ Z a start
  intro N ZN e onto r prem
  obtain ⟨ord,hp',sub',possible,u,T,hu,fs,d,sf⟩ := (issue30FencedInput_sat_l ZN ψ r).mp prem
  exact (issue30ChartOutput_sat_l ψ ZN.1 r).mpr
    (issue30_fenced_decides_position ZN ψ ⟨e,onto⟩ hu fs sub' ord hp' d sf possible)

theorem issue30_ground_choice {w L P V p S R D x f g : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w L)
    (sub : M.MemberSubset D R) (yes : GhFixedGoal (M:=M) x f g D R)
    (order : Issue30Order σ P V) (hp : M.mem p P)
    (dense : Issue30Dense Z ψ w L R P) (dc : Dc_d I w)
    (tree : Issue30GoodTree Z w S)
    (can : Issue30CanSee (issue30BareSchema ψ) P V p S R D) :
    ∃ q ξ B, M.mem q P ∧ Entry_d M q p V ∧
      Issue30Psi Z σ (issue30PositionSchema issue30MarkSchema addr) q S x f g ξ B ∧
      M.MemberSubset B R ∧ GhFixedGoal (M:=M) x f g B R ∧
      Issue30Exact (issue30LiteralRead ψ) (issue30Args q S x f g) w B := by
  obtain ⟨r,hr,rp,pos⟩ := issue30_fenced_position Z ψ real.1 space sub order hp dense
    (issue30_ground_fence Z real.1 space dc tree) can
  obtain ⟨q,ξ,B,hq,qr,good⟩ :=
    issue30_choose_at_condition Z σ issue30MarkSchema addr order hr real sub yes pos
  exact ⟨q,ξ,B,hq,order.1.trans q r p hq hr hp qr rp,good⟩


#print axioms issue30_bare_of_filter
#print axioms issue30_fenced_position
#print axioms issue30_ground_choice
end UltimateL.Intro.WeakCollapse
