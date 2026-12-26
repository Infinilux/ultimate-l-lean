import UBRelativeDegreeGame
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
set_option maxHeartbeats 2000000
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_predicate RelLe / relLe_m (S x y) in M using Z.1, (ZF.modelsKP Z) :=
  ⟪∃ p T, pair_sat_l(p,S,y) ∧ tc_sat_l(p,T) ∧ la_sat_l(T,x)⟫

include Z in
theorem rel_le_seed {S x y T : M.Domain} (seed : Seed (M:=M) S y T) :
    RelLe S x y ↔ La_d T x := by
  constructor
  · rintro ⟨p,U,pa,tc,inside⟩
    obtain rfl := (show Seed (M:=M) S y U from ⟨p,pa,tc⟩).unique Z seed
    exact inside
  · intro inside
    obtain ⟨p,pa,tc⟩ := seed
    exact ⟨p,T,pa,tc,inside⟩

include Z in
theorem seed_mono_both {A B U V : M.Domain} (seed : Seed (M:=M) A B U)
    (a : La_d V A) (b : La_d V B) (tr : M.TransitiveSet V) {x : M.Domain}
    (inside : La_d U x) : La_d V x := by
  let W := la_model_zf_l V Z tr
  let e := la_inner_l Z tr
  let a' : (relativeModel Z V).Domain := ⟨A,a⟩
  let b' : (relativeModel Z V).Domain := ⟨B,b⟩
  obtain ⟨T,t⟩ := seed_exists W a' b'
  have eq := (t.image Z W e).unique Z seed
  exact la_seed_mono_l Z tr (eq ▸ T.property) inside

include Z in
theorem rel_le_refl (S x : M.Domain) : RelLe S x x := by
  obtain ⟨T,t⟩ := seed_exists Z S x
  exact (rel_le_seed Z t).mpr (t.contains_right Z)

include Z in
theorem rel_le_trans {S x y z : M.Domain} (xy : RelLe S x y) (yz : RelLe S y z) :
    RelLe S x z := by
  obtain ⟨T,t⟩ := seed_exists Z S y
  obtain ⟨U,u⟩ := seed_exists Z S z
  exact (rel_le_seed Z u).mpr (seed_mono_both Z t (u.contains_left Z)
    ((rel_le_seed Z u).mp yz) u.transitive ((rel_le_seed Z t).mp xy))

private noncomputable def subtypeStructure (M : Structure.{0}) (P : M.Domain → Prop)
    (np : Nonempty {x // P x}) : Structure.{0} :=
  ⟨{x // P x},np,fun x y => M.mem x.val y.val⟩

private noncomputable def subMono (P Q : M.Domain → Prop)
    (np : Nonempty {x // P x}) (nq : Nonempty {x // Q x})
    (incl : ∀ x,P x → Q x) (trans : ∀ x y,P x → M.mem y x → P y) :
    FullMap (subtypeStructure M P np) (subtypeStructure M Q nq) := by
  let f : {x // P x} → {x // Q x} := fun x => ⟨x.val,incl x.val x.property⟩
  refine ⟨f,?_,?_⟩
  · intro x y eq
    exact Subtype.ext (congrArg (fun x : {x // Q x} => x.val) eq)
  · intro x y
    change M.mem y.val x.val ↔ ∃ z : {x // P x},M.mem z.val x.val ∧ f z=y
    constructor
    · intro h
      exact ⟨⟨y.val,trans x.val y.val x.property h⟩,h,Subtype.ext rfl⟩
    · rintro ⟨z,h,eq⟩
      exact (congrArg (fun x : {x // Q x} => x.val) eq : z.val=y.val) ▸ h

private theorem subMono_value (P Q : M.Domain → Prop)
    (np : Nonempty {x // P x}) (nq : Nonempty {x // Q x})
    (incl : ∀ x,P x → Q x) (trans : ∀ x y,P x → M.mem y x → P y)
    (x : {x // P x}) :
    ((subMono P Q np nq incl trans).map x).val=x.val := rfl

/-- A member-full map and its literal value equation. -/
theorem relative_mono_map {A B U V : M.Domain} (seed : Seed (M:=M) A B U)
    (a : La_d V A) (b : La_d V B) (tr : M.TransitiveSet V) :
    ∃ j : FullMap (relativeModel Z U) (relativeModel Z V), ∀ x,(j.map x).val=x.val := by
  let incl : ∀ x,La_d U x → La_d V x := fun _ h => seed_mono_both Z seed a b tr h
  let trans : ∀ x y,La_d U x → M.mem y x → La_d U y :=
    fun _ _ h k => la_transitive_l U (ZF.models_kpi_l Z) seed.transitive h k
  let j := subMono (La_d U) (La_d V) (relativeModel Z U).nonempty (relativeModel Z V).nonempty incl trans
  exact ⟨j,subMono_value _ _ _ _ incl trans⟩

theorem rel_le_canonical_pair {w R S x y : M.Domain}
    (real : Baire_d J w R) (xr : M.mem x R) (yr : M.mem y R) :
    ∃ p,M.mem p R ∧ RelLe S x p ∧ RelLe S y p := by
  -- Establish the clock in the degree base L(S,S), not in the whole
  -- real universe. Then its images are the same data in L(S,p).
  obtain ⟨B,base⟩ := seed_exists Z S S
  let W := la_model_zf_l B Z base.transitive
  let e : FullMap (relativeModel Z B) M := ⟨Subtype.val,(la_inner_l Z base.transitive).inj,(la_inner_l Z base.transitive).full⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have eq : e.map v=w := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) vw) |>.symm
  obtain ⟨L,H,turn⟩ := turns_exist W vw
  have big := eq ▸ turns_image Z W e turn
  obtain ⟨p,fp,rx,ry⟩ := big.join ((real.2 x).mp xr) ((real.2 y).mp yr)
  obtain ⟨T,t⟩ := seed_exists Z S p
  let U := la_model_zf_l T Z t.transitive
  obtain ⟨j,comm⟩ := relative_mono_map Z base (t.contains_left Z) (t.contains_left Z) t.transitive
  let i : FullMap (relativeModel Z T) M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let p' : (relativeModel Z T).Domain := ⟨p,t.contains_right Z⟩
  have pv : (i.map (j.map v))=w := by
    change (j.map v).val=w
    exact (comm v).trans eq
  have fn : (relativeModel Z T).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP U)) p' (j.map v) (j.map v) := by
    let ρ : Env (relativeModel Z T) 2 := ⟨fun n => [j.map v,p'].get n,fun _ => p'⟩
    apply fn0_function_l (ZF.modelsKP U)
    apply (fn0_sat_l U.1 ρ (.bound 0) (.bound 0) (.bound 1)).mp
    apply (delta0_image_l i.map i.inj i.full (fn0_delta_l (.bound 0) (.bound 0) (.bound 1)) ρ).mpr
    apply (fn0_sat_l Z.1 (image_env_l i.map ρ) (.bound 0) (.bound 0) (.bound 1)).mpr
    change Fn0_d (i.map (j.map v)) (i.map (j.map v)) p
    rw [pv]
    exact fn0_of_function_l (ZF.modelsKP Z) fp
  have tt := turns_image U W j turn
  obtain ⟨u,_,ux⟩ := re_exists_l (kp_pair_l (ZF.modelsKP U)) U tt.left.1 fn
  obtain ⟨v',_,vy⟩ := re_exists_l (kp_pair_l (ZF.modelsKP U)) U tt.right.1 fn
  have ux' := re_image Z U i tt.left.1 fn ux
  have vy' := re_image Z U i tt.right.1 fn vy
  have eL : i.map (j.map L)=e.map L := comm L
  have eH : i.map (j.map H)=e.map H := comm H
  rw [eL] at ux'
  rw [eH] at vy'
  have ex : u.val=x := re_unique_l J Z.1 ux' rx
  have ey : v'.val=y := re_unique_l J Z.1 vy' ry
  exact ⟨p,(real.2 p).mpr fp,(rel_le_seed Z t).mpr (ex ▸ u.property),
    (rel_le_seed Z t).mpr (ey ▸ v'.property)⟩

#print axioms rel_le_trans
#print axioms rel_le_canonical_pair
end UltimateL.HODSeat.RelativeDegree
