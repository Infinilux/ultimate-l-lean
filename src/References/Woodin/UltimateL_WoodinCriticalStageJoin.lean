import UltimateL_WoodinRelativizedStageLift
import UltimateL_WoodinActualSeedTriangle
import UltimateL_CaptureFixed

/-! # Join the lower elementary lift to the actual common ambient

Below the critical point the collapsed copy and the elementary image
give the same actual conditions. Compare the two pushes of the old
filter in the larger realized cut, then lift the inclusion of j(T)
into that cut. Above the critical point we do not identify c and j.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T X V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
variable (seed : UltimateL.CaptureModel.Seed CM CN δ T j s)
variable (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
variable (nX : Nonempty {x // N.mem x (j X)})
local_alias "D" => rt_model_l T nT
local_alias "E" => rt_model_l (j T) nJ
local_alias "K" => rt_model_l (j X) nX

/-- Actual literal inclusion of the smaller image rank into the
larger image rank. The set j(T), not a mere external range predicate,
presents its range in the larger rank. -/
def actual_image_rank_inclusion (tX : N.mem (j T) (j X))
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) : FullMap E K :=
  ⟨fun a => ⟨a.val,tr _ tX _ a.property⟩,
    fun _a _b eq => Subtype.ext (congrArg (fun x : (K).Domain => x.val) eq),
    fun a y => ⟨fun h => ⟨⟨y.val,tt _ a.property _ h⟩,h,rfl⟩,
      fun ⟨_b,h,eq⟩ => eq ▸ h⟩⟩

theorem actual_image_rank_range (tX : N.mem (j T) (j X))
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) :
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    ∀ y, (K).mem y ⟨j T,tX⟩ ↔ ∃ x, u.map x = y := by
  intro u y
  refine ⟨fun hy => ⟨⟨y.val,hy⟩,rfl⟩,?_⟩
  rintro ⟨x,eq⟩
  change N.mem y.val (j T)
  exact (congrArg (fun a : (K).Domain => a.val) eq) ▸ x.property

include cut sc rank vt in
/-- Identity of the two actual generic filters on the same small
carrier in the common ambient. Only the accepted points, not all
source-rank points, need be fixed below the critical rank. -/
theorem critical_seed_same_pushed_generic
    (u : FullMap E K) (uval : ∀ x, (u.map x).val = x.val)
    (b : FullMap D K) (bval : ∀ x, (b.map x).val = c x.val)
    {P : (D).Domain} (pV : M.mem P.val V)
    {H : (K).Domain → Prop} (domain : ∀ v, H v → (K).mem v (b.map P)) :
    let jt : (D).Domain → (E).Domain :=
      fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    Em_generic_d jt (H ∘ b.map) = H ∘ u.map := by
  intro jt
  have fixed x (hx : (D).mem x P) : u.map (jt x) = b.map x := by
    apply Subtype.ext
    rw [uval,bval]
    exact (cut.fixed seed sc rank vt (v_transitive_l I rank P.val pV x.val hx)).symm
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    have xp := (b.mem (x := x) (a := P)).mp (domain (b.map x) hx)
    unfold Function.comp
    rw [fixed x xp]
    exact hx
  · intro hy
    obtain ⟨x,xp,eq⟩ := (b.full P (u.map y)).mp (domain (u.map y) hy)
    exact ⟨x,by simpa only [Function.comp_apply,eq] using hy,u.inj ((fixed x xp).trans eq)⟩

private theorem respect_stage_inclusion {A : Structure.{u}} {B : Structure.{v}}
    (ZA : A.Models ZF) (ZB : B.Models ZF) (u : FullMap A B)
    (Rng : ∃ X, ∀ y, B.mem y X ↔ ∃ x, u.map x = y)
    {P R z : A.Domain} (O : Cond_order_d A P R z)
    {Q S w : B.Domain} (eqP : u.map P = Q) (eqR : u.map R = S) (eqz : u.map z = w)
    {H : B.Domain → Prop} (g : Generic_d B Q S w H)
    {G : A.Domain → Prop} (eqG : H ∘ u.map = G)
    (a : A.Domain → (extension_l A ZA P R z G).Domain)
    (ga : ∀ x, Gval_d A P R z G x (a x))
    (b : B.Domain → (extension_l B ZB Q S w H).Domain)
    (gb : ∀ x, Gval_d B Q S w H x (b x)) :
    ∃ i : FullMap (extension_l A ZA P R z G) (extension_l B ZB Q S w H),
      (∀ x, i.map (a x) = b (u.map x)) ∧
      ∀ t x, Qval_d A P R z G t x → Qval_d B Q S w H (u.map t) (i.map x) := by
  subst Q
  subst S
  subst w
  subst G
  obtain ⟨X,range⟩ := Rng
  exact common_lift_of_set_range ZA ZB u O g range a ga b gb

include cut sc rank vt in
/-- The actual restricted elementary lift and the actual common forcing
fit in the same lower-stage diagram. Its target rank embeds fully
into the larger cut's actual extension; the composed checked
j-square and both name-value maps are produced. -/
theorem join_relativized_lower_stage
    (ZD : (D).Models ZF) (ZE : (E).Models ZF) (ZK : (K).Models ZF)
    (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tX : N.mem (j T) (j X))
    (b : FullMap D K) (bval : ∀ x, (b.map x).val = c x.val)
    {P R z : (D).Domain} (O : Cond_order_d D P R z)
    (pV : M.mem P.val V) (rV : M.mem R.val V) (zV : M.mem z.val V)
    (smallP : M.CardinalLess I P.val δ)
    {A₀ : M.Domain} (pow : M.IsPowerSetOf A₀ P.val) (atT : M.mem A₀ T)
    (smallA : M.CardinalLess I A₀ δ)
    {H : (K).Domain → Prop} (g : Generic_d K (b.map P) (b.map R) (b.map z) H) :
    let u := actual_image_rank_inclusion nJ nX tX tt tr
    let jt : (D).Domain → (E).Domain :=
      fun x => ⟨j x.val,(Elementary.mem seed.el x.val T).mpr x.property⟩
    let G := H ∘ b.map
    let H' := Em_generic_d jt G
    let L := extension_l D ZD P R z G
    let B := extension_l E ZE (jt P) (jt R) (jt z) H'
    let F := extension_l K ZK (b.map P) (b.map R) (b.map z) H
    Generic_d E (jt P) (jt R) (jt z) H' ∧
    ∃ (move : L.Domain → B.Domain) (inc : FullMap B F),
      Elementary L B move ∧
      (∀ t x, Qval_d D P R z G t x → Qval_d E (jt P) (jt R) (jt z) H' (jt t) (move x)) ∧
      (∀ t x, Qval_d E (jt P) (jt R) (jt z) H' t x → Qval_d K (b.map P) (b.map R) (b.map z) H (u.map t) (inc.map x)) ∧
      ∃ (d : (D).Domain → L.Domain) (e : (E).Domain → B.Domain) (f : (K).Domain → F.Domain),
        (∀ x, Gval_d D P R z G x (d x)) ∧
        (∀ y, Gval_d E (jt P) (jt R) (jt z) H' y (e y)) ∧
        (∀ v, Gval_d K (b.map P) (b.map R) (b.map z) H v (f v)) ∧
        (∀ x, move (d x) = e (jt x)) ∧
        (∀ y, inc.map (e y) = f (u.map y)) ∧
        ∀ x, inc.map (move (d x)) = f (u.map (jt x)) := by
  intro u jt G H' L B F
  have literal (x : (D).Domain) (hx : M.mem x.val V) : u.map (jt x) = b.map x := by
    apply Subtype.ext
    change j x.val = (b.map x).val
    rw [bval]
    exact (cut.fixed seed sc rank vt hx).symm
  have contained v (hv : H v) := (g.proper v hv).1
  have same : H ∘ u.map = H' :=
    (critical_seed_same_pushed_generic seed cut sc rank vt nT nJ nX u (fun _ => rfl) b bval pV contained).symm
  have gen := g.ground_pull_l (ZF.modelsKP ZD) ZK.1 b.map b.inj b.full
  obtain ⟨generic,move,elm,vals,d,e,gd,ge,square⟩ :=
    relativized_seed_small_stage_lift seed cut.source tt nT nJ ZD ZE O smallP pow atT smallA gen
  have PEl : Elementary D E jt := elementary_actual_rank_restriction (ZFC.models_zf_l CM) (ZFC.models_zf_l CN) seed.el nT nJ
  have pe : Pe_d jt :=
    fun φ fc ρ => (PEl φ fc ρ (image_env_l jt ρ) (fun _ => rfl)).symm
  have O' := em_order_l ZD.1 ZE.1 jt pe O
  have OK := image_cond_order_l (ZF.modelsKP ZD) ZK.1 b.map b.inj b.full O
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨f,fc,_,_⟩ := check_map_l OK ZK g hp
  have gf x := (gval_check_map_l OK ZK g hp f fc x (f x)).mpr rfl
  obtain ⟨inc,checked,eval⟩ := respect_stage_inclusion ZE ZK u
    ⟨⟨j T,tX⟩,actual_image_rank_range nJ nX tX tt tr⟩ O'
    (literal P pV) (literal R rV) (literal z zV) g same e ge f gf
  exact ⟨generic,move,inc,elm,vals,eval,d,e,f,gd,ge,gf,square,checked,
    fun x => (congrArg inc.map (square x)).trans (checked (jt x))⟩

#print axioms critical_seed_same_pushed_generic
#print axioms join_relativized_lower_stage

end UltimateL.Intro.WeakCollapse
