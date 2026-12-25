import UltimateL_WoodinIssue30SmallQuotient

/-!
# Issue 30: the two semantic tests of the tree-production lemma

The first forcing has size bounded by an ordinal below δ, the second
has size at most the checked δ. The formula is evaluated on old
parameters and a real of the first extension. In the tower test only
the ordinary ground parameters are checked on the extension side;
the tower side uses their elementary images. No generic correctness
of a countable hull occurs in either test.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


def Issue30TwoStep {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  ∀ P V : M.Domain, (∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I P μ) →
    ∀ (O : Cond_order_d M P V P) (H : M.Domain → Prop) (g : Generic_d M P V P H),
      let F := extension_l M Z P V P H
      let ZF₀ := preserves_zf_l O Z g
      ∀ k : M.Domain → F.Domain, (∀ d, Gval_d M P V P H d (k d)) →
      ∀ D U : F.Domain, F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) D (k δ) →
      Cond_order_d F D U D → ∀ L : F.Domain → Prop, Generic_d F D U D L →
      ∀ j : F.Domain → (extension_l F ZF₀ D U D L).Domain, (∀ d, Gval_d F D U D L d (j d)) →
      ∀ y, Fn0_d (k w) (k w) y →
        (φ.denote (image_env_l k a) y ↔ φ.denote (image_env_l j (image_env_l k a)) (j y))

def Issue30TowerTest {n : Nat} (φ : UnarySchema n) (a : Env M n) (w δ : M.Domain) : Prop :=
  ∀ W Q T : M.Domain, V_d I δ W → Ct_carrier_d I w W Q →
    ∀ (ord : ∀ d e, Entry_d M d e T ↔ M.mem d Q ∧ M.mem e Q ∧ Ft_le_d d e)
      (G : M.Domain → Prop) (g : Generic_d M Q T Q G),
      let E := extension_l M Z Q T Q G
      let N := ft_structure_l Z ord g
      ∀ i : M.Domain → E.Domain, (∀ d, Gval_d M Q T Q G d (i d)) →
      ∀ π : N.Domain → E.Domain, (∀ d, Ct_copy_d C ord g i d (π d)) →
      ∀ η : Env N n, (∀ j, Ft_image_d Z ord g (a.bound j) (η.bound j)) →
      ∀ x, Fn0_d (i w) (i w) (π x) →
        (φ.denote (image_env_l i a) (π x) ↔ φ.denote η x)

def Issue30Defines {n : Nat} (φ : UnarySchema n) (a : Env M n) (w A : M.Domain) : Prop :=
  ∀ x, Fn0_d w w x → (M.mem x A ↔ φ.denote a x)

private def issue30Cols (n : Nat) : Fin (n+1) → Term (n+3) :=
  Fin.cases .newest (fun i => .bound ⟨i.val + 3,by omega⟩)

private noncomputable def issue30Def_m {n : Nat} (φ : UnarySchema n) : Formula 1 (n+2) :=
  .forallE (.imp (fn0_m (.bound 1) (.bound 1) .newest)
    (.iff (.mem .newest (.bound 2)) (φ.code.erase.bind (issue30Cols n))))

private theorem issue30Def_closed {n : Nat} (φ : UnarySchema n) : (issue30Def_m φ).FreeClosed :=
  ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,⟨⟨rfl,rfl⟩,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases rfl (fun _ => rfl)) _).mpr
      φ.code.closed⟩⟩

private theorem issue30Def_sat (z : M.Models ZF) {n : Nat} (φ : UnarySchema n)
    (a : Env M n) (w A : M.Domain) :
    Formula.satisfies ((a.push A).push w) (issue30Def_m φ) ↔ Issue30Defines φ a w A := by
  simp only [issue30Def_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    fn0_sat_l z.1,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_bind]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply iff_congr Iff.rfl
  apply Iff.trans _ (UnarySchema.denote_iff φ a x).symm
  exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))

set_option maxHeartbeats 650000 in
theorem issue30_image_reads {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ W Q T A : M.Domain} (hw : M.IsOmega w)
    (rank : V_d I δ W) (carrier : Ct_carrier_d I w W Q)
    (ord : ∀ d e, Entry_d M d e T ↔ M.mem d Q ∧ M.mem e Q ∧ Ft_le_d d e)
    {G : M.Domain → Prop} (g : Generic_d M Q T Q G)
    (defn : Issue30Defines φ a w A) (tower : Issue30TowerTest C φ a w δ) :
    let E := extension_l M Z Q T Q G
    let N := ft_structure_l Z ord g
    ∀ i : M.Domain → E.Domain, (∀ d, Gval_d M Q T Q G d (i d)) →
    ∀ π : N.Domain → E.Domain, Function.Injective π →
      (∀ d y, E.mem y (π d) ↔ ∃ x, N.mem x d ∧ π x = y) →
      (∀ d, Ct_copy_d C ord g i d (π d)) →
    ∀ A' : N.Domain, Ft_image_d Z ord g A A' →
    ∀ x, Fn0_d (i w) (i w) (π x) → (φ.denote (image_env_l i a) (π x) ↔ N.mem x A') := by
  intro E N i ground π pi pf copies A' ai x fx
  let ref := carrier.refines_l I
  have ZN := ZFC.models_zf_l (ft_models_zfc_l C hw rank ref ord g)
  have ZE := preserves_zf_l (ct_order_l Z carrier ord) Z g
  obtain ⟨w',wi⟩ := ft_image_total_l Z ord g w
  have image (j : Fin n) := ft_image_total_l Z ord g (a.bound j)
  obtain ⟨v,iv⟩ := Classical.axiomOfChoice image
  let η : Env N n := ⟨v,fun _ => A'⟩
  have imgs : ∀ j, Ft_image_d Z ord g (((a.push A).push w).bound j) (((η.push A').push w').bound j) :=
    Fin.cases wi (Fin.cases ai iv)
  have named := (ft_project_elementary_l C hw rank ref ord g _ (issue30Def_closed φ)
    ((a.push A).push w) ((η.push A').push w') imgs).mpr ((issue30Def_sat Z φ a w A).mpr defn)
  have hωN : N.IsOmega w' := by
    let r : Env M 1 := ⟨fun _ => w,fun _ => w⟩
    let t : Env N 1 := ⟨fun _ => w',fun _ => w'⟩
    exact (Formula.satisfies_isOmega_iff t .newest).mp
      ((ft_project_elementary_l C hw rank ref ord g _ (by simp -implicitDefEqProofs) r t
        (fun _ => wi)).mpr ((Formula.satisfies_isOmega_iff r .newest).mpr hw))
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨j,jc,jf,ji⟩ := check_map_l (ct_order_l Z carrier ord) Z g hb
  have eq : j = i := funext fun d => (gval_check_map_l (ct_order_l Z carrier ord) Z g hb j jc d (i d)).mp (ground d)
  subst j
  have ew := (image_omega_kp_l π pi pf ZN (ZF.modelsKP ZE) hωN).eq_l ZE.1
    (image_omega_kp_l i ji jf Z (ZF.modelsKP ZE) hw)
  have fx' : Fn0_d w' w' x := by
    have fx₀ : Fn0_d (π w') (π w') (π x) := by simpa only [ew] using fx
    transferₛ from fx₀ via π using [ZN.1]
  exact (tower W Q T rank carrier ord G g i ground π copies η iv x fx).trans
    (((issue30Def_sat ZN φ η w' A').mp named) x fx').symm


set_option maxHeartbeats 900000 in
theorem issue30_two_step_reads {n : Nat} {φ : UnarySchema n} {a : Env M n}
    {w δ P V Q T : M.Domain} (agree : Issue30TwoStep C φ a w δ)
    (small : ∃ μ, M.mem μ δ ∧ M.CardinalLessOrEqual I P μ)
    (o : Cond_order_d M P V P) {H : M.Domain → Prop} (g : Generic_d M P V P H)
    (O : Cond_order_d M Q T Q) {G : M.Domain → Prop} (big : Generic_d M Q T Q G) :
    let F := extension_l M Z P V P H
    let E := extension_l M Z Q T Q G
    let ZF₀ := preserves_zf_l o Z g
    ∀ i : M.Domain → E.Domain, (∀ d, Gval_d M Q T Q G d (i d)) →
      ∀ k : M.Domain → F.Domain, (∀ d, Gval_d M P V P H d (k d)) →
      ∀ D U L, Cond_order_d F D U D → F.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZF₀)) D (k δ) →
      Generic_d F D U D L →
      Miso_over_d (extension_l F ZF₀ D U D L) E
        (fun d => Gval_d F D U D L (k d)) (Gval_d M Q T Q G) →
      ∃ l : F.Domain → E.Domain, Function.Injective l ∧
        (∀ d z, E.mem z (l d) ↔ ∃ u, F.mem u d ∧ l u = z) ∧
        (∀ d, l (k d) = i d) ∧
        ∀ y, Fn0_d (k w) (k w) y →
          (φ.denote (image_env_l k a) y ↔ φ.denote (image_env_l i a) (l y)) := by
  intro F E ZF₀ i ig k kg D U L ord size gen iso
  let F' := extension_l F ZF₀ D U D L
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨j,jc,jf,ji⟩ := check_map_l ord ZF₀ gen hp
  have jg d := (gval_check_map_l ord ZF₀ gen hp j jc d (j d)).mpr rfl
  obtain ⟨m,rel,mi,onto,fixed⟩ := iso
  have mf d y : E.mem y (m d) ↔ ∃ x, F'.mem x d ∧ m x = y := by
    constructor
    · intro hx
      obtain ⟨x,hx'⟩ := onto y
      rw [← hx'] at hx
      exact ⟨x,(rel x d).mpr hx,hx'⟩
    · rintro ⟨z,hz,rfl⟩
      exact (rel z d).mp hz
  have base (d : M.Domain) : m (j (k d)) = i d :=
    ((fixed d (j (k d))).mp (jg (k d))).unique_l O Z big (ig d)
  refine ⟨m ∘ j,mi.comp ji,image_full_comp_l j m jf mf,base,fun y fy => ?_⟩
  apply (agree P V small o H g k kg D U size ord L gen j jg y fy).trans
  let η := (image_env_l j (image_env_l k a)).push (j y)
  apply (UnarySchema.denote_iff φ _ _).trans
  apply (formula_image_l m onto rel φ.code.erase η).trans
  apply Iff.trans _ (UnarySchema.denote_iff φ _ _).symm
  exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun q => base (a.bound q))))

#print axioms issue30_two_step_reads

#print axioms issue30_image_reads
end UltimateL.Intro.WeakCollapse
