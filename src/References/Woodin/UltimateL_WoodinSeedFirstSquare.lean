import UltimateL_WoodinSeedCutForcing
import UltimateL_WoodinSeedPosetAlignment

/-! # One actual bounded-stage name quotient in both checked squares

The collapsed seed and the elementary lift are distinct. Below the
critical rank their clean forcing presentations and generic image
agree. A set-sized source rank therefore has genuine full maps into
both first extensions, with one common source name quotient.
-/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}
variable {C : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ZN" => ZFC.models_zf_l CN

private theorem common_lift_renamed {S : Structure.{u}} {Q : Structure.{v}}
    (ZS : S.Models ZF) (ZQ : Q.Models ZF) (e : FullMap S Q) {X : Q.Domain}
    (range : ∀ y, Q.mem y X ↔ ∃ x, e.map x = y)
    {P U : S.Domain} (O : Cond_order_d S P U P)
    {B R : Q.Domain} (sameB : e.map P = B) (sameR : e.map U = R)
    {H : Q.Domain → Prop} (gen : Generic_d Q B R B H)
    {G : S.Domain → Prop} (sameG : H ∘ e.map = G)
    (a : S.Domain → (extension_l S ZS P U P G).Domain)
    (ha : ∀ x, Gval_d S P U P G x (a x))
    (b : Q.Domain → (extension_l Q ZQ B R B H).Domain)
    (hb : ∀ y, Gval_d Q B R B H y (b y)) :
    ∃ i : FullMap (extension_l S ZS P U P G) (extension_l Q ZQ B R B H),
      ∀ x, i.map (a x) = b (e.map x) := by
  subst B
  subst R
  subst G
  obtain ⟨i,comm,_⟩ := common_lift_of_set_range ZS ZQ e O gen range a ha b hb
  exact ⟨i,comm⟩

/-- The rank-side pullbacks of the actual two generic filters agree.
Membership in the clean carrier suffices: the two maps need not
agree on the rest of the rank. -/
theorem seed_cut_pull_generic_eq
    {δ T V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T j s)
    (cut : CutCopy M N T j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
    (a : FullMap D M) (b : FullMap D N)
    (copy : ∀ d, b.map d = c (a.map d))
    {P : D.Domain} (pV : M.mem (a.map P) V)
    {H : M.Domain → Prop} (contained : ∀ p, H p → M.mem p (a.map P)) :
    Em_generic_d j H ∘ b.map = H ∘ a.map := by
  have peq : b.map P = j (a.map P) := (copy P).trans (cut.fixed h sc rank vt pV)
  have agree p (hp : D.mem p P) : b.map p = j (a.map p) :=
    (copy p).trans (cut.fixed h sc rank vt (v_transitive_l I rank _ pV _ (a.mem.mpr hp)))
  funext p
  apply propext
  constructor
  · rintro ⟨x,hx,ex⟩
    have bp : N.mem (b.map p) (b.map P) := by
      rw [← ex, peq]
      exact (Elementary.mem h.el x (a.map P)).mpr (contained x hx)
    change H (a.map p)
    exact h.inj (ex.trans (agree p (b.mem.mp bp))) ▸ hx
  · intro hp
    exact ⟨a.map p,hp,(agree p (a.mem.mp (contained _ hp))).symm⟩

/-- Genuine simultaneous full extensions of the two checked rank maps
through a clean bounded forcing. The target filter is the elementary
image of the ground generic, as supplied by the actual bounded Lévy
lift; it is not a second freely chosen generic. -/
theorem first_checked_seed_square
    (ZD : D.Models ZF) {δ T V : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
    (h : UltimateL.CaptureModel.Seed C CN δ T j s)
    (cut : CutCopy M N T j s W π σ c)
    (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
    (a : FullMap D M) (b : FullMap D N) (rangeA : ∀ y, M.mem y T ↔ ∃ x, a.map x = y)
    (rangeB : ∀ y, N.mem y W ↔ ∃ x, b.map x = y)
    (copy : ∀ d, b.map d = c (a.map d))
    {P U : D.Domain} (O : Cond_order_d D P U P)
    (pV : M.mem (a.map P) V) (uV : M.mem (a.map U) V)
    {H : M.Domain → Prop} (gen : Generic_d M (a.map P) (a.map U) (a.map P) H)
    (lift : Generic_d N (j (a.map P)) (j (a.map U)) (j (a.map P)) (Em_generic_d j H)) :
    let L := extension_l D ZD P U P (H ∘ a.map)
    let E := extension_l M Z (a.map P) (a.map U) (a.map P) H
    let F := extension_l N ZN (j (a.map P)) (j (a.map U)) (j (a.map P)) (Em_generic_d j H)
    ∀ (m : M.Domain → E.Domain) (n : N.Domain → F.Domain),
      (∀ x, Gval_d M (a.map P) (a.map U) (a.map P) H x (m x)) →
      (∀ y, Gval_d N (j (a.map P)) (j (a.map U)) (j (a.map P)) (Em_generic_d j H) y (n y)) →
      ∃ (l : D.Domain → L.Domain) (i : FullMap L E) (k : FullMap L F),
        (∀ d, Gval_d D P U P (H ∘ a.map) d (l d)) ∧
        ∀ d, i.map (l d) = m (a.map d) ∧ k.map (l d) = n (c (a.map d)) := by
  intro L E F m n gm gn
  have g := gen.ground_pull_l (ZF.modelsKP ZD) Z.1 a.map a.inj a.full
  obtain ⟨d,hd⟩ := g.inhabited
  obtain ⟨l,lck,_,_⟩ := check_map_l O ZD g hd
  have gl x := (gval_check_map_l O ZD g hd l lck x (l x)).mpr rfl
  obtain ⟨i,ci,_⟩ := common_lift_of_set_range ZD Z a O gen rangeA l gl m gm
  have peq : b.map P = j (a.map P) := (copy P).trans (cut.fixed h sc rank vt pV)
  have ueq : b.map U = j (a.map U) := (copy U).trans (cut.fixed h sc rank vt uV)
  have geq := seed_cut_pull_generic_eq h cut sc rank vt a b copy pV
    (fun x hx => (gen.proper x hx).1)
  obtain ⟨k,ck⟩ := common_lift_renamed ZD ZN b rangeB O peq ueq lift geq l gl n gn
  exact ⟨l,i,k,gl,fun d => ⟨ci d,(ck d).trans (congrArg n (copy d))⟩⟩

#print axioms seed_cut_pull_generic_eq
#print axioms first_checked_seed_square

end UltimateL.Intro.WeakCollapse
