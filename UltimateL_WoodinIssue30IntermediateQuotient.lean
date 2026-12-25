import UltimateL_WoodinIssue30EveryPrefix
/-!
# The ordinary initial extension is an actual intermediate model

The same tower quotient supplies a small second forcing. The induced
full map sends the initial generic to its previously identified value,
not just to a different generic over the same ground.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}

variable {C} {K : N.Models KP} {x y : M.Domain}
local_alias "J₀" => kp_pair_l K


open UltimateL.Sealing OrdinaryTailProof
namespace TowerView
variable {g h : M.Domain → Prop} (u : TowerView C w δ V P g)

def Factors {A S : M.Domain} (O : Cond_order_d M A S A) (gen : Generic_d M A S A h) : Prop :=
  let L := extension_l M Z A S A h
  let z := preserves_zf_l O Z gen
  ∃ (i : FullMap M L), (∀ x, Gval_d M A S A h x (i.map x)) ∧
    ∃ (B R : L.Domain) (K : L.Domain → Prop), Cond_order_d L B R B ∧
      L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B (i.map δ) ∧ Generic_d L B R B K ∧
      Miso_over_d (extension_l L z B R B K) u.ext
        (fun a => Gval_d L B R B K (i.map a)) (Gval_d M P u.order P g)

theorem factors {A S : M.Domain} (O : Cond_order_d M A S A)
    (gen : Generic_d M A S A h) (size : M.CardinalLessOrEqual I P δ)
    {Y : u.ext.Domain} (sub : u.ext.MemberSubset Y (u.j.map A))
    (read : ∀ p, u.ext.mem (u.j.map p) Y ↔ h p) : u.Factors O gen := by
  obtain ⟨τ,_,ty⟩ := value_name_l Y
  have eq : (fun p => u.ext.mem (u.j.map p) Y) = h := funext (fun p => propext (read p))
  obtain rfl := eq
  obtain ⟨_,_,k',ki,kf,_,kg,_,_,_,B,_,od,gd,_,_,dense,sm,iso⟩ :=
    cr_shell_quotient_l Z u.po O u.limit.1 size u.generic u.unit
      u.j.map u.j.inj u.j.full u.check ty sub gen
  obtain ⟨R,L,ord,lg,over⟩ := issue30_dense_restrict (preserves_zf_l O Z gen) od gd dense
  exact ⟨⟨k',ki,kf⟩,kg,B,R,L,ord,sm,lg,(over.comp_l k').trans_l iso⟩

theorem Factors.include_value {u : TowerView C w δ V P g} {A S : M.Domain}
    {O : Cond_order_d M A S A} {gen : Generic_d M A S A h}
    (f : u.Factors O gen) {Y : u.ext.Domain} (sub : u.ext.MemberSubset Y (u.j.map A))
    (read : ∀ p, u.ext.mem (u.j.map p) Y ↔ h p) :
    let L := extension_l M Z A S A h
    ∃ (i : FullMap M L) (j : FullMap L u.ext) (H : L.Domain),
      (∀ x, Gval_d M A S A h x (i.map x)) ∧ (∀ x, j.map (i.map x) = u.j.map x) ∧
      (∀ y, L.mem y H ↔ ∃ p, h p ∧ i.map p = y) ∧ j.map H = Y := by
  intro L
  let z := preserves_zf_l O Z gen
  obtain ⟨i,ig,B,R,K,ob,_,kgen,iso⟩ := f
  obtain ⟨φ,over⟩ := iso_to_full iso
  obtain ⟨r,kr⟩ := kgen.inhabited
  obtain ⟨l,check,full,inj⟩ := check_map_l ob z kgen kr
  let j := (show FullMap L (extension_l L z B R B K) from ⟨l,inj,full⟩).composed φ
  have sq x : j.map (i.map x) = u.j.map x :=
    ((over x _).mp ((gval_check_map_l ob z kgen kr l check _ _).mpr rfl)).unique_l
      u.po Z u.generic (u.ground x)
  obtain ⟨H,hit,_⟩ := Generic_d.value_set_l Z O gen i.map ig
  refine ⟨i,j,H,ig,sq,hit,?_⟩
  apply (ZFC.models_zf_l u.zfc).1.eq_of_same_members
  intro y
  constructor
  · intro hy
    obtain ⟨d,dh,rfl⟩ := (j.full H y).mp hy
    obtain ⟨p,hp,rfl⟩ := (hit d).mp dh
    rw [sq]
    exact (read p).mpr hp
  · intro hy
    obtain ⟨p,_,rfl⟩ := (u.j.full A y).mp (sub y hy)
    exact (j.full H _).mpr ⟨i.map p,(hit _).mpr ⟨p,(read p).mp hy,rfl⟩,sq p⟩

end TowerView
#print axioms TowerView.factors
#print axioms TowerView.Factors.include_value
end UltimateL.Intro.WeakCollapse.Steel66
