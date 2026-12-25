import UltimateL_WoodinIssue30TailForcing
/-!
# The actual full generics agree on fixed statements with old parameters

The necessary hypothesis is equality of the two actual restrictions
at the chosen cardinal, not just that each is generic there.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

open ProductLevy
variable {o r s : M.Domain}
variable {G : M.Domain → Prop}
variable {H : M.Domain → Prop}

local_alias "MG" => extension_l M Z P R P G
local_alias "MH" => extension_l M Z P R P H

theorem cofinal_of_woodins (h : Unbounded C δ) : CofinalCardinals C δ := by
  intro a ad
  obtain ⟨κ,kd,ak,_,_,_,_,reg,_⟩ := h a ad
  exact ⟨κ,kd,reg.isCardinal,ak⟩

theorem bounded_truth (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (cof : CofinalCardinals C δ)
    (small : Levy Z w κ A B S) (card : M.IsCardinal I κ) (kd : M.mem κ δ)
    (gen : Generic_d M P R P G) (orig : Generic_d M P R P H)
    (agree : ∀ a, M.mem a B → (G a ↔ H a))
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (η : Env MG n) (θ : Env MH n)
    (params : ∀ i,
      (ReadsStar C w δ P R G (η.bound i) ∧ ReadsStar C w δ P R H (θ.bound i)) ∨
      ∃ t, Name_d M B t ∧ Qval_d M P R P G t (η.bound i) ∧ Qval_d M P R P H t (θ.bound i)) :
    Formula.satisfies η φ ↔ Formula.satisfies θ φ := by
  obtain ⟨o,empty⟩ := KP.exists_empty k
  obtain ⟨r,star⟩ := name_exists Z L hw empty od
  have names (i : Fin n) : ∃ t, (t = r ∨ Name_d M B t) ∧
      Qval_d M P R P G t (η.bound i) ∧ Qval_d M P R P H t (θ.bound i) := by
    rcases params i with ⟨x,y⟩|⟨t,nt,x,y⟩
    · exact ⟨r,Or.inl rfl,StarName.read C L hw od cof empty star gen x,
        StarName.read C L hw od cof empty star orig y⟩
    · exact ⟨t,Or.inr nt,x,y⟩
  let ρ : Env M n := ⟨fun i => Classical.choose (names i),fun _ => o⟩
  have prop (i) := Classical.choose_spec (names i)
  have left := StarName.tail_truth Z L hw od small card kd empty star gen φ closed ρ
    (fun i => (prop i).1) η (fun i => (prop i).2.1)
  have right := StarName.tail_truth Z L hw od small card kd empty star orig φ closed ρ
    (fun i => (prop i).1) θ (fun i => (prop i).2.2)
  exact left.trans ((exists_congr fun a =>
    and_congr_right fun ha => and_congr (agree a ha) Iff.rfl).trans right.symm)

/-- From equality of restrictions construct the two real inclusion maps.
Any parameters read from a common object are then allowed, not just reals. -/
theorem common_extension_truth (L : Levy Z w δ K P R) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (cof : CofinalCardinals C δ)
    (small : Levy Z w κ A B S) (card : M.IsCardinal I κ) (kd : M.mem κ δ)
    (gen : Generic_d M P R P G) (orig : Generic_d M P R P H)
    (agree : ∀ a, M.mem a B → (G a ↔ H a)) :
    let U := fun a => M.mem a B ∧ G a
    Generic_d M B S B U ∧ ∃ i j, Keep Z B S P R U G i ∧ Keep Z B S P R U H j ∧
      ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (η : Env MG n) (θ : Env MH n),
        (∀ k, (ReadsStar C w δ P R G (η.bound k) ∧ ReadsStar C w δ P R H (θ.bound k)) ∨
          ∃ a, i a = η.bound k ∧ j a = θ.bound k) →
        (Formula.satisfies η φ ↔ Formula.satisfies θ φ) := by
  intro U
  have eq : (fun a => M.mem a B ∧ H a) = U :=
    funext fun a => propext (and_congr_right fun h => (agree a h).symm)
  obtain ⟨gu,i,ki⟩ := levy_step C small L card.1 (od.transitive κ kd) hw gen
  have second := levy_step C small L card.1 (od.transitive κ kd) hw orig
  dsimp only at second
  rw (config := { transparency := .all }) [eq] at second
  obtain ⟨_,j,kj⟩ := second
  refine ⟨gu,i,j,ki,kj,?_⟩
  intro n φ closed η θ par
  apply bounded_truth C L hw od cof small card kd gen orig agree φ closed η θ
  intro l
  rcases par l with st|⟨a,ia,ja⟩
  · exact .inl st
  obtain ⟨t,nt,v⟩ := value_name_l a
  exact .inr ⟨t,nt,ia ▸ ki.values a t v,ja ▸ kj.values a t v⟩

#print axioms common_extension_truth
#print axioms cofinal_of_woodins
#print axioms bounded_truth
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
