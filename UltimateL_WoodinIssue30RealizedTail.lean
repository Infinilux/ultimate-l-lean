import UltimateL_WoodinIssue30CheckedFront
/-!
# From the prescribed collapse filter to the original ordinary interval

This transports the very filter from the upper tower, not a new generic
obtained by enumerating the lower structure.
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

open UltimateL.Sealing
open OrdinaryTailProof
variable {O : Structure.{v}} {i : FullMap M O} {J₀' : O.Models ZF}
  {Q S F : M.Domain} {g₀ g₁ : M.Domain → Prop}

variable {α β κ Ka Pa Ua Kb Pb Ub : M.Domain}

theorem realized_tail (C : M.Models ZFC) (z : N.Models ZF) (zo : O.Models ZF)
    (j : FullMap M N) (base : Levy Z w α Ka Pa Ua) (high : Levy Z w β Kb Pb Ub)
    (hw : M.IsOmega w) (ob : M.IsOrdinal β) (card : M.IsUncountableCardinal I w κ)
    (succ : M.SuccessorOf β κ) (ak : M.MemberSubset α κ)
    (space : Fseq_space_d I w κ A) {r : N.Domain}
    (seq : Cond_order_d N (j.map A) r (j.map A))
    (ord : ∀ p q, Entry_d N p q r ↔ N.mem p (j.map A) ∧ N.mem q (j.map A) ∧ N.MemberSubset q p)
    (gen : Generic_d N (j.map A) r (j.map A) (Em_generic_d j.map g₀))
    (live : Realized i g₀) :
    ∃ B S, OrdinaryTail Ka Pb B S ∧ ∃ g : M.Domain → Prop, Realized i g ∧
      Generic_d N (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g) ∧
      Miso_over_d (extension_l N z (j.map A) r (j.map A) (Em_generic_d j.map g₀))
        (extension_l N z (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g))
        (Gval_d N (j.map A) r (j.map A) (Em_generic_d j.map g₀))
        (Gval_d N (j.map B) (j.map S) (j.map B) (Em_generic_d j.map g)) := by
  obtain ⟨K,P,U,mid⟩ := levy_exists Z w κ
  obtain ⟨Bm,Sm,first⟩ := ordinary_tail_exists C Ka P
  obtain ⟨Br,Sr,last⟩ := ordinary_tail_exists C K Pb
  obtain ⟨B,S,tail⟩ := ordinary_tail_exists C Ka Pb
  obtain ⟨A',T,sp,po,read⟩ := fseq_collapse_order_l Z hw κ
  have eq : A' = A := Z.1.eq_of_same_members _ _ (fun x => (sp x).trans (space x).symm)
  subst A'
  obtain ⟨F,d⟩ := ordinary_whole_tail_dense C base mid high first last tail hw ob card succ ak space po read
  have m := checked_graph (C:=C) z j d read ord
  obtain ⟨b,hb,top⟩ := middle_top C hw high tail
  have up (p : N.Domain) (hp : N.mem p (j.map B)) : Entry_d N p (j.map b) (j.map S) := by
    obtain ⟨a,ha,rfl⟩ := (j.full B p).mp hp
    exact (link_entry k z.1 j a b S).mp (top a ha)
  have O' := image_cond_order_l k z.1 j.map j.inj j.full (tail.poset C)
  obtain ⟨gg,iso⟩ := m.push_extension_l z seq O' (j.mem.mpr hb) up gen
  rw [closed_push (C:=C) z j] at gg iso
  exact ⟨B,S,tail,_,live.push (C:=C) zo d,gg,iso⟩

#print axioms realized_tail
end UltimateL.Intro.WeakCollapse.Steel66
