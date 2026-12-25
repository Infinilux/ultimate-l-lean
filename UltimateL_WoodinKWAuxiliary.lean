import UltimateL_WoodinKWRequirements
import UltimateL_WoodinKWInterleave

/-! The auxiliary generic is over the *exterior*. Apart from ordinary
forcing genericity, its union hits the old dense sets and its members
supply cofinally many actual stages and every desired real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 840000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.ProductLevy
variable {R : M.Domain} (real : Baire_d J w R)
  (birth : ∀ x, M.mem x R → GhKWCollapseBirth C e Ω x)


theorem gh_kw_enum {X Y : Type} (i : X → Y) (inj : Function.Injective i)
    (cnt : ∃ f : Nat → Y,Function.Surjective f) (A : X → Prop) (ne : ∃ x,A x) :
    ∃ g : Nat → X,(∀ n,A (g n)) ∧ ∀ x,A x → ∃ n,g n=x := by
  obtain ⟨f,onto⟩ := cnt
  obtain ⟨a,ha⟩ := ne
  have choice (n : Nat) : ∃ x,A x ∧ ∀ y,A y → f n=i y → x=y := by
    by_cases h : ∃ y,A y ∧ f n=i y
    · obtain ⟨y,hy,fy⟩ := h
      exact ⟨y,hy,fun z _ fz => inj (fy.symm.trans fz)⟩
    · exact ⟨a,ha,fun y hy fy => (h ⟨y,hy,fy⟩).elim⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice choice
  refine ⟨g,fun n => (hg n).1,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := onto (i x)
  exact ⟨n,(hg n).2 x hx hn⟩

def GhKWUnion (H : M.Domain → Prop) (p : N.Domain) : Prop :=
  ∃ F,H F ∧ M.mem (e.map p) F

def GhKWSees (Ω : M.Domain) (v : N.Domain) (H : M.Domain → Prop) (x : M.Domain) : Prop :=
  ∃ F,H F ∧ ∃ α K₀ Q T U, GhKWStage C e (Ω:=Ω) v α K₀ Q T U ∧
    (∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y) ∧
    ∃ l : FullMap (extension_l N W Q T Q U) M,
      (∀ b y,Gval_d N Q T Q U b y → l.map y = e.map b) ∧ ∃ t,l.map t=x

include small real birth
theorem gh_kw_auxiliary {v δ K₁ P S : N.Domain} {B O : M.Domain}
    (hw : N.IsOmega v) (frame : GhKWPrefixOrder C e Ω v B O)
    (high : Levy W v δ K₁ P S) (height : e.map δ=Ω)
    (cnt : ∃ f : Nat → M.Domain,Function.Surjective f) :
    ∃ H,Generic_d M B O B H ∧
      (∀ D,Dense_set_d N P S P D → ∃ p,GhKWUnion e H p ∧ N.mem p D) ∧
      (∀ a,N.mem a δ → ∃ F,H F ∧ ∃ α K₀ Q T U,N.mem a α ∧
        GhKWStage C e (Ω:=Ω) v α K₀ Q T U ∧ (∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y)) ∧
      ∀ x,M.mem x R → GhKWSees C e Ω v H x := by
  have wd : N.mem v δ := by
    apply e.mem.mp
    rw [height,(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact (small.one.2 w (small.nat.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  have dp : Dense_set_d N P S P P :=
    ⟨fun a ha => ⟨ha,fun eq => KP.mem_irrefl_d (ZF.modelsKP W) P (eq ▸ ha)⟩,
      fun a ha nz => ⟨a,below_refl_l (Levy.poset W high) ha nz,ha⟩⟩
  obtain ⟨r,rf,_⟩ := ZF.exists_identityBijection Z J w
  obtain ⟨x,hx,ox⟩ := gh_kw_enum id (fun _ _ h => h) cnt (fun y => M.mem y R)
    ⟨r,(real.2 r).mpr rf.1⟩
  obtain ⟨a,ha,oa⟩ := gh_kw_enum e.map e.inj cnt (fun i => N.mem i δ) ⟨v,wd⟩
  obtain ⟨d,hd,od⟩ := gh_kw_enum e.map e.inj cnt (Dense_set_d N P S P) ⟨P,dp⟩
  obtain ⟨H,g,job⟩ := gh_kw_interleave Z frame.order cnt
    (gh_kw_prefix_nonempty Z C e small hw frame)
    (fun n => GhKWJob C e Ω v (d n) (a n) (x n))
    (fun n _ hf => gh_kw_requirements Z C e small real birth hw frame high height
      (hd n) (ha n) (hx n) hf)
  refine ⟨H,g,?_,?_,?_⟩
  · intro D dense
    obtain ⟨n,rfl⟩ := od D dense
    obtain ⟨F,hf,⟨p,pf,pd⟩,_⟩ := job n
    exact ⟨p,⟨F,hf,pf⟩,pd⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := oa i hi
    obtain ⟨F,hf,_,α,K₀,Q,T,U,lt,st,read,_⟩ := job n
    exact ⟨F,hf,α,K₀,Q,T,U,lt,st,read⟩
  · intro y yr
    obtain ⟨n,rfl⟩ := ox y yr
    obtain ⟨F,hf,_,α,K₀,Q,T,U,_,st,read,seen⟩ := job n
    exact ⟨F,hf,α,K₀,Q,T,U,st,read,seen⟩

#print axioms gh_kw_auxiliary
end UltimateL.Intro.RankMarker
