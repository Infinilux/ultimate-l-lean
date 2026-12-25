import UltimateL_WoodinIssue30FrontOrder
/-!
# Dense requests as one set function with parameters in M
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


set_predicate Handled / handled_m (W π L G w A B t z) in M using I,Z.1,k,C :=
  ⟪∃ a x p E, Task(t,a,x,p,E) ∧ ∃ β ∈ L, ∃ P ∈ W, ∃ H,
    kpair0_sat_l(z,P,H) ∧ InFront(W,π,L,G,w,β,P,H) ∧ a ∈ β ∧
    GivenTable(W,A,P,H,x) ∧ p ∈ P ∧ (DenseFrom(B,E,p) → p ∈ H → ∃ r ∈ H, r ∈ E)⟫

include C in
theorem request_family (W π L G w A B T U : M.Domain) :
    ∃ V f, M.IsSetFunctionFromTo I f T V ∧
      ∀ t E, Entry_d M t E f → ∀ z, M.mem z E ↔ M.mem z U ∧
        Handled (C:=C) W π L G w A B t z := by
  obtainₛ V,power := ⟪𝒫(U)⟫
  obtainₛ (point) f,fn,law := ⟪t ∈ T ↦ E ∈ V |
    ∀ z, z ∈ E ↔ z ∈ U ∧ Handled(W,π,L,G,w,A,B,t,z)⟫ using I
  case value =>
    intro t _
    obtainₛ E,cut := ⟪z ∈ U | Handled(W,π,L,G,w,A,B,t,z)⟫ using I
    exact ⟨E,(power E).mpr (fun z h => ((cut z).mp h).1),cut,
      fun E' h => Z.1.eq_of_same_members _ _ (fun z => (cut z).trans (h z).symm)⟩
  exact ⟨V,f,fn,fun t E h => ((law t E).mp h).2⟩

namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

theorem handled_iff (hw : M.IsOmega w) (q : OnStages Φ) (test : ordinaryQ ∈ Φ)
    {A B a p E : D.left.Domain} {t z x : M.Domain}
    (sq : D.left.IsCartesianProduct (kp_pair_l s.native) A D.wLeft D.wLeft)
    (code : Task (M:=M) t a.val x p.val E.val) :
    Handled (C:=C) D.W D.P s.stages.l.val s.G w A.val B.val t z ↔
      ∃ (β P : D.left.Domain) (H : M.Domain), KPair_d M z P.val H ∧ s.Front β P H ∧
        D.left.mem a β ∧ ReadsReal D s.native H x ∧ D.left.mem p P ∧
        (DenseFrom B E p → M.mem p.val H → ∃ r, D.left.mem r E ∧ M.mem r.val H) := by
  constructor
  · rintro ⟨a',x',p',E',c,b,bl,P,pw,H,pair,fr,ab,read,pp,hit⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := task_unique (C:=C) code c
    let β : D.left.Domain := ⟨b,D.ground.trans _ s.stages.l.property _ bl⟩
    let R : D.left.Domain := ⟨P,pw⟩
    have h := (s.front_iff hw q test β R H).mp fr
    refine ⟨β,R,H,pair,h,ab,(s.read_iff (P:=R) sq h.1.2.1).mp read,pp,?_⟩
    intro dense ph
    obtain ⟨r,rh,re⟩ := hit ((Collapses.native_dense D B E p).mpr dense) ph
    exact ⟨⟨r,D.ground.trans _ E.property _ re⟩,re,rh⟩
  · rintro ⟨β,P,H,pair,h,ab,read,pp,hit⟩
    refine ⟨_,_,_,_,code,β.val,h.1.1,P.val,P.property,H,pair,
      (s.front_iff hw q test β P H).mpr h,ab,(s.read_iff (P:=P) sq h.1.2.1).mpr read,pp,?_⟩
    intro dense ph
    obtain ⟨r,re,rh⟩ := hit ((Collapses.native_dense D B E p).mp dense) ph
    exact ⟨r.val,rh,re⟩

end SmallFactor
#print axioms request_family
#print axioms SmallFactor.handled_iff
end UltimateL.Intro.WeakCollapse.Steel66
