import UltimateL_WoodinIssue30SelectTasks
/-!
# The internal order of exact ordinary prefixes

States are pairs of the condition carrier and the chosen filter. The
height is existential and need not be uniquely coded by the carrier.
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


set_predicate Lengthens / lengthens_m (z u) in M using Z.1 :=
  ⟪∃ B G P H, kpair0_sat_l(z,B,G) ∧ kpair0_sat_l(u,P,H) ∧
    P ⊆ B ∧ ∀ d, d ∈ H ↔ d ∈ P ∧ d ∈ G⟫

include C in
theorem lengthens_iff {z u B G P H : M.Domain}
    (r : KPair_d M z B G) (t : KPair_d M u P H) :
    Lengthens (M:=M) z u ↔ M.MemberSubset P B ∧ (∀ d, M.mem d H ↔ M.mem d P ∧ M.mem d G) := by
  constructor
  · rintro ⟨B',G',P',H',r',t',h⟩
    obtain ⟨rfl,rfl⟩ := I.injective r r'
    obtain ⟨rfl,rfl⟩ := I.injective t t'
    exact h
  · exact fun h => ⟨B,G,P,H,r,t,h⟩

namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)

def Fronts (U : M.Domain) : Prop :=
  ∀ z, M.mem z U ↔ ∃ (a P : D.left.Domain) (H : M.Domain), KPair_d M z P.val H ∧ s.Front a P H

theorem fronts (hw : M.IsOmega w) (q : OnStages Φ) (test : ordinaryQ ∈ Φ) :
    ∃ U, s.Fronts U := by
  let L := s.stages.l.val
  let W := D.W
  let G := s.G
  let j := D.P
  obtainₛ A,pow := ⟪𝒫(W)⟫
  obtainₛ B,prod := ⟪W × A⟫ using I
  obtainₛ U,cut := ⟪z ∈ B | ∃ a ∈ L, ∃ P ∈ W, ∃ H,
    kpair0_sat_l(z,P,H) ∧ InFront(W,j,L,G,w,a,P,H)⟫ using I
  refine ⟨U,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨_,a,al,P,pw,H,code,g⟩ := (cut z).mp hz
    let b : D.left.Domain := ⟨a,D.ground.trans _ s.stages.l.property _ al⟩
    let V : D.left.Domain := ⟨P,pw⟩
    exact ⟨b,V,H,code,(s.front_iff hw q test b V H).mp g⟩
  · rintro ⟨a,P,H,code,g⟩
    have sub : M.MemberSubset H W := fun d hd => D.ground.trans _ P.property _ (g.1.2.1 _ hd)
    exact (cut z).mpr ⟨(prod z).mpr ⟨P.val,P.property,H,(pow H).mpr sub,code⟩,
      a.val,g.1.1,P.val,P.property,H,code,(s.front_iff hw q test a P H).mpr g⟩

structure FrontOrder (U S : M.Domain) : Prop where
  fronts : s.Fronts U
  order : Cond_order_d M U S U
  below : ∀ a b, Entry_d M a b S ↔ M.mem a U ∧ M.mem b U ∧ Lengthens (M:=M) a b

theorem front_order {U : M.Domain} (h : s.Fronts U) : ∃ S, s.FrontOrder U S := by
  obtainₛ A,prod := ⟪U × U⟫ using I
  obtainₛ S,cut := ⟪d ∈ A | ∃ a b, kpair0_sat_l(d,a,b) ∧ Lengthens(a,b)⟫
  have law a b : Entry_d M a b S ↔ M.mem a U ∧ M.mem b U ∧ Lengthens (M:=M) a b := by
    constructor
    · rintro ⟨d,pair,hd⟩
      obtain ⟨h₀,x,y,r,l⟩ := (cut d).mp hd
      obtain ⟨rfl,rfl⟩ := I.injective pair r
      obtain ⟨x,hx,y,hy,p⟩ := (prod d).mp h₀
      obtain ⟨rfl,rfl⟩ := I.injective pair p
      exact ⟨hx,hy,l⟩
    · rintro ⟨ha,hb,l⟩
      obtain ⟨d,pair⟩ := I.total a b
      exact ⟨d,pair,(cut d).mpr ⟨(prod d).mpr ⟨a,ha,b,hb,pair⟩,a,b,pair,l⟩⟩
  refine ⟨S,h,⟨?_,?_,?_⟩,law⟩
  · intro a ha
    obtain ⟨_,P,H,p,f⟩ := (h a).mp ha
    exact (law _ _).mpr ⟨ha,ha,_,_,_,_,p,p,fun _ h' => h',
      fun _ => ⟨fun hd => ⟨f.1.2.1 _ hd,hd⟩,And.right⟩⟩
  · intro a b c ha _ hc ab bc
    obtain ⟨A,F,B,G,aa,bb,ba,cut₁⟩ := ((law _ _).mp ab).2.2
    obtain ⟨B',G',P,H,bb',cc,pb,cut₂⟩ := ((law _ _).mp bc).2.2
    obtain ⟨rfl,rfl⟩ := I.injective bb bb'
    refine (law _ _).mpr ⟨ha,hc,_,_,_,_,aa,cc,fun d hd => ba _ (pb _ hd),?_⟩
    intro d
    exact (cut₂ d).trans (and_congr_right fun hd => (cut₁ d).trans
      ⟨And.right,fun v => ⟨pb _ hd,v⟩⟩)
  · exact fun a _ e => (KP.mem_irrefl_d k U ((law a U).mp e).2.1).elim

end SmallFactor
#print axioms SmallFactor.fronts
#print axioms SmallFactor.front_order
end UltimateL.Intro.WeakCollapse.Steel66
