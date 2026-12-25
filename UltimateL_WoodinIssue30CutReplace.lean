import UltimateL_WoodinIssue30SplitImage
/-!
# What a common tail says about an actual bounded stage

A new front is sufficient to reconstruct the new bounded filter.
All cuts in this statement are taken on the actual shared conditions.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
namespace SmallStep
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
  (j : FullMap M N) {w δ A B P R : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
open OrdinaryTailProof
variable {f t g : M.Domain → Prop}

def cut (P : M.Domain) (g : M.Domain → Prop) := fun p => M.mem p P ∧ g p

include W in
theorem realize_cut (h : Realized j g) (P : M.Domain) : Realized j (cut P g) := by
  obtain ⟨H,val⟩ := h
  let Q := j.map P
  obtainₛ X,read := ⟪x ∈ H | x ∈ Q⟫
  refine ⟨X,fun x => (read x).trans ?_⟩
  rw [val]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,q⟩
    exact ⟨p,⟨j.mem.mp q,hp⟩,rfl⟩
  · rintro ⟨p,⟨q,hp⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,j.mem.mpr q⟩

theorem cut_pull {g' : N.Domain → Prop} :
    cut (j.map P) g' ∘ j.map = cut P (g' ∘ j.map) := by
  funext x
  exact propext (and_congr_left' j.mem)

theorem realized_pull {O : Structure.{0}} (i : FullMap N O) {g' : N.Domain → Prop}
    (p : ∀ y, g' y → N.mem y (j.map P)) :
    Realized i g' ↔ Realized (j.composed i) (g' ∘ j.map) := by
  apply exists_congr
  intro H
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨a,_,rfl⟩ := (j.full P x).mp (p x hx)
    exact ⟨a,hx,eq⟩
  · rintro ⟨a,ha,eq⟩
    exact ⟨j.map a,ha,eq⟩

include W in
theorem cut_front (split : Split A B f t g) (ap : M.MemberSubset A P)
    (r : Realized j (cut P g)) : Realized j f := by
  have eq : f = cut A (cut P g) := by
    funext x
    exact propext ((split.front x).trans ⟨fun h => ⟨h.1,ap x h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩)
  exact eq.symm ▸ realize_cut W j r A

include W in
theorem cut_tail (split : Split A B f t g) (r : Realized j (cut P g)) :
    Realized j (cut P t) := by
  have eq : cut P t = cut B (cut P g) := by
    funext x
    exact propext ((and_congr_right' (split.back x)).trans and_left_comm)
  rw [eq]
  exact realize_cut W j r B

variable {K : M.Domain}
include W in
theorem cut_recover (C : M.Models ZFC) (split : Split A B f t g)
    (L : Levy (ZFC.models_zf_l C) w δ K P R) (fr : Realized j f) (ta : Realized j (cut P t)) :
    Realized j (cut P g) := by
  obtain ⟨F,hF⟩ := fr
  obtain ⟨T,hT⟩ := ta
  let Q := j.map P
  obtainₛ X,read := ⟪x ∈ Q | ∃ a ∈ F, ∃ b ∈ T, JoinGraphs(a,b,x)⟫
  refine ⟨X,fun x => (read x).trans ?_⟩
  constructor
  · rintro ⟨hx,a,ha,b,hb,join⟩
    obtain ⟨p,hp,rfl⟩ := (j.full P x).mp hx
    obtain ⟨q,fq,rfl⟩ := (hF a).mp ha
    obtain ⟨u,tu,rfl⟩ := (hT b).mp hb
    exact ⟨p,⟨hp,(split.exactJoin p).mpr ⟨q,u,fq,tu.2,(join_image j).mp join⟩⟩,rfl⟩
  · rintro ⟨p,⟨hp,gp⟩,rfl⟩
    obtain ⟨q,u,fq,tu,join⟩ := (split.exactJoin p).mp gp
    have hu := weaken C L hp (a:=u) (fun z hz => (join z).mpr (.inr hz))
    exact ⟨j.mem.mpr hp,j.map q,(hF _).mpr ⟨q,fq,rfl⟩,j.map u,
      (hT _).mpr ⟨u,⟨hu,tu⟩,rfl⟩,(join_image j).mpr join⟩

include W in
theorem cut_replace (C : M.Models ZFC) (split : Split A B f t g)
    {f' g' : M.Domain → Prop} (other : Split A B f' t g')
    (L : Levy (ZFC.models_zf_l C) w δ K P R) (fr : Realized j f')
    (r : Realized j (cut P g)) : Realized j (cut P g') :=
  cut_recover W j C other L fr (cut_tail W j split r)

#print axioms cut_replace
#print axioms cut_front
#print axioms cut_tail
#print axioms cut_recover
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
