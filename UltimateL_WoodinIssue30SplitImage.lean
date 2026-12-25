import UltimateL_WoodinIssue30FilterJoin
/-! # Moving ordinary splittings through full member maps. -/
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

include Z W in
theorem front_cell {a : M.Domain} :
    FrontCell (M:=N) (j.map A) (j.map a) ↔ FrontCell (M:=M) A a := by
  constructor
  · rintro ⟨x,hx,y,q⟩
    obtain ⟨b,c,p,rfl,rfl⟩ := image_kpair_pull_l k W.1 j.map j.inj j.full q
    exact ⟨b,j.mem.mp hx,c,p⟩
  · rintro ⟨b,hb,c,q⟩
    exact ⟨j.map b,j.mem.mpr hb,j.map c,image_kpair_l j.map j.full q⟩

include Z W in
theorem tail_image (tail : OrdinaryTail (M:=M) A P B R) :
    OrdinaryTail (M:=N) (j.map A) (j.map P) (j.map B) (j.map R) := by
  refine ⟨?_, order_image Z W j tail.order⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (j.full B x).mp hx
    obtain ⟨ap,h⟩ := (tail.conditions a).mp ha
    refine ⟨j.mem.mpr ap,?_⟩
    intro y hy hit
    obtain ⟨b,hb,rfl⟩ := (j.full a y).mp hy
    exact h b hb ((front_cell Z W j).mp hit)
  · rintro ⟨hx,h⟩
    obtain ⟨a,ha,rfl⟩ := (j.full P x).mp hx
    exact j.mem.mpr ((tail.conditions a).mpr ⟨ha,fun b hb hit =>
      h _ (j.mem.mpr hb) ((front_cell Z W j).mpr hit)⟩)

theorem join_image {a : M.Domain} :
    JoinGraphs (M:=N) (j.map A) (j.map B) (j.map a) ↔ JoinGraphs (M:=M) A B a := by
  constructor
  · intro h x
    exact j.mem.symm.trans ((h _).trans (or_congr j.mem j.mem))
  · intro h y
    rw [j.full a,j.full A,j.full B]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((h x).mp hx).elim (fun ha => .inl ⟨x,ha,rfl⟩) (fun hb => .inr ⟨x,hb,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · exact ⟨x,(h x).mpr (.inl hx),rfl⟩
      · exact ⟨x,(h x).mpr (.inr hx),rfl⟩

theorem em_at {p : M.Domain} :
    Em_generic_d (N:=N) j.map g (j.map p) ↔ g p :=
  ⟨by rintro ⟨q,h,e⟩; exact j.inj e ▸ h,fun h => ⟨p,h,rfl⟩⟩

theorem split_pull {f' t' g' : N.Domain → Prop}
    (split : Split (j.map A) (j.map B) f' t' g') :
    Split A B (f' ∘ j.map) (t' ∘ j.map) (g' ∘ j.map) := by
  have fr x := (split.front (j.map x)).trans (and_congr_left' j.mem)
  have ta x := (split.back (j.map x)).trans (and_congr_left' j.mem)
  refine ⟨fr,ta,fun r => (split.exactJoin (j.map r)).trans ?_⟩
  constructor
  · rintro ⟨p,b,hp,hb,q⟩
    obtain ⟨s,_,rfl⟩ := (j.full A p).mp ((split.front p).mp hp).1
    obtain ⟨u,_,rfl⟩ := (j.full B b).mp ((split.back b).mp hb).1
    exact ⟨s,u,hp,hb,(join_image j).mp q⟩
  · rintro ⟨s,u,hs,hu,q⟩
    exact ⟨j.map s,j.map u,hs,hu,(join_image j).mpr q⟩

#print axioms tail_image
#print axioms split_pull
end SmallStep
end UltimateL.Intro.WeakCollapse.Steel66
