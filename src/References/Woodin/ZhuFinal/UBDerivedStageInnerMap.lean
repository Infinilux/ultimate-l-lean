import UBDerivedStageFilterOld
import UBDerivedGroundSubsetNamed
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W X M N:Structure.{0}} (CW:W.Models ZFC) (ZX:X.Models ZF) (ZM:M.Models ZF) (ZN:N.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G"=> (fun p=>X.mem (j.map p) f)
local_alias "E"=>extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5500000

include CW ZX ZM ZN in
/-- The actual bounded birth quotient embeds in the very same Prikry
model containing W. Comparison with its original full-collapse image
is exact on all checked ground objects and every subset of a checked
ground object. This is sufficient for both trees, whose alphabet
and finite-word carrier are checked ordinals and finite structures. -/
theorem vp_bounded_stage_inner_map
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal J κ∧W.IsStrongLimitCardinal J κ)
    (high:Levy Z w lam Kp P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (m:FullMap M N)(k:FullMap N X)(i:FullMap W N)
    (wk:∀u,k.map (i.map u)=j.map u)
    {ω Rm:M.Domain}(real:Baire_d (kp_pair_l (ZF.modelsKP ZM)) ω Rm)
    (bounded:∀x,X.mem x (k.map (m.map Rm))↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage) :
    ∃ H₀ Hs,HCActual (M:=M) ω H₀∧
      k.map (m.map H₀)=r.map (s.i.map Hs)∧
      (∀p,s.model.mem (s.j.map p) Hs↔W.mem p s.P₀∧G p)∧
      ∃ u:FullMap s.model N,(∀a,u.map (s.j.map a)=i.map a)∧
        ∀ D y,s.model.MemberSubset y (s.j.map D)→k.map (u.map y)=r.map (s.i.map y) := by
  let a := m.composed k
  obtain ⟨H₀,Hs,hc,heq,hs,hr⟩ := vp_bounded_stage_filter_old CW ZX ZM j e hw ol cof high gen eg r rg a real bounded s
  have eq : k.map (m.map H₀)=r.map (s.i.map Hs) := heq
  have ground p : r.map (s.i.map (s.j.map p))=k.map (i.map p) :=
    (congrArg r.map (s.square p)).trans ((rg p _ (eg p)).trans (wk p).symm)
  have hN : N.MemberSubset (m.map H₀) (i.map s.P₀) := by
    intro x xH
    have hx:X.mem (k.map x) (r.map (s.i.map Hs)) := eq ▸ k.mem.mpr xH
    have sub := (image_subset_iff_l (s.i.composed r).map (s.i.composed r).inj (s.i.composed r).full).mpr hs
    exact k.mem.mp (ground s.P₀ ▸ sub _ hx)
  have read p : N.mem (i.map p) (m.map H₀) ↔ W.mem p s.P₀∧G p := by
    refine k.mem.symm.trans ?_
    rw [←ground p,eq]
    exact (s.i.composed r).mem.trans (hr p)
  have eqG : (fun p=>N.mem (i.map p) (m.map H₀))=(fun p=>W.mem p s.P₀∧G p) :=
    funext fun p=>propext (read p)
  have gN := eqG.symm ▸ s.gen
  have existFull : ∃ u:FullMap s.model N,∀p,u.map (s.j.map p)=i.map p := by
    have src : ∃ v:FullMap (extension_l W Z s.P₀ s.R₀ s.P₀ (fun p=>W.mem p s.P₀∧G p)) N,
      ∀ p, Gval_d W s.P₀ s.R₀ s.P₀ (fun p=>W.mem p s.P₀∧G p) p (s.j.map p) →
        v.map (s.j.map p)=i.map p := by
      let P₀:=s.P₀
      let R₀:=s.R₀
      have hmap : ∃ v:FullMap (extension_l W Z P₀ R₀ P₀ (fun p=>N.mem (i.map p) (m.map H₀))) N,
        ∀ p y,Gval_d W P₀ R₀ P₀ (fun p=>N.mem (i.map p) (m.map H₀)) p y→v.map y=i.map p := by
        obtain ⟨v,law⟩ := actual_generic_full_map Z ZN i (Levy.poset Z s.low) hN gN
        refine ⟨v,?_⟩
        intro p y gy
        obtain ⟨b,t,bg,ct,ty⟩:=gy
        exact checked_name_matches_ground_anchor ZN Z i (Levy.poset Z s.low) hN gN bg v law ct ty
      rw [show (fun p=>N.mem (i.map p) (m.map H₀))=(fun p=>W.mem p s.P₀∧G p) from eqG] at hmap
      obtain ⟨v,vr⟩:=hmap
      exact ⟨v,fun p yp=>vr p _ yp⟩
    obtain ⟨v,vr⟩:=src
    exact ⟨v,fun p=>vr p (s.ground p)⟩
  obtain ⟨u,ur⟩ := existFull
  refine ⟨H₀,Hs,hc,eq,hr,u,ur,?_⟩
  intro D y ys
  have left : X.MemberSubset ((u.composed k).map y) (j.map D) := by
    have v := (image_subset_iff_l (u.composed k).map (u.composed k).inj (u.composed k).full).mpr ys
    exact (show (u.composed k).map (s.j.map D)=j.map D from (congrArg k.map (ur D)).trans (wk D)) ▸ v
  exact vp_ground_subset_unique ZX j s.j (u.composed k) (s.i.composed r)
    (fun p=>(congrArg k.map (ur p)).trans (wk p))
    (fun p=>(congrArg r.map (s.square p)).trans (rg p _ (eg p))) left

#print axioms vp_bounded_stage_inner_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
