import UltimateL_WoodinGHTreeBelowSeedTheta
import YesMetaZFC.Model.SetTheory.Images.RelationCodeImage

/-! A single chart in the full-real inner model surjects onto all ambient
subsets of an ordinal-injected carrier, not just the subsets constructed
internally. The chart is retained for ranking well-order codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M L : Structure.{0}} (Z : M.Models ZF) (W : L.Models ZF) (e : FullMap L M)
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l k

set_option maxHeartbeats 1600000 in
theorem gh_ambient_subset_chart_in_full_model {w R η f X h : L.Domain}
    (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J) (ord : M.IsOrdinal (e.map η))
    (fn : M.IsSetFunctionFromTo J (e.map f) (e.map R) (e.map η)) (sur : M.IsSetSurjectiveOnto J (e.map f) (e.map R) (e.map η))
    (small : L.IsSetInjectionFromTo I h X η) :
    ∃ P H : L.Domain, L.IsPowerSetOf P X ∧ L.IsSetFunctionFromTo I H R P ∧
      ∀ B, M.MemberSubset B (e.map X) → ∃ b r : L.Domain, e.map b=B ∧ L.mem r R ∧ Rd_entry_d r b H := by
  obtain ⟨U,code⟩ := gh_bounded_coding Z k e real ad ord fn.1.2 sur
  obtain ⟨G,get⟩ := gh_decoder_chart_from_coded_norm k Z e (R:=R) (η:=η) (U:=U) (f:=f)
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W X
  obtainₛ (point) H,hf,hr := ⟪r ∈ R ↦ b ∈ P | ∀ x, x ∈ b ↔ x ∈ X ∧
    ∃ i ∈ η, rd_entry0_sat_l(x,i,h) ∧ rd_entry0_sat_l(r,i,G)⟫ using I
  case value =>
    intro r _
    obtainₛ b,read := ⟪x ∈ X | ∃ i ∈ η, rd_entry0_sat_l(x,i,h) ∧ rd_entry0_sat_l(r,i,G)⟫ via₀ k
    exact ⟨b,(pow b).mpr (fun x xb => ((read x).mp xb).1),read,fun a same => W.1.eq_of_same_members _ _ fun x =>
      (read x).trans (same x).symm⟩
  refine ⟨P,H,pow,hf,?_⟩
  intro B bx
  let t := e.map η
  let a := e.map h
  obtainₛ T,law := ⟪i ∈ t | ∃ x ∈ B, rd_entry0_sat_l(x,i,a)⟫
  obtain ⟨r₀,rR,realizes⟩ := code T (fun i hi => ((law i).mp hi).1)
  obtain ⟨r,rr,rfl⟩ := (e.full R r₀).mp rR
  obtain ⟨b,bp,rb⟩ := hf.2.2 _ rr
  have bX := (pow b).mp bp
  have read := ((hr r b).mp rb).2
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have hi : M.IsSetInjectionFromTo J (e.map h) (e.map X) (e.map η) :=
    image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full small
  refine ⟨b,r,Z.1.eq_of_same_members _ _ ?_,rr,rb⟩
  intro x
  constructor
  · intro xb
    obtain ⟨y,yb,rfl⟩ := (e.full b x).mp xb
    obtain ⟨_,i,io,yi,ri⟩ := (read y).mp yb
    have io' := e.mem.mpr io
    have it := (realizes _ io').mpr ((get _ _ rR io').mp ((edge r i G).mp ri))
    obtain ⟨_,z,zb,zi⟩ := (law _).mp it
    exact hi.2 _ _ _ zi ((edge y i h).mp yi) ▸ zb
  · intro xb
    obtain ⟨y,yX,rfl⟩ := (e.full X x).mp (bx x xb)
    obtain ⟨i,io,yi⟩ := small.1.2.2 _ yX
    have io' := e.mem.mpr io
    have ti := (law _).mpr ⟨io',e.map y,xb,(edge y i h).mp yi⟩
    have ri := (edge r i G).mpr ((get _ _ rR io').mpr ((realizes _ io').mp ti))
    exact e.mem.mpr ((read _).mpr ⟨yX,i,io,yi,ri⟩)

#print axioms gh_ambient_subset_chart_in_full_model
end UltimateL.Intro.RankMarker
