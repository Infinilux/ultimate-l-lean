import UBBooleanBoundedDown
import UltimateL_WoodinGHCodedTransfer
import UltimateL_WoodinGHReflectingRanks
import YesMetaZFC.SetTheory.Descriptive.Game.GameStrategyProjection
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

structure BoundedGameCard (w γ μ : N.Domain) : Prop where
  ord : N.IsOrdinal μ
  omega : N.MemberSubset w μ
  alph : N.MemberSubset γ μ
  powers : ∀ C,M.MemberSubset C (e.map μ) → ∃ c,e.map c=C

theorem bounded_game_card {w R θ γ : N.Domain} (real : Baire_d I w R)
    (same : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (th : Theta I R θ) (below : N.mem γ θ) :
    ∃ μ,N.mem μ θ ∧ BoundedGameCard e w γ μ := by
  obtain ⟨μ,f,om,wm,gm,fn,onto⟩ := gh_seed_norm W real th below
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection W I μ
  have top := (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full).mp om
  have F := KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e.map e.inj e.full fn
  obtain ⟨P,_,powers⟩ := gh_coded_powerset_ad Z (ZF.modelsKP W) e same ad top F.1.2
    (Wadge.move_onto W Z e.inj e.full onto) inj
  refine ⟨μ,surjection_below_theta W th om fn onto,om,?_,?_,?_⟩
  · exact wm.elim (fun h=>h ▸ fun _ a=>a) om.transitive.memberSubset
  · exact gm.elim (fun h=>h ▸ fun _ a=>a) om.transitive.memberSubset
  · intro C sub
    obtain ⟨c,_,h⟩ := (e.full P C).mp ((powers C).mpr sub)
    exact ⟨c,h⟩

include Z W in
theorem function_down {w γ μ X Y : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (smallX : N.CardinalLessOrEqual I X μ)
    (smallY : N.CardinalLessOrEqual I Y μ) {f : M.Domain} (fn : Fn0_d (e.map X) (e.map Y) f) :
    ∃ g, e.map g=f ∧ Fn0_d X Y g := by
  obtain ⟨g,eg⟩ := bounded_product_down Z W e hw h.ord h.omega h.powers smallX smallY (A:=f) (by
    intro p hp
    obtain ⟨x,hx,y,hy,pr⟩ := fn.1 p hp
    exact ⟨x,y,hx,hy,pr⟩)
  exact ⟨g,eg,(rq_fn_image_l W Z e.map e.inj e.full X Y g).mpr (eg.symm ▸ fn)⟩

theorem finite_game_context {w γ μ F : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (fs : Fseq_space_d I w γ F) :
    N.CardinalLessOrEqual I F μ := by
  obtain ⟨δ,od,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP W) h.ord
  have md := suc.predecessor_mem
  obtain ⟨κ,kd,inf,⟨j,ij⟩,_⟩ := ZF.common_cardinal_l I W od
    (ordinal_down_l (ZF.modelsKP W) (hw.isOrdinal (ZF.modelsKP W)) od h.omega md) md md
  have sho : N.CardinalLessOrEqual I γ κ := ZF.exists_compositionInjection W I (ZF.exists_inclusionInjection W I h.alph).choose_spec ij
  have small := ZF.fseq_bound_l I W hw inf sho fs
  have sub : N.MemberSubset κ μ := ((suc κ).mp kd).elim (h.ord.transitive κ) (fun eq x hx=>(eq x).mp hx)
  exact ZF.exists_compositionInjection W I small.choose_spec (ZF.exists_inclusionInjection W I sub).choose_spec

include Z W in
theorem plays_down {w γ μ : N.Domain} (hw : N.IsOmega w) (h : BoundedGameCard e w γ μ)
    {r : M.Domain} (play : Fn0_d (e.map w) (e.map γ) r) :
    ∃ p, e.map p=r ∧ Fn0_d w γ p :=
  function_down Z W e hw h (ZF.exists_inclusionInjection W I h.omega)
    (ZF.exists_inclusionInjection W I h.alph) play

theorem exact_finite_context {w γ μ F : N.Domain} (hw : N.IsOmega w) (h : BoundedGameCard e w γ μ)
    (fs : Fseq_space_d I w γ F) : Fseq_space_d J (e.map w) (e.map γ) (e.map F) := by
  intro r
  constructor
  · intro mem
    obtain ⟨s,sF,rfl⟩ := (e.full F r).mp mem
    obtain ⟨n,nw,fn⟩ := (fs s).mp sF
    exact ⟨e.map n,e.mem.mpr nw,KP.kp_function_from_to_image_l (ZF.modelsKP W) (ZF.modelsKP Z)
      e.map e.inj e.full fn⟩
  · rintro ⟨n,nw,fn⟩
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
    have sub : N.MemberSubset i μ := fun v vi=>h.omega v ((hw.isOrdinal (ZF.modelsKP W)).transitive i iw v vi)
    obtain ⟨s,es,loc⟩ := function_down Z W e hw h (ZF.exists_inclusionInjection W I sub)
      (ZF.exists_inclusionInjection W I h.alph) (fn0_of_function_l (ZF.modelsKP Z) fn)
    exact es ▸ e.mem.mpr ((fs s).mpr ⟨i,iw,fn0_function_l (ZF.modelsKP W) loc⟩)

#print axioms bounded_game_card
#print axioms finite_game_context
#print axioms plays_down
#print axioms exact_finite_context
end UltimateL.RouteOrdGame
