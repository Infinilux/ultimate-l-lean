import OrdGameFollows
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


theorem turns_image (b : Bool) {w γ F O : N.Domain} (hw : N.IsOmega w)
    (loc : Gm_turns_d I b w γ F O) :
    Gm_turns_d J b (e.map w) (e.map γ) (e.map F) (e.map O) := by
  intro s
  constructor
  · intro sO
    obtain ⟨t,tO,rfl⟩ := (e.full O s).mp sO
    obtain ⟨tF,n,nw,fn,turn⟩ := (loc t).mp tO
    exact ⟨e.mem.mpr tF,e.map n,e.mem.mpr nw,(rq_fn_image_l W Z e.map e.inj e.full n γ t).mp fn,
      (real_turn_image Z W e b hw nw).mp turn⟩
  · rintro ⟨sF,n,nw,fn,turn⟩
    obtain ⟨t,tf,rfl⟩ := (e.full F s).mp sF
    obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
    exact e.mem.mpr ((loc t).mpr ⟨tf,i,iw,(rq_fn_image_l W Z e.map e.inj e.full i γ t).mpr fn,
      (real_turn_image Z W e b hw iw).mpr turn⟩)

theorem own_strategy_down (b : Bool) {w γ μ F : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (fs : Fseq_space_d I w γ F) {σ : M.Domain}
    (up : Gm_strategy_d J b (e.map w) (e.map γ) (e.map F) σ) :
    ∃ t, e.map t=σ ∧ Gm_strategy_d I b w γ F t := by
  obtain ⟨O,turns⟩ := gm_turns_l W b w γ F
  obtain ⟨D,tD,fn⟩ := up
  have eO := turns_image Z W e b hw turns
  have dy := Z.1.eq_of_same_members D (e.map O) (fun s=>(tD s).trans (eO s).symm)
  subst D
  have sub : N.MemberSubset O F := fun s hs=>((turns s).mp hs).1
  obtain ⟨f,fi⟩ := finite_game_context W e hw h fs
  have small := ZF.exists_compositionInjection W I (ZF.exists_inclusionInjection W I sub).choose_spec fi
  obtain ⟨t,eq,l⟩ := function_down Z W e hw h small (ZF.exists_inclusionInjection W I h.alph) fn
  exact ⟨t,eq,O,turns,l⟩

theorem own_strategy_up (b : Bool) {w γ F σ : N.Domain} (hw : N.IsOmega w)
    (st : Gm_strategy_d I b w γ F σ) : Gm_strategy_d J b (e.map w) (e.map γ) (e.map F) (e.map σ) := by
  obtain ⟨O,own,fn⟩ := st
  exact ⟨e.map O,turns_image Z W e b hw own,(rq_fn_image_l W Z e.map e.inj e.full O γ σ).mp fn⟩

def OrdWinner {D : Structure.{0}} (L : D.Models ZF) (b : Bool) (w γ F σ : D.Domain)
    (P : D.Domain → Prop) : Prop :=
  Gm_strategy_d (kp_pair_l (ZF.modelsKP L)) b w γ F σ ∧
    ∀ f, Fn0_d w γ f → Gm_follows_d (kp_pair_l (ZF.modelsKP L)) b w σ f →
      (if b then P f else ¬P f)

theorem win_image (b : Bool) {w γ μ F σ : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (P : N.Domain → Prop) (Q : M.Domain → Prop)
    (matchPay : ∀ r,Fn0_d w γ r → (P r ↔ Q (e.map r))) (st : Gm_strategy_d I b w γ F σ) :
    OrdWinner W b w γ F σ P ↔ OrdWinner Z b (e.map w) (e.map γ) (e.map F) (e.map σ) Q := by
  have signed r (fn : Fn0_d w γ r) : (if b then P r else ¬P r) ↔ (if b then Q (e.map r) else ¬Q (e.map r)) := by
    cases b
    · exact not_congr (matchPay r fn)
    · exact matchPay r fn
  constructor
  · intro ⟨_,wins⟩
    refine ⟨own_strategy_up Z W e b hw st,?_⟩
    intro r fn follows
    obtain ⟨p,rfl,hp⟩ := plays_down Z W e hw h fn
    exact (signed p hp).mp (wins p hp ((actual_follows_absolute Z W e b hw hp).mpr follows))
  · intro ⟨_,wins⟩
    exact ⟨st,fun r hr follow=>(signed r hr).mpr (wins (e.map r)
      ((rq_fn_image_l W Z e.map e.inj e.full w γ r).mp hr) ((actual_follows_absolute Z W e b hw hr).mp follow))⟩

theorem winner_down (b : Bool) {w γ μ F : N.Domain} (hw : N.IsOmega w)
    (h : BoundedGameCard e w γ μ) (fs : Fseq_space_d I w γ F) (P : N.Domain → Prop) (Q : M.Domain → Prop)
    (matchPay : ∀ r,Fn0_d w γ r → (P r ↔ Q (e.map r))) {σ : M.Domain}
    (upper : OrdWinner Z b (e.map w) (e.map γ) (e.map F) σ Q) :
    ∃ s,e.map s=σ ∧ OrdWinner W b w γ F s P := by
  obtain ⟨s,rfl,localS⟩ := own_strategy_down Z W e b hw h fs upper.1
  exact ⟨s,rfl,(win_image Z W e b hw h P Q matchPay localS).mpr upper⟩

#print axioms own_strategy_down
#print axioms win_image
#print axioms winner_down
end UltimateL.RouteOrdGame
