import UltimateL_WoodinKWPrefixFamily

/-! A genuine set forcing of realized prefixes in the exterior. Its
conditions are *just sets of conditions*. Genericity over the ground
is checked by its old powerset, not by all exterior dense sets. The
order is reverse inclusion. No closure property of this forcing is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 970000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows

def GhKWPrefix (Ω : M.Domain) (v : N.Domain) (F : M.Domain) : Prop :=
  ∃ α K₀ Q T U, GhKWStage C e (Ω:=Ω) v α K₀ Q T U ∧
    ∀ y,M.mem y F ↔ ∃ p,U p ∧ e.map p=y

structure GhKWPrefixOrder (Ω : M.Domain) (v : N.Domain) (B O : M.Domain) : Prop where
  filters : ∀ F,M.mem F B ↔ GhKWPrefix C e Ω v F
  order : Cond_order_d M B O B
  edge : ∀ F H,Entry_d M F H O ↔ M.mem F B ∧ M.mem H B ∧ M.MemberSubset H F

include Z
theorem gh_kw_prefix_forcing {v δ K₁ P S : N.Domain} (hw : N.IsOmega v) (od : N.IsOrdinal δ)
    (hi : Levy W v δ K₁ P S) (eq : e.map δ=Ω) : ∃ B O,GhKWPrefixOrder C e Ω v B O := by
  obtain ⟨A,read⟩ := gh_kw_prefix_family C hw od hi
  obtain ⟨D,pow⟩ := ZF.exists_powerSet W P
  obtain ⟨L,upper⟩ := ZF.exists_powerSet Z (e.map P)
  let a := e.map A
  let s := e.map S
  let d := e.map D
  obtainₛ B,bb := ⟪F ∈ L | ∃ Q ∈ a, gset_sat_l(Q,s,Q,d,F)⟫
  obtainₛ O,_rel,edge := ⟪F, H ∈ B | H ⊆ F⟫ using J
  have order : Cond_order_d M B O B :=
    ⟨fun F h => (edge F F).mpr ⟨h,h,fun _ t => t⟩,
    fun F H G f _ g fh hg => (edge F G).mpr
      ⟨f,g,fun p hp => ((edge F H).mp fh).2.2 p (((edge H G).mp hg).2.2 p hp)⟩,
    fun F _ fb => (KP.mem_irrefl_d K B ((edge F B).mp fb).2.1).elim⟩
  refine ⟨B,O,?_,order,edge⟩
  intro F
  apply (bb F).trans
  constructor
  · rintro ⟨_,Q',qa,g⟩
    obtain ⟨Q,hq,rfl⟩ := (e.full A Q').mp qa
    obtain ⟨α,K₀,T,ad,low⟩ := (read Q).mp hq
    have inc := gh_kw_levy_inc C hw low hi (od.mem ad) (od.transitive α ad)
    obtain ⟨D',power⟩ := ZF.exists_powerSet W Q
    have cover : M.MemberSubset (e.map D') (e.map D) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := (e.full D' x).mp hx
      exact e.mem.mpr ((pow z).mpr (fun p hp => inc p ((power z).mp hz p hp)))
    have g' : Gset_d (e.map Q) s (e.map Q) (e.map D') F :=
      ⟨g.proper,g.inhabited,g.upward,g.directed,fun p hp E hE => g.meets p hp E (cover E hE)⟩
    have gu := g'.ground_l W Z.1 e.map e.inj e.full power
    have same := gh_kw_order_match C low hi inc
    have gen := gh_kw_generic_congr (fun p q h k => (same p q h k).symm) gu
    obtain ⟨k,_,_,fix,_⟩ := gh_larson_fibre_extension_grounded Z W e (Levy.poset W low)
      (show M.MemberSubset F (e.map Q) from fun p hp => (g.proper p hp).1) gen
    refine ⟨α,K₀,Q,T,_,⟨eq ▸ e.mem.mpr ad,low,gen,k,fix⟩,fun y => ⟨?_,?_⟩⟩
    · intro hy
      obtain ⟨q,_,rfl⟩ := (e.full Q y).mp (g.proper y hy).1
      exact ⟨q,hy,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact hq
  · rintro ⟨α,K₀,Q,T,U,st,filter⟩
    have ad : N.mem α δ := e.mem.mp (eq.symm ▸ st.cut)
    have inc := gh_kw_levy_inc C hw st.levy hi (od.mem ad) (od.transitive α ad)
    have gs := gh_kw_generic_congr (gh_kw_order_match C st.levy hi inc) st.generic
    refine ⟨(upper F).mpr ?_,e.map Q,e.mem.mpr ((read Q).mpr ⟨α,K₀,T,ad,st.levy⟩),
      image_gset_l W Z.1 e.map e.inj e.full gs filter⟩
    intro p hp
    obtain ⟨q,uq,rfl⟩ := (filter p).mp hp
    exact e.mem.mpr (inc q (gs.proper q uq).1)

#print axioms gh_kw_prefix_forcing
end UltimateL.Intro.RankMarker
