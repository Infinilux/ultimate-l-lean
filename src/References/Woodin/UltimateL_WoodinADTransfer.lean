import UltimateL_WoodinCutGames

/-! Winning strategies descend to ZF rank cuts, for either player. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

theorem restriction_play_up {w n x s : K.Domain}
    (fn : M.IsSetFunctionFromTo I x.val w.val w.val)
    (res : K.IsRestrictionOf J s x n) :
    M.IsRestrictionOf I s.val x.val n.val := by
  have full := rank_inclusion tr d.ne
  have rel : M.IsSetRelation I s.val := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (full s p).mp hp
    obtain ⟨a, b, pair⟩ := res.1 q hq
    exact ⟨a.val, b.val, image_kpair_l (M := K) (N := M) Subtype.val full pair⟩
  refine ⟨rel, ?_⟩
  intro a b
  constructor
  · rintro ⟨p, pair, hp⟩
    obtain ⟨q, hq, rfl⟩ := (full s p).mp hp
    obtain ⟨i, j, ij⟩ := res.1 q hq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair (image_kpair_l (M := K) (N := M) Subtype.val full ij)
    have h := (res.2 i j).mp ⟨q, ij, hq⟩
    exact ⟨h.1, (rt_entry_l tr d.ne Z.1 i j x).mp h.2⟩
  · rintro ⟨ha, e⟩
    obtain ⟨i, hi, rfl⟩ := (full n a).mp ha
    obtain ⟨j, _, rfl⟩ := (full w b).mp (fn.output_mem_of_pairMember e)
    exact (rt_entry_l tr d.ne Z.1 i j s).mp
      ((res.2 i j).mpr ⟨hi, (rt_entry_l tr d.ne Z.1 i j x).mpr e⟩)

theorem cut_follows_up {p : Bool} {w x σ : K.Domain}
    (hw : K.IsOmega w) (hw' : M.IsOmega w.val)
    (fn : M.IsSetFunctionFromTo I x.val w.val w.val)
    (follow : Gm_follows_d J p w σ x) : Gm_follows_d I p w.val σ.val x.val := by
  have full := rank_inclusion tr d.ne
  intro n hn turn s res a e
  obtain ⟨i, hi, rfl⟩ := (full w n).mp hn
  have turn' : Gm_turn_d J p w i := by
    have parity := cut_even_iff Z d k hw hw' i hi
    cases p <;> simp only [Gm_turn_d, parity] at * <;> exact turn
  obtain ⟨u, hu⟩ := ZF.exists_restriction k J x i
  obtain rfl := Structure.IsRestrictionOf.eq Z.1 res (restriction_play_up Z d k fn hu)
  obtain ⟨b, _, rfl⟩ := (full w a).mp (fn.output_mem_of_pairMember e)
  exact (rt_entry_l tr d.ne Z.1 u b σ).mp
    (follow i hi turn' u hu b ((rt_entry_l tr d.ne Z.1 i b x).mpr e))

theorem cut_win_down {p : Bool} {w r t a : K.Domain} {σ : M.Domain}
    (real : Baire_d J w r) (win : Gm_win_d I p w.val r.val t.val a.val σ) :
    ∃ g : K.Domain, g.val = σ ∧ Gm_win_d J p w r t a g := by
  let g : K.Domain := ⟨σ, graph_low Z d k (r := t) (a := w) win.1⟩
  have up := cut_baire_up Z d k real
  refine ⟨g, rfl, (cut_function_iff Z d k).mpr win.1, ?_⟩
  intro x hx follow
  exact win.2 x.val hx (cut_follows_up Z d k real.1 up.1 ((up.2 x.val).mp hx) follow)

theorem ad_to_cut (ad : AD_d I) : AD_d J := by
  obtain ⟨w, hw⟩ := ZF.exists_omega k
  obtain ⟨r, real⟩ := baire_exists_l J k hw
  obtain ⟨t, fin⟩ := ZF.fseq_space_exists_l J k hw w
  have up := cut_baire_up Z d k real
  have ft := cut_finite_up Z d k fin
  apply (ad_iff_l J k.1 real fin).mpr
  intro a sub
  have sub' : M.MemberSubset a.val r.val := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := (rank_inclusion tr d.ne a x).mp hx
    exact sub b hb
  rcases (ad_iff_l I Z.1 up ft).mp ad a.val sub' with ⟨σ, h⟩ | ⟨σ, h⟩
  · obtain ⟨g, _, win⟩ := cut_win_down Z d k real h
    exact .inl ⟨g, win⟩
  · obtain ⟨g, _, win⟩ := cut_win_down Z d k real h
    exact .inr ⟨g, win⟩

#print axioms cut_follows_up
#print axioms cut_win_down
#print axioms ad_to_cut
end UltimateL.Intro.RankMarker
