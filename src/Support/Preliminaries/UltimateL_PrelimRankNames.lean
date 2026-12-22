import UltimateL_PrelimBudget

/-! # Ground names for a whole uncountable cardinal rank in an extension

For any uncountable ground cardinal κ and any forcing B ∈ V_κ, the
elements of V_{e(κ)} in the generic extension have names in V_κ.
Unlike the inaccessible-rank theorem, this needs neither regularity nor
the strong-limit hypothesis, nor preservation of the cardinal κ.

The argument follows the normalization and support-value constructions
in YesMetaZFC's Ground.RankNames, replacing the inaccessible-cardinal
size estimate by a uniform ordinal budget. Foundation is applied inside
the extension to a definable set of failures; there is no external
well-foundedness assumption. -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ α β σ γ τ W V B R z b : M.Domain} {G : M.Domain → Prop}

/-- A rank-initial collection of all names is a set-sized support. -/
theorem rank_support (rank : V_d I κ W) (B : M.Domain) :
    ∃ K, Supp_d M B K ∧ ∀ t, M.mem t K ↔ M.mem t W ∧ Name_d M B t := by
  obtainₛ K, read := ⟪t ∈ W | Name_d(B, t)⟫
  refine ⟨K, ?_, read⟩
  intro t ht p hp
  obtain ⟨tw, S, ts, ss⟩ := (read t).mp ht
  obtain ⟨s, a, pair, st, ab⟩ := ss t ts p hp
  have edge : Entry_d M s a t := ⟨p, pair, hp⟩
  exact ⟨s, a, pair, (read s).mpr ⟨(rd_entry_transitive_l (v_transitive_l I rank)
    tw edge).1, S, st, ss⟩, ab⟩

/-- If names for every member of x lie in a common V_μ, normalize x
against the entire pool. The resulting name lies in any limit rank that
contains both V_μ and the forcing carrier. -/
theorem normalize_bounded (rank : V_d I κ W) (lim : M.IsLimitOrdinal κ)
    (low : M.mem B W) (pool : V_d I α V) (vw : M.mem V W)
    (O : Cond_order_d M B R z) (g : Generic_d M B R z G) (gb : G b)
    (x : (extension_l M Z B R z G).Domain)
    (children : ∀ y, (extension_l M Z B R z G).mem y x →
      ∃ t, M.mem t V ∧ Qval_d M B R z G t y) :
    ∃ q, M.mem q W ∧ Qval_d M B R z G q x := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨K, ks, read⟩ := rank_support Z pool B
  obtainₛ H, hs := ⟪{b}⟫
  obtainₛ T, ts := ⟪K × H⟫ using J
  obtainₛ S, ss := ⟪K ∪ {T}⟫
  have tS := (ss T).mpr (.inr rfl)
  have sS : Supp_d M B S := by
    intro t ht p hp
    rcases (ss t).mp ht with tk | eq
    · obtain ⟨s, c, pair, sk, cb⟩ := ks t tk p hp
      exact ⟨s, c, pair, (ss s).mpr (.inl sk), cb⟩
    · obtain ⟨s, sk, c, ch, pair⟩ := (ts p).mp (eq ▸ hp)
      exact ⟨s, c, pair, (ss s).mpr (.inl sk), ((hs c).mp ch).symm ▸ (g.proper b gb).1⟩
  obtain ⟨v, tv⟩ := name_value_l (R := R) (z := z) (U := G) ⟨S, tS, sS⟩
  obtain ⟨s, _, sx⟩ := value_name_l x
  have sub : (extension_l M Z B R z G).MemberSubset x v := by
    intro y hy
    obtain ⟨a, av, ay⟩ := children y hy
    obtain ⟨p, pair⟩ := J.total a b
    have ak := (read a).mpr ⟨av, qval_name_l ay⟩
    exact (qval_mem_l O Z g tv).mpr
      ⟨a, b, ⟨p, pair, (ts p).mpr ⟨a, ak, b, (hs b).mpr rfl, pair⟩⟩, gb, ay⟩
  obtain ⟨q, ⟨U, qu, su⟩, _, source, qx⟩ := normalize_name_l O Z g sS tS sx tv sub
  obtainₛ P, prod := ⟪V × B⟫ using J
  have pw := ZF.v_product_mem_l J Z rank lim vw low prod
  refine ⟨q, v_subset_mem_l J rank pw ?_, qx⟩
  intro p hp
  obtain ⟨a, c, pair, _, hc⟩ := su q qu p hp
  obtain ⟨d, ⟨p', pair', hp'⟩, _⟩ := source a c ⟨p, pair, hp⟩
  obtain ⟨u, uk, d', _, pair''⟩ := (ts p').mp hp'
  have eq := (kpair_injective_l M pair' pair'').1
  exact (prod p).mpr ⟨a, eq.symm ▸ ((read u).mp uk).1, c, hc, pair⟩

section
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

/-- A definable test in the extension. D stores the values of names,
F their old ranks, and L the rank bound as a function of the new rank. -/
set_predicate BudgetRep / budgetRepFormula (D F L x) in M using J :=
  ⟪∃ α t ρ τ, rk_sat_l(x, α) ∧ entry_sat_l(t, x, D) ∧
    entry_sat_l(t, ρ, F) ∧ entry_sat_l(α, τ, L) ∧ ρ ∈ τ⟫

end

/-- The ground and extension rank cuts match on evaluated names. The
forward implication is new here; the reverse is the upstream rank lemma. -/
theorem cardinal_name_cover (hw : M.IsOmega ω) (above : M.mem ω κ)
    (card : M.IsCardinal I κ) (ground : V_d I κ W) (low : M.mem B W)
    (O : Cond_order_d M B R z) (g : Generic_d M B R z G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R z G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {Y : (extension_l M Z B R z G).Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e κ) Y)
    (x : (extension_l M Z B R z G).Domain) :
    (extension_l M Z B R z G).mem x Y ↔ ∃ τ, M.mem τ W ∧ Qval_d M B R z G τ x := by
  classical
  suffices cover : ∀ v, (extension_l M Z B R z G).mem v Y →
      ∃ τ, M.mem τ W ∧ Qval_d M B R z G τ v from
    ⟨cover x, fun ⟨_, tw, tx⟩ => name_value_rank_l Z ground O g gb e ei ef ec rank tw tx⟩
  let E := extension_l M Z B R z G
  let ZE := preserves_zf_l O Z g
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨σ, br⟩ := ZF.rk_exists_l I Z B
  have hs := (ZF.rk_mem_l I Z br ground).mp low
  obtain ⟨L, lf, le⟩ := budget_graph Z card hw above hs
  obtain ⟨K, ks, km⟩ := rank_support Z ground B
  obtain ⟨_, F, fn, rf⟩ := name_rank_graph_l Z K
  obtain ⟨D, _, df⟩ := support_values_l Z O g (g.proper b gb).1 ks e ec
  have embed := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZE.1
  have rep (v : E.Domain) : BudgetRep J D (e F) (e L) v ↔
      ∃ α t ρ τ, Rk_d J v (e α) ∧ Qval_d M B R z G t v ∧ Rk_d I t ρ ∧
        Entry_d M α τ L ∧ M.mem ρ τ := by
    constructor
    · rintro ⟨a, t, r, q, ra, tv, tr, aq, rq⟩
      obtain ⟨α, τ, edge, rfl, rfl⟩ := (image_entries_l e ef lf.1.1 a q).mp aq
      obtain ⟨s, ρ, sr, rfl, rfl⟩ := (image_entries_l e ef fn.1.1 t r).mp tr
      obtain ⟨s', _, eq, val⟩ := (df _ _).mp tv
      exact ⟨α, s, ρ, τ, ra, ei eq ▸ val, ((rf s ρ).mp sr).2, edge,
        (image_member_l e ei ef).mp rq⟩
    · rintro ⟨α, t, ρ, τ, ra, tv, tr, aq, rq⟩
      have tk := (km t).mpr ⟨(ZF.rk_mem_l I Z tr ground).mpr
        (card.1.transitive τ (lf.output_mem_of_pairMember aq) ρ rq), qval_name_l tv⟩
      exact ⟨e α, e t, e ρ, e τ, ra, (df _ _).mpr ⟨t, tk, rfl, tv⟩,
        (embed _ _ _).mp ((rf _ _).mpr ⟨tk, tr⟩), (embed _ _ _).mp aq,
        (image_member_l e ei ef).mpr rq⟩
  have step (v : E.Domain) (vy : E.mem v Y)
      (ih : ∀ w, E.mem w v → BudgetRep J D (e F) (e L) w) :
      BudgetRep J D (e F) (e L) v := by
    obtain ⟨a, ra⟩ := ZF.rk_exists_l J ZE v
    obtain ⟨α, ha, rfl⟩ := (ef κ a).mp ((ZF.rk_mem_l J ZE ra rank).mp vy)
    obtain ⟨τ, ht, at'⟩ := lf.2.2 α ha
    obtain ⟨lim, st, μ, mt, earlier⟩ :=
      budget_window Z hw (card.1.mem hs) (card.1.mem ha) ((le α τ).mp at').2
    obtain ⟨U, ru⟩ := ZF.v_exists_l I Z (card.1.mem ht)
    obtain ⟨V, rv⟩ := ZF.v_exists_l I Z (lim.1.mem mt)
    have bu := (ZF.rk_mem_l I Z br ru).mpr st
    have vu := ZF.v_mem_l I Z rv ru mt
    have children (w) (wv : E.mem w v) : ∃ s, M.mem s V ∧ Qval_d M B R z G s w := by
      obtain ⟨β, s, ρ, q, rb, sw, sr, bq, rq⟩ := (rep w).mp (ih w wv)
      have ba := (image_member_l e ei ef).mp (ZF.rk_member_l J ZE rb ra wv)
      have rm := earlier β q ba ((le _ _).mp bq).2 ρ rq
      exact ⟨s, (ZF.rk_mem_l I Z sr rv).mpr rm, sw⟩
    obtain ⟨t, tu, tv⟩ := normalize_bounded Z ru lim bu rv vu O g gb v children
    obtain ⟨ρ, tr⟩ := ZF.rk_exists_l I Z t
    exact (rep v).mpr ⟨α, t, ρ, τ, ra, tv, tr, at', (ZF.rk_mem_l I Z tr ru).mp tu⟩
  obtainₛ Bad, bad := ⟪v ∈ Y | ¬ BudgetRep(D, ⌜e F⌝ₛ, ⌜e L⌝ₛ, v)⟫ using J
  intro v vy
  have ok : BudgetRep J D (e F) (e L) v := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u, hu, least⟩ := internal_foundation_l O Z g Bad ⟨v, (bad v).mpr ⟨vy, no⟩⟩
    obtain ⟨uy, miss⟩ := (bad u).mp hu
    refine miss (step u uy (fun w wu => Classical.byContradiction fun none => ?_))
    exact least w ((bad w).mpr ⟨v_transitive_l J rank u uy w wu, none⟩) wu
  obtain ⟨_, t, ρ, τ, _, tv, tr, aq, rq⟩ := (rep v).mp ok
  exact ⟨t, (ZF.rk_mem_l I Z tr ground).mpr
    (card.1.transitive τ (lf.output_mem_of_pairMember aq) ρ rq), tv⟩

end UltimateL.Prelim
