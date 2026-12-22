import UltimateL_ClubSentence
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep

/-! # Two dense maps with a common domain

For every small nonempty topological space, compare a bounded collapse
with the product of the open-set forcing and a finite sequence collapse.
The source of the two maps is exactly the same sequence tree. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

theorem not_self {P x : M.Domain} (h : M.mem x P) (z : M.Models ZF) : x ≠ P :=
  fun eq => KP.mem_irrefl_d (ZF.modelsKP z) P (eq ▸ h)

variable {ω κ F R : M.Domain} (cnt : ∃ e : Nat → M.Domain, Function.Surjective e)
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal I ω κ)
    (space : Fseq_space_d I ω κ F) (o : Cond_order_d M F R F)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)

include cnt hw card space o order in
theorem open_map {X T B U : M.Domain} (opens : OpenPoset (M := M) X T B U)
    (size : M.CardinalLessOrEqual I B κ) (ne : ∃ x, M.mem x X) :
    ∃ D S b g, Prod_d Z B U F R D S ∧ Cond_order_d M D S D ∧ M.mem b D ∧
      Dmap_at_d F R F D S D g b ∧ ∀ y, M.mem y D → Entry_d M y b S := by
  have hX := (opens.carrier _).mpr ⟨opens.top.1.1,ne⟩
  have top (q) (hq : M.mem q B) := (opens.order q X).mpr ⟨hq,hX,opens.subset hq⟩
  have O := opens.cond Z
  obtain ⟨D,S,prod,ord⟩ := product_order_l Z O o
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive.memberSubset card.2)⟩
  have bound := ZF.infinite_product_l I Z hw inf size (ZF.fseq_bound_l I Z hw inf
    (ZF.exists_inclusionInjection Z I (show M.MemberSubset κ κ from fun _ h => h)) space) prod.pair
  obtain ⟨e,empty,ew⟩ := hw.1.1
  obtain ⟨t,ft,_⟩ := fn0_constant_l (ZF.modelsKP Z) (A := e) card.2
  have tf := (space t).mpr ⟨e,ew,fn0_function_l (ZF.modelsKP Z) ft⟩
  obtain ⟨b,pb⟩ := I.total X t
  have bd := (prod.pair b).mpr ⟨X,hX,t,tf,pb⟩
  have collapse := prod.right_collapses_l Z O o ord hX top
    (fseq_psurj_l Z hw space order ⟨ω,card.2⟩) bd
  obtain ⟨enum,onto⟩ := cnt
  obtain ⟨G,gen,gb⟩ := internal_generic_l ord enum onto bd (not_self bd Z)
  obtain ⟨g,map,_⟩ := kripke_generic_l C ord hw card bound space o order gen gb collapse
  refine ⟨D,S,b,g,prod,ord,bd,map,?_⟩
  intro y hy
  obtain ⟨q,hq,s,hs,ys⟩ := (prod.pair y).mp hy
  refine (prod.pair_order_l Z hy bd ys pb).mpr ⟨top q hq,(order _ _).mpr ⟨hs,tf,?_⟩⟩
  intro z hz
  obtain ⟨m,hm,_⟩ := ft.1 z hz
  exact (empty m hm).elim

include cnt hw card space o order in
theorem levy_map {α K P U : M.Domain}
    (succ : M.SuccessorOf α κ) (l : Levy Z ω α K P U) :
    ∃ b g, M.mem b P ∧ Dmap_at_d F R F P U P g b := by
  obtain ⟨e,empty,_⟩ := hw.1.1
  have tail : OrdinaryTail (M := M) e P P U := by
    refine ⟨fun q => ⟨fun h => ⟨h,?_⟩,And.left⟩,l.order⟩
    rintro _ _ ⟨x,hx,_⟩
    exact empty x hx
  have kb := (succ κ).mpr (.inr (fun _ => Iff.rfl))
  exact tail_map C hw l tail kb (fun _ x _ => empty x)
    (KP.successor_isOrdinal (ZF.modelsKP Z) card.1.1 succ) card.2
    C (FullMap.identity M) cnt card (tail_size C hw card succ l tail) space o order

variable (c : Context.{u}) (w : Window c)
local_alias "Z₀" => ZFC.models_zf_l c.C
local_alias "I₀" => pairs c.C

theorem open_coordinate {X T B U : c.M.Domain} (small : c.M.mem T w.V)
    (opens : OpenPoset (M := c.M) X T B U) :
    ∃ κ α, c.M.IsUncountableCardinal I₀ c.w κ ∧ c.M.CardinalLessOrEqual I₀ B κ ∧
      c.M.SuccessorOf α κ ∧ c.M.mem α c.δ := by
  obtain ⟨_,_,hw',above,reg,strong,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  obtain ⟨ξ,V,xd,rank,sv⟩ := (ZF.v_limit_mem_l I₀ Z₀ w.rank lim.2.2 T).mp small
  obtain ⟨μ,md,_,vi⟩ := ZFC.inaccessible_level_small_l I₀ c.C c.omega
    (hw'.eq_l Z₀.1 c.omega ▸ above) reg strong xd rank
  obtain ⟨κ,mk,kd,wk,rk,_⟩ := woodin_inaccessible_above_l I₀ c.C c.omega c.woodin md
  obtain ⟨α,succ⟩ := KP.exists_successor (ZF.modelsKP Z₀) κ
  have bv : c.M.MemberSubset B V := fun q hq =>
    v_transitive_l I₀ rank T sv q ((opens.carrier _).mp hq).1
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z₀ I₀ bv
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z₀ I₀ (rk.isCardinal.1.transitive.memberSubset mk)
  obtain ⟨_,inj⟩ := ZF.exists_compositionInjection Z₀ I₀ inc vi
  exact ⟨κ,α,⟨rk.isCardinal,wk⟩,ZF.exists_compositionInjection Z₀ I₀ inj incl,succ,
    YesMetaZFC.SetTheory.Pmax.Prep.succ_mem_limit_l Z₀ lim kd succ⟩

end UltimateL.Intro.WeakCollapse
