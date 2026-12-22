import UltimateL_SingleGraph
import UltimateL_GenericSegments
import UltimateL_CaptureInternalDcl

/-!
# Covering by actual internal conditions, Lemmas 2.12 and 2.13

A singleton is not closed under pairs. For X ∪ {s} we code a term
directly as the graph of a partial function with input s. This gives
the internal hull construction without replacing an internal
elementarity requirement by an external one.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CaptureModel

universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
  {X Y W P R S A θ s x : M.Domain} {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem singleton_values (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (ex : Elem M rd(W) A X) (sx : M.mem S X) (ss : M.mem s S)
    (sg : M.IsSingletonOf Y s) (win : Windows M X A A)
    (U : M.Domain) (un : M.IsUnionOfTwo U X Y)
    (z : M.Domain) (dz : definableIn M rd(W) A U z) :
    M.mem z A ∧ GraphValue A X Y z := by
  obtain ⟨_,_,za,_,_⟩ := Presented.dclValue dz
  obtain ⟨E,ex',ze,_⟩ := win z za
  obtain ⟨f,df,fn,edge⟩ := singleton_graph Z rank lim ex sx ex' ss ze un sg dz
  exact ⟨za,f,mem_of_definable ex df,s,(sg s).mpr rfl,edge,fun y _ sy => fn.2 s y z sy edge⟩

/-- The same construction works at a smaller regularity bound, needed
for the chain of small models in Claim 2.17.2. -/
theorem internal_singleton_hull {ω δ : M.Domain} {k : Kind} {names : List M.Domain}
    (hw : M.IsOmega ω) (wa : M.mem ω A) (above : M.mem ω δ)
    (card : M.IsCardinal I δ) (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I W A) (wo : M.IsSetCodedWellOrder I W A)
    (hx : InternalCond I k ω δ A W names X) (sx : M.mem S X) (ss : M.mem s S)
    (win : Windows M X A A) :
    ∃ Y U H, M.IsSingletonOf Y s ∧ M.IsUnionOfTwo U X Y ∧ Dcl M rd(W) A U H ∧
      Sub M X H ∧ M.mem s H ∧ InternalCond I k ω δ A W names H := by
  have tr := v_transitive_l I rank
  have ex := hx.1.external I Z hw tr
  obtain ⟨Y,sg⟩ := KP.exists_singleton (ZF.modelsKP Z) s
  have sy : M.mem s Y := (sg s).mpr rfl
  have ya : Sub M Y A := fun y hy => ((sg y).mp hy).symm ▸ tr _ (ex.1 _ sx) _ ss
  obtain ⟨U,H,un,d,xh,yh,hh⟩ := internal_graph_hull_of_values C hw wa above card rank lim
    rel wo hx (singleton_small Z hw above card sg) ya ⟨s,sy⟩
    (singleton_values C rank lim ex sx ss sg win) win
  exact ⟨Y,U,H,sg,un,d,xh,yh _ sy,hh⟩

theorem large_seed_internal (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta) (up : a.Upper I W P R) (xp : M.mem X P) :
    ∃ Q, M.mem Q a.measure ∧ ∀ s, M.mem s Q →
      ∃ H, M.mem H P ∧ EndExt M a.delta (V_d I) H X ∧ M.mem s H := by
  have hx : a.HighCond I X := up.sound Z xp
  obtain ⟨Q,hq,good⟩ := large_low C data strong hx
  refine ⟨Q,hq,?_⟩
  intro s hs
  have ss := data.measureData.ultra.1.1 Q hq s hs
  have sx := hx.2.1 a.smallPower (by simp [Parameters.highNames])
  have wa := v_transitive_l I data.highRank a.delta
    (hx.1.1 _ (hx.2.1 _ (by simp [Parameters.highNames]))) _ data.above
  obtain ⟨Y,U,H,sg,un,d,xh,sh,hh⟩ := internal_singleton_hull C up.isOmega wa data.above
    data.regular.isCardinal data.highRank up.limit up.coded up.well ((up.carrier X).mp xp)
    sx ss (named_high_windows C data.toRankData hx)
  refine ⟨H,(up.carrier H).mpr hh,⟨xh,?_⟩,sh⟩
  intro z low zh
  have ex := hx.1.agree up.agrees
  obtain ⟨β,bx,bd,V,rv,zv⟩ := low
  have dt := data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _ (data.toRankData.delta_low Z)
  have bt := data.thetaRegular.isCardinal.1.transitive _ dt _ bd
  have zt := v_transitive_l I data.middleRank _ (ZF.v_mem_l I Z rv data.middleRank bt) _ zv
  obtain ⟨f,df,fn,edge⟩ := singleton_graph Z data.highRank up.limit ex sx (theta_mem C data hx)
    ss zt un sg ((d z).mp zh)
  exact good _ hs _ (mem_of_definable ex df) fn z ⟨β,bx,bd,V,rv,zv⟩ edge

theorem lemma_2_12_internal (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta) (up : a.Upper I W P R)
    (xθ : M.mem x a.thetaRank) (xp : M.mem X P) :
    ∃ H, M.mem H P ∧ EndExt M a.delta (V_d I) H X ∧ Covers M a.smallPower x H := by
  obtain ⟨Q,hq,good⟩ := large_seed_internal C data strong up xp
  obtain ⟨cone,hc,read⟩ := data.measureData.fine x xθ
  obtain ⟨s,hs,hs'⟩ := data.measureData.common hq hc
  obtain ⟨H,hp,ext,sh⟩ := good s hs
  obtain ⟨sp,xs⟩ := (read s).mp hs'
  exact ⟨H,hp,ext,s,sh,sp,xs⟩

theorem dense_open_on (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W P R) (xθ : M.mem x a.thetaRank) :
    ∃ E, (∀ H, M.mem H E ↔ M.mem H P ∧ Covers M a.smallPower x H) ∧
      Lower_d M P R P (fun H => M.mem H E) ∧
      ∀ p, Dense_d M P R P (fun H => M.mem H E) p := by
  obtain ⟨E, read⟩ := covers_set Z P a.smallPower x
  refine ⟨E, read, ?_, ?_⟩
  · intro p q _ h hp
    exact (read q).mpr ⟨h.1, covers_open ((up.graph q p).mp h.2.2).2.2 ((read p).mp hp).2⟩
  · intro _ q hq
    obtain ⟨H,hp,ext,cov⟩ := lemma_2_12_internal C data strong up xθ hq.1
    have hn : H ≠ P := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp)
    exact ⟨H, ⟨hp, hn, (up.graph H q).mpr ⟨hp, hq.1, ext⟩⟩, (read H).mpr ⟨hp, cov⟩⟩

theorem generic_covers_internal (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W P R) (gen : Generic_d M P R P K) (xθ : M.mem x a.thetaRank) :
    ∃ s, unionK M K s ∧ M.mem s a.smallPower ∧ M.mem x s := by
  obtain ⟨E, read, _, dense⟩ := dense_open_on C data strong up xθ
  obtain ⟨p, hp⟩ := gen.inhabited
  obtain ⟨q, hq, qe⟩ := gen.meets p hp E (dense p)
  obtain ⟨s, sq, sp, xs⟩ := ((read q).mp qe).2
  exact ⟨s, ⟨q, hq, sq⟩, sp, xs⟩

theorem corollary_2_13_internal (data : a.Data I)
    (strong : M.IsStrongLimitCardinal I a.delta)
    (up : a.Upper I W P R) (gen : Generic_d M P R P K) : Above a K := by
  have sub := v_transitive_l I data.middleRank _ (delta_below C data)
  intro α ha
  obtain ⟨s, ⟨X, kx, sx⟩, sp, hs⟩ := generic_covers_internal C data strong up gen (sub α ha)
  have hx : a.HighCond I X := up.sound Z (gen.proper X kx).1
  obtain ⟨d, dx, dd, upper⟩ := bound_in_model Z hx.1 (v_transitive_l I data.highRank)
    data.regular data.towerData.limit data.above
    (hx.2.1 a.delta (by simp [Parameters.highNames])) sx ((data.measureData.space s).mp sp).2
  exact ⟨d, ⟨X, kx, dx⟩, sub d dd, dd, upper α hs ha⟩

end UltimateL.CoveringInternal
