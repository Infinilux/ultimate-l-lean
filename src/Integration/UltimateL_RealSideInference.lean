import UltimateL_WeakGammaMatch
import UltimateL_OriginalFinalInference

/-! # Exact reduction of the matching task to real agreement

For arbitrary countable grounds the original comparison only aligns the
ordinals. Internal foundation in the common model upgrades this to alignment
on the whole ground. In the externally well-founded case the residual
condition can be stated purely in terms of bounded cuts of the filters.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
open Measure

/-- The two maps need not be internal. On each transitive set their
disagreement is nevertheless coded internally by the images of one
enumeration, since they agree on all its indices. -/
theorem FullMap.ext_of_ordinals {M D : Structure.{u}} (C : M.Models ZFC)
    (ZD : D.Models ZF) (e f : FullMap M D)
    (align : ∀ α, M.IsOrdinal α → e.map α = f.map α) (x : M.Domain) :
    e.map x = f.map x := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_,V,rank,hx⟩ := ZF.v_cover_l I Z x
  have tr := v_transitive_l I rank
  obtain ⟨κ,card,F,bij⟩ := ZFC.cardinal_rep_l I C V
  have fn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  let A := e.map V
  let B := e.map κ
  let L := e.map F
  let R := f.map F
  obtainₛ bad, law := ⟪z ∈ A | ∃ i ∈ B, rd_entry0_sat_l(i,z,L) ∧ ¬ rd_entry0_sat_l(i,z,R)⟫
  have detect (y : M.Domain) (hy : M.mem y V) : D.mem (e.map y) bad ↔ e.map y ≠ f.map y := by
    rw [law]
    constructor
    · rintro ⟨_,i,hi,edge,no⟩ eq
      obtain ⟨j,hj,rfl⟩ := (e.full _ _).mp hi
      obtain ⟨z,jz,ez⟩ := read_edge e fn edge
      have zy := e.inj ez
      subst z
      apply no
      rw [align j (card.1.mem hj),eq]
      exact mapped_edge f jz
    · intro ne
      obtain ⟨j,hj,jy⟩ := bij.2 y hy
      refine ⟨e.mem.mpr hy,e.map j,e.mem.mpr hj,mapped_edge e jy,?_⟩
      rw [align j (card.1.mem hj)]
      intro edge
      obtain ⟨z,jz,ez⟩ := read_edge f fn edge
      exact ne (ez.symm.trans (congrArg f.map (unique_edge fn jz jy)))
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,hu,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP ZD) ⟨_,(detect x hx).mpr ne⟩
  obtain ⟨y,hy,rfl⟩ := (e.full _ _).mp ((law u).mp hu).1
  have step (z) (hz : M.mem z y) : e.map z = f.map z := by
    apply Classical.byContradiction
    intro h
    exact least _ ((detect z (tr y hy z hz)).mpr h) (e.mem.mpr hz)
  apply (detect y hy).mp hu
  apply ZD.1.eq_of_same_members
  intro t
  rw [e.full,f.full]
  exact ⟨fun ⟨z,hz,eq⟩ => ⟨z,hz,(step z hz).symm.trans eq⟩,
    fun ⟨z,hz,eq⟩ => ⟨z,hz,(step z hz).trans eq⟩⟩


section Comparison
variable (c : Context.{u}) (s : Window c) (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z s.P s.U s.P s.J
local_alias "o" => ct_order_l Z s.carrier s.order
local_alias "ZA" => preserves_zf_l o Z s.generic

theorem match_iff_realSide {R Γ : A.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) R)
    (top : TopGamma (M := A) (a.i.map (a.j c.w)) R Γ) :
    Nonempty (Match c s a.e R Γ) ↔ Nonempty (RealCollapseSide c s a R) := by
  constructor
  · rintro ⟨m⟩
    have align := FullMap.ext_of_ordinals c.C m.model (a.e.composed m.e)
      (m.l.composed m.f) m.commute
    have hw := image_omega_kp_l m.l.map m.l.inj m.l.full Z
      (ZF.modelsKP (Collapse.zf c m.h)) c.omega
    exact ⟨⟨m.h,m.outer,m.model,m.e,m.f,m.l,m.checked,align,m.RH,
      (m.realH.1.eq_l (Collapse.zf c m.h).1 hw) ▸ m.realH,m.reals⟩⟩
  · rintro ⟨m⟩
    exact m.matching c s a real top

end Comparison


section Filters
variable (c : Context.{u}) (s : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "A" => extension_l c.M Z s.P s.U s.P s.J
local_alias "o" => ct_order_l Z s.carrier s.order
local_alias "ZA" => preserves_zf_l o Z s.generic

/-- A condition on the two generic filters. No presentation, real space,
UB predicate or measured tree occurs in this statement. -/
def AlignedCuts : Prop :=
  ∃ (h : Collapse c) (i : FullMap c.M A) (k : FullMap c.M (Collapse.extension c h)),
    (∀ x, Gval_d c.M s.P s.U s.P s.J x (i.map x)) ∧
    (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧
    Keeps c.C c.δ s.J k ∧ Keeps c.C c.δ h.H i ∧
    ∃ (D : Structure.{u}), D.Models ZF ∧
      ∃ (e : FullMap A D) (f : FullMap (Collapse.extension c h) D),
        ∀ α, c.M.IsOrdinal α → e.map (i.map α) = f.map (k.map α)

variable (a : CountablePresentation c.C s.order s.generic)

theorem match_iff_alignedCuts {R Γ : A.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP ZA)) (a.i.map (a.j c.w)) R)
    (top : TopGamma (M := A) (a.i.map (a.j c.w)) R Γ) :
    Nonempty (Match c s a.e R Γ) ↔ AlignedCuts c s := by
  rw [match_iff_realSide c s a real top]
  constructor
  · rintro ⟨m⟩
    obtain ⟨left,right⟩ := shared_cuts_at_of_real_agreement c s m.h a m.l m.checked
      m.model m.e m.f real m.realH m.reals m.commute
    exact ⟨m.h,a.e,m.l,a.ground,m.checked,left,right,m.outer,m.model,m.e,m.f,fun α _ => m.commute α⟩
  · rintro ⟨h,i,k,ci,ck,left,right,D,ZD,e,f,ord⟩
    let ZB := Collapse.zf c h
    have align (x) : e.map (i.map x) = f.map (k.map x) :=
      FullMap.ext_of_ordinals c.C ZD (i.composed e) (k.composed f) ord x
    have eq (x) : a.e.map x = i.map x := (a.ground x).unique_l o Z s.generic (ci x)
    have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZB) c.omega
    obtain ⟨S,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP ZB)) ZB hw
    refine ⟨⟨h,D,ZD,e,f,k,ck,fun x => (congrArg e.map (eq x)).trans (align x),S,hs,?_⟩⟩
    have bdA := tower_bounded_hits c.C c.omega c.woodin s.rank s.carrier s.order s.generic
    have bdB := Levy.bounded_hits c.C c.omega h.levy c.woodin s.rank h.generic
    rw [(copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1,eq] at real
    apply ZD.1.eq_of_same_members
    intro z
    rw [e.full,f.full]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have fx := fn0_of_function_l (ZF.modelsKP ZA) ((real.2 x).mp hx)
      obtain ⟨y,fy,xy⟩ := bdA.transfer_common c.C o s.generic i ci ZB k left ZD e f align fx
      exact ⟨y,(hs.2 y).mpr (fn0_function_l (ZF.modelsKP ZB) fy),xy.symm⟩
    · rintro ⟨y,hy,rfl⟩
      have fy := fn0_of_function_l (ZF.modelsKP ZB) ((hs.2 y).mp hy)
      obtain ⟨x,fx,yx⟩ := bdB.transfer_common c.C (Levy.poset Z h.levy) h.generic k ck ZA i
        right ZD f e (fun t => (align t).symm) fy
      exact ⟨x,(real.2 x).mpr (fn0_function_l (ZF.modelsKP ZA) fx),yx.symm⟩

/-- Pointwise in the actual collapse generic, even before existential
quantification. The comparison never changes the filter. -/
theorem sameUB_iff_sharedCuts (wf : WellFounded c.M.mem) (h : Collapse c) :
    SameUB c s wf h ↔ SharedCuts c s h := by
  let b := actualTower c.C s.order s.generic c.omega c.woodin s.rank s.carrier
  obtain ⟨R,r⟩ := baire_exists_l (pairs c.C) Z c.omega
  have real := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier b r
  obtain ⟨Γ,top⟩ := topGamma_exists ZA (b.i.map (b.j c.w)) (b.i.map (b.j R))
  let ZB := Collapse.zf c h
  obtain ⟨l,ck⟩ := check_map Z (Levy.poset Z h.levy) h.generic
  have hw := image_omega_kp_l l.map l.inj l.full Z (ZF.modelsKP ZB) c.omega
  obtain ⟨S,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP ZB)) ZB hw
  obtain ⟨Λ,ht⟩ := topGamma_exists ZB (l.map c.w) S
  obtain ⟨t,onto⟩ := c.count
  obtain ⟨D,ZD,e,f,eq⟩ := common_outer ZA (Window.wf c s wf) (extension_countable_l Z t onto)
    ZB (Collapse.wf c wf h) (extension_countable_l Z t onto)
  have align := FullMap.unique wf ZD.1 (b.e.composed e) (l.composed f)
  constructor
  · intro same
    have gamma : e.map Γ = f.map Λ := (eq _ _).mpr (YesMetaZFC.Model.SmallGraph.SG_set.ext
      fun x => (represents_iff ZA _ real top x).symm.trans
        ((same x).trans (represents_iff ZB _ hs ht x)))
    exact sharedCuts_of_real_agreement c s h b l ck ZD e f real hs
      (real_image_of_gamma ZA ZB ZD.1 e f top ht gamma) align
  · intro cuts
    let m : RealCollapseSide c s b (b.i.map (b.j R)) :=
      ⟨h,D,ZD,e,f,l,ck,align,S,hs,(eq _ _).mpr (cuts.reals c s h wf real hs)⟩
    have gamma : e.map Γ = f.map Λ := m.collections c s b real top ht
    intro x
    rw [represents_iff ZA (Window.wf c s wf) real top,
      represents_iff ZB (Collapse.wf c wf h) hs ht,(eq _ _).mp gamma]

theorem alignedCuts_iff_sharedCuts (wf : WellFounded c.M.mem) :
    AlignedCuts c s ↔ ∃ h : Collapse c, SharedCuts c s h := by
  let b := actualTower c.C s.order s.generic c.omega c.woodin s.rank s.carrier
  obtain ⟨R,r⟩ := baire_exists_l (pairs c.C) Z c.omega
  have real := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier b r
  obtain ⟨Γ,top⟩ := topGamma_exists ZA (b.i.map (b.j c.w)) (b.i.map (b.j R))
  exact (match_iff_alignedCuts c s b real top).symm.trans
    ((match_iff c s wf b.e real top).trans (exists_congr (sameUB_iff_sharedCuts c s wf)))
end Filters

theorem matchingUB_iff_sharedCuts : MatchingUB.{u} ↔
    ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ s : Window c, ∃ h : Collapse c, SharedCuts c s h :=
  ⟨fun H c wf s => (exists_congr (sameUB_iff_sharedCuts c s wf)).mp (H c wf s),
   fun H c wf s => (exists_congr (sameUB_iff_sharedCuts c s wf)).mpr (H c wf s)⟩

/-- The remaining forcing problem, with no well-foundedness restriction. -/
def FilterComparison : Prop := ∀ (c : Context.{u}) (s : Window c), AlignedCuts c s

theorem FilterComparison.traceTests (H : FilterComparison.{u})
    (woodin49 : Derives ZFC WeakCollapse.weakSentence) : TraceTests.{u} := by
  refine PovedaWeakSealingCitation.TowerAndMatching.traceTests
    ⟨countable_maximality_for_trace, countableTowerSteel, ?_⟩ woodin49
  intro c s a R Γ real top
  exact (match_iff_alignedCuts c s a real top).mpr (H c s)

/-- Theorem 3.7 in the original arbitrary ZFC ground, without Remark 4.4. -/
theorem FilterComparison.theorem37 (H : FilterComparison.{u})
    (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    {M : Structure.{u}} (C : M.Models ZFC) {w δ R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_sc C (H.traceTests woodin49) sc pc real good

/-- Corollaries 3.8–3.9. Consistency is needed only to conclude
nonprovability over the theory with an extendible cardinal. -/
theorem FilterComparison.cor38_and_cor39 (H : FilterComparison.{0})
    (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    (woodin44 : WoodinChoice) :
    Cor38 ∧ (∀ M : Structure.{v}, ¬ Candidate M) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) := by
  obtain ⟨cor38, cor39⟩ := PovedaCitation.cor38_and_cor39_checked (H.traceTests woodin49) woodin44
  exact ⟨cor38, refute_candidate cor38, cor39⟩

end UltimateL.Sealing
