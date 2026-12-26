import UBDerivedWoodinClockSyntax
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

noncomputable def vp_stem_clock_min_m {n} (S w G s lam a : Term n) : Formula 1 n :=
  .disj (.conj (.mem a lam) (.conj (vp_stem_clock_good_m S w G s a)
    (Formula.forallMem a (.neg (vp_stem_clock_good_m S.weaken w.weaken G.weaken s.weaken .newest)))))
    (.conj (Formula.extensionalEq a w)
      (Formula.forallMem lam (.neg (vp_stem_clock_good_m S.weaken w.weaken G.weaken s.weaken .newest))))

theorem vp_stem_clock_min_closed {n} (S w G s lam a : Term n)
    (Sc:S.freeSupport=[]) (wc:w.freeSupport=[]) (Gc:G.freeSupport=[]) (sc:s.freeSupport=[])
    (lc:lam.freeSupport=[]) (ac:a.freeSupport=[]) :
    (vp_stem_clock_min_m S w G s lam a).FreeClosed := by
  have sub := vp_stem_clock_good_closed S.weaken w.weaken G.weaken s.weaken .newest
    (by simpa using Sc) (by simpa using wc) (by simpa using Gc) (by simpa using sc) rfl
  exact ⟨⟨⟨ac,lc⟩,vp_stem_clock_good_closed _ _ _ _ _ Sc wc Gc sc ac,
    (Formula.forallMem_freeClosed _ _).mpr ⟨ac,sub⟩⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨ac,wc⟩,
    (Formula.forallMem_freeClosed _ _).mpr ⟨lc,sub⟩⟩

def VpStemClockMin (S w G s lam a : M.Domain) : Prop :=
  (M.mem a lam∧VpStemClockGood Z S w G s a∧∀b,M.mem b a→¬VpStemClockGood Z S w G s b)∨
    (a=w∧∀b,M.mem b lam→¬VpStemClockGood Z S w G s b)

theorem vp_stem_clock_min_read {n} (ρ : Env M n) (S w G s lam a : Term n) :
    Formula.satisfies ρ (vp_stem_clock_min_m S w G s lam a) ↔
      VpStemClockMin Z (S.eval ρ) (w.eval ρ) (G.eval ρ) (s.eval ρ) (lam.eval ρ) (a.eval ρ) := by
  simp only [vp_stem_clock_min_m,VpStemClockMin,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,vp_stem_clock_good_read Z,Formula.satisfies_forallMem_iff,
    Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq Z.1,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

include Z in
theorem vp_stem_clock_min_unique {S w G s lam a b : M.Domain} (ol:M.IsOrdinal lam)
    (ha:VpStemClockMin Z S w G s lam a) (hb:VpStemClockMin Z S w G s lam b) : a=b := by
  rcases ha with ⟨al,ag,amin⟩|⟨aw,an⟩ <;> rcases hb with ⟨bl,bg,bmin⟩|⟨bw,bn⟩
  · rcases KP.ordinal_trichotomy_l K (ol.mem al) (ol.mem bl) with eq|lt|gt
    · exact eq
    · exact (bmin a lt ag).elim
    · exact (amin b gt bg).elim
  · exact (bn a al ag).elim
  · exact (an b bl bg).elim
  · exact aw.trans bw.symm

include Z in
theorem vp_stem_clock_min_total {S w G s lam : M.Domain} (ol:M.IsOrdinal lam) (wl:M.mem w lam) :
    ∃ a,M.mem a lam∧VpStemClockMin Z S w G s lam a := by
  by_cases hit:∃ a,M.mem a lam∧VpStemClockGood Z S w G s a
  · obtain ⟨a,al,ag⟩ := hit
    let ρ : Env M 4 := ⟨fun i=>[S,w,G,s].get i,fun _=>s⟩
    let φ : UnarySchema 4 := ⟨closedₛ[vp_stem_clock_good_closed _ _ _ _ _ rfl rfl rfl rfl rfl]
      vp_stem_clock_good_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
    have read b : φ.denote ρ b↔VpStemClockGood Z S w G s b := by
      simp only [φ,schema_eval,vp_stem_clock_good_read Z]; rfl
    obtain ⟨b,ba,bg,bmin⟩ := ZF.ordinal_min_l Z φ ρ (ol.mem al) ((read a).mpr ag)
    have bl : M.mem b lam := by
      rcases KP.ordinal_trichotomy_l K ba (ol.mem al) with eq|lt|gt
      · exact eq.symm ▸ al
      · exact ol.transitive a al b lt
      · exact (bmin a gt ((read a).mpr ag)).elim
    exact ⟨b,bl,.inl ⟨bl,(read b).mp bg,fun c cb cg=>bmin c cb ((read c).mpr cg)⟩⟩
  · exact ⟨w,wl,.inr ⟨rfl,fun b bl bg=>hit ⟨b,bl,bg⟩⟩⟩

include Z in
/-- The least actual local true Woodin above the first Hartogs cutoff
of the last degree, if possible, with a literal omega fallback. The
result is an internal function of all finite stems and countable
ordinal bounds; no choice of degree representative or local model. -/
theorem vp_stem_clock_table {S w G F lam : M.Domain} (ol:M.IsOrdinal lam) (wl:M.mem w lam) :
    ∃ H,M.IsSetFunctionFromTo J H F lam∧
      ∀ s a,Rd_entry_d s a H↔M.mem s F∧VpStemClockMin Z S w G s lam a := by
  let ρ : Env M 4 := ⟨fun i=>[S,w,G,lam].get i,fun _=>w⟩
  let φ : BinarySchema 4 := ⟨closedₛ[vp_stem_clock_min_closed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
    vp_stem_clock_min_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) (.bound 5) .newest⟩
  have read s a : φ.denote ρ s a↔VpStemClockMin Z S w G s lam a := by
    simp only [φ,schema_eval,vp_stem_clock_min_read Z]; rfl
  obtain ⟨H,hf,hr⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ (source:=F) (target:=lam)
    (fun s _=>by obtain ⟨a,_,am⟩ := vp_stem_clock_min_total Z (S:=S) (G:=G) (s:=s) ol wl; exact ⟨a,(read s a).mpr am⟩)
    (fun s _ a b ha hb=>vp_stem_clock_min_unique Z ol ((read s a).mp ha) ((read s b).mp hb))
    (fun s a _ h=>((read s a).mp h).elim (fun h=>h.1) (fun h=>h.1.symm ▸ wl))
  exact ⟨H,hf,fun s a=>(hr s a).trans (and_congr Iff.rfl (read s a))⟩

#print axioms vp_stem_clock_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
