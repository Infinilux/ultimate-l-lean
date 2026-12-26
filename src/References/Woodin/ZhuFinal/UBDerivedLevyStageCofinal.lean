import UBDerivedLevyStageGeneric
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include CW in
theorem vp_stage_succ {ω A A₀ P R lam T U Q S B L X P' R' G F E H m n κ:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (mw:W.mem m ω) (succ:W.SuccessorOf n m) (ik:Entry_d W m κ A) :
    ∃ δ,W.SuccessorOf δ κ∧W.mem δ lam∧W.IsOrdinal δ∧
      ∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n) := by
  obtain ⟨δ,suc⟩ := KP.exists_successor K κ
  have ord i κ (ik:Entry_d W i κ A) := (big i κ ik).1.1
  have od := KP.successor_isOrdinal K (ord m κ ik) suc
  obtain ⟨j,sj,jw⟩ := hw.1.2 m mw
  obtain ⟨k,sk,kw⟩ := hw.1.2 j jw
  obtain ⟨α,αA,jα⟩ := af.2.2 j jw
  obtain ⟨β,βA,kβ⟩ := af.2.2 k kw
  have κα := inc m j κ α sj.predecessor_mem ik jα
  have αβ := inc j k α β sk.predecessor_mem jα kβ
  have sub : W.MemberSubset δ α := fun x hx=>((suc x).mp hx).elim
    ((ord j α jα).transitive κ κα x) (fun e=>(Z.1.eq_of_same_members x κ e).symm ▸ κα)
  have δβ : W.mem δ β := by
    rcases KP.ordinal_trichotomy_l K od (ord j α jα) with e|lt|gt
    · exact e.symm ▸ αβ
    · exact (ord k β kβ).transitive α αβ δ lt
    · exact (KP.mem_irrefl_d K α (sub α gt)).elim
  exact ⟨δ,suc,(comp.supremum δ).mpr ⟨k,β,kw,kβ,δβ⟩,od,
    fun ξ i idx=>vp_stage_index CW hw af ord inc comp.table comp.rows mw succ ik suc idx⟩

include CW in
theorem vp_stage_for_prefix {ω A A₀ P R lam T U Q S B L X P' R' G F E H n:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (nw:W.mem n ω) :
    ∃ δ,W.mem δ lam∧W.IsOrdinal δ∧∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n) := by
  rcases Internal.omega_cases_l K hw nw with empty|⟨m,mw,succ⟩
  · obtain ⟨κ,κA,ik⟩ := af.2.2 n nw
    have nκ := (big n κ ik).1.1.transitive ω (big n κ ik).2 n nw
    exact ⟨n,(comp.supremum n).mpr ⟨n,κ,nw,ik,nκ⟩,Structure.IsOrdinal.of_no_members empty,
      fun ξ i _=>⟨fun h=>(empty ξ h).elim,fun h=>(empty i h).elim⟩⟩
  · obtain ⟨κ,κA,ik⟩ := af.2.2 m mw
    obtain ⟨δ,suc,δl,od,idx⟩ := vp_stage_succ CW hw af big inc comp mw succ ik
    exact ⟨δ,δl,od,idx⟩

include CW in
theorem vp_stage_cofinal {ω A A₀ P R lam T U Q S B L X P' R' G F E H α:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (αl:W.mem α lam) :
    ∃ n δ,W.mem n ω∧W.mem δ lam∧W.mem α δ∧W.IsOrdinal δ∧
      ∀ ξ i,VpLevyIndex T i ξ→(W.mem ξ δ↔W.mem i n) := by
  obtain ⟨m,κ,mw,ik,ακ⟩ := (comp.supremum α).mp αl
  obtain ⟨n,succ,nw⟩ := hw.1.2 m mw
  obtain ⟨δ,suc,δl,od,idx⟩ := vp_stage_succ CW hw af big inc comp mw succ ik
  exact ⟨n,δ,nw,δl,(suc α).mpr (.inl ακ),od,idx⟩

#print axioms vp_stage_for_prefix
#print axioms vp_stage_cofinal
end UltimateL.HODSeat.RelativeDegree.Vopenka
