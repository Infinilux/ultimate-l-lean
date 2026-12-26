import UltimateL_WoodinGHMartinProjectionBallot
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem measure_projection {w R I C δ A W T G η Y ρ E O k l U V : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (clock : GhExactClock Z w E O)
    (ad : AD_d J) (node : GhMSNode Z w R C δ A W T G η Y k ρ)
    (later : GhMSNode Z w R C δ A W T G η Y l ρ)
    (ur : GhMSBallotRow Z w R C δ A W T G η Y ρ E O I k U) (vr : GhMSBallotRow Z w R C δ A W T G η Y ρ E O I l V)
    (lift : ∀ X X', (∀ q, M.mem q X' ↔ Fn0_d l η q ∧ ∃ p, M.mem p X ∧ M.MemberSubset p q) →
      GhMartinBallot Z w R C δ A W T G η Y k ρ E O I X → GhMartinBallot Z w R C δ A W T G η Y l ρ E O I X') :
    Rq_project_at_d η k l U V := by
  obtain ⟨a,ws,row⟩ := ur
  obtain ⟨b,ws',row'⟩ := vr
  refine ⟨a,b,ws,ws',?_⟩
  intro d da
  obtainₛ s,rs := ⟪q ∈ b | ∃ p ∈ d, p ⊆ q⟫
  have lifted X X' (p : ∀ r, M.mem r X' ↔ M.mem r b ∧ ∃ z, M.mem z X ∧ M.MemberSubset z r) :=
    lift X X' (fun r => (p r).trans (and_congr_left (fun _ => ws' r)))
  refine ⟨s,rs,fun hit => (row' s).mpr ⟨fun q qs => ((rs q).mp qs).1,lifted d s rs ((row d).mp hit).2⟩,?_⟩
  intro hit
  apply Classical.byContradiction
  intro notin
  obtainₛ d',diff := ⟪p ∈ a | ¬ p ∈ d⟫
  have old := (gh_martin_ballot_decides Z real idx clock ad node (X:=d) (A:=d')
    (fun q qf no => (diff q).mpr ⟨(ws q).mpr qf,no⟩)).resolve_left (fun h => notin ((row d).mpr ⟨da,h⟩))
  obtainₛ s',rs' := ⟪q ∈ b | ∃ p ∈ d', p ⊆ q⟫
  obtain ⟨z,empty,_⟩ := real.1.1.1
  apply gh_martin_ballot_proper Z real idx clock.turns later.scoring.length later.code later.live empty
  apply gh_martin_ballot_meet Z real idx clock ad later ((row' s).mp hit).2 (lifted d' s' rs' old)
  intro q qs qs'
  obtain ⟨qb,p,pd,pq⟩ := (rs q).mp qs
  obtain ⟨_,p',pd',pq'⟩ := (rs' q).mp qs'
  obtain ⟨pa',pn⟩ := (diff p').mp pd'
  have qf := fn0_function_l K ((ws' q).mp qb)
  have eq := ((ds_restrict_iff_l J (fn0_function_l K ((ws p).mp (da p pd))) qf.1).mpr pq).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K ((ws p').mp pa')) qf.1).mpr pq')
  exact (pn (eq ▸ pd)).elim

set_option maxHeartbeats 3300000 in
theorem gh_martin_positive_projection
    {w R I e E C P Q T δ Q' H T' J₀ digit G L V₀ W J₁ S N G₀ H₀ U₀ X K₀ η F Scores BVec
      E₀ O ρ k l U V : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (mono : GhMSNumberMonotone (M:=M) w e) (clock : GhExactClock Z w E₀ O) (ad : AD_d J) (dc : Dc_d J w)
    (good : ∀ c, M.mem c C ↔ M.mem c R ∧ GhMSGood (M:=M) w R e E c)
    (source : GhMSOriginalSource Z w E L W V₀ J₁ S N G₀ H₀)
    (common : GhMSCommonPayoffChart Z w R e C N V₀ U₀ X K₀)
    (ordη : M.IsOrdinal η) (fr : M.IsSetFunctionFromTo J F X η)
    (rule : ∀ p q a b, Rd_entry_d p a F → Rd_entry_d q b F → (GhMSCompare Z w R p q ↔ a=b ∨ M.mem a b))
    (ws : M.IsFunctionSpace J BVec w η) (yf : Fn0_d C BVec Scores)
    (scores : ∀ c f i a, Rd_entry_d c f Scores →
      (Rd_entry_d i a f ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F c i a))
    (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w P)
    (pair' : M.IsCartesianProduct J Q' w δ) (space : Fseq_space_d J w Q' H)
    (chart : GhMSLexChart Z w P Q δ J₀)
    (branch : ∀ c x y f h r, Fn0_d w w c → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
      Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J J₀ h r →
      GhMSEval (M:=M) w e c x y → (GhPlayBranch (M:=M) w δ Q' T' c r ↔ GhPlayBranch (M:=M) w P Q T y f))
    (unpack : ∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
      Td_zip_d x f h ∧ Fseq_recode_d J J₀ h r)
    (dual : ∀ c, Fn0_d w w c → (Tp_projection_d J w w Q' H T' c ↔ ¬ GhMSGood (M:=M) w R e E c))
    (pf : Fn0_d δ w digit) (gate : GhMSDomainGate (M:=M) w δ I e digit G)
    (digits : ∀ a x, Rd_entry_d a x digit ↔
      ∃ b t, M.mem x w ∧ M.mem b P ∧ J.Codes t x b ∧ Rd_entry_d t a J₀)
    (kw : M.mem k w) (pos : ∃ i, M.mem i k) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (node : GhMSNode Z w R C δ Q' H T' G η Scores k ρ) (later : GhMSNode Z w R C δ Q' H T' G η Scores l ρ)
    (ur : GhMSBallotRow Z w R C δ Q' H T' G η Scores ρ E₀ O I k U)
    (vr : GhMSBallotRow Z w R C δ Q' H T' G η Scores ρ E₀ O I l V) :
    Rq_project_at_d η k l U V := by
  obtain ⟨D,D',Q₀,tab,π,map⟩ := gh_martin_nested_partition Z real idx enum mono kw pos lw kl
  have fn {x} (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨z,zero,_⟩ := real.1.1.1
  apply measure_projection Z real idx clock ad node later ur vr
  intro d d' rel old
  apply gh_martin_project_ballot_win Z real idx enum mono clock map kw lw kl node.code _ old
  intro σ φ τ sr pr tr inside outside score
  by_cases tb : M.mem τ C
  · by_cases sb : M.mem σ C
    · obtain ⟨_,pb,g,h,σg,φh,win,p,pd,pf',ph⟩ := (score.resolve_left (fun p => p.1 sb)).resolve_left (fun p => p.1 sb)
      obtain ⟨b,bW,τb⟩ := yf.2.1 τ tb
      have hf := fn0_of_function_l K ((ws h).mp (yf.bound_l φh).2)
      have bf := fn0_of_function_l K ((ws b).mp bW)
      have ⟨agree,le⟩ := gh_martin_nested_good_scores Z real idx enum dc zero map kw lw kl source common sb pb
        (fn sr) (fn pr) ordη fr rule (fn0_of_function_l K ((ws g).mp (yf.bound_l σg).2)) hf bf
        scores σg φh τb win inside outside
      obtain ⟨q,qf,qb,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K bf) lw
      have qb' := (ds_restrict_iff_l J qf (fn0_function_l K bf).1).mp qb
      have pb' : M.MemberSubset p b := by
        intro r rp
        obtain ⟨i,ik,c,_,ric⟩ := pf'.1 r rp
        obtain ⟨r',ric',rb⟩ := (agree i ik c).mp ⟨r,ric,ph r rp⟩
        exact J.unique ric' ric ▸ rb
      have pq := ds_prefix_mono_l J (fn0_function_l K pf') qf.1
        ((ds_restrict_iff_l J (fn0_function_l K pf') (fn0_function_l K bf).1).mpr pb') qb kl
      exact .inr (.inr ⟨sb,tb,g,b,σg,τb,le,q,(rel q).mpr ⟨fn0_of_function_l K qf,p,pd,pq⟩,
        fn0_of_function_l K qf,qb'⟩)
    · exact .inl ⟨sb,tb⟩
  · have ⟨nb,cmp⟩ := gh_ms_nested_bad_score Z real idx enum kw lw kl map good ord pair pair' space chart branch unpack
      dual pf gate digits sr pr tr inside outside score tb
    exact .inr (.inl ⟨nb,tb,cmp⟩)

#print axioms gh_martin_positive_projection
end UltimateL.Intro.RankMarker
