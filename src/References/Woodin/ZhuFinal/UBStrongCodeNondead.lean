import UBStrongCodeRankGraphs
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3200000

/-- The structural heart of the strong-code argument: for every
measure-one restriction there is a genuine nondead local partial
isomorphism. No class ultrapower or external WF, and all strategy
outputs on finite histories of the old range are included. -/
theorem vp_actual_nondead {w D B₀ U F V X B Q π C V₀ G H σ z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D B)
    (range : M.IsUnionOf V B)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z a) (oz : M.IsOrdinal z)
    (zV : M.mem z V) (quo : RelQuotient U X Q)
    (πf : M.IsSetFunctionFromTo J π X Q) (πonto : M.IsSetSurjectiveOnto J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (ct : M.CardinalLessOrEqual J C w) (Gf : M.IsSetFunctionFromTo J G C V₀)
    (Hf : Fseq_space_d J w Q H) (σf : M.IsSetFunctionFromTo J σ H Q)
    (large : M.mem B₀ U) :
    ∃ d a T E u,M.mem d B₀ ∧ Rd_entry_d d a F ∧ VpLocalSpace U G d a Q T ∧
      VpLocalEdges H σ T a E ∧ M.mem u T ∧ ¬ ∃ b,VpDeadRank T a E u b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨P,Plaw⟩ := vp_config_space Z (w:=w) (X:=X)
  obtain ⟨s,sf,sr⟩ := fn0_constant_l K (A:=D) zV
  have sx := (secs s).mpr ⟨sf,fun d a i da di=>((sr d i).mp di).2.symm ▸ zero d a da⟩
  obtain ⟨p,pf,_⟩ := fn0_constant_l K (A:=w) sx
  have non : ∃ p,M.mem p P := ⟨p,(Plaw p).mpr (fn0_function_l K pf)⟩
  obtain ⟨γ,oγ,zγ,bound⟩ := vp_uniform_rank_bound Z
    (U:=U) (G:=G) (Q:=Q) (w:=w) (π:=π) (H:=H) (σ:=σ) ff oz
  obtain ⟨R,Rlaw⟩ := vp_rank_graph_exists Z (D:=D) (P:=P) (γ:=γ)
    (U:=U) (G:=G) (F:=F) (Q:=Q) (w:=w) (π:=π) (H:=H) (σ:=σ)
  obtain ⟨Kc,Blaw⟩ := vp_block_graph_exists Z (D:=D) (P:=P) (V:=V)
    (U:=U) (G:=G) (F:=F) (Q:=Q) (w:=w) (π:=π) (H:=H) (σ:=σ)
  have blockers p (pp : M.mem p P) : ∃ A,M.mem A U ∧ ∀ d,M.mem d A →
      ∃ a i,Rd_entry_d d a F ∧ M.mem i a ∧ VpHere Kc d p i := by
    obtain ⟨A,au,chart⟩ := vp_actual_partial_iso_chart Z hw ultra cc secs quo
      ((Plaw p).mp pp) πf classLaw ct Gf ff
    obtain ⟨C,cu,ca,cb⟩ := ultra.1.2.2.2 A B₀ au large
    refine ⟨C,cu,fun d dc' =>?_⟩
    have dd := ultra.1.1 C cu d dc'
    obtain ⟨a,u,da,c,iso⟩ := chart d (ca d dc')
    obtain ⟨T,E,tl,el⟩ := vp_local_spaces_at Z (U:=U) (G:=G) (d:=d) (a:=a) (Q:=Q) (H:=H) (σ:=σ)
    have ut := (tl u).mpr iso
    have dead : ∃ b,VpDeadRank T a E u b := by
      apply Classical.byContradiction
      intro nd
      exact no ⟨d,a,T,E,u,cb d dc',da,tl,el,ut,nd⟩
    obtain ⟨b,rank⟩ := dead
    obtain ⟨i,ia,block⟩ := vp_min_rank_has_block Z da tl el c rank
    have iV := (range i).mpr ⟨a,ff.output_mem_of_pairMember da,ia⟩
    exact ⟨a,i,da,ia,(Blaw d p i).mpr ⟨dd,pp,iV,block⟩⟩
  have extend p (pp : M.mem p P) s (sx : M.mem s X) :
      ∃ p',M.mem p' P ∧ ∃ A,M.mem A U ∧ ∀ d,M.mem d A →
        ∀ i,Rd_entry_d d i s → VpHere Kc d p i →
          ∃ b c,VpHere R d p b ∧ VpHere R d p' c ∧ M.mem c b := by
    have pf := (Plaw p).mp pp
    obtain ⟨p',p'f,ext⟩ := vp_config_extend Z hw dc pf πf πonto Hf σf sx
    have p'P := (Plaw p').mpr p'f
    obtain ⟨A,au,chart⟩ := vp_actual_partial_iso_chart Z hw ultra cc secs quo pf πf classLaw ct Gf ff
    obtain ⟨A',au',chart'⟩ := vp_actual_partial_iso_chart Z hw ultra cc secs quo p'f πf classLaw ct Gf ff
    obtain ⟨C,cu,ca,ca'⟩ := ultra.1.2.2.2 A A' au au'
    refine ⟨p',p'P,C,cu,fun d dc' i si bi=>?_⟩
    have dd := ultra.1.1 C cu d dc'
    obtain ⟨a,u,da,c,iso⟩ := chart d (ca d dc')
    obtain ⟨a',v,da',c',iso'⟩ := chart' d (ca' d dc')
    have eq := ff.1.2 d a' a da' da
    subst a'
    have edge := vp_chart_edge Z secs pf p'f πf sx dd si c c' iso ext
    obtain ⟨b,e,hr,hr',lt⟩ := vp_block_chart_descend Z ff da c c' iso iso' edge ((Blaw d p i).mp bi).2.2.2
    exact ⟨b,e,(Rlaw d p b).mpr ⟨dd,pp,bound d p b dd hr,hr⟩,
      (Rlaw d p' e).mpr ⟨dd,p'P,bound d p' e dd hr',hr'⟩,lt⟩
  exact vp_strong_rank_contradiction Z hw dc ultra cc secs ff range ford zero oγ zγ non
    (fun d p a dd pp r=>((Rlaw d p a).mp r).2.2.1)
    (fun d p a b dd pp ra rb=>vp_config_rank_unique Z ff ((Rlaw d p a).mp ra).2.2.2 ((Rlaw d p b).mp rb).2.2.2)
    blockers extend

#print axioms vp_actual_nondead
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
