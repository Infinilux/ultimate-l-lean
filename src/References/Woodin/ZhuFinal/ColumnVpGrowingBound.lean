import ColumnVpGrowingCardinal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

theorem vp_growing_step_bound {w κ θ α B P F Y : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (oθ : M.IsOrdinal θ) (aθ : M.mem α θ)
    (ac : M.CardinalLessOrEqual I α κ)
    (ff : M.IsSetFunction I F) (fd : M.IsDomainOf I α F)
    (pf : M.IsSetFunction I P) (pd : M.IsDomainOf I θ P)
    (psmall : ∀i D,Rd_entry_d i D P→M.TransitiveSet D∧M.CardinalLessOrEqual I D κ)
    (fsmall : ∀i D,Rd_entry_d i D F→M.TransitiveSet D∧M.CardinalLessOrEqual I D κ)
    (base : ∃D,Tc_d (M:=M) B D∧M.CardinalLessOrEqual I D κ)
    (step : VpGrowStep (M:=M) B P F Y) : M.CardinalLessOrEqual I Y κ := by
  obtain ⟨U,⟨a,L,p,q,r,da,Lr,pp,qq,rr,tc⟩,jh⟩ := step
  have eq : a=α := Z.1.eq_of_same_members a α fun i=>(da i).trans (fd i).symm
  subst a
  have lr : M.IsRestrictionOf I L P α := Lr
  obtain ⟨F',ft,fc⟩ := vp_transitive_table_bound C hw inf (oθ.mem aθ) ac ff fd fsmall
  obtain ⟨L',lt,lc⟩ := vp_transitive_table_bound C hw inf (oθ.mem aθ) ac
    (lr.isSetFunction pf) (lr.isDomainOf pd (oθ.transitive α aθ))
    (fun i D iD=>psmall i D ((lr.2 i D).mp iD).2)
  obtain ⟨A,ar⟩ := KP.exists_insert K α α
  have at' : M.TransitiveSet A := by
    intro a aa b ba
    apply (ar b).mpr
    left
    exact ((ar a).mp aa).elim (fun h=>(oθ.mem aθ).transitive a h b ba) (fun h=>h ▸ ba)
  have alc := ZF.infinite_insert_l I Z hw inf ac ar
  obtain ⟨D,dt,dc⟩ := base
  obtain ⟨E,er,et,ec⟩ := vp_transitive_union C ft.1 lt.1 w κ hw inf fc lc
  obtain ⟨G,gr,gt,gc⟩ := vp_transitive_union C at' dt.1 w κ hw inf alc dc
  obtain ⟨H,hr,ht,hc⟩ := vp_transitive_union C et gt w κ hw inf ec gc
  obtain ⟨J,js⟩ := jh_step_exists_l Kπ H
  have jc := vp_jh_step_cardinal C hw inf ht hc js
  have jt := jh_step_transitive_l Kπ ht js
  have jcl := jh_step_spec_l Kπ js
  have fj := jcl.2.1 F ((hr F).mpr (.inl ((er F).mpr (.inl ft.2.1))))
  have lj := jcl.2.1 L ((hr L).mpr (.inl ((er L).mpr (.inr lt.2.1))))
  have aj := jcl.2.1 α ((hr α).mpr (.inr ((gr α).mpr (.inl ((ar α).mpr (.inr rfl))))))
  have bj := jcl.2.1 B ((hr B).mpr (.inr ((gr B).mpr (.inr dt.2.1))))
  have pj := vp_rud_pair_closed jcl.1 fj lj pp
  have qj := vp_rud_pair_closed jcl.1 aj bj qq
  have rj := vp_rud_pair_closed jcl.1 pj qj rr
  have uc := vp_card_subset C (tc.2.2 J jt rj) jc
  exact vp_jh_step_cardinal C hw inf tc.1 uc jh

/-- All actual lower rank stages are bounded by the same infinite
cardinal. Induction uses the original model's set of counterexamples. -/
theorem vp_growing_chart_cardinal {w κ θ B P F : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (counts : ∀α,M.mem α θ→M.CardinalLessOrEqual I α κ)
    (pf : M.IsSetFunction I P) (pd : M.IsDomainOf I θ P)
    (psmall : ∀i D,Rd_entry_d i D P→M.TransitiveSet D∧M.CardinalLessOrEqual I D κ)
    (base : ∃D,Tc_d (M:=M) B D∧M.CardinalLessOrEqual I D κ) :
    ∀α Y,Rd_entry_d α Y F→M.CardinalLessOrEqual I Y κ := by
  obtainₛ D,dr := ⟪a∈θ | ∃Y,rd_entry0_sat_l(a,Y,F)∧¬Formula.satisfies_cardinalLessOrEqual_iff(Y,κ)⟫ using I
  intro a Y aY
  apply Classical.byContradiction
  intro bad
  have aθ := (rec.1.2.2 a).mpr ⟨Y,aY⟩
  have ad := (dr a).mpr ⟨aθ,Y,aY,bad⟩
  obtain ⟨b,bd,min⟩ := KP.mem_minimal_exists_d K ⟨a,ad⟩
  obtain ⟨bθ,U,bU,noc⟩ := (dr b).mp bd
  obtain ⟨L,lr,step⟩ := rec.2 b bθ U bU
  have small i T (it : Rd_entry_d i T L) : M.TransitiveSet T∧M.CardinalLessOrEqual I T κ := by
    obtain ⟨ib,edge⟩ := (lr.2 i T).mp it
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tr,_,_⟩ := vp_grow_chart_stage Z rec edge
    refine ⟨tr,?_⟩
    apply Classical.byContradiction
    intro bnd
    exact min i ((dr i).mpr ⟨rec.1.1.transitive b bθ i ib,T,edge,bnd⟩) ib
  exact noc (vp_growing_step_bound C hw inf rec.1.1 bθ (counts b bθ)
    (lr.isSetFunction rec.1.2.1) (lr.isDomainOf rec.1.2.2 (rec.1.1.transitive b bθ))
    pf pd psmall small base step)

#print axioms vp_growing_chart_cardinal
end UltimateL.RouteCol

