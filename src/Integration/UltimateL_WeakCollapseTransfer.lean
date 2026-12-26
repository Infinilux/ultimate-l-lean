import UltimateL_LevyRankBound
import UltimateL_MatchingUB
import YesMetaZFC.SetTheory.Stationary.SingleTowerOrdinals

/-! # Transferring the trace from the ground to every Lévy collapse

First prescribe one condition in the matching collapse. The countable
tower contains all extension ordinals in its transitive image, so the
relative Jensen comparison also works in the forward direction.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

open Levy

theorem visible_through {K P U p : c.M.Domain} (l : Levy Z c.w c.δ K P U)
    (hp : c.M.mem p P) :
    ∃ s : InitialGeneric c.C c.w c.δ, Visible c w a s ∧ s.filter p := by
  obtain ⟨_,_,hw,wd,reg,_,_,_⟩ := c.woodin
  have lim := reg.isLimitOrdinal
  have pv := (Levy.bounds c.C c.omega l c.woodin w.rank).1 p hp
  obtain ⟨β,W,bδ,rW,pW⟩ := (ZF.v_limit_mem_l I Z w.rank lim.2.2 p).mp pv
  obtain ⟨K₀,P₀,U₀,low⟩ := levy_exists Z c.w β
  have ob := lim.1.mem bδ
  have bp := initial_at_rank c.C low l lim.1 ob (fun _ h => h) rW hp pW
  have small := carrier_mem_rank c.C low w.rank lim bδ (hw.eq_l Z.1 c.omega ▸ wd)
  obtain ⟨z,vz⟩ := visible_start c w a
  obtain ⟨H,seen⟩ := vz
  have lo := Levy.poset Z z.levy
  obtain ⟨j,_,T,sub,hit,g⟩ := tower_bounded_tail_generic c w a z (stage_small c w z)
    seen small (Levy.poset Z low) bp
  have gen := Generic_d.ground_pull_l (ZF.modelsKP Z) (preserves_zf_l lo Z z.generic).1
    j.map j.inj j.full g
  refine ⟨⟨β,K₀,P₀,U₀,low,ob,bδ,_,gen⟩,⟨T,?_⟩,p,hit,rfl⟩
  intro x
  constructor
  · intro hx
    obtain ⟨q,_,rfl⟩ := (a.e.full P₀ x).mp (sub x hx)
    exact ⟨q,⟨q,hx,rfl⟩,rfl⟩
  · rintro ⟨q,⟨t,ht,eq⟩,rfl⟩
    exact j.inj eq ▸ ht

variable {R Γ : c.M.Domain} (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)

theorem tower_trace_iff :
    Trace (M := c.M) R Γ ↔
    Trace (M := E) (a.i.map (a.j R)) (a.i.map (a.j Γ)) := by
  have el : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 2 := ⟨fun k => [R,Γ].get k,fun _ => R⟩
  have eq : Trace (M := c.M) R Γ ↔ Trace (M := N) (a.j R) (a.j Γ) :=
    (trace_sat_l Z ρ (.bound 0) (.bound 1)).symm.trans
      ((el _ (trace_m_freeClosed _ _ rfl rfl) ρ).trans
        (trace_sat_l ZN (image_env_l a.j ρ) (.bound 0) (.bound 1)))
  rw [eq]
  constructor
  · exact trace_transfer ZE ZN ZE (FullMap.identity E) a.i (fun x hx => by
      obtain ⟨p,op,px⟩ := ct_ordinals_l c.C c.omega c.woodin w.rank w.carrier w.order w.generic
        a.e.map a.e.inj a.e.full a.ground a.i.map a.i.inj a.i.full a.copy hx
      exact ⟨p,op,px.symm⟩) rfl rfl
  · exact trace_transfer ZN ZE ZE a.i (FullMap.identity E) (fun x hx =>
      ⟨_,(KP.kp_ord_image_l (ZF.modelsKP ZN) (ZF.modelsKP ZE)
        a.i.map a.i.inj a.i.full).mp hx,rfl⟩) rfl rfl

include w real good in
theorem collapse_through_iff {K P U p : c.M.Domain} (l : Levy Z c.w c.δ K P U)
    (hp : c.M.mem p P) :
    ∃ G, ∃ _ : Generic_d c.M P U P G, G p ∧
      (Trace (M := c.M) R Γ ↔ (extension_l c.M Z P U P G).SatisfiesSentence traceSentence) := by
  let b := actualTower c.C w.order w.generic c.omega c.woodin w.rank w.carrier
  obtain ⟨s,v,hit⟩ := visible_through c w b l hp
  obtain ⟨G,g,through,_,k,ck,kept,D,ZD,e,f,align,read⟩ :=
    aligned_visible_collapse_from c w b s v l
  let h : Collapse c := ⟨K,P,U,l,G,g⟩
  let L := Collapse.zf c h
  obtain ⟨re,ge⟩ := countable_sealing c.C w.order w.generic c.omega c.woodin w.rank w.carrier b
    (countable_maximality_for_trace c w b) real good (countableTowerSteel c w b R Γ real good)
  have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP L) c.omega
  obtain ⟨r,hr⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP L)) L hw
  obtain ⟨t,ht⟩ := topGamma_exists L (k.map c.w) r
  let o := Levy.poset Z l
  have bound := bounded_hits c.C c.omega l c.woodin w.rank g
  have re' := (Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier b).1 ▸ re
  have rr := baire_eq_of_mutual_reads ZE L ZD b.e k e f re' hr align
    (read (localCapture c w b)) (fun _ fy =>
      BoundedHits.transfer_by_graph c.C o g k ck bound ZE b.e kept fy)
  let m : RealCollapseSide c w b (b.i.map (b.j R)) := ⟨h,D,ZD,e,f,k,ck,align,r,hr,rr⟩
  have gg := m.collections c w b re ge ht
  refine ⟨G,g,(through p (s.generic.proper p hit).1).mp hit,(tower_trace_iff c w b).trans
    (Iff.trans ?_ (trace_iff L hr ht).symm)⟩
  exact ⟨trace_transfer L ZE ZD f e
    (compare_ordinals Z o g ZE k ck b.e f e (fun x _ => (align x).symm)) rr.symm gg.symm,
    trace_transfer ZE L ZD e f
      (compare_ordinals Z O w.generic L b.e b.ground k e f (fun x _ => align x)) rr gg⟩

/-- A closed sentence with the same truth value on a family meeting
every cone has this truth value in every generic extension. -/
theorem sentence_of_cones {M : Structure.{u}} (z : M.Models ZF) {P U : M.Domain}
    (o : Cond_order_d M P U P) (φ : Sentence) (B : Prop)
    (cones : ∀ p, M.mem p P → ∃ G, ∃ _ : Generic_d M P U P G, G p ∧
      (B ↔ (extension_l M z P U P G).SatisfiesSentence φ))
    {G} (g : Generic_d M P U P G) :
    B ↔ (extension_l M z P U P G).SatisfiesSentence φ := by
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => P⟩
  have read (ψ : Sentence) {H} (h : Generic_d M P U P H) :
      (∃ p, H p ∧ Forces_d M P U P ψ.formula ρ p) ↔
        (extension_l M z P U P H).SatisfiesSentence ψ := by
    obtain ⟨x⟩ := (extension_l M z P U P H).nonempty
    exact (forcing_closed_truth_l z o h ψ.formula ψ.freeClosed ρ ⟨Fin.elim0,fun _ => x⟩
      (fun i => i.elim0)).trans (sat_at ψ (fun _ => x))
  have send (ψ : Sentence) (h : (extension_l M z P U P G).SatisfiesSentence ψ) :
      ∃ H, (B ↔ (extension_l M z P U P H).SatisfiesSentence φ) ∧
        (extension_l M z P U P H).SatisfiesSentence ψ := by
    obtain ⟨p,gp,f⟩ := (read ψ g).mpr h
    obtain ⟨H,gh,ph,eq⟩ := cones p (g.proper _ gp).1
    exact ⟨H,eq,(read ψ gh).mp ⟨p,ph,f⟩⟩
  constructor
  · intro b
    apply Classical.byContradiction
    intro fail
    obtain ⟨_,eq,neg⟩ := send (negative φ) (satisfies_negative.mpr fail)
    exact satisfies_negative.mp neg (eq.mp b)
  · intro h
    obtain ⟨_,eq,yes⟩ := send φ h
    exact eq.mpr yes

include real good in
theorem trace_collapse_iff (h : Collapse c) :
    Trace (M := c.M) R Γ ↔ (Collapse.extension c h).SatisfiesSentence traceSentence := by
  obtain ⟨u⟩ := window_exists c c.woodin
  exact sentence_of_cones Z (Levy.poset Z h.levy) traceSentence _
    (fun _ hp => collapse_through_iff c u real good h.levy hp) h.generic

theorem test_ground_iff : Test c ↔ c.M.SatisfiesSentence traceSentence := by
  obtain ⟨r,hr⟩ := baire_exists_l I Z c.omega
  obtain ⟨t,ht⟩ := topGamma_exists Z c.w r
  rw [test_iff,trace_iff Z hr ht]
  constructor
  · intro h
    obtain ⟨g⟩ := collapse_exists c
    exact (trace_collapse_iff c hr ht g).mpr (h g)
  · exact fun tr g => (trace_collapse_iff c hr ht g).mp tr

theorem derives_iff_ground :
    Derives ZFC weakSentence ↔ ∀ c : Context.{0}, c.M.SatisfiesSentence traceSentence :=
  weak_iff_derives.symm.trans (forall_congr' fun d => test_ground_iff d)

/-- The ground assertion as a pure membership sentence with its original
large-cardinal antecedent. -/
noncomputable def groundSentence : Sentence :=
  Sentence.ofFormula (.imp supercompactSentence.formula
    (.imp Axioms.woodin_proper.formula traceSentence.formula))
    ⟨supercompactSentence.freeClosed,Axioms.woodin_proper.freeClosed,traceSentence.freeClosed⟩

theorem ground_read {M : Structure.{u}} (C : M.Models ZFC) :
    M.SatisfiesSentence groundSentence ↔
      (∃ δ, SupercompactAt (pairs C) δ) → Wd_proper_d (pairs C) →
        M.SatisfiesSentence traceSentence := by
  obtain ⟨x⟩ := M.nonempty
  let f := fun _ : FreeVarId => x
  rw [← sat_at groundSentence f,← satisfies_supercompact C,
    ← wd_proper_axiom_sat_l (pairs C) C.1,← sat_at supercompactSentence f,
    ← sat_at Axioms.woodin_proper f,← sat_at traceSentence f]
  exact (Formula.satisfies_imp_iff _ _ _).trans
    (imp_congr_right fun _ => Formula.satisfies_imp_iff _ _ _)

theorem ground_equivalence {M : Structure.{u}} (C : M.Models ZFC)
    (cnt : ∃ e : Nat → M.Domain, Function.Surjective e) :
    M.SatisfiesSentence weakSentence ↔ M.SatisfiesSentence groundSentence := by
  rw [ground_read C]
  constructor
  · rintro h ⟨δ,sc⟩ pc
    obtain ⟨ω,hw⟩ := ZF.exists_omega (ZFC.models_zf_l C)
    let d : Context := ⟨M,C,cnt,ω,δ,hw,sc,pc⟩
    exact (test_ground_iff d).mp (test_of_sentence d h)
  · intro h
    apply sentence_of_countable C cnt
    rintro d rfl
    exact (test_ground_iff d).mpr (h ⟨d.δ,d.sc⟩ d.pc)

noncomputable def comparisonSentence : Sentence :=
  Sentence.ofFormula (.conj (.imp weakSentence.formula groundSentence.formula)
    (.imp groundSentence.formula weakSentence.formula))
    ⟨⟨weakSentence.freeClosed,groundSentence.freeClosed⟩,
      groundSentence.freeClosed,weakSentence.freeClosed⟩

/-- The equivalence itself is a ZFC derivation. It leaves the proof of
either side of the equivalence open. -/
theorem comparison_derivation : Derives ZFC comparisonSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro M C
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => x⟩
  obtain ⟨N,_,th,_,_,cnt⟩ := FirstOrderSemantics.countable_env_l M C.1 ρ
  have cn := (th ZFC).mpr C
  let T : YesMetaZFC.SetTheory.Theory := fun s => s = comparisonSentence
  suffices hn : N.SatisfiesSentence comparisonSentence from
    ((th T).mp ⟨cn.1,fun s eq => Eq.mpr (congrArg N.SatisfiesSentence eq) hn⟩).2 _ rfl
  obtain ⟨y⟩ := N.nonempty
  let f := fun _ : FreeVarId => y
  have eq := ground_equivalence cn cnt
  rw [← sat_at weakSentence f,← sat_at groundSentence f] at eq
  rw [← sat_at comparisonSentence f]
  exact (Formula.satisfies_conj_iff _ _ _).mpr
    ⟨(Formula.satisfies_imp_iff _ _ _).mpr eq.mp,(Formula.satisfies_imp_iff _ _ _).mpr eq.mpr⟩

theorem derives_iff_trace :
    Derives ZFC weakSentence ↔ Derives (withWoodins supercompactSentence) traceSentence := by
  rw [derives_iff_ground]
  constructor
  · intro h
    apply withWoodins_derive
    intro M C cnt pc hs
    obtain ⟨δ,sc⟩ := (satisfies_supercompact C).mp hs
    obtain ⟨ω,hw⟩ := ZF.exists_omega (ZFC.models_zf_l C)
    exact h ⟨M,C,cnt,ω,δ,hw,sc,pc⟩
  · intro h d
    exact FirstOrderSemantics.sound_l (withWoodins_iff.mpr
      ⟨d.C,d.pc,(satisfies_supercompact d.C).mpr ⟨d.δ,d.sc⟩⟩) h

end UltimateL.Intro.WeakCollapse
