import UltimateL_WoodinBoundedPositiveBirth
import UltimateL_WoodinHomStarComplement
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # Analytic outputs with new real codes in the full collapse
Positive finite words have a single old numbering. The characteristic
real of an arbitrary full tree is captured in one proper stage. Decode
inside that actual stage and prove equality of the literal image with
the initial full tree; its projection, not just the old trace, is read. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u

section Codes
variable {D : Structure.{u}} (W : D.Models ZF)
local_alias "I₀" => kp_pair_l (ZF.modelsKP W)

private set_predicate Analytic_word_present_d / analytic_word_present_m (i h T) in D :=
  ⟪∃ q ∈ T, rd_entry0_sat_l(q,i,h)⟫

/-- No ground-real assumption on the binary characteristic real. The
membership decoder is exact for the old numbering, including the zero
and one bits. -/
theorem analytic_tree_has_real_code {w F T h zero one : D.Domain}
    (zw : D.mem zero w) (ow : D.mem one w) (diff : zero ≠ one)
    (hi : D.IsSetInjectionFromTo I₀ h F w) :
    ∃ c, Fn0_d w w c ∧ ∀ q, D.mem q F →
      (D.mem q T ↔ ∃ i, Rd_entry_d q i h ∧ Rd_entry_d i one c) := by
  obtainₛ c, fn, read := ⟪i ∈ w ↦ d ∈ w |
    (Analytic_word_present_d(i,h,T) ∧ d = one) ∨ (¬ Analytic_word_present_d(i,h,T) ∧ d = zero)⟫ using I₀
  case total =>
    intro i iw
    by_cases yes : Analytic_word_present_d i h T
    · exact ⟨one,.inl ⟨yes,rfl⟩⟩
    · exact ⟨zero,.inr ⟨yes,rfl⟩⟩
  case unique =>
    intro i iw a b ha hb
    rcases ha with ⟨yes,rfl⟩ | ⟨no,rfl⟩ <;> rcases hb with ⟨yes',rfl⟩ | ⟨no',rfl⟩
    · rfl
    · exact (no' yes).elim
    · exact (no yes').elim
    · rfl
  case bound =>
    intro i d _ h
    exact h.elim (fun eq => eq.2.symm ▸ ow) (fun eq => eq.2.symm ▸ zw)
  refine ⟨c,fn0_of_function_l (ZF.modelsKP W) fn,fun q qF => ⟨?_,?_⟩⟩
  · intro qt
    obtain ⟨i,iw,qi⟩ := hi.1.2.2 q qF
    exact ⟨i,qi,(read i one).mpr ⟨iw,.inl ⟨⟨q,qt,qi⟩,rfl⟩⟩⟩
  · rintro ⟨i,qi,bit⟩
    rcases ((read i one).mp bit).2 with ⟨⟨q',qt,qi'⟩,_⟩ | ⟨_,eq⟩
    · exact (hi.2 q q' i qi qi').symm ▸ qt
    · exact (diff eq.symm).elim
end Codes

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z lev) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ground : ∀ a, Gval_d M P U P G a (e.map a))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include lev gen ground in
/-- Decode a full-collapse real against the old natural numbering of
the finite words. The actual tree is separated in an actual proper
stage, and the equality of full trees is not restricted to old reals. -/
theorem actual_stage_of_real_coded_tree
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) (s : Stage)
    {F h one : M.Domain} {c T : E.Domain}
    (hi : M.IsSetInjectionFromTo I h F w)
    (real : Fn0_d (e.map w) (e.map w) c) (tree : Tree_d (e.map F) T)
    (read : ∀ q, E.mem q (e.map F) →
       (E.mem q T ↔ ∃ i, Rd_entry_d q i (e.map h) ∧ Rd_entry_d i (e.map one) c)) :
    ∃ t : Stage, M.MemberSubset s.α t.α ∧
      ∃ d X : t.model.Domain, Fn0_d (t.j.map w) (t.j.map w) d ∧ t.i.map d = c ∧
        Tree_d (t.j.map F) X ∧ t.i.map X = T ∧
        t.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) X (t.j.map w) := by
  obtain ⟨t,st,d,dr,de⟩ := real_after_stage lev gen ground s hw wd reg sl real
  let W := ZFC.models_zf_l t.zfc
  let Iₜ := kp_pair_l (ZF.modelsKP W)
  have ht := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) t.j.map t.j.inj t.j.full hi
  have hp := image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full hi
  let f := t.j.map F
  let a := t.j.map w
  let g := t.j.map h
  let b := t.j.map one
  obtainₛ X, cut := ⟪q ∈ f | ∃ i ∈ a, rd_entry0_sat_l(q,i,g) ∧ rd_entry0_sat_l(i,b,d)⟫ using Iₜ
  have edge (a b h : t.model.Domain) : Rd_entry_d a b h ↔
      Rd_entry_d (t.i.map a) (t.i.map b) (t.i.map h) := by
    let ρ : Env t.model 3 := ⟨fun k => [a,b,h].get k,fun _ => a⟩
    exact (rd_entry0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l t.i.map t.i.inj t.i.full (rd_entry0_delta_l ..) ρ).trans
        (rd_entry0_sat_l ZE.1 (image_env_l t.i.map ρ) (.bound 0) (.bound 1) (.bound 2)))
  have same : t.i.map X = T := by
    apply ZE.1.eq_of_same_members
    intro q
    constructor
    · intro hx
      obtain ⟨v,vX,rfl⟩ := (t.i.full X q).mp hx
      obtain ⟨vf,i,iw,vi,id⟩ := (cut v).mp vX
      have qf : E.mem (t.i.map v) (e.map F) := t.square F ▸ t.i.mem.mpr vf
      exact (read _ qf).mpr ⟨t.i.map i,t.square h ▸ (edge v i _).mp vi,
        by simpa only [t.square,de] using (edge i (t.j.map one) d).mp id⟩
    · intro ht'
      have qf := tree.1 q ht'
      obtain ⟨v,vf,rfl⟩ := (t.i.full (t.j.map F) q).mp (t.square F ▸ qf)
      obtain ⟨i,qi,bit⟩ := (read _ qf).mp ht'
      obtain ⟨i₀,iw,rfl⟩ := (t.i.full (t.j.map w) i).mp (t.square w ▸ hp.1.output_mem_of_pairMember qi)
      apply t.i.mem.mpr
      exact (cut v).mpr ⟨vf,i₀,iw,
        (edge v i₀ _).mpr (by simpa only [g,t.square] using qi),
        (edge i₀ (t.j.map one) d).mpr (by simpa only [t.square,de] using bit)⟩
  have tr : Tree_d (t.j.map F) X := by
    refine ⟨fun q hq => ((cut q).mp hq).1,fun q hq p hp sub => ?_⟩
    apply t.i.mem.mp
    rw [same]
    have qt : E.mem (t.i.map q) T := same ▸ t.i.mem.mpr hq
    have pf : E.mem (t.i.map p) (e.map F) := t.square F ▸ t.i.mem.mpr hp
    exact tree.2 _ qt _ pf ((image_subset_iff_l t.i.map t.i.inj t.i.full).mpr sub)
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection W Iₜ tr.1
  exact ⟨t,st,d,X,dr,de,tr,same,ZF.exists_compositionInjection W Iₜ ii
    (show t.model.IsSetInjectionFromTo Iₜ (t.j.map h) (t.j.map F) (t.j.map w) by
      simpa only [Iₜ,kp_pair_l] using ht)⟩

include lev gen ground in
/-- Every internally analytic set of reals in the complete ordinary
collapse has an actual Wilson witness. Its underlying analytic code
may have been added by the full generic. There is no supplied lower
tree, stage or membership trace in the input. -/
theorem hom_star_of_analytic_in_full_collapse
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    {R F N A : E.Domain} (ba : Baire_d J (e.map w) R)
    (fs : Fseq_space_d J (e.map w) (e.map w) F)
    (digits : Npair_d J (e.map w) N) (analytic : An_d J (e.map w) F R N A) :
    HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  classical
  have fw : E.CardinalLessOrEqual J (e.map w) (e.map w) :=
    ZF.exists_inclusionInjection ZE J (fun _ h => h)
  have hs : E.CardinalLessOrEqual J F (e.map w) := ZF.countable_fseq_l J ZE ba.1 fw fs
  obtain ⟨Q₁,F₁,T,p₁,f₁,tr,readT⟩ := an_prefix_tp_l ZE ba.1 ba fs hs digits analytic
  obtain ⟨Q,p⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨W,f⟩ := ZF.fseq_space_exists_l I Z hw Q
  have pe := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full p
  have eqQ := ZE.1.eq_of_same_members Q₁ (e.map Q) (fun q => (p₁ q).trans (pe q).symm)
  subst Q₁
  have fe := image_fseq_l Z ZE e.map e.inj e.full hw ba.1 f
  have eqF := ZE.1.eq_of_same_members F₁ (e.map W) (fun q => (f₁ q).trans (fe q).symm)
  subst F₁
  have ww : M.CardinalLessOrEqual I w w := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have qw : M.CardinalLessOrEqual I Q w := ZF.infinite_product_l I Z hw
    ⟨ZF.omega_cardinal_l I Z hw,ww⟩ ww ww p
  obtain ⟨h,hh⟩ := ZF.countable_fseq_l I Z hw qw f
  have he := image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full hh
  obtain ⟨zero,isZero,zw⟩ := hw.1.1
  obtain ⟨one,suc,ow⟩ := hw.1.2 zero zw
  have ne : e.map zero ≠ e.map one := fun eq => isZero zero ((e.inj eq).symm ▸ suc.predecessor_mem)
  obtain ⟨c,cr,readC⟩ := analytic_tree_has_real_code ZE (e.mem.mpr zw) (e.mem.mpr ow) ne
    (show E.IsSetInjectionFromTo J (e.map h) (e.map W) (e.map w) by simpa only [kp_pair_l] using he)
    (T := T)
  obtain ⟨s,_⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) lev gen ground hw reg.isCardinal.1 wd
  obtain ⟨t,_,d,X,_,_,xt,xe,n,ni⟩ :=
    actual_stage_of_real_coded_tree C lev gen e ground hw wd reg sl s hh cr tr readC
  let W' := ZFC.models_zf_l t.zfc
  have hwt := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W') hw
  have pt := image_product_l (hEN:=W'.1) (hPN:=KP.exists_pair (ZF.modelsKP W')) t.j.map t.j.inj t.j.full p
  have ft := image_fseq_l Z W' t.j.map t.j.inj t.j.full hw hwt f
  obtain ⟨B,readB,hom⟩ := numbered_positive_has_hom_star_birth C lev gen e ground count hw wd reg sl t pt ft xt ni
  have eq : B = A := by
    apply ZE.1.eq_of_same_members
    intro x
    have same : E.mem x B ↔ Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map W) T x := by
      simpa only [t.square,xe] using readB x
    exact same.trans (((readT x).trans (and_iff_right_of_imp (fun proj =>
      (ba.2 x).mpr (proj.elim fun _ r => r.2.2.1)))).symm)
  exact eq ▸ hom

include lev gen ground in
/-- Flip the exact same signed birth of the analytic complement. Thus
coanalytic sets with new parameters are covered without assuming any
additional projection closure of the derived class. -/
theorem hom_star_of_coanalytic_in_full_collapse
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ)
    {R F N A : E.Domain} (ba : Baire_d J (e.map w) R)
    (fs : Fseq_space_d J (e.map w) (e.map w) F)
    (digits : Npair_d J (e.map w) N) (coanalytic : Coan_d J (e.map w) F R N A) :
    HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  obtain ⟨B,analytic,flip⟩ := coanalytic
  exact hom_star_complement C lev gen e count ba flip
    (hom_star_of_analytic_in_full_collapse C lev gen e ground count hw wd reg sl ba fs digits analytic)

#print axioms hom_star_of_coanalytic_in_full_collapse
#print axioms analytic_tree_has_real_code
#print axioms actual_stage_of_real_coded_tree
#print axioms hom_star_of_analytic_in_full_collapse
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
