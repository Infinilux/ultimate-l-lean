import UltimateL_WoodinNumberedHomStarBirth
import UltimateL_WoodinOrdinaryPoolCoordinate
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax

/-! # A Hom* birth for a bounded-size positive tree
Only the tree's node set needs to have internal size below δ. A later
proper stage of the given Lévy generic makes that exact moved set
countable. The checked finite words make the two full tree images equal.
No countability or size restriction is put on the whole alphabet. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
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

include C in
private theorem ordinal_join_below {α β δ : M.Domain} (od : M.IsOrdinal δ)
    (ad : M.mem α δ) (bd : M.mem β δ) :
    ∃ κ, M.mem κ δ ∧ (α = κ ∨ M.mem α κ) ∧ (β = κ ∨ M.mem β κ) := by
  rcases od.compare_eq_l Z.1 ad bd with eq | lt | gt
  · exact ⟨β,bd,.inl eq,.inl rfl⟩
  · exact ⟨β,bd,.inr lt,.inl rfl⟩
  · exact ⟨α,ad,.inl rfl,.inr gt⟩

include lev gen ground in
/-- The actual generic has a later proper stage in which any fixed
old ordinal below δ has an internal injection into ω, even when the
ordinal was supplied as an internal cardinal bound in an earlier stage. -/
theorem countable_old_ordinal_after_stage (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (s : Stage) {μ : M.Domain} (md : M.mem μ δ) :
    ∃ t : Stage, M.mem s.α t.α ∧
      t.model.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map μ) (t.j.map w) := by
  let od := reg.isCardinal.1
  obtain ⟨η,ed,me,se⟩ := ordinal_join_below C od md s.lt
  obtain ⟨κ,kd,ek,wk⟩ := ordinal_join_below C od ed wd
  have sub {a b : M.Domain} (bd : M.mem b δ) (h : a = b ∨ M.mem a b) : M.MemberSubset a b :=
    h.elim (fun eq => eq ▸ fun _ h => h) (od.mem bd).transitive.memberSubset
  have mκ : M.MemberSubset μ κ := fun z hz => sub kd ek z (sub ed me z hz)
  have wκ := sub kd wk
  obtain ⟨β,ob,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (od.mem kd)
  have bd := YesMetaZFC.SetTheory.Pmax.Prep.succ_mem_limit_l Z reg.isLimitOrdinal kd suc
  obtain ⟨t,eq⟩ := ordinary_hc_stage_exists_at (C:=C) (e:=e) lev gen ground hw od bd
  have ts : M.SuccessorOf t.α κ := eq.symm ▸ suc
  obtain ⟨a,_,aw⟩ := hw.1.1
  let W := ZFC.models_zf_l t.zfc
  let Iₜ := kp_pair_l (ZF.modelsKP W)
  obtain ⟨i,ii⟩ := ordinary_last_coordinate_countable C t.low hw (eq.symm ▸ ob) ts ⟨a,wκ a aw⟩ t.gen t.j t.ground
  obtain ⟨q,qi⟩ := ZF.exists_inclusionInjection Z I mκ
  have qi' := image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) t.j.map t.j.inj t.j.full qi
  have sBeta : M.mem s.α t.α := by
    have eBeta : M.mem η t.α := ek.elim (fun eq => eq.symm ▸ ts.predecessor_mem)
      (fun lt => (ts η).mpr (.inl lt))
    exact se.elim (fun eq => eq.symm ▸ eBeta) (fun lt =>
      (od.mem t.lt).transitive η eBeta s.α lt)
  exact ⟨t,sBeta,ZF.exists_compositionInjection W Iₜ qi' ii⟩

include lev gen ground in
/-- The strictly bounded *actual node set* of a born positive tree is
enough. Its size bound is extracted inside that birth stage, not
required to be named in the input. The final projection is that of
the original tree, including on any new real of the full collapse. -/
theorem bounded_positive_has_hom_star_birth
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ)
    (sl : M.IsStrongLimitCardinal I δ) (s : Stage)
    {Ω Q F T : s.model.Domain}
    (ordinal : s.model.IsOrdinal Ω)
    (p : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map w) Ω)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F)
    (tree : Tree_d F T)
    (small : s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) T (s.j.map δ)) :
    ∃ A : E.Domain,
      (∀ x, E.mem x A ↔ Tp_projection_d J (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map T) x) ∧
      HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A := by
  let W := ZFC.models_zf_l s.zfc
  let Iₛ := kp_pair_l (ZF.modelsKP W)
  let od := reg.isCardinal.1
  have ds := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP W) s.j.map s.j.inj s.j.full).mp od
  obtain ⟨b,bd,h,hf⟩ := ZF.ordinal_small_bound_l Iₛ W ds small
  obtain ⟨μ,md,rfl⟩ := (s.j.full δ b).mp bd
  obtain ⟨t,st,k,ki⟩ := countable_old_ordinal_after_stage C lev gen e ground hw wd reg s md
  have st' := (od.mem t.lt).transitive.memberSubset st
  obtain ⟨f,names⟩ := same_names_between s t od hw st'
  let W' := ZFC.models_zf_l t.zfc
  let Iₜ := kp_pair_l (ZF.modelsKP W')
  have hk := image_injection_l (hEN:=W'.1) (hPN:=KP.exists_pair (ZF.modelsKP W')) f.map f.inj f.full hf
  have hk' : t.model.IsSetInjectionFromTo Iₜ (f.map h) (f.map T) (t.j.map μ) := by
    simpa only [Iₜ,kp_pair_l,names.1] using hk
  obtain ⟨q,qi⟩ := ZF.exists_compositionInjection W' Iₜ hk' ki
  obtain ⟨Ω₀,_,oEq⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground ordinal
  subst Ω
  obtain ⟨Q₀,p₀⟩ := ZF.exists_cartesianProduct Z I w Ω₀
  obtain ⟨F₀,f₀⟩ := ZF.fseq_space_exists_l I Z hw Q₀
  have hws := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP W) hw
  have hwt := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP W') hw
  have ps := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) s.j.map s.j.inj s.j.full p₀
  have qEq := W.1.eq_of_same_members Q (s.j.map Q₀) fun x => (p x).trans (ps x).symm
  subst Q
  have fEq := W.1.eq_of_same_members F (s.j.map F₀) fun x =>
    (fs x).trans ((image_fseq_l Z W s.j.map s.j.inj s.j.full hw hws f₀) x).symm
  subst F
  have p' := image_product_l (hEN:=W'.1) (hPN:=KP.exists_pair (ZF.modelsKP W')) t.j.map t.j.inj t.j.full p₀
  have fs' := image_fseq_l Z W' t.j.map t.j.inj t.j.full hw hwt f₀
  have tree' : Tree_d (t.j.map F₀) (f.map T) := names.1 F₀ ▸ image_tree_l f.map f.inj f.full tree
  have moved := maps_on_checked_subsets s t ZE f names.1 tree.1
  obtain ⟨A,ea,hom⟩ := numbered_positive_has_hom_star_birth C lev gen e ground count hw wd reg sl t
    p' fs' tree' qi
  exact ⟨A,fun x => by simpa only [s.square,t.square,moved] using ea x,hom⟩

#print axioms countable_old_ordinal_after_stage
#print axioms bounded_positive_has_hom_star_birth
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
