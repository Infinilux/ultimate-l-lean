import UltimateL_WoodinWilsonActualTailProbe
import UltimateL_WoodinHomStarProbePacket

/-! # Choose the actual residual product *before* choosing the one fine seed
The eight names here are names of the true low-stage product and factors and their two real size injections;
the independent upper tuple contains the original arbitrary probe itself.
Nothing presupposes that a second generic or a different first stage
will happen to give the same eight values. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy UltimateL.CaptureModel UltimateL.Prelim
open OrdinaryTailProof
open UltimateL.CoveringInternal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
  (hi : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z gen
variable (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
variable (s : OrdinaryHCStage (w:=w) (δ:=δ) (G:=G) C e)
local_alias "D" => s.model
local_alias "ZD" => ZFC.models_zf_l s.zfc
local_alias "J" => kp_pair_l (ZF.modelsKP ZD)

/-- Intermediate data independent of the choice of supercompact seed. -/
structure FixedProbeProduct (V W : E.Domain) where
  B : M.Domain
  S : M.Domain
  tail : OrdinaryTail s.K₀ P B S
  data : Fin 6 → D.Domain
  i : FullMap D E
  checked : ∀ x, i.map (s.j.map x) = e.map x
  names : ∀ x τ, Qval_d M s.P₀ s.R₀ s.P₀ (fun p => M.mem p s.P₀ ∧ G p) τ x →
    Qval_d M P U P G τ (i.map x)
  onSubsets : ∀ {B' : M.Domain} {y : D.Domain}, D.MemberSubset y (s.j.map B') → i.map y = s.i.map y
  budget : D.IsRegularCardinal J (data 0) ∧ D.IsStrongLimitCardinal J (data 0) ∧
    D.mem (s.j.map w) (data 0) ∧ D.mem (data 1) (data 0) ∧ D.CardinalLessOrEqual J (s.j.map B) (data 1)
  seq : Fseq_space_d J (s.j.map w) (data 0) (data 2)
  nextOrder : Cond_order_d D (data 2) (data 3) (data 2)
  relation : ∀ a b, Entry_d D a b (data 3) ↔ D.mem a (data 2) ∧ D.mem b (data 2) ∧ D.MemberSubset b a
  prod : Prod_d ZD (s.j.map B) (s.j.map S) (data 2) (data 3) (data 4) (data 5)
  order : Cond_order_d D (data 4) (data 5) (data 4)
  test : ∀ {Tgt : Structure.{u}} (CT : Tgt.Models ZFC) (r : FullMap Tgt D)
      (wₜ R₀ X Ω Y F T S₀ : Tgt.Domain), r.map wₜ = s.j.map w →
      GroundPair (ZFC.models_zf_l CT) wₜ R₀ X Ω Y F T S₀ →
      Cr_force_cover_d (M := D) (data 4) (data 5) (r.map wₜ) (r.map Y) (r.map F) (r.map T) (r.map S₀) →
      ForcesChecked V W complement_m (fun v =>
        [i.map (r.map wₜ),i.map (r.map Y),i.map (r.map F),i.map (r.map T),i.map (r.map S₀)].get v)

/-- Slot ordering used by `exact_named_tail_probe_product`: both factors,
their product and two actual size injections. -/
def FixedProbeProduct.presentation {V W : E.Domain} (p : FixedProbeProduct C e s V W)
    (f g : D.Domain) : Fin 8 → D.Domain :=
  fun n => [s.j.map p.B,s.j.map p.S,p.data 2,p.data 3,p.data 4,p.data 5,f,g].get n

include hi gen eg in
private theorem make_fixed_probe_product
    (hw : M.IsOmega w) (od : M.IsOrdinal δ) (high : UnboundedInaccessibles C)
    (cnt : ∃ f : Nat → M.Domain, Function.Surjective f) {V W : E.Domain} (ord : Cond_order_d E V W V) :
    Nonempty (FixedProbeProduct C e s V W) := by
  obtain ⟨B,S,tail,i,keep,κ,μ,Q,R,J',L,reg,sl,wk,mk,sm,seq,o,rel,prod,op,test⟩ :=
    actual_ordinary_product_for_given_probe C s.low hi gen s.gen s.j s.ground hw (od.mem s.lt)
      (od.transitive.memberSubset s.lt) high cnt ord
  have checked x : i.map (s.j.map x) = e.map x := by
    obtain ⟨p,τ,hp,ck,tx⟩ := s.ground x
    have gx : Gval_d M P U P G x (i.map (s.j.map x)) := ⟨p,τ,hp.2,ck,keep _ _ tx⟩
    exact gx.unique_l (Levy.poset Z hi) Z gen (eg x)
  have sub {B' : M.Domain} {y : D.Domain} (incl : D.MemberSubset y (s.j.map B')) : i.map y = s.i.map y := by
    apply ZE.1.eq_of_same_members
    intro a
    apply (i.full y a).trans
    apply Iff.trans _ (s.i.full y a).symm
    apply exists_congr
    intro z
    apply and_congr_right
    intro hz
    obtain ⟨x,_,rfl⟩ := (s.j.full B' z).mp (incl z hz)
    rw [checked,s.square]
  let data : Fin 6 → D.Domain := fun v => [κ,μ,Q,R,J',L].get v
  refine ⟨⟨B,S,tail,data,i,checked,keep,fun h' => sub h',?_,?_,o,rel,?_,op,?_⟩⟩
  · exact ⟨reg,sl,wk,mk,sm⟩
  · exact seq
  · change Prod_d ZD (s.j.map B) (s.j.map S) Q R J' L
    exact prod
  · intro Tgt CT r a R₀ X Ω Y F T S₀ aw pair cover
    exact test CT r a R₀ X Ω Y F T S₀ aw pair cover

include hi gen eg in
/-- Choose the literal product, its old cardinal and the eight actual
prefix names before committing to *any* ground packet or seed budget. -/
theorem fixed_probe_product_with_eight_names
    (hw : M.IsOmega w) (od : M.IsOrdinal δ) (high : UnboundedInaccessibles C)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {V W : E.Domain} (ord : Cond_order_d E V W V) :
    ∃ p : FixedProbeProduct C e s V W, ∃ κ : M.Domain, M.IsOrdinal κ ∧ s.j.map κ = p.data 0 ∧
      ∃ f g : D.Domain, D.IsSetInjectionFromTo J f (s.j.map p.B) (p.data 0) ∧
        D.IsSetInjectionFromTo J g (p.data 2) (p.data 0) ∧ ∃ τ : Fin 8 → M.Domain,
        ∀ n, Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ n)
          (FixedProbeProduct.presentation C e s p f g n) := by
  obtain ⟨p⟩ := make_fixed_probe_product C hi gen e eg s hw od high count ord
  obtain ⟨κ,ok,eq⟩ := every_ordinal_old Z (Levy.poset Z s.low) s.gen s.j s.ground p.budget.1.isCardinal.1
  obtain ⟨reg,_,wk,mk,sm⟩ := p.budget
  have wi := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZD) hw
  have inf : D.IsInfiniteCardinal J (s.j.map w) (p.data 0) :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection ZD J (reg.isCardinal.1.transitive.memberSubset wk)⟩
  obtain ⟨m,inj⟩ := sm
  obtain ⟨b,inc⟩ := ZF.exists_inclusionInjection ZD J (reg.isCardinal.1.transitive.memberSubset mk)
  obtain ⟨f,hf⟩ := ZF.exists_compositionInjection ZD J inj inc
  obtain ⟨g,hg⟩ := ZF.fseq_bound_l J ZD wi inf (ZF.exists_inclusionInjection ZD J (fun _ h => h)) p.seq
  obtain ⟨τ,val⟩ := Classical.axiomOfChoice (fun n : Fin 8 => by
    obtain ⟨t,_,vt⟩ := value_name_l (FixedProbeProduct.presentation C e s p f g n)
    exact ⟨t,vt⟩)
  exact ⟨p,κ,ok,eq,f,g,hf,hg,τ,val⟩

#print axioms fixed_probe_product_with_eight_names

include hi gen eg in
/-- Given the actual Wilson birth stage and bounded certificate, choose a
single seed containing names of the true prefix product, original upper
probe, and both native trees. Its copied bound is for the *selected*
residual cardinal, not some independently chosen ordinal. The product
testing clause still requires its lifted-pair covering certificate. -/
theorem native_pair_for_actual_tail_product
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (high : UnboundedInaccessibles C) (sc : UltimateL.Intro.SupercompactAt I δ)
    (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    {H Y F T S R₀ X : D.Domain}
    (card : D.IsCardinal J (s.j.map δ))
    (pair : GroundPair ZD (s.j.map w) R₀ X H Y F T S)
    (cov : WilsonCoverBelow J (s.j.map δ) (s.j.map w) Y F T S)
    {V W : E.Domain} (ord : Cond_order_d E V W V) (extra : M.Domain) :
    ∃ p : FixedProbeProduct C e s V W, ∃ κ θ A : M.Domain, M.IsOrdinal κ ∧
      s.j.map κ = p.data 0 ∧ M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧ V_d I θ A ∧
      M.mem κ A ∧ M.mem extra A ∧ M.mem p.B A ∧ M.mem p.S A ∧
      (∃ f g : D.Domain, D.IsSetInjectionFromTo J f (s.j.map p.B) (p.data 0) ∧
        D.IsSetInjectionFromTo J g (p.data 2) (p.data 0) ∧
        ∃ τ : Fin 8 → M.Domain, ∀ n, M.mem (τ n) A ∧
          Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ n)
            (FixedProbeProduct.presentation C e s p f g n)) ∧
      (∃ τ : Fin 2 → M.Domain, ∀ n, M.mem (τ n) A ∧ Qval_d M P U P G (τ n) ([V,W].get n)) ∧
      NativeWilsonAt C e s (fun n => [H,Y,F,T,S].get n) X A ∧
      ∃ B L, ∃ m : FineNormal I δ A B L,
        let N := nu_structure_l I m.ultra.1 Z
        let CN := nu_models_zfc_l C m.ultra
        ∃ (j : M.Domain → N.Domain) (z : N.Domain), ∃ _h : UltimateL.CaptureModel.Seed C CN δ A j z,
          (∀ x, Nu_image_d I m.ultra.1 x (j x)) ∧
          ∀ {W' π σ c}, CutCopy M N A j z W' π σ c → N.mem (c κ) (j δ) := by
  obtain ⟨p,κ,ok,eq,f,g,hf,hg,τ,val⟩ :=
    fixed_probe_product_with_eight_names C hi gen e eg s hw od high count ord
  let entries : Fin 11 → M.Domain := Fin.cases extra (Fin.cases p.B (Fin.cases p.S τ))
  obtain ⟨packet,_,mem⟩ := ZF.finite_params_l I Z hw entries
  obtain ⟨θ,A,reg,sl,rank,κA,pk,native,upper,seed⟩ :=
    fine_probe_seed_with_native_pair C e hi gen eg count high sc hw ok
      (fun n : Fin 2 => [V,W].get n) packet s card pair cov
  have all n : M.mem (entries n) A :=
    v_transitive_l I rank packet pk (entries n) ((mem _).mpr ⟨n,rfl⟩)
  exact ⟨p,κ,θ,A,ok,eq,reg,sl,rank,κA,all 0,all 1,all 2,
    ⟨f,g,hf,hg,τ,fun n => ⟨all n.succ.succ.succ,val n⟩⟩,upper,native,seed⟩

#print axioms native_pair_for_actual_tail_product
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
