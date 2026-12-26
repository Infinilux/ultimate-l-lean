import UltimateL_WoodinRawQueryOperations
import UltimateL_WoodinHomStarOldAlphabet
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjection

/-! # Uniform checked trees for the positive real-query fragment
A binder moves the bound real into the witness coordinate before taking
a projection. The new tree does not depend on the remaining parameters;
in particular those parameters, and the bound witness, can be new reals
of the upper model. A complement *after* an existential is not supplied. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M E : Structure.{u}} (C : M.Models ZFC) (ZE : E.Models ZF) (e : FullMap M E)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- Unlike a per-row comparison, a single actual tree is fixed before
either the lower or upper finite parameter row is chosen. -/
def HcRawSharedTree (w N A R : M.Domain) (B S : E.Domain) {n : Nat} (φ : Rt_form_m n) : Prop :=
  ∃ H Q F T : M.Domain, M.IsCartesianProduct I Q w H ∧ Fseq_space_d I w Q F ∧ Tree_d F T ∧
    (∀ (v : Fin n → M.Domain) r, Kq_raw_d I w N v r →
      (Tp_projection_d I w w Q F T r ↔ Rt_truth_d A R φ v)) ∧
    (∀ (v : Fin n → E.Domain) r, Kq_raw_d J (e.map w) (e.map N) v r →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) r ↔ Rt_truth_d B S φ v))

inductive HcPositiveMatrix : {n : Nat} → Rt_form_m n → Prop where
  | pos {n} (i : Fin n) : HcPositiveMatrix (.holds i)
  | negLit {n} (i : Fin n) : HcPositiveMatrix (.neg (.holds i))
  | bounded {n} (χ : Formula 1 n) (closed : χ.FreeClosed) (bounded : χ.IsDelta0) :
      HcPositiveMatrix (.bounded χ closed bounded)
  | conj {n} {φ ψ : Rt_form_m n} : HcPositiveMatrix φ → HcPositiveMatrix ψ → HcPositiveMatrix (.conj φ ψ)
  | existsR {n} {φ : Rt_form_m (n+1)} : HcPositiveMatrix φ → HcPositiveMatrix (.existsR φ)

private theorem hc_binder_read {D : Structure.{u}} (W : D.Models ZF)
    {w N X A Q F T Q' F' S : D.Domain} {n : Nat} {φ : Rt_form_m (n+1)}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP W)) w N) (ba : Baire_d (kp_pair_l (ZF.modelsKP W)) w X)
    (compiled : ∀ (a : Fin (n+1) → D.Domain) t, Kq_raw_d (kp_pair_l (ZF.modelsKP W)) w N a t →
      (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q F T t ↔ Rt_truth_d A X φ a))
    (semantic : ∀ t, Fn0_d w w t → (Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q' F' S t ↔
      ∃ y r, Fn0_d w w y ∧ Rp_d (kp_pair_l (ZF.modelsKP W)) N t y r ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q F T r))
    (v : Fin n → D.Domain) r (raw : Kq_raw_d (kp_pair_l (ZF.modelsKP W)) w N v r) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP W)) w w Q' F' S r ↔ Rt_truth_d A X (.existsR φ) v := by
  let kp := ZF.modelsKP W
  let L := kp_pair_l kp
  refine (semantic r raw.real_l.1).trans ⟨?_,?_⟩
  · rintro ⟨y,t,fy,rp,hit⟩
    have ft := fn0_of_function_l kp (hit.elim fun _ b => b.2.2.1)
    have row : Kq_raw_d L w N (Fin.cases y v) t := ⟨ft,fy,r,raw,rp⟩
    exact ⟨y,(ba.2 y).mpr (fn0_function_l kp fy),(compiled _ _ row).mp hit⟩
  · rintro ⟨y,yX,truth⟩
    have fy := fn0_of_function_l kp ((ba.2 y).mp yX)
    obtain ⟨t,ft,rp⟩ := rp_exists_l L W digits (fn0_function_l kp raw.real_l.1) (fn0_function_l kp fy)
    have row : Kq_raw_d L w N (Fin.cases y v) t := ⟨fn0_of_function_l kp ft,fy,r,raw,rp⟩
    exact ⟨y,t,fy,rp,(compiled _ _ row).mpr truth⟩

/-- In particular the real quantifier does not require an existing projected
template or homogeneity pool: its coordinate reassociation and tree are
constructed, and interpreted in each model for arbitrary real rows. -/
theorem hc_raw_shared_positive {w N A R H Q F T S : M.Domain} {B V : E.Domain}
    (digits : Npair_d I w N) (ba : Baire_d I w R) (be : Baire_d J (e.map w) V)
    (p : M.IsCartesianProduct I Q w H) (f : Fseq_space_d I w Q F) (tt : Tree_d F T) (ts : Tree_d F S)
    (lo : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ M.mem x A) ∧
      (Tp_projection_d I w w Q F S x ↔ ¬ M.mem x A))
    (hi : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔ E.mem x B) ∧
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map S) x ↔ ¬ E.mem x B))
    {n : Nat} {φ : Rt_form_m n} (positive : HcPositiveMatrix φ) :
    HcRawSharedTree C ZE e w N A R B V φ := by
  let idM := FullMap.identity M
  induction positive with
  | pos i =>
    obtain ⟨U,hu,read⟩ := hc_actual_predicate_slot C ba.1 digits p f tt i
    exact ⟨H,Q,F,U,p,f,hu,fun v r raw =>
      (read M Z idM v r raw).trans (lo _ (raw.real_l.2 i)).1,
      fun v r raw => (read E ZE e v r raw).trans (hi _ (raw.real_l.2 i)).1⟩
  | negLit i =>
    obtain ⟨U,hu,read⟩ := hc_actual_predicate_slot C ba.1 digits p f ts i
    exact ⟨H,Q,F,U,p,f,hu,fun v r raw =>
      (read M Z idM v r raw).trans (lo _ (raw.real_l.2 i)).2,
      fun v r raw => (read E ZE e v r raw).trans (hi _ (raw.real_l.2 i)).2⟩
  | bounded χ closed bounded =>
    obtain ⟨F₀,fs⟩ := ZF.fseq_space_exists_l I Z ba.1 w
    obtain ⟨D,G,U,pr,fs',ut,read⟩ := kq_bounded_tree_l C ba.1 digits fs χ closed bounded
    exact ⟨w,D,G,U,pr,fs',ut,fun v r raw => read M Z idM.map idM.inj idM.full ba.1 v r raw A,
      fun v r raw => read E ZE e.map e.inj e.full be.1 v r raw B⟩
  | conj _ _ ih₀ ih₁ =>
    obtain ⟨_,_,_,_,p₀,f₀,t₀,l₀,u₀⟩ := ih₀
    obtain ⟨_,_,_,_,p₁,f₁,t₁,l₁,u₁⟩ := ih₁
    obtain ⟨H',Q',F',T',pr,fs,tree,base,both⟩ := tp_projection_inter_l Z ba.1 p₀ p₁ f₀ f₁ t₀ t₁
    exact ⟨H',Q',F',T',pr,fs,tree,fun v r raw => (base r).trans (and_congr (l₀ v r raw) (l₁ v r raw)),
      fun v r raw => (both E ZE e.map e.inj e.full be.1 r).trans (and_congr (u₀ v r raw) (u₁ v r raw))⟩
  | existsR _ ih =>
    obtain ⟨H',Q',F',T',pr,fs,tree,base,up⟩ := ih
    obtain ⟨D,K,L,g,letters⟩ := rq_proj_letters_l Z pr digits
    obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l I Z ba.1 L
    obtain ⟨S',st,pull⟩ := td_fiber_tree_image_l Z fs gs tree letters.bij
    have dg := kq_digits_image_l Z ZE e.map e.inj e.full digits
    have lE := letters.image_l Z ZE e.map e.inj e.full
    have pE := image_tree_pullback_l Z ZE e.map e.inj e.full letters.bij.1.1 fs pull
    have fsE := image_fseq_l Z ZE e.map e.inj e.full ba.1 be.1 fs
    have gsE := image_fseq_l Z ZE e.map e.inj e.full ba.1 be.1 gs
    exact ⟨K,L,G,S',letters.new,gs,st,
      hc_binder_read Z digits ba base (fun _ fx => letters.projection_l Z ba.1 fs gs pull fx),
      hc_binder_read ZE dg be up (fun _ fx => lE.projection_l ZE be.1 fsE gsE pE fx)⟩

#print axioms hc_raw_shared_positive

namespace OrdinaryMeasures
open Stationary UltimateL.Sealing.Levy.CheckedRows
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
local_alias "Ext" => extension_l M Z P U P G
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "W" => preserves_zf_l (Levy.poset Z lev) Z gen
variable (j : FullMap M Ext) (gj : ∀ z, Gval_d M P U P G z (j.map z))
include gj

/-- The actual Wilson witness supplies the starting pair. One birth stage
and both real domains are chosen once for all positive matrices. No
L(ℝ) bound, externally well-founded measurable or separate formula family is assumed. -/
theorem hom_star_positive_shared_trees (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : Ext.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=j) A) :
    ∃ S : Ext.Domain, Baire_d (kp_pair_l (ZF.modelsKP W)) (j.map w) S ∧
      ∃ s : OrdinaryHCStage (w:=w) (δ:=δ) C j, ∃ X R N : s.model.Domain,
        let L := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
        Baire_d L (s.j.map w) R ∧ Npair_d L (s.j.map w) N ∧
        ∀ {n : Nat} {φ : Rt_form_m n}, HcPositiveMatrix φ →
          HcRawSharedTree s.zfc W s.i (s.j.map w) N X R A S φ := by
  obtain ⟨H,Q,F,_,_,_,s,T,U₀,R,X,_,pair,_,signs⟩ :=
    old_alphabet_of_hom_star C lev gen j gj hw wd reg sl hom
  let I₀ := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
  have he := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W) hw
  obtain ⟨S,ba⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP W)) W he
  obtain ⟨N,digits⟩ := npair_exists_l I₀ (ZFC.models_zf_l s.zfc) pair.1.1
  refine ⟨S,ba,s,X,R,N,pair.1,digits,?_⟩
  intro n φ positive
  apply hc_raw_shared_positive s.zfc W s.i digits pair.1 (by simpa only [s.square] using ba)
    pair.2.1 pair.2.2.1 pair.2.2.2.1 pair.2.2.2.2.1 pair.2.2.2.2.2 _ positive
  simpa only [s.square] using signs

#print axioms hom_star_positive_shared_trees
end OrdinaryMeasures

end UltimateL.Intro.WeakCollapse
