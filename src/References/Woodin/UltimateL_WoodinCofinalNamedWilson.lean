import UltimateL_WoodinCleanHomBirth
import UltimateL_WoodinNativeOldSigns

/-! # The same two packets throughout the actual ordinary collapse

An individual old real is caught by a clean bounded prefix. The
fixed names—not the stage-dependent quotient maps or representatives—
identify each old and lifted tree in the full collapse. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C g
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- Five entries: ordinal alphabet, pair alphabet, finite words,
positive tree, negative tree. -/
def WilsonPacket {N : Structure.{u}} (ZN : N.Models ZF) (w : N.Domain) (v : Fin 5 → N.Domain) : Prop :=
  WilsonTreeFields ZN w (v 0) (v 1) (v 2) (v 3) (v 4)

def WilsonSigns {N : Structure.{u}} (ZN : N.Models ZF) (w : N.Domain) (a b : Fin 5 → N.Domain) : Prop :=
  let J := kp_pair_l (ZF.modelsKP ZN)
  ∀ x, Fn0_d w w x →
    (Tp_projection_d J w w (a 1) (a 2) (a 3) x ↔ Tp_projection_d J w w (b 1) (b 2) (b 3) x) ∧
    (Tp_projection_d J w w (a 1) (a 2) (a 4) x ↔ Tp_projection_d J w w (b 1) (b 2) (b 4) x)

def NamedStageWilson (t : Stage) (τ ρ : Fin 5 → M.Domain) : Prop :=
  let W := ZFC.models_zf_l t.zfc
  let H := fun p => M.mem p t.P₀ ∧ G p
  ∃ a b : Fin 5 → t.model.Domain,
    (∀ k, Qval_d M t.P₀ t.R₀ t.P₀ H (τ k) (a k) ∧ Qval_d M t.P₀ t.R₀ t.P₀ H (ρ k) (b k)) ∧
    WilsonPacket W (t.j.map w) a ∧ WilsonPacket W (t.j.map w) b ∧ WilsonSigns W (t.j.map w) a b

/-- Restricting the actual later filter to the birth carrier adds no
extra condition. This is equality of predicates, not just genericity. -/
theorem birth_filter_eq_after_clean_stage (s t : Stage) (hw : M.IsOmega w)
    (od : M.IsOrdinal δ) (le : M.MemberSubset s.α t.α) :
    (fun p => M.mem p s.P₀ ∧ M.mem p t.P₀ ∧ G p) = (fun p => M.mem p s.P₀ ∧ G p) := by
  obtain ⟨_,emb,edge⟩ := Levy.CheckedRows.initial_embedding C s.low t.low (od.mem s.lt) le hw
  funext p
  apply propext
  exact ⟨fun ⟨h,_,g⟩ => ⟨h,g⟩,
    fun ⟨h,g⟩ => ⟨h,(emb.domain p p ((edge p p).mpr ⟨h,rfl⟩)).2.2.1,g⟩⟩

/-- All four parameters of a clean proper stage fit in the same
critical rank; no larger rank or fresh seed need depend on the stage. -/
theorem clean_stage_tuple_in_critical_rank (t : Stage) (wd : M.mem w δ)
    (lim : M.IsLimitOrdinal δ) {Vδ : M.Domain} (rank : V_d I δ Vδ)
    (pt : M.mem t.P₀ Vδ) (ut : M.mem t.R₀ Vδ) :
    M.mem t.α Vδ ∧ M.mem t.K₀ Vδ ∧ M.mem t.P₀ Vδ ∧ M.mem t.R₀ Vδ := by
  have a := ZF.v_ordinal_mem_l I Z rank t.lt
  exact ⟨a,ZF.v_product_mem_l I Z rank lim a (ZF.v_ordinal_mem_l I Z rank wd) t.low.positions,pt,ut⟩

include eg in
/-- It suffices to build the named signed comparison in clean proper
prefixes above one given birth height. Coherence does not have to be
proved between native comparison maps. The five lifted names may be
absent from the original birth stage; single-valued evaluation at the
actual full generic is what identifies their later values. -/
theorem full_named_wilson_from_clean_prefixes (s : Stage)
    (hw : M.IsOmega w) (wd : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {Vδ : M.Domain} (rank : V_d I δ Vδ) (τ ρ : Fin 5 → M.Domain)
    (stageOK : ∀ t : Stage, M.MemberSubset s.α t.α → M.mem t.P₀ Vδ → M.mem t.R₀ Vδ →
      ReadsAllNames C e t → NamedStageWilson C e t τ ρ) :
    ∃ a b : Fin 5 → E.Domain,
      (∀ k, Qval_d M P U P G (τ k) (a k) ∧ Qval_d M P U P G (ρ k) (b k)) ∧
      WilsonPacket ZE (e.map w) a ∧ WilsonPacket ZE (e.map w) b ∧ WilsonSigns ZE (e.map w) a b := by
  have hωE := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have one : ∃ x, Fn0_d (e.map w) (e.map w) x := by
    obtain ⟨x,fx,_⟩ := ZF.exists_identityBijection ZE J (e.map w)
    exact ⟨x,fn0_of_function_l (ZF.modelsKP ZE) fx.1⟩
  obtain ⟨x,fx⟩ := one
  obtain ⟨t,le,ps,rs,live,_⟩ := clean_real_after_stage C hi g e eg s hw wd reg sl rank fx
  obtain ⟨a,b,read,la,lb,_⟩ := stageOK t le ps rs live
  have omAt (t' : Stage) : t'.model.IsOmega (t'.j.map w) :=
    image_omega_kp_l t'.j.map t'.j.inj t'.j.full Z (ZF.modelsKP (ZFC.models_zf_l t'.zfc)) hw
  let a' : Fin 5 → E.Domain := t.i.map ∘ a
  let b' : Fin 5 → E.Domain := t.i.map ∘ b
  have names k : Qval_d M P U P G (τ k) (a' k) ∧ Qval_d M P U P G (ρ k) (b' k) :=
    ⟨live _ _ (read k).1,live _ _ (read k).2⟩
  refine ⟨a',b',names,?_,?_,?_⟩
  · exact t.square w ▸ WilsonTreeFields.image (ZB:=ZE) t.i (omAt t) la
  · exact t.square w ▸ WilsonTreeFields.image (ZB:=ZE) t.i (omAt t) lb
  intro x fx
  obtain ⟨r,lr,pr,rr,rv,y,fy,eq⟩ := clean_real_after_stage C hi g e eg s hw wd reg sl rank fx
  obtain ⟨p,n,pn,lp,ln,signs⟩ := stageOK r lr pr rr rv
  have pa k : r.i.map (p k) = a' k := qval_unique_l (rv _ _ (pn k).1) (names k).1
  have nb k : r.i.map (n k) = b' k := qval_unique_l (rv _ _ (pn k).2) (names k).2
  let W := ZFC.models_zf_l r.zfc
  have compare (v : Fin 5 → r.model.Domain) (hv : WilsonPacket W (r.j.map w) v)
      {k : Fin 5} (tree : Tree_d (v 2) (v k)) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP W)) (r.j.map w) (r.j.map w) (v 1) (v 2) (v k) y ↔
        Tp_projection_d J (e.map w) (e.map w) (r.i.map (v 1)) (r.i.map (v 2)) (r.i.map (v k)) x := by
    have hb := image_omega_kp_l r.i.map r.i.inj r.i.full W (ZF.modelsKP ZE) (omAt r)
    rw [← r.square w,← eq]
    exact ⟨Tp_projection_d.image_l W ZE r.i.map r.i.inj r.i.full hv.1,
      tp_projection_reflect_l W ZE r.i.map r.i.inj r.i.full (omAt r) hb
        (ZFC.dc_l (kp_pair_l (ZF.modelsKP W)) r.zfc (omAt r)) hv.1 hv.2.1 tree
        (fn0_function_l (ZF.modelsKP W) fy)⟩
  obtain ⟨pos,neg⟩ := signs y fy
  have yes := (compare p lp lp.2.2.1).symm.trans (pos.trans (compare n ln ln.2.2.1))
  have no := (compare p lp lp.2.2.2).symm.trans (neg.trans (compare n ln ln.2.2.2))
  exact ⟨by simpa only [pa,nb] using yes,by simpa only [pa,nb] using no⟩

#print axioms full_named_wilson_from_clean_prefixes
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
