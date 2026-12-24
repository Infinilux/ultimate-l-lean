import UltimateL_WoodinGHUBMSFiniteTree
import YesMetaZFC.SetTheory.Pmax.Prep.MABookkeeping

/-! Finite checks of the actual numbered Martin–Solovay construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (j : M.Domain → N.Domain) (el : Elementary j)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W

set_predicate GhUBMSReadyExists / ghUBMSReadyExists_m (w P Q T V idx k s i) in M :=
  ⟪∃ t n U, Rq_ready_d(w,P,Q,T,V,idx,k,s,t,n,U,i)⟫

include Z W el in
private theorem ready_iff {w P Q T V idx k s t n U i : M.Domain} :
    Rq_ready_d w P Q T V idx k s t n U i ↔
      Rq_ready_d (j w) (j P) (j Q) (j T) (j V) (j idx) (j k) (j s) (j t) (j n) (j U) (j i) := by
  let ρ : Env M 12 := ⟨fun l => [w,P,Q,T,V,idx,k,s,t,n,U,i].get l,fun _ => w⟩
  exact (rq_ready_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)).symm.trans
      ((el _ (rq_ready_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
        (rq_ready_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
          (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)))

include el in
private theorem mem_iff {x y : M.Domain} : M.mem x y ↔ N.mem (j x) (j y) := by
  let ρ : Env M 2 := ⟨fun l => [x,y].get l,fun _ => x⟩
  exact el (.mem (.bound 0) (.bound 1)) (by decide) ρ

include el in
private theorem subset_iff {x y : M.Domain} : M.MemberSubset x y ↔ N.MemberSubset (j x) (j y) := by
  let ρ : Env M 2 := ⟨fun l => [x,y].get l,fun _ => x⟩
  exact (Formula.satisfies_subset_iff ρ (.bound 0) (.bound 1)).symm.trans
    ((el _ (by decide) ρ).trans (Formula.satisfies_subset_iff (image_env_l j ρ) (.bound 0) (.bound 1)))

include Z W el in
private theorem succ_iff {x y : M.Domain} : M.SuccessorOf x y ↔ N.SuccessorOf (j x) (j y) := by
  let ρ : Env M 2 := ⟨fun l => [x,y].get l,fun _ => x⟩
  exact (KP.succ0_sat_l Z.1 ρ (.bound 0) (.bound 1)).symm.trans
    ((el _ (KP.succ0_m_freeClosed _ _ rfl rfl) ρ).trans
      (KP.succ0_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1)))

include Z W el in
private theorem lift_inj {f A B : M.Domain} (hf : M.IsSetInjectionFromTo (kp_pair_l K) f A B) :
    N.IsSetInjectionFromTo (kp_pair_l L) (j f) (j A) (j B) := by
  let ρ : Env M 3 := ⟨fun l => [f,A,B].get l,fun _ => A⟩
  exact (Formula.satisfies_isInjectionFromTo_iff (kp_pair_l L) W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (Formula.isInjectionFromTo_freeClosed _ _ _ _ rfl rfl rfl) ρ).mp
      ((Formula.satisfies_isInjectionFromTo_iff (kp_pair_l K) Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr hf))

include W in
private theorem ready_unique {w P Q T V idx k s t u n m U V' i A : N.Domain}
    (hw : N.IsOmega w) (kw : N.mem k w)
    (ix : N.IsSetInjectionFromTo (kp_pair_l L) idx A w)
    (r : Rq_ready_d w P Q T V idx k s t n U i)
    (r' : Rq_ready_d w P Q T V idx k s u m V' i) :
    t = u ∧ n = m ∧ U = V' := by
  obtain ⟨_,ti,a,ak,sa,tf,nu,_⟩ := r
  obtain ⟨_,ui,b,bk,sb,uf,mv,_⟩ := r'
  have eq := ix.2 t u i ti ui
  subst u
  have eq := (fn0_function_l L tf).2.1.eq W.1 (fn0_function_l L uf).2.1
  subst b
  have aw := hw.transitive L k kw a ak
  have oa := (hw.isOrdinal L).mem aw
  have eq := YesMetaZFC.SetTheory.Pmax.Prep.successor_predecessor_unique_l (hE:=W.1) oa sa sb
  subst m
  exact ⟨rfl,rfl,(fn0_function_l L tf).1.2 n U V' nu mv⟩

include Z W el in
private theorem ready_pull {w P Q T V idx k s A i : M.Domain} {t' n' U' : N.Domain}
    (hw' : N.IsOmega (j w)) (kw : M.mem k w)
    (ix : M.IsSetInjectionFromTo (kp_pair_l K) idx A w)
    (r' : Rq_ready_d (j w) (j P) (j Q) (j T) (j V) (j idx) (j k) (j s) t' n' U' (j i)) :
    ∃ t n U, j t = t' ∧ j n = n' ∧ j U = U' ∧ Rq_ready_d w P Q T V idx k s t n U i := by
  let ρ : Env M 9 := ⟨fun l => [w,P,Q,T,V,idx,k,s,i].get l,fun _ => w⟩
  have h := (ghUBMSReadyExists_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mpr ⟨t',n',U',r'⟩
  have old := (el _ (ghUBMSReadyExists_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ).mpr h
  obtain ⟨t,n,U,r⟩ := (ghUBMSReadyExists_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).mp old
  obtain ⟨et,en,eU⟩ := ready_unique W hw' ((mem_iff j el).mp kw) (lift_inj Z W j el ix)
    ((ready_iff Z W j el).mp r) r'
  exact ⟨t,n,U,et,en,eU,r⟩


universe z
variable {D : Structure.{z}} (ZD : D.Models ZF) (e : FullMap M D) (g : FullMap N D)
local_alias "KD" => ZF.modelsKP ZD

def GhUBMSLabelBound (V J : M.Domain) : Prop :=
  ∀ U, M.mem U V → ∀ b : M.Domain, ∀ b' : N.Domain, g.map b' = e.map b →
    (Rq_label_bound_d J U b ↔ Rq_label_bound_d (j J) (j U) b')

def GhUBMSLabelStep (P Q T V w θ J : M.Domain) : Prop :=
  ∀ s t l n m U V', Rq_candidate_d w P Q T s t → Fn0_d l V t →
    Rd_entry_d n U t → Rd_entry_d m V' t → M.MemberSubset n m →
    ∀ b c : M.Domain, ∀ b' c' : N.Domain, g.map b' = e.map b → g.map c' = e.map c →
    (Rq_label_step_d θ J U V' b c ↔ Rq_label_step_d (j θ) (j J) (j U) (j V') b' c')

include Z W ZD el in
private theorem finite_real_eq {w k s : M.Domain} (hw : M.IsOmega w) (kw : M.mem k w)
    (fix : ∀ n, M.mem n w → g.map (j n) = e.map n) (sf : Fn0_d k w s) :
    e.map s = g.map (j s) := by
  have eF := (rq_fn_image_l Z ZD e.map e.inj e.full k w s).mp sf
  have gF := (rq_fn_image_l W ZD g.map g.inj g.full (j k) (j w) (j s)).mp (lift_fn Z W j el sf)
  rw [fix k kw] at gF
  refine Fn0_d.ext_l ZD.1 eF gF fun x xk => ?_
  obtain ⟨n,nk,rfl⟩ := (e.full k x).mp xk
  obtain ⟨y,yw,ny⟩ := sf.2.1 n nk
  have nw := hw.transitive K k kw n nk
  have en := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZD.1 n y s).mp ny
  have gn := (image_entry_iff_l g.map g.inj g.full (KP.exists_pair L) ZD.1 _ _ _).mp (lift_edge Z W j el ny)
  rw [fix n nw,fix y yw] at gn
  exact ⟨e.map y,en,gn⟩

private theorem ready_gate {w P Q T V idx k s t u n m U V' i l : M.Domain}
    (r : Rq_ready_d w P Q T V idx k s t n U i)
    (r' : Rq_ready_d w P Q T V idx k s u m V' l)
    (next : M.SuccessorOf m n) (sub : M.MemberSubset t u) :
    ∃ len, Rq_candidate_d w P Q T s u ∧ Fn0_d len V u ∧ Rd_entry_d n U u ∧
      Rd_entry_d m V' u ∧ M.MemberSubset n m := by
  obtain ⟨_,_,_,_,_,_,nu,_⟩ := r
  obtain ⟨_,_,len,_,_,uf,mv,cand⟩ := r'
  have nm : M.MemberSubset n m := fun x hx => (next x).mpr (.inl hx)
  have nu' : Rd_entry_d n U u := nu.elim fun c h => ⟨c,h.1,sub c h.2⟩
  exact ⟨len,cand,uf,nu',mv,nm⟩

include Z W ZD el in
set_option maxHeartbeats 1800000 in
/-- Lift and reflect all—and only—the loaded local checks. Each candidate
is recovered by its actual finite natural-number index. No enumeration
of new ultrafilters or reindexing of the given tree is assumed. -/
theorem gh_ub_ms_checks_of_labels
    {w P Q T V idx θ J Λ A : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (j w))
    (fix : ∀ n, M.mem n w → g.map (j n) = e.map n)
    (ix : M.IsSetInjectionFromTo (kp_pair_l K) idx A w)
    (bound : GhUBMSLabelBound j e g V J) (step : GhUBMSLabelStep j e g P Q T V w θ J) :
    GhUBMSAlignedChecks e g w P Q T V idx θ J Λ (j w) (j P) (j Q) (j T) (j V) (j idx) (j θ) (j J) (j Λ) := by
  intro k s f k' s' f' kw _ sf ff _ ff' ek es ef
  have kEq := g.inj (ek.symm.trans (fix k kw).symm)
  subst k'
  have sEq := g.inj (es.symm.trans (finite_real_eq Z W j el ZD e g hw kw fix sf))
  subst s'
  have pullNat {x' : N.Domain} (hx : N.mem x' (j k)) : ∃ x, M.mem x k ∧ j x = x' := by
    have xD : D.mem (g.map x') (e.map k) := fix k kw ▸ g.mem.mpr hx
    obtain ⟨x,xk,eq⟩ := (e.full k (g.map x')).mp xD
    exact ⟨x,xk,g.inj ((fix x (hw.transitive K k kw x xk)).trans eq)⟩
  have pull {t' n' U' i' : N.Domain}
      (r' : Rq_ready_d (j w) (j P) (j Q) (j T) (j V) (j idx) (j k) (j s) t' n' U' i') :
      ∃ t n U i, j t = t' ∧ j n = n' ∧ j U = U' ∧ j i = i' ∧ Rq_ready_d w P Q T V idx k s t n U i := by
    obtain ⟨i,_,rfl⟩ := pullNat r'.1
    obtain ⟨t,n,U,et,en,eU,r⟩ := ready_pull Z W j el hw' kw ix r'
    exact ⟨t,n,U,i,et,en,eU,rfl,r⟩
  have edge {i b : M.Domain} {b' : N.Domain}
      (h : Rd_entry_d i b f) (h' : Rd_entry_d (j i) b' f') : g.map b' = e.map b := by
    have ik := (ff.bound_l h).1
    have old := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZD.1 _ _ _).mp h
    have new := (image_entry_iff_l g.map g.inj g.full (KP.exists_pair L) ZD.1 _ _ _).mp h'
    rw [fix i (hw.transitive K k kw i ik),← ef] at new
    have efF := (rq_fn_image_l Z ZD e.map e.inj e.full k Λ f).mp ff
    exact (fn0_function_l KD efF).1.2 _ _ _ new old
  have labUp {i b : M.Domain} (h : Rd_entry_d i b f) :
      ∃ b', Rd_entry_d (j i) b' f' ∧ g.map b' = e.map b := by
    obtain ⟨b',_,hb'⟩ := ff'.2.1 (j i) ((mem_iff j el).mp (ff.bound_l h).1)
    exact ⟨b',hb',edge h hb'⟩
  have labDown {i : M.Domain} {b' : N.Domain} (h : Rd_entry_d (j i) b' f') :
      ∃ b, Rd_entry_d i b f ∧ g.map b' = e.map b := by
    obtain ⟨b,_,hb⟩ := ff.2.1 i ((mem_iff j el).mpr (ff'.bound_l h).1)
    exact ⟨b,hb,edge hb h⟩
  have hu {t n U i : M.Domain} (r : Rq_ready_d w P Q T V idx k s t n U i) : M.mem U V := by
    obtain ⟨_,_,_,_,_,tf,nu,_⟩ := r
    exact (tf.bound_l nu).2
  constructor
  · intro h
    constructor
    · intro t' n' U' i' r' b' ib'
      obtain ⟨t,n,U,i,rfl,rfl,rfl,rfl,r⟩ := pull r'
      obtain ⟨b,ib,eq⟩ := labDown ib'
      exact (bound U (hu r) b b' eq).mp (h.1 t n U i r b ib)
    · intro t' u' n' m' U' V' i' l' r' s' nm' tu' b' c' ib' lc'
      obtain ⟨t,n,U,i,rfl,rfl,rfl,rfl,r⟩ := pull r'
      obtain ⟨u,m,V₀,l,rfl,rfl,rfl,rfl,r₀⟩ := pull s'
      obtain ⟨b,ib,eb⟩ := labDown ib'
      obtain ⟨c,lc,ec⟩ := labDown lc'
      have nm := (succ_iff Z W j el).mpr nm'
      have tu := (subset_iff j el).mpr tu'
      obtain ⟨len,cand,tf,nu,mv,ns⟩ := ready_gate r r₀ nm tu
      exact (step s u len n m U V₀ cand tf nu mv ns b c b' c' eb ec).mp (h.2 t u n m U V₀ i l r r₀ nm tu b c ib lc)
  · intro h
    constructor
    · intro t n U i r b ib
      obtain ⟨b',ib',eq⟩ := labUp ib
      exact (bound U (hu r) b b' eq).mpr (h.1 (j t) (j n) (j U) (j i) ((ready_iff Z W j el).mp r) b' ib')
    · intro t u n m U V₀ i l r r₀ nm tu b c ib lc
      obtain ⟨b',ib',eb⟩ := labUp ib
      obtain ⟨c',lc',ec⟩ := labUp lc
      obtain ⟨len,cand,tf,nu,mv,ns⟩ := ready_gate r r₀ nm tu
      exact (step s u len n m U V₀ cand tf nu mv ns b c b' c' eb ec).mpr
        (h.2 (j t) (j u) (j n) (j m) (j U) (j V₀) (j i) (j l) ((ready_iff Z W j el).mp r)
          ((ready_iff Z W j el).mp r₀) ((succ_iff Z W j el).mp nm) ((subset_iff j el).mp tu) b' c' ib' lc')

set_predicate GhUBMSNodeDefinition / ghUBMSNodeDefinition_m (w P Q T V idx θ J Λ H S) in M :=
  ⟪∀ b, b ∈ S ↔ b ∈ H ∧ Rq_complement_node_d(w,P,Q,T,V,idx,θ,J,Λ,b)⟫

include Z W el in
private theorem node_definition_up {w P Q T V idx θ J Λ H S : M.Domain}
    (h : GhUBMSNodeDefinition w P Q T V idx θ J Λ H S) :
    GhUBMSNodeDefinition (j w) (j P) (j Q) (j T) (j V) (j idx) (j θ) (j J) (j Λ) (j H) (j S) := by
  let ρ : Env M 11 := ⟨fun l => [w,P,Q,T,V,idx,θ,J,Λ,H,S].get l,fun _ => w⟩
  exact (ghUBMSNodeDefinition_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)).mp
      ((el _ (ghUBMSNodeDefinition_m_freeClosed _ _ _ _ _ _ _ _ _ _ _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ρ).mp
          ((ghUBMSNodeDefinition_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)
            (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)).mpr h))

#print axioms gh_ub_ms_checks_of_labels

section ActualTower

variable {M₀ : Structure.{0}} (C : M₀.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l C
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)
variable {w δ V P₀ U₀ : M₀.Domain} {G : M₀.Domain → Prop}
    (order : ∀ a b, Entry_d M₀ a b U₀ ↔ M₀.mem a P₀ ∧ M₀.mem b P₀ ∧ Ft_le_d (M:=M₀) a b)
    (gen : Generic_d M₀ P₀ U₀ P₀ G)
    (hw : M₀.IsOmega w) (wd : Woodin_d I₀ δ)
    (rank : V_d I₀ δ V) (car : Ct_carrier_d I₀ w V P₀)
    (a : CountablePresentation C order gen)
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I₀ car) order gen)
local_alias "ZE" => preserves_zf_l (ct_order_l Z₀ car order) Z₀ gen

include hw wd rank car in
set_option maxHeartbeats 1600000 in
/-- Instantiate the finite-node and full-tree comparison for the same
tower presentation used by the Baire certificate. The two label
comparisons are the only measure-specific inputs of this transfer. -/
theorem gh_ub_ms_tower_fixed_of_labels
    {P Q T U idx θ J Λ Y H S A : M₀.Domain}
    (height : a.i.map (a.j Λ) = a.e.map Λ)
    (sh : GhUBTreeShape Z₀ w Λ Y H S)
    (nodes : GhUBMSNodeDefinition w P Q T U idx θ J Λ H S)
    (ix : M₀.IsSetInjectionFromTo I₀ idx A w)
    (bound : GhUBMSLabelBound a.j a.e a.i U J)
    (step : GhUBMSLabelStep a.j a.e a.i P Q T U w θ J) :
    a.i.map (a.j S) = a.e.map S := by
  have el : Elementary a.j := countable_elementary C order gen hw rank car a
  obtain ⟨R,real⟩ := baire_exists_l I₀ Z₀ hw
  have hw' := (gh_ub_j_real C order gen hw rank car a real).1
  obtain ⟨wEq,fix⟩ := copy_omega C order gen hw wd rank car a
  have sh' := gh_ub_tree_shape_elementary Z₀ ZN el sh
  have nodes' := node_definition_up Z₀ ZN a.j el nodes
  have checks : GhUBMSAlignedChecks a.e a.i w P Q T U idx θ J Λ
      (a.j w) (a.j P) (a.j Q) (a.j T) (a.j U) (a.j idx) (a.j θ) (a.j J) (a.j Λ) :=
    gh_ub_ms_checks_of_labels Z₀ ZN a.j el ZE a.e a.i hw hw' (fun n nw => fix ⟨n,nw⟩) ix bound step
  exact (gh_ub_ms_tree_fixed_of_checks Z₀ ZN ZE a.e a.i hw hw' wEq.symm height.symm
    sh.2.1 sh'.2.1 sh.2.2.1 sh'.2.2.1 nodes nodes' checks).symm

#print axioms gh_ub_ms_tower_fixed_of_labels
end ActualTower
end UltimateL.Intro.RankMarker
