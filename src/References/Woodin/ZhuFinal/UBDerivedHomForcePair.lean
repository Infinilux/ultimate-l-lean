import UBDerivedHomSmallGeneric
import UltimateL_SteelForcingLift
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Sealing.Measure
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain} {G:W.Domain→Prop}
local_alias "E" => extension_l W Z P R P G
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 9000000

include CW in
/-- Genuine all-small-forcing complementarity from signs on the real union
    of the fixed native collapse. The generic through a putative negative
    condition is an actual object of a later bounded stage. -/
theorem vp_native_pair_forces_complement (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a)) (s:Stage)
    {Ω Y F T S:s.model.Domain}
    (pair:s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Y (s.j.map w) Ω)
    (words:Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Y F)
    (pos:Tree_d F T)(neg:Tree_d F S)
    (cover:∀(t:Stage)(f:FullMap s.model t.model),W.MemberSubset s.α t.α→SameStageNames s t f→
      ∀ y,Fn0_d (t.j.map w) (t.j.map w) y→
       (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w) (f.map Y) (f.map F) (f.map T) y↔
        ¬Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w) (f.map Y) (f.map F) (f.map S) y)):
    ∀ Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) Y F T S:=by
  intro Q L small O
  let D:=s.model
  let CD:=s.zfc
  let ZD:=ZFC.models_zf_l CD
  let J:=kp_pair_l (ZF.modelsKP ZD)
  have hwD:=image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP ZD) hw
  apply (qComplements_iff Q L (s.j.map w) Y F T S).mpr
  intro b hb ne
  let a : Fin 5→D.Domain:=fun i=>[s.j.map w,Y,F,T,S].get i
  obtain ⟨τ,ck⟩:=Classical.axiomOfChoice (fun i:Fin 5=>(zf_check_l D ZD hb (a i)).imp fun _ h=>h.1)
  refine ⟨τ,ck,?_⟩
  let ρ:Env D 5:=⟨τ,fun _=>b⟩
  change Forces_d D Q L Q complement_m ρ b
  apply Classical.byContradiction
  intro nforce
  obtain ⟨o,eo⟩:=KP.exists_empty (ZF.modelsKP ZD)
  let σ:Env D 5:=⟨τ,fun _=>o⟩
  have hnσ:¬Forces_d D Q L Q complement_m σ b:=fun h=>nforce
    ((forces_env_l ZD.1 complement_m complement_m_freeClosed ρ σ (fun _=>rfl) b).mpr h)
  have names:∀ t:Term 5,Name_d D Q (t.eval σ):=by
    intro t
    cases t with
    | free i => exact name_empty_l D (KP.exists_pair (ZF.modelsKP ZD)) Q o eo
    | bound i => exact check_name_l D (check_range_l D ZD) hb (ck i)
  obtain ⟨p,hp,hneg⟩:=regular_neg_witness_l (forces_regular_l O ZD complement_m σ names) hb ne hnσ
  obtain ⟨t,st,f,same,H,hsub,ph,hg⟩:=vp_native_small_generic_after CW e hw ol cof high gen eg s O small hp.1
  let U:=fun q=>t.model.mem (f.map q) H
  let ZE:=preserves_zf_l O ZD hg
  let CE:=preserves_zfc_l O CD hg
  let ZT:=ZFC.models_zf_l t.zfc
  let KT:=ZF.modelsKP ZT
  let V:=extension_l D ZD Q L Q U
  let JV:=kp_pair_l (ZF.modelsKP ZE)
  have bh:U b:=hg.upward p b ph hb hp.2.2
  obtain ⟨j,jg⟩:=actual_generic_full_map ZD ZT f O hsub hg
  obtain ⟨k,checks,kfull,ki⟩:=check_map_l O ZD hg bh
  have kg a: Gval_d D Q L Q U a (k a):=(gval_check_map_l O ZD hg bh k checks a (k a)).mpr rfl
  have align a:j.map (k a)=f.map a:=by
    obtain ⟨c,ct,_,_⟩:=zf_check_l D ZD hb a
    obtain ⟨v,cv⟩:=name_value_l (R:=L) (z:=Q) (U:=U)
      (check_name_l D (check_range_l D ZD) hb ct)
    have eq: k a=v:=(kg a).unique_l O ZD hg ⟨b,c,bh,ct,cv⟩
    have cvalue: j.map v=f.map a:=by
      obtain ⟨B,cs,supp⟩:=qval_name_l cv
      obtain ⟨J,V,F,edges,ev⟩:=nv_eval_exists_l ZT H (f.map B)
      obtain ⟨u,_,cu⟩:=ev.function.2.1 (f.map c) (f.mem.mpr cs)
      have h:=actual_check_valuation ZT bh
        ((image_supp_l (ZF.modelsKP ZD) ZT.1 f.map f.inj f.full).mp supp) edges ev
        (image_check_l f.map f.inj f.full (ZF.modelsKP ZD) ZT.1 ct) (f.mem.mpr cs) cu
      exact ((actual_qvalue_eq_iff ZD ZT f O hsub hg (jg v) ⟨c,B,J,V,F,cv,cs,supp,edges,ev,cu⟩).mpr rfl).trans h
    exact eq.symm ▸ cvalue
  let η:Env V 5:=⟨fun i=>k (a i),fun _=>k (s.j.map w)⟩
  have values i : Qval_d D Q L Q U (τ i) (η.bound i):=checks _ _ (ck i)
  have notSat:¬Formula.satisfies η complement_m:=
    (Formula.satisfies_neg_iff η complement_m).mp
      ((forcing_closed_truth_l ZD O hg (.neg complement_m) (by simpa only [Definitional.Formula.FreeClosed] using UltimateL.Sealing.complement_m_freeClosed) σ η values).mp
        ⟨p,ph,(forces_neg_l ZD.1 complement_m σ p).mpr hneg⟩)
  apply notSat
  apply (complement_sat_l ZE η).mpr
  intro y fy
  change (Tp_projection_d JV (k (s.j.map w)) (k (s.j.map w)) (k Y) (k F) (k T) y↔
    ¬Tp_projection_d JV (k (s.j.map w)) (k (s.j.map w)) (k Y) (k F) (k S) y)
  have wv:=image_omega_kp_l k ki kfull ZD (ZF.modelsKP ZE) hwD
  have wt:=image_omega_kp_l j.map j.inj j.full ZE KT wv
  have pp:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k ki kfull pair
  have sp:=image_fseq_l ZD ZE k ki kfull hwD wv words
  have tp:=image_tree_l k ki kfull pos
  have ts:=image_tree_l k ki kfull neg
  have proj {B:V.Domain}(tr:Tree_d (k F) B):
      Tp_projection_d JV (k (s.j.map w)) (k (s.j.map w)) (k Y) (k F) B y↔
      Tp_projection_d (kp_pair_l KT) (j.map (k (s.j.map w))) (j.map (k (s.j.map w))) (j.map (k Y)) (j.map (k F)) (j.map B) (j.map y):=by
    exact ⟨Tp_projection_d.image_l ZE ZT j.map j.inj j.full pp,
      tp_projection_reflect_l ZE ZT j.map j.inj j.full wv wt (ZFC.dc_l JV CE wv) pp sp tr (fn0_function_l (ZF.modelsKP ZE) fy)⟩
  have fyT:=image_fn0_weak_l (ZF.modelsKP ZE) ZT.1 j.map j.inj j.full fy
  have wEq: j.map (k (s.j.map w))=t.j.map w:=(align _).trans (same.1 w)
  have C:=cover t f st same (j.map y) (wEq ▸ fyT)
  have p₀:=proj tp
  have p₁:=proj ts
  rw [wEq,align Y,align F,align T] at p₀
  rw [wEq,align Y,align F,align S] at p₁
  exact p₀.trans (C.trans (not_congr p₁.symm))
#print axioms vp_native_pair_forces_complement
end UltimateL.HODSeat.RelativeDegree.Vopenka
