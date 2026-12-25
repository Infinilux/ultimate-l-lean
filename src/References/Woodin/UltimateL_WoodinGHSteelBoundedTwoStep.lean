import YesMetaZFC.Model.Forcing.TwoStep.ComposeExtension
import YesMetaZFC.SetTheory.Card.Basic

/-! A second forcing on a subset of a checked ordinal has a genuine ground
two-step presentation with no more conditions than the first forcing times
that ordinal. The presentation is dense and the equivalence fixes every
ground check value. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP Z))

private theorem entry_pair (x y f : M.Domain) :
    Entry_d M x y f ↔ M.PairMember J x y f := Iff.rfl

private noncomputable def steelSubsetName_m : Formula 1 2 :=
  .forallE (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))

private theorem steel_subset_name_closed : steelSubsetName_m.FreeClosed := by decide

private theorem steel_subset_name_sat (ρ : Env M 2) :
    Formula.satisfies ρ steelSubsetName_m ↔ M.MemberSubset (ρ.bound 0) (ρ.bound 1) := by
  simp only [steelSubsetName_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff]
  rfl

include Z in
private theorem steel_subset_name_force {P R z p A K : M.Domain} (O : Cond_order_d M P R z)
    (hA : Name_d M P A) (hK : Name_d M P K) (ρ : Env M 2)
    (rA : ρ.bound 0 = A) (rK : ρ.bound 1 = K) (rF : ∀ i, ρ.free i = K) (hp : M.mem p P)
    (h : Forces_d M P R z steelSubsetName_m ρ p)
    {q s : M.Domain} (hq : Below_d M P R z q p) (ns : Name_d M P s)
    (hm : Mem_force_d M P R z q s A) : Mem_force_d M P R z q s K := by
  have env (t : Term 2) : Name_d M P (t.eval ρ) := by
    cases t with
    | free i =>
      change Name_d M P (ρ.free i)
      rw [rF]
      exact hK
    | bound i =>
      change Name_d M P (ρ.bound i)
      refine Fin.cases ?_ ?_ i
      · rw [rA]
        exact hA
      · intro k
        have he : k = 0 := Fin.ext (by have h := k.isLt; omega)
        subst k
        rw [show (0 : Fin 1).succ = (1 : Fin 2) from rfl,rK]
        exact hK
  have low := (forces_regular_l O Z _ ρ env).1 p q hp hq h
  have imp := (forces_all_l Z.1 (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2))) ρ q).mp low s ns
  let fa : Formula 1 3 := .mem .newest (.bound 1)
  let fk : Formula 1 3 := .mem .newest (.bound 2)
  have ea : Forces_d M P R z fa (ρ.push s) = (fun t => Mem_force_d M P R z t s A) := by
    funext t
    apply propext
    unfold fa
    rw [forces_mem_l Z.1]
    change Mem_force_d M P R z t s (ρ.bound 0) ↔ _
    rw [rA]
  have ek : Forces_d M P R z fk (ρ.push s) = (fun t => Mem_force_d M P R z t s K) := by
    funext t
    apply propext
    unfold fk
    rw [forces_mem_l Z.1]
    change Mem_force_d M P R z t s (ρ.bound 1) ↔ _
    rw [rK]
  have ea' : Forces_d M P R z fa (ρ.push s) q ↔ Mem_force_d M P R z q s A := by rw [ea]
  have ek' : Forces_d M P R z fk (ρ.push s) q ↔ Mem_force_d M P R z q s K := by rw [ek]
  exact ek'.mp (forces_mp_l Z.1 (ea.symm ▸ (regular_mem_l O s A).1)
    (ek.symm ▸ regular_mem_l O s K) hq.1 hq.2.1 imp (ea'.mpr hm))

set_option maxHeartbeats 7200000 in
/-- From the full support-closed two-step forcing, retain only pairs
whose second name is the check of an actual member of the size bound.
The forcing definition of membership gives the needed refinement. -/
theorem steel_bounded_two_step_dense {P R z p b A T K W C S κ : M.Domain}
    (O : Cond_order_d M P R z) (L : Cond_order_d M C S C)
    (step : Two_step_d M P R z p A T W C S)
    (hT : Name_d M P T) (kc : Check_d M b κ K) (KW : M.mem K W)
    (pre : Forces_d M P R z (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) p)
    (bound : ∀ q s, Below_d M P R z q p → Name_d M P s →
      Mem_force_d M P R z q s A → Mem_force_d M P R z q s K) :
    ∃ D V F Y, Cond_order_d M D V D ∧ Dmap_d D V D C S C F ∧
      M.IsCartesianProduct J Y P κ ∧ M.CardinalLessOrEqual J D Y := by
  obtainₛ D, d := ⟪x ∈ C | ∃ q t ξ, ξ ∈ κ ∧ KPair_d(x,q,t) ∧ check_sat_l(b,ξ,t)⟫
  have sub x (dx : M.mem x D) : M.mem x C := ((d x).mp dx).1
  have dense x (hx : M.mem x C) : ∃ y, M.mem y D ∧ Entry_d M y x S := by
    obtain ⟨q,t,pair,tw,qp,ta⟩ := (step.conditions x).mp hx
    have nt : Name_d M P t := ⟨W,tw,step.closed⟩
    obtain ⟨r,u,c,rq,uck,_,tu⟩ := (bound q t qp nt ta).2 q (below_refl_l O qp.1 qp.2.1)
    obtain ⟨_,ξ,hξ,cu⟩ := (check_entry_l M Z.1 (check_ind_l M Z)
      (KP.exists_pair (ZF.modelsKP Z)) kc u c).mp uck
    have uw := (supp_entry_l M step.closed KW uck).1
    have nu : Name_d M P u := ⟨W,uw,step.closed⟩
    have nA : Name_d M P A := ⟨W,step.root,step.closed⟩
    have ra : Mem_force_d M P R z r t A := (regular_mem_l O t A).1 q r qp.1 rq ta
    have ua := mem_force_left_l O Z nt nu nA tu ra
    have rp := below_trans_l O step.base rq qp
    have env (v : Term 2) : Name_d M P (v.eval (ord_env_l M A T)) := by
      cases v with
      | free _ => exact hT
      | bound i => exact Fin.cases nA (fun _ => hT) i
    have preR := (forces_regular_l O Z _ _ env).1 p r step.base rp pre
    have reflexive := (forced_preord_l O Z nA hT rq.1 rq.2.1 preR).1 t nt ra
    have congr := rel_force_congr_l O Z hT nt nt nu nt rq.1 rq.2.1 tu (eq_force_refl_l O Z rq.1 nt)
    obtain ⟨y,yp⟩ := J.total r u
    have yp' : KPair_d M y r u := yp
    have yc := (two_step_mem_l step yp').mpr ⟨uw,rp,ua⟩
    exact ⟨y,(d y).mpr ⟨yc,r,u,ξ,hξ,yp',cu⟩,
      (two_step_le_l step yc hx yp' pair).mpr ⟨rq,congr.mp reflexive⟩⟩
  have preD : Preord_d M D S := ⟨fun x hx => L.refl x (sub x hx),
    fun a b c ha hb hc => L.trans a b c (sub a ha) (sub b hb) (sub c hc)⟩
  obtain ⟨V,edges,order,_,_⟩ := preord_order_l Z preD
  let I := J
  obtain ⟨F,idF,_⟩ := reg_embed_id_l Z order
  have dmap : Dmap_d D V D C S C F := dmap_of_order_l L
    (fun p hp h => ⟨p,(idF p p).mpr ⟨hp,h,rfl⟩⟩)
    (fun p q h => by
      obtain ⟨hp,nz,e⟩ := (idF p q).mp h
      have qc : M.mem q C := e.symm ▸ sub p hp
      exact ⟨⟨hp,nz⟩,qc,fun e' => KP.mem_irrefl_d (ZF.modelsKP Z) C (e' ▸ qc)⟩)
    (fun p q r g h => ((idF p q).mp g).2.2.trans ((idF p r).mp h).2.2.symm)
    (fun p q x y hp hq => by
      obtain ⟨pd,_,e⟩ := (idF p x).mp hp
      obtain ⟨qd,_,e'⟩ := (idF q y).mp hq
      rw [e,e']
      exact ⟨fun h => (edges p q).mpr ⟨pd,qd,h⟩,fun h => ((edges p q).mp h).2.2⟩)
    (fun x hx _ => by
      obtain ⟨y,yd,yx⟩ := dense x hx
      exact ⟨y,y,(idF y y).mpr ⟨yd,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) D (e ▸ yd),rfl⟩,yx⟩)
  obtainₛ Y,y := ⟪P × κ⟫ using I
  obtainₛ U,u := ⟪D ∪ Y⟫
  obtainₛ F₀,fr,edge := ⟪x, y ∈ U | x ∈ D ∧ y ∈ Y ∧
    ∃ q t ξ, KPair_d(x,q,t) ∧ KPair_d(y,q,ξ) ∧ check_sat_l(b,ξ,t)⟫ using I
  have spec x a : Entry_d M x a F₀ ↔ M.mem x D ∧ M.mem a Y ∧
      ∃ q t ξ, KPair_d M x q t ∧ KPair_d M a q ξ ∧ Check_d M b ξ t :=
    (edge x a).trans ⟨fun h => h.2.2,fun h =>
      ⟨(u x).mpr (Or.inl h.1),(u a).mpr (Or.inr h.2.1),h⟩⟩
  have total x (xd : M.mem x D) : ∃ a, M.mem a Y ∧ Entry_d M x a F₀ := by
    obtain ⟨xc,q,t,ξ,hξ,xt,ct⟩ := (d x).mp xd
    have qp := ((two_step_mem_l step xt).mp xc).2.1.1
    obtain ⟨a,pa⟩ := I.total q ξ
    have ay := (y a).mpr ⟨q,qp,ξ,hξ,pa⟩
    exact ⟨a,ay,(spec x a).mpr ⟨xd,ay,q,t,ξ,xt,pa,ct⟩⟩
  refine ⟨D,V,F,Y,order,dmap,y,F₀,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨x,y,xy⟩ := fr.1 a ha
    exact ⟨x,y,xy⟩
  · intro x a v ha hb
    obtain ⟨_,_,q,t,ξ,xt,pa,ct⟩ := (spec x a).mp ((entry_pair Z ..).mpr ha)
    obtain ⟨_,_,r,s,η,xs,bs,cs⟩ := (spec x v).mp ((entry_pair Z ..).mpr hb)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xt xs
    have e := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) b ξ η t ct cs
    subst η
    exact I.unique pa bs
  · intro x
    exact ⟨fun xd => let ⟨a,_,ha⟩ := total x xd; ⟨a,(entry_pair Z ..).mp ha⟩,
      fun ⟨a,ha⟩ => ((spec x a).mp ((entry_pair Z ..).mpr ha)).1⟩
  · intro x xd
    obtain ⟨a,ay,xa⟩ := total x xd
    exact ⟨a,ay,(entry_pair Z ..).mp xa⟩
  · intro x v a xa ya
    obtain ⟨_,_,q,t,ξ,xt,pa,ct⟩ := (spec x a).mp ((entry_pair Z ..).mpr xa)
    obtain ⟨_,_,r,s,η,ys,as,cs⟩ := (spec v a).mp ((entry_pair Z ..).mpr ya)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa as
    have e := check_unique_l M Z.1 (check_ind_l M Z) b ξ t s ct cs
    subst s
    exact I.unique xt ys

#print axioms steel_bounded_two_step_dense



set_option maxHeartbeats 6800000 in
/-- A generic for a genuinely new poset can be reduced to a small
ground forcing if its conditions have been relabelled in a checked set.
This is an isomorphism of the original extensions, not a replacement
of the given first or second generic. -/
theorem steel_two_step_extension_over_small_l
    {P R z κ : M.Domain} (O : Cond_order_d M P R z)
    {G : M.Domain → Prop} (gen : Generic_d M P R z G)
    {b : M.Domain} (gb : G b)
    (j : M.Domain → (extension_l M Z P R z G).Domain)
    (checks : ∀ a t, Check_d M b a t → Qval_d M P R z G t (j a))
    {Q T : (extension_l M Z P R z G).Domain}
    (OQ : Cond_order_d (extension_l M Z P R z G) Q T Q)
    {H} (gH : Generic_d (extension_l M Z P R z G) Q T Q H)
    (sub : (extension_l M Z P R z G).MemberSubset Q (j κ)) :
    ∃ D V Y U, M.IsCartesianProduct J Y P κ ∧
      M.CardinalLessOrEqual J D Y ∧ Cond_order_d M D V D ∧ Generic_d M D V D U ∧
      Miso_over_d (extension_l M Z D V D U)
        (extension_l (extension_l M Z P R z G) (preserves_zf_l O Z gen) Q T Q H)
        (Gval_d M D V D U) (fun a => Gval_d _ Q T Q H (j a)) := by
  let E := extension_l M Z P R z G
  let ZE := preserves_zf_l O Z gen
  obtain ⟨A,nA,vA⟩ := value_name_l Q
  obtain ⟨B,nB,vB⟩ := value_name_l T
  obtain ⟨K,ck,_,_⟩ := zf_check_l M Z (gen.proper b gb).1 κ
  have nK := check_name_l M (check_range_l M Z) (gen.proper b gb).1 ck
  let χ := preord_m (.bound 0 : Term 2) (.bound 1)
  have cl : χ.FreeClosed := preord_m_freeClosed _ _ rfl rfl
  have holds := (preord_sat_l ZE.1 (ord_env_l E Q T) (.bound 0) (.bound 1)).mpr ⟨OQ.refl,OQ.trans⟩
  have vpre : ∀ i, Qval_d M P R z G ((ord_env_l M A B).bound i) ((ord_env_l E Q T).bound i) :=
    Fin.cases vA (Fin.cases vB (fun i => i.elim0))
  obtain ⟨p,gp,pr⟩ := (forcing_closed_truth_l Z O gen χ cl (ord_env_l M A B)
    (ord_env_l E Q T) vpre).mpr holds
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => K),fun _ => K⟩
  let σ : Env E 2 := ⟨Fin.cases Q (fun _ => j κ),fun _ => j κ⟩
  have vals : ∀ i, Qval_d M P R z G (ρ.bound i) (σ.bound i) :=
    Fin.cases vA (Fin.cases (checks κ K ck) (fun i => i.elim0))
  obtain ⟨c,gc,forced⟩ := (forcing_closed_truth_l Z O gen steelSubsetName_m
    steel_subset_name_closed ρ σ vals).mpr ((steel_subset_name_sat σ).mpr sub)
  obtain ⟨d,gd,dp,dc⟩ := gen.directed p c gp gc
  have hd := gen.proper d gd
  have pnames (t : Term 2) : Name_d M P (t.eval (ord_env_l M A B)) := by
    cases t with
    | free _ => exact nB
    | bound i => exact Fin.cases nA (fun _ => nB) i
  have snames (t : Term 2) : Name_d M P (t.eval ρ) := by
    cases t with
    | free _ => exact nK
    | bound i => exact Fin.cases nA (fun _ => nK) i
  have fd := (forces_regular_l O Z _ _ pnames).1 p d (gen.proper p gp).1 ⟨hd.1,hd.2,dp⟩ pr
  have bd := (forces_regular_l O Z steelSubsetName_m ρ snames).1 c d (gen.proper c gc).1 ⟨hd.1,hd.2,dc⟩ forced
  have bound q s (dq : Below_d M P R z q d) (ns : Name_d M P s)
      (hm : Mem_force_d M P R z q s A) : Mem_force_d M P R z q s K :=
    steel_subset_name_force Z O nA nK ρ rfl rfl (fun _ => rfl) hd.1 bd dq ns hm
  obtain ⟨W,aw,kw,closed⟩ := name_support_l M (KP.exists_pair (ZF.modelsKP Z))
    (KP.exists_union (ZF.modelsKP Z)) nA nK
  obtain ⟨C,S,step,OC⟩ := two_step_on_l O Z closed aw nB hd.1 fd
  obtain ⟨D,V,F,Y,OD,dm,prod,size⟩ := steel_bounded_two_step_dense Z O OC step nB ck kw fd bound
  let U₀ := Compose_generic_d M P R z C G H
  have gU := (two_step_compose_l O Z gen step OC gd vA vB gH).1
  have m := dm.regular_l OC
  obtain ⟨x,gx⟩ := gU.inhabited
  have hit := m.dense_hit_l Z OC gU gx (fun q hq => dm.dense q hq.1 hq.2.1)
  let U := Pull_generic_d M F U₀
  have gU' : Generic_d M D V D U := reg_generic_l OD OC Z m gU hit
  obtain ⟨f,value,mem,inj,onto⟩ := two_step_iso_l O Z gen step OC vA vB
    (fun _ _ _ _ => Iff.rfl) OQ gH gd
  have iso : Miso_over_d (extension_l M Z C S C U₀) (extension_l E ZE Q T Q H)
      (Gval_d M C S C U₀) (fun x => Gval_d E Q T Q H (j x)) :=
    ⟨f,mem,inj,onto,curry_ground_l O Z gen step OQ gH gU f value inj gb j checks⟩
  exact ⟨D,V,Y,U,prod,size,OD,gU',(dm.ground_l Z OD OC gU).trans_l iso⟩

#print axioms steel_two_step_extension_over_small_l
end UltimateL.Intro.RankMarker
