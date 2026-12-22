import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # Realizing an actual generic extension inside a larger model
An accepted set already in W determines name values there. Their
bisimulation with the forcing quotient yields an injective membership-full
map; no genericity over the larger W is needed.
-/
namespace UltimateL.RankTransfer
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u w
variable {M : Structure.{u}} {W : Structure.{w}}
  (z : M.Models ZF) (zW : W.Models ZF) {B R b : M.Domain} {G : M.Domain → Prop}
  (O : Cond_order_d M B R b) (g : Generic_d M B R b G)
  (i : M.Domain → W.Domain) (ii : Function.Injective i)
  (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
  {h : W.Domain} (hH : ∀ y, W.mem y h ↔ ∃ a, G a ∧ i a = y)
  (wf : WellFounded M.mem)
local notation "E" => extension_l M z B R b G

theorem extension_wf (O : Cond_order_d M B R b) (g : Generic_d M B R b G)
    (wf : WellFounded M.mem) : WellFounded (E).mem := by
  have step (t : M.Domain) : ∀ x : (E).Domain, Qval_d M B R b G t x → Acc (E).mem x := by
    induction t using wf.transGen.induction with
    | h t ih =>
      intro x tx
      refine .intro x ?_
      intro y yx
      obtain ⟨s,q,sq,_,sy⟩ := (qval_mem_l O z g tx).mp yx
      exact ih s (entry_descent_l M sq) y sy
  refine ⟨fun x => ?_⟩
  obtain ⟨t,_,tx⟩ := value_name_l x
  exact step t x tx

/-- Two membership-full maps from an externally well-founded relation
to an extensional universe agree. -/
theorem full_unique (ext : Extensional W) (wf : WellFounded M.mem)
    (f j : M.Domain → W.Domain)
    (ff : ∀ a y, W.mem y (f a) ↔ ∃ t, M.mem t a ∧ f t = y)
    (fj : ∀ a y, W.mem y (j a) ↔ ∃ t, M.mem t a ∧ j t = y)
    (a) : f a = j a := by
  induction a using wf.induction with
  | h a ih =>
    apply ext.eq_of_same_members
    intro y
    rw [ff,fj]
    exact ⟨fun ⟨t,ht,eq⟩ => ⟨t,ht,(ih t ht).symm.trans eq⟩,
      fun ⟨t,ht,eq⟩ => ⟨t,ht,(ih t ht).trans eq⟩⟩

theorem full_injective (ext : Extensional M) (wf : WellFounded M.mem)
    (f : M.Domain → W.Domain)
    (ff : ∀ a y, W.mem y (f a) ↔ ∃ t, M.mem t a ∧ f t = y) :
    Function.Injective f := by
  have step (a) : ∀ b, f a = f b → a = b := by
    induction a using wf.induction with
    | h a ih =>
      intro b eq
      apply ext.eq_of_same_members
      intro t
      constructor
      · intro ta
        obtain ⟨u,ub,ue⟩ := (ff b _).mp (eq ▸ (ff a _).mpr ⟨t,ta,rfl⟩)
        exact (ih t ta u ue.symm).symm ▸ ub
      · intro tb
        obtain ⟨u,ua,ue⟩ := (ff a _).mp (eq.symm ▸ (ff b _).mpr ⟨t,tb,rfl⟩)
        exact ih u ua t ue ▸ ua
  exact fun {a b} => step a b

private def Eval (i : M.Domain → W.Domain) (h : W.Domain)
    (x : (E).Domain) (y : W.Domain) : Prop :=
  ∃ S t T X F, Supp_d M B S ∧ M.mem t S ∧ Qval_d M B R b G t x ∧
    Nv_edges_d (M := W) h (i S) T ∧ Wc_map_d (i S) T X F ∧ Rd_entry_d (i t) y F

private theorem eval_exists (zW : W.Models ZF)
    (i : M.Domain → W.Domain)
    (fi : ∀ a y, W.mem y (i a) ↔ ∃ t, M.mem t a ∧ i t = y)
    (h : W.Domain) (x : (E).Domain) : ∃ y, Eval z i h x y := by
  obtain ⟨t,⟨S,ts,supp⟩,tx⟩ := value_name_l x
  obtain ⟨T,X,F,edges,ev⟩ := nv_eval_exists_l zW h (i S)
  obtain ⟨y,_,ty⟩ := ev.function.2.1 (i t) ((fi S _).mpr ⟨t,ts,rfl⟩)
  exact ⟨y,S,t,T,X,F,supp,ts,tx,edges,ev,ty⟩

include zW O g ii fi hH

private theorem eval_mem {x : (E).Domain} {y : W.Domain} (xy : Eval z i h x y) :
    (∀ w, (E).mem w x → ∃ v, W.mem v y ∧ Eval z i h w v) ∧
    (∀ v, W.mem v y → ∃ w, (E).mem w x ∧ Eval z i h w v) := by
  obtain ⟨S,t,T,X,F,supp,ts,tx,edges,ev,ty⟩ := xy
  have pair := image_entry_iff_l i ii fi (KP.exists_pair (ZF.modelsKP z)) zW.1
  have read := (ev.graph_l.2 _ _ ty).2.2
  constructor
  · intro w wx
    obtain ⟨s,p,sp,hp,sw⟩ := (qval_mem_l O z g tx).mp wx
    have ss := (supp_entry_l M supp ts sp).1
    have iss := (fi S _).mpr ⟨s,ss,rfl⟩
    obtain ⟨v,_,sv⟩ := ev.function.2.1 (i s) iss
    have st := (edges.read (i s) (i t)).mpr ⟨iss,(fi S _).mpr ⟨t,ts,rfl⟩,i p,
      (hH _).mpr ⟨p,hp,rfl⟩,(pair s p t).mp sp⟩
    exact ⟨v,(read v).mpr ⟨i s,iss,st,sv⟩,S,s,T,X,F,supp,ss,sw,edges,ev,sv⟩
  · intro v vy
    obtain ⟨u,us,ut,uv⟩ := (read v).mp vy
    obtain ⟨s,ss,rfl⟩ := (fi S u).mp us
    obtain ⟨_,_,q,hq,sq⟩ := (edges.read _ _).mp ut
    obtain ⟨p,hp,rfl⟩ := (hH q).mp hq
    obtain ⟨w,sw⟩ := name_value_l (R := R) (z := b) (U := G) ⟨S,ss,supp⟩
    exact ⟨w,(qval_mem_l O z g tx).mpr ⟨s,p,(pair s p t).mpr sq,hp,sw⟩,
      S,s,T,X,F,supp,ss,sw,edges,ev,uv⟩

include wf

private theorem eval_unique (x : (E).Domain) :
    ∀ y y', Eval z i h x y → Eval z i h x y' → y = y' := by
  induction x using (extension_wf z O g wf).induction with
  | h x ih =>
    intro y y' xy xy'
    have mem := eval_mem z zW O g i ii fi hH xy
    have mem' := eval_mem z zW O g i ii fi hH xy'
    apply zW.1.eq_of_same_members
    intro v
    constructor
    · intro vy
      obtain ⟨w,wx,wv⟩ := mem.2 v vy
      obtain ⟨u,uy,wu⟩ := mem'.1 w wx
      exact ih w wx u v wu wv ▸ uy
    · intro vy
      obtain ⟨w,wx,wv⟩ := mem'.2 v vy
      obtain ⟨u,uy,wu⟩ := mem.1 w wx
      exact ih w wx u v wu wv ▸ uy

/-- In particular this realizes V[H] in V[K] when H is projected from
K, and the collapse extension X̄[G] in V[K] once G has been recovered. -/
theorem realize :
    ∃ j : (E).Domain → W.Domain, Function.Injective j ∧
      (∀ a y, W.mem y (j a) ↔ ∃ t, (E).mem t a ∧ j t = y) ∧
      ∀ x y, Gval_d M B R b G x y → j y = i x := by
  let j (x : (E).Domain) := Classical.choose (eval_exists z zW i fi h x)
  have ev (x) : Eval z i h x (j x) := Classical.choose_spec (eval_exists z zW i fi h x)
  have fj (a y) : W.mem y (j a) ↔ ∃ t, (E).mem t a ∧ j t = y := by
    have mem := eval_mem z zW O g i ii fi hH (ev a)
    constructor
    · intro ya
      obtain ⟨t,ta,ty⟩ := mem.2 y ya
      exact ⟨t,ta,eval_unique z zW O g i ii fi hH wf t _ _ (ev t) ty⟩
    · rintro ⟨t,ta,rfl⟩
      obtain ⟨v,va,tv⟩ := mem.1 t ta
      exact eval_unique z zW O g i ii fi hH wf t _ _ tv (ev t) ▸ va
  refine ⟨j,full_injective (extension_ext_l O z g) (extension_wf z O g wf) j fj,fj,?_⟩
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨e,checks,fe,_⟩ := check_map_l O z g gp
  have full (a y) : W.mem y ((j ∘ e) a) ↔ ∃ t, M.mem t a ∧ (j ∘ e) t = y := by
    rw [Function.comp_apply,fj]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (fe _ _).mp hx
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨e t,(fe _ _).mpr ⟨t,ht,rfl⟩,rfl⟩
  intro x y xy
  rw [← (gval_check_map_l O z g gp e checks x y).mp xy]
  exact full_unique zW.1 wf (j ∘ e) i full fi x

end UltimateL.RankTransfer
