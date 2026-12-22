import UltimateL_SeedChart
import UltimateL_LocalTower

/-!
# Reading a comparison table across a collapsed name

The comparison table itself is a named parameter. Only its answers
on the two graphs and a test condition are needed. To avoid assuming
that the collapse is elementary into the whole universe we prove the
absoluteness of those answers through the intermediate transitive set.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace

universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}}

set_predicate Token / token_m (T f g a) in M :=
  ⟪∃ p D, KPair_d(p,f,g) ∧ Rd_entry_d(p,D,T) ∧ a ∈ D⟫

section
variable (m : M.Models KP) (ext : Extensional N) (i : M.Domain → N.Domain)
    (inj : Function.Injective i) (full : ∀ x y, N.mem y (i x) ↔ ∃ z, M.mem z x ∧ i z = y)

include m ext inj full

private theorem pull_edge {T : M.Domain} {a b}
    (edge : Rd_entry_d a b (i T)) :
    ∃ x y, Rd_entry_d x y T ∧ i x = a ∧ i y = b := by
  obtain ⟨p,hp,pt⟩ := edge
  obtain ⟨q,qt,rfl⟩ := (full _ _).mp pt
  obtain ⟨x,y,xy,rfl,rfl⟩ := image_kpair_pull_l m ext i inj full hp
  exact ⟨x,y,⟨q,xy,qt⟩,rfl,rfl⟩

theorem token_absolute (T f g a : M.Domain) :
    Token T f g a ↔ Token (i T) (i f) (i g) (i a) := by
  constructor
  · rintro ⟨w,D,pair,ed,ad⟩
    exact ⟨i w,i D,image_kpair_l i full pair,
      (image_entry_iff_l i inj full (KP.exists_pair m) ext _ _ _).mp ed,
      (image_member_l i inj full).mpr ad⟩
  · rintro ⟨w,D,pair,ed,ad⟩
    obtain ⟨p,X,px,rfl,rfl⟩ := pull_edge m ext i inj full ed
    obtain ⟨f',g',pair',ff,gg⟩ := image_kpair_pull_l m ext i inj full pair
    obtain rfl := inj ff
    obtain rfl := inj gg
    exact ⟨p,X,pair',px,(image_member_l i inj full).mp ad⟩

theorem selected_iff {G : M.Domain → Prop} {H : N.Domain}
    (hH : ∀ y, N.mem y H ↔ ∃ b, G b ∧ i b = y) (T f g : M.Domain) :
    Fe_selected_d H (i T) (i f) (i g) ↔ ∃ a, G a ∧ Token T f g a := by
  constructor
  · rintro ⟨w,D,x,pair,ed,hx,xd⟩
    obtain ⟨a,ha,rfl⟩ := (hH _).mp hx
    exact ⟨a,ha,(token_absolute m ext i inj full _ _ _ _).mpr ⟨w,D,pair,ed,xd⟩⟩
  · rintro ⟨a,ha,tok⟩
    obtain ⟨w,D,pair,ed,ad⟩ := (token_absolute m ext i inj full _ _ _ _).mp tok
    exact ⟨w,D,i a,pair,ed,(hH _).mpr ⟨a,ha,rfl⟩,ad⟩

omit m ext in
private theorem cap_absolute (X z t : M.Domain) :
    Sp_inter_d X z t ↔ Sp_inter_d (i X) (i z) (i t) := by
  constructor
  · intro h y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (full _ _).mp hy
      exact ⟨(image_member_l i inj full).mpr ((h x).mp hx).1,
        (image_member_l i inj full).mpr ((h x).mp hx).2⟩
    · rintro ⟨yz,yx⟩
      obtain ⟨x,hx,rfl⟩ := (full _ _).mp yz
      exact (image_member_l i inj full).mpr ((h _).mpr ⟨hx,(image_member_l i inj full).mp yx⟩)
  · intro h x
    have t' := h (i x)
    simpa only [image_member_l i inj full] using t'

private theorem at_absolute (X Y f g a : M.Domain) :
    Fe_at_d false X Y f g a ↔ Fe_at_d false (i X) (i Y) (i f) (i g) (i a) := by
  constructor
  · intro h z hz
    obtain ⟨w,hw,rfl⟩ := (full _ _).mp hz
    obtain ⟨x,y,⟨t,ct,tx⟩,⟨u,cu,uy⟩,xy⟩ := h w hw
    exact ⟨i x,i y,⟨i t,(cap_absolute i inj full _ _ _).mp ct,
      (image_entry_iff_l i inj full (KP.exists_pair m) ext _ _ _).mp tx⟩,
      ⟨i u,(cap_absolute i inj full _ _ _).mp cu,
      (image_entry_iff_l i inj full (KP.exists_pair m) ext _ _ _).mp uy⟩,
      (image_member_l i inj full).mpr xy⟩
  · intro h z hz
    obtain ⟨x,y,⟨t,ct,tx⟩,⟨u,cu,uy⟩,xy⟩ := h (i z) ((image_member_l i inj full).mpr hz)
    obtain ⟨s,p,sp,rfl,rfl⟩ := pull_edge m ext i inj full tx
    obtain ⟨v,q,vq,rfl,rfl⟩ := pull_edge m ext i inj full uy
    exact ⟨p,q,⟨s,(cap_absolute i inj full _ _ _).mpr ct,sp⟩,
      ⟨v,(cap_absolute i inj full _ _ _).mpr cu,vq⟩,(image_member_l i inj full).mp xy⟩
end

section
variable {j : M.Domain → N.Domain} (pe : Pe_d (M := M) (N := N) j)
    (m : M.Models ZF) (n : N.Models ZF)
include m n pe

theorem token_transfer (T f g a : M.Domain) :
    Token T f g a ↔ Token (j T) (j f) (j g) (j a) := by
  let ρ : Env M 4 := ⟨Fin.cases a (Fin.cases g (Fin.cases f (fun _ => T))),fun _ => T⟩
  exact (token_sat_l m.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (token_sat_l n.1 (image_env_l j ρ) (.bound 3) (.bound 2) (.bound 1) .newest))

private theorem at_transfer (X Y f g a : M.Domain) :
    Fe_at_d false X Y f g a ↔ Fe_at_d false (j X) (j Y) (j f) (j g) (j a) := by
  let ρ : Env M 5 :=
    ⟨Fin.cases a (Fin.cases g (Fin.cases f (Fin.cases Y (fun _ => X)))),fun _ => X⟩
  exact (fe_at_sat_l m false ρ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (fe_at_sat_l n false (image_env_l j ρ) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))

private theorem fn_transfer (p X f : M.Domain) :
    Fn0_d p X f ↔ Fn0_d (j p) (j X) (j f) := by
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases X (fun _ => p)),fun _ => X⟩
  exact (fn0_sat_l m.1 ρ (.bound 2) (.bound 1) .newest).symm.trans
    ((pe _ (by simp -implicitDefEqProofs) ρ).trans
      (fn0_sat_l n.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest))
end

theorem token_iff {D : Structure.{u}} (Z : D.Models ZF) {X P Y Q T f g a : D.Domain}
    (table : Fe_table_d false X P X Y Q T)
    (hf : D.mem f X) (hg : D.mem g X) (ha : D.mem a P) :
    Token T f g a ↔ Fe_compare_d false X a f g := by
  constructor
  · rintro ⟨w,L,fg,wl,al⟩
    obtain ⟨_,f',g',fg',test⟩ := (table.2.2.2 _ _ wl a).mp al
    obtain ⟨rfl,rfl⟩ := kpair_injective_l D fg fg'
    exact test
  · intro test
    obtain ⟨w,fg⟩ := (kp_pair_l (ZF.modelsKP Z)).total f g
    obtain ⟨L,_,wl⟩ := table.2.2.1.2.1 w ((table.1 _).mpr ⟨f,hf,g,hg,fg⟩)
    exact ⟨w,L,fg,wl,(table.2.2.2 _ _ wl a).mpr ⟨ha,f,g,fg,test⟩⟩

section
variable {D : Structure.{v}} {B : D.Domain}
    (z : D.Models ZF) (tr : D.TransitiveSet B) (nb : Nonempty {x // D.mem x B})
    (n : (rt_model_l B nb).Models ZF)
    {j : M.Domain → (rt_model_l B nb).Domain} (pe : Pe_d (M := M) (N := rt_model_l B nb) j)
    (m : M.Models ZF)
local notation "J" => rt_model_l B nb
local notation "I" => kp_pair_l (ZF.modelsKP m)
include tr n pe m

include z in
theorem pull_closed {P X : M.Domain} (closed : ∀ p f, D.mem p (j P).val →
    Fn0_d p (j X).val f → D.mem f (j X).val)
    (p f : M.Domain) (hp : M.mem p P) (fn : Fn0_d p X f) : M.mem f X :=
  (mem_iff pe _ _).mpr (closed _ _ ((mem_iff pe _ _).mp hp)
    ((rt_fn_l tr nb z.1 (j p) (j X) (j f)).mp ((fn_transfer pe m n _ _ _).mp fn)))

omit n m tr in
theorem pull_transitive {X : M.Domain} (tx : D.TransitiveSet (j X).val) : M.TransitiveSet X := by
  intro x hx y hy
  exact (mem_iff pe _ _).mpr (tx _ ((mem_iff pe x X).mp hx) _ ((mem_iff pe _ _).mp hy))

variable {P R X T : M.Domain} {Y Q : D.Domain} {G : M.Domain → Prop}
  (gen : Generic_d M P R P G) (table : Fe_table_d false (j X).val (j P).val (j X).val Y Q (j T).val)

include z gen table

theorem pull_token (s r : Ft_rep_m I G)
    (bs : Fe_bounded_d m X s) (br : Fe_bounded_d m X r) {a : M.Domain} (ha : G a) :
    Token T s.graph r.graph a ↔
      Ft_le_d (M := M) a s.condition ∧ Ft_le_d (M := M) a r.condition ∧
        Ft_at_d I M.mem a s r := by
  have fi (x : (J).Domain) y :
      D.mem y x.val ↔ ∃ t : (J).Domain, (J).mem t x ∧ t.val = y :=
    ⟨fun h => ⟨⟨y,tr _ x.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have inj : Function.Injective (fun x : (J).Domain => x.val) := fun _ _ eq => Subtype.ext eq
  have func (t : Ft_rep_m I G) (bt : Fe_bounded_d m X t) :
      Fn0_d (j t.condition).val (j X).val (j t.graph).val :=
    (rt_fn_l tr nb z.1 _ _ _).mp ((fn_transfer pe m n _ _ _).mp bt.2)
  have support (t : Ft_rep_m I G) : D.IsUnionOf (j t.support).val (j t.condition).val :=
    (rt_union_l tr nb _ _).mp ((union_iff pe _ _).mp t.union)
  have le (p q : M.Domain) := (le_iff pe p q).trans (ft_le_native_l z tr nb n _ _)
  have test := (at_transfer pe m n s.support r.support s.graph r.graph a).trans
    (at_absolute (ZF.modelsKP n) z.1 Subtype.val inj fi _ _ _ _ _)
  refine (token_transfer pe m n T s.graph r.graph a).trans
    ((token_absolute (ZF.modelsKP n) z.1 Subtype.val inj fi _ _ _ _).trans
      ((token_iff z table ((mem_iff pe _ _).mp bs.1) ((mem_iff pe _ _).mp br.1)
        ((mem_iff pe _ _).mp (gen.proper _ ha).1)).trans ?_))
  constructor
  · rintro ⟨p,q,S,V,fp,fq,ps,qv,ap,aq,h⟩
    obtain rfl := fp.domain_eq_l z.1 (func s bs)
    obtain rfl := fq.domain_eq_l z.1 (func r br)
    obtain rfl := ps.eq z.1 (support s)
    obtain rfl := qv.eq z.1 (support r)
    exact ⟨(le _ _).mpr ap,(le _ _).mpr aq,test.mpr h⟩
  · rintro ⟨ap,aq,h⟩
    exact ⟨_,_,_,_,func s bs,func r br,support s,support r,(le _ _).mp ap,
      (le _ _).mp aq,test.mp h⟩

theorem pull_selected {e : M.Domain → E.Domain} (ext : Extensional E)
    (inj : Function.Injective e)
    (full : ∀ x y, E.mem y (e x) ↔ ∃ t, M.mem t x ∧ e t = y)
    {H} (hH : ∀ y, E.mem y H ↔ ∃ b, G b ∧ e b = y)
    (s r : Ft_rep_m I G) (bs : Fe_bounded_d m X s) (br : Fe_bounded_d m X r) :
    Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r := by
  refine (selected_iff (ZF.modelsKP m) ext e inj full hH T s.graph r.graph).trans ?_
  exact exists_congr fun a => and_congr_right fun ha =>
    pull_token z tr nb n pe m gen table s r bs br ha

end
end UltimateL.Seed
