import UltimateL_WoodinSteelMatchedSchedule
import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants

/-! # Exact ordinal coverage in the very same matched countable tower

The proof uses the native graph of constant representatives in the
stationary tower extension. An external strictly increasing class map
alone does not imply domination on ill-founded ordinals. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable (c : Sealing.Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "ZE" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
variable (a : CountablePresentation c.C w.order w.generic)

private theorem ordBelow {F : Structure.{u}} (z : F.Models ZF) {A B f : F.Domain}
    (o : F.IsOrdinal A) (b : F.IsOrdinal B) (fn : Fn0_d A B f)
    (inc : ∀ i j x y, F.mem i j → Rd_entry_d i x f → Rd_entry_d j y f → F.mem x y) :
    F.MemberSubset A B := by
  obtainₛ D,read := ⟪i ∈ A | ∃ x, rd_entry0_sat_l(i,x,f) ∧ x ∈ i⟫
  have no i (hi : F.mem i D) : False := by
    obtain ⟨j,hj,least⟩ := o.wellOrder.least D (fun j dj => ((read j).mp dj).1) ⟨i,hi⟩
    obtain ⟨ja,x,jx,xj⟩ := (read j).mp hj
    have xa := o.transitive j ja x xj
    obtain ⟨y,_,xy⟩ := fn.2.1 x xa
    have xd := (read x).mpr ⟨xa,y,xy,inc x j y x xj xy jx⟩
    rcases least x xd with same | jx'
    · exact KP.mem_irrefl_d (ZF.modelsKP z) x ((same x).mp xj)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) x ((o.mem xa).transitive j jx' x xj)
  intro i ia
  obtain ⟨x,xb,ix⟩ := fn.2.1 i ia
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (o.mem ia) (b.mem xb) with rfl|lt|gt
  · exact xb
  · exact b.transitive x xb i lt
  · exact (no i ((read i).mpr ⟨ia,x,ix,gt⟩)).elim

private theorem towerPoints (p) (gp : w.J p) : ∃ x, c.M.mem x p :=
  by
    obtain ⟨_,_,_,_,stat⟩ := (Ct_carrier_d.refines_l I w.carrier).valid p (w.generic.proper p gp).1
    exact stat.2.2.1

set_option maxHeartbeats 800000 in
theorem steel_single_tower_ordinal_table (T : c.M.Domain) :
    ∃ f : E.Domain, Fn0_d (a.e.map T) (a.i.map (a.j T)) f ∧
      ∀ x, c.M.mem x T → Rd_entry_d (a.e.map x) (a.i.map (a.j x)) f := by
  let t := a.j T
  obtain ⟨θ,W,jW,dθ,reg,rW,image,ht,_⟩ :=
    ct_rank_pair_cover_l c.C c.omega c.woodin w.carrier w.order w.generic t t
  obtain ⟨A,q,C,L,U,f,qu,is,fw,bk⟩ := ct_rank_collapse_l c.C c.omega c.woodin w.rank
    w.carrier w.order w.generic a.e.map a.e.inj a.e.full a.ground dθ reg rW image
  have tr := ct_image_transitive_l c.C c.omega w.rank w.carrier w.order w.generic (v_transitive_l I rW) image
  have pts := towerPoints c w
  have tW := (ft_image_member_l Z w.order w.generic pts (a.image T) image).mp ht
  obtain ⟨d,gd⟩ := w.generic.inhabited
  obtain ⟨dV,D,S,unD,_⟩ := ((Ct_carrier_d.refines_l I w.carrier).valid d (w.generic.proper d gd).1)
  have dW := ZF.v_mono_l I Z w.rank rW (reg.isCardinal.1.transitive.memberSubset dθ) d dV
  obtain ⟨H,h,rd⟩ := ct_constant_table_l c.C w.order w.generic a.e.map ZE a.e.inj a.e.full
    reg.isLimitOrdinal rW tW dW gd unD qu is
  have read {x y} (xy : Rd_entry_d (a.e.map x) y H) : a.i.map (a.j x) = y := by
    obtain ⟨p,ip,py⟩ := rd x y xy
    have eq := (ft_image_eq_l Z w.order w.generic pts (a.image x) ip).mpr rfl
    exact eq ▸ (a.copy p).unique_l c.C w.order w.generic a.e.map ZE
      ⟨θ,W,jW,A,q,C,L,U,f,rW,image,tr,qu,is,fun v hv => (fw v hv).imp fun _ hx => hx.2,bk,py⟩
  refine ⟨H,h.retarget_l (fun {x y} xy => ?_),fun x xt => ?_⟩
  · obtain ⟨x₀,xT,rfl⟩ := (a.e.full T x).mp (h.bound_l xy).1
    rw [← read xy]
    exact a.i.mem.mpr ((ft_image_member_l Z w.order w.generic pts (a.image x₀) (a.image T)).mpr xT)
  · obtain ⟨y,_,xy⟩ := h.2.1 (a.e.map x) (a.e.mem.mpr xt)
    exact (read xy).symm ▸ xy

private theorem constOrd {α : c.M.Domain} (ord : c.M.IsOrdinal α) : N.IsOrdinal (a.j α) := by
  let ρ : Env c.M 1 := ⟨fun _ => α,fun _ => α⟩
  have elem : Elementary a.j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  exact (Formula.satisfies_isOrdinal_iff (image_env_l a.j ρ) .newest).mp
    ((elem (Formula.isOrdinal .newest) (by simp -implicitDefEqProofs) ρ).mp
      ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ord))

theorem steel_single_tower_dominates {α : c.M.Domain} (ord : c.M.IsOrdinal α) :
    E.MemberSubset (a.e.map α) (a.i.map (a.j α)) := by
  have oe := (image_ordinal_kp_iff_l a.e.map a.e.inj a.e.full (ZF.modelsKP Z) (ZF.modelsKP ZE)).mp ord
  have on' := constOrd c w a ord
  have on := (image_ordinal_kp_iff_l a.i.map a.i.inj a.i.full
    (ZF.modelsKP (ZFC.models_zf_l CN)) (ZF.modelsKP ZE)).mp on'
  obtain ⟨f,fn,rows⟩ := steel_single_tower_ordinal_table c w a α
  refine ordBelow ZE oe on fn (fun x y s t xy xs yt => ?_)
  obtain ⟨p,pa,rfl⟩ := (a.e.full α x).mp (fn.bound_l xs).1
  obtain ⟨q,qa,rfl⟩ := (a.e.full α y).mp (fn.bound_l yt).1
  obtain rfl := (fn0_function_l (ZF.modelsKP ZE) fn).1.2 _ _ _ xs (rows p pa)
  obtain rfl := (fn0_function_l (ZF.modelsKP ZE) fn).1.2 _ _ _ yt (rows q qa)
  exact a.i.mem.mpr ((ft_image_member_l Z w.order w.generic (towerPoints c w)
    (a.image p) (a.image q)).mpr (a.e.mem.mp xy))

/-- The uncovered-ordinal issue for the native *single* tower disappears
even for externally ill-founded ordinal orders. A preimage occurs inside
j(α+1), rather than merely somewhere in a cofinal class. -/
theorem steel_single_tower_hits_old_ordinal {α : c.M.Domain} (ord : c.M.IsOrdinal α) :
    ∃ p : N.Domain, N.IsOrdinal p ∧ a.i.map p = a.e.map α := by
  obtain ⟨t,ot,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ord
  have small := steel_single_tower_dominates c w a ot (a.e.map α) (a.e.mem.mpr s.predecessor_mem)
  obtain ⟨p,_,eq⟩ := (a.i.full (a.j t) _).mp small
  refine ⟨p,(image_ordinal_kp_iff_l a.i.map a.i.inj a.i.full
    (ZF.modelsKP (ZFC.models_zf_l CN)) (ZF.modelsKP ZE)).mpr ?_,eq⟩
  rw [eq]
  exact (image_ordinal_kp_iff_l a.e.map a.e.inj a.e.full (ZF.modelsKP Z) (ZF.modelsKP ZE)).mp ord

#print axioms steel_single_tower_ordinal_table
#print axioms steel_single_tower_hits_old_ordinal
end UltimateL.Intro.WeakCollapse
