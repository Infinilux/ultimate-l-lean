import UltimateL_SeedFilter

/-! # Checked names for the digits read by a fragment -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.CollapseTrace UltimateL.Sealing.Measure UltimateL.Sealing.Levy
variable {M : Structure.{u}}

set_predicate GraphRead / graphRead_m (K D G x) in M :=
  ⟪∀ z, z ∈ x ↔ z ∈ K ∧ ∃ p ∈ G, entry_sat_l(p,z,D)⟫

def TableName (P K D b τ : M.Domain) : Prop :=
  Name_d M P τ ∧
  (∀ t p, Entry_d M t p τ → ∃ z, M.mem z K ∧ Entry_d M p z D ∧ Check_d M b z t) ∧
  (∀ p z, M.mem p P → M.mem z K → Entry_d M p z D →
    ∃ t, Entry_d M t p τ ∧ Check_d M b z t)

theorem table_name (Z : M.Models ZF) {b P : M.Domain} (hb : M.mem b P) (K D : M.Domain) :
    ∃ τ, TableName (M := M) P K D b τ := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtain ⟨v,⟨A,ha,kv⟩,⟨S,vs,sup⟩,_⟩ := zf_check_l M Z hb K
  obtain ⟨W,prod⟩ := ZF.exists_cartesianProduct Z I S P
  obtainₛ τ,h := ⟪r ∈ W | ∃ t p, kpair0_sat_l(r,t,p) ∧ ∃ z ∈ K,
    entry_sat_l(p,z,D) ∧ rd_entry0_sat_l(z,t,A)⟫
  refine ⟨τ,name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) sup ?_,?_,?_⟩
  · intro r hr
    obtain ⟨t,ht,p,hp,pr⟩ := (prod r).mp ((h r).mp hr).1
    exact ⟨t,p,pr,ht,hp⟩
  · rintro t p ⟨r,pr,hr⟩
    obtain ⟨_,t',p',pr',z,hz,pz,zt⟩ := (h r).mp hr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ⟨z,hz,pz,A,ha,zt⟩
  · intro p z hp hz pz
    obtain ⟨t,zt⟩ := (ha.2 K v kv).1 z hz
    obtain ⟨q,pq⟩ := I.total t b
    have qv := ((ha.2 K v kv).2 q).mpr ⟨z,t,hz,zt,pq⟩
    have ts := (supp_entry_l M sup vs (show Entry_d M t b v from ⟨q,pq,qv⟩)).1
    obtain ⟨r,pr⟩ := I.total t p
    exact ⟨t,⟨r,pr,(h r).mpr ⟨(prod r).mpr ⟨t,ts,p,hp,pr⟩,t,p,pr,z,hz,pz,zt⟩⟩,A,ha,zt⟩

variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

local_alias "j" => a.j
local_alias "i" => a.i.map
local_alias "e" => a.e.map

theorem omega_pairs {K : c.M.Domain}
    (prod : c.M.IsCartesianProduct I K c.w c.w) (z : N.Domain) :
    N.mem z (j K) ↔ ∃ y, c.M.mem y K ∧ j y = z := by
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have idx := index_cover c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
  let ρ : Env c.M 2 := ⟨fun n => [K,c.w].get n,fun _ => K⟩
  have h : N.IsCartesianProduct (pairs CN) (j K) (j c.w) (j c.w) := by
    exact (Formula.satisfies_isCartesianProduct_iff (pairs CN) (image_env_l j ρ)
      (.bound 0) (.bound 1) (.bound 1)).mp
      ((el _ (by simp -implicitDefEqProofs) ρ).mp
        ((Formula.satisfies_isCartesianProduct_iff I ρ (.bound 0) (.bound 1) (.bound 1)).mpr prod))
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,pr⟩ := (h z).mp hz
    obtain ⟨⟨m,hm⟩,rfl⟩ := idx p hp
    obtain ⟨⟨n,hn⟩,rfl⟩ := idx q hq
    obtain ⟨y,kp⟩ := I.total m n
    exact ⟨y,(prod y).mpr ⟨m,hm,n,hn,kp⟩,(pairs CN).unique
      (code_map (j := j) el (ZF.modelsKP Z) (ZF.modelsKP ZN) kp) pr⟩
  · rintro ⟨y,hy,rfl⟩
    exact (mem_iff (j := j) el _ _).mp hy


variable {P U W K D b τ : c.M.Domain} {L G r : N.Domain}
    (seed : OnSeed c w a W L) (sub : c.M.MemberSubset P W)
    (pow : ∀ X, c.M.MemberSubset X P → c.M.mem X W)
    (frag : Fragment (M := N) (j P) (j U) L G)
    (prod : c.M.IsCartesianProduct I K c.w c.w)
    (read : GraphRead (M := N) (j K) (j D) G r)
    (name : TableName (M := c.M) P K D b τ) (gb : N.mem (j b) G)
local_alias "H" => (fun p => c.M.mem p P ∧ N.mem (j p) G)

include seed frag prod read in
theorem seed_entries (y : E.Domain) :
    E.mem y (i r) ↔ ∃ z, c.M.mem z K ∧ (∃ p, H p ∧ Entry_d c.M p z D) ∧ e z = y := by
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have fix := (copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).2
  have eq (z) (hz : c.M.mem z K) : i (j z) = e z := by
    obtain ⟨p,hp,q,hq,pq⟩ := (prod z).mp hz
    have u := image_kpair_l i a.i.full (code_map (j := j) el (ZF.modelsKP Z) (ZF.modelsKP ZN) pq)
    rw [show i (j p) = e p from fix ⟨p,hp⟩,show i (j q) = e q from fix ⟨q,hq⟩] at u
    exact kpair_unique_l E ZE.1 u (image_kpair_l e a.e.full pq)
  constructor
  · intro hy
    obtain ⟨t,ht,rfl⟩ := (a.i.full _ y).mp hy
    obtain ⟨tk,p,hp,pt⟩ := (read t).mp ht
    obtain ⟨z,hz,rfl⟩ := (omega_pairs c w a prod t).mp tk
    obtain ⟨q,_,rfl⟩ := (seed p).mp (frag.1 _ hp).1
    have hq := (mem_iff (j := j) el _ _).mpr (frag.1 _ hp).2
    let ρ : Env c.M 3 := ⟨fun n => [q,z,D].get n,fun _ => q⟩
    exact ⟨z,hz,⟨q,⟨hq,hp⟩,(entry_sat_l c.M Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((el _ (entry_m_freeClosed _ _ _ rfl rfl rfl) ρ).mpr
        ((entry_sat_l N ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mpr pt))⟩,
      (eq z hz).symm⟩
  · rintro ⟨z,hz,⟨p,hp,pz⟩,rfl⟩
    rw [← eq z hz,a.i.mem]
    exact (read _).mpr ⟨(mem_iff (j := j) el _ _).mp hz,j p,hp.2,lift_edge Z ZN j el pz⟩

include seed sub pow frag prod read name gb in
theorem seed_value (ord : Cond_order_d c.M P U P)
    (fx : Fn0_d (e c.w) (e c.w) (i r)) :
    Fn_value_d Z e P U P c.w τ H (i r) := by
  have g := seed_generic c w a seed sub pow frag ord gb
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have hb : H b := ⟨(mem_iff (j := j) el _ _).mpr (frag.1 _ gb).2,gb⟩
  obtain ⟨_,seen⟩ := visible_trace c w a P G
  obtain ⟨k,ck,f,align⟩ := visible_generic_full_map Z O ord w.generic g a.e a.ground seen
  let B := extension_l c.M Z P U P H
  let zB := preserves_zf_l ord Z g
  have check (z t) (ct : Check_d c.M b z t) : Qval_d c.M P U P H t (k.map z) := by
    obtain ⟨y,v⟩ := name_value_l (R := U) (z := P) (U := H)
      (check_name_l c.M (check_range_l c.M Z) hb.1 ct)
    exact ((ck z).unique_l ord Z g ⟨b,t,hb,ct,v⟩).symm ▸ v
  obtain ⟨y,v⟩ := name_value_l (R := U) (z := P) (U := H) name.1
  have eq : f.map y = i r := by
    apply ZE.1.eq_of_same_members
    intro t
    rw [f.full,seed_entries c w a seed frag prod read]
    constructor
    · rintro ⟨y',hy',rfl⟩
      obtain ⟨s,p,sp,hp,sv⟩ := (qval_mem_l ord Z g v).mp hy'
      obtain ⟨z,hz,pz,cs⟩ := name.2.1 _ _ sp
      exact ⟨z,hz,⟨p,hp,pz⟩,(align z).symm.trans (congrArg f.map (qval_unique_l (check z s cs) sv))⟩
    · rintro ⟨z,hz,⟨p,hp,pz⟩,rfl⟩
      obtain ⟨s,sp,cs⟩ := name.2.2 p z hp.1 hz pz
      exact ⟨_,(qval_mem_l ord Z g v).mpr ⟨s,p,sp,hp,check z s cs⟩,align z⟩
  have fy : Fn0_d (M := B) (k.map c.w) (k.map c.w) y :=
    (fe_fn_image_l zB.1 ZE.1 f.map f.inj f.full _ _ _).mpr (by rw [align,eq]; exact fx)
  refine ⟨k.map,y,v,ck,fy,?_⟩
  have edges := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP zB)) ZE.1
  intro p q
  constructor
  · intro pq
    obtain ⟨m,_,rfl⟩ := (a.e.full _ _).mp (fx.bound_l pq).1
    obtain ⟨n,_,rfl⟩ := (a.e.full _ _).mp (fx.bound_l pq).2
    exact ⟨m,n,rfl,rfl,(edges _ _ _).mpr (by rw [align,align,eq]; exact pq)⟩
  · rintro ⟨m,n,rfl,rfl,pq⟩
    rw [← align m,← align n,← eq]
    exact (edges _ _ _).mp pq

end UltimateL.Intro.WeakCollapse
