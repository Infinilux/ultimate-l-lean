import UltimateL_TowerCopy

/-!
# Comparing old ordinals to their genuine generic images

Take one set-sized regular window large enough to contain an old ordinal
and a condition. The constant-name table for that condition, followed by
the internal quotient and collapse maps, gives an actual graph in V[J].
Foundation there suffices; no induction over an external model is used.
-/
namespace UltimateL.TowerCopy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro UltimateL.Seed

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
local_alias "D" => extension_l M Z P R P G

local_alias "ZD" => preserves_zf_l tower.order Z gen
local_alias "ZN" => ZFC.models_zf_l CN

include tower gen


variable (e : M.Domain → D.Domain) (inj : Function.Injective e)
    (full : ∀ x y, D.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d M P R P G x (e x))
local notation "copy" => Ct_copy_d CM tower.graph gen e


variable (sc : SupercompactAt I δ)
    (good : ∀ {X : M.Domain} {A q B L : D.Domain},
      Fe_quotient_d Z (G:=G) e X A q B L → Wf_rel_d B L)
include inj full ground sc good



theorem constant_graph (i : FullMap N D) (hi : ∀ p, copy p (i.map p))
    {x : M.Domain} {p : N.Domain} (im : Ft_image_d Z tower.graph gen x p) :
    ∃ σ, ∀ y, M.mem y x → ∀ q, Ft_image_d Z tower.graph gen y q → ∀ z,
      Rd_entry_d (e y) z σ ↔ z = i.map q := by
  obtain ⟨b,gb⟩ := gen.inhabited
  obtain ⟨s,is'⟩ := ft_image_total_l Z tower.graph gen b
  have points (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
    balance via [tower.carrier.refines.valid a (gen.proper a ha).1]
  obtain ⟨θ,W,jW,lt,regular,rW,img,tr,hp,hs⟩ := pair_window CM tower gen p s
  obtain ⟨w,hw,_,wd⟩ := sc.1
  have above : M.mem ω δ := hw.eq_l Z.1 tower.omega ▸ wd
  obtain ⟨reg,strong,_⟩ := inaccessible CM sc
  have closed := Seed.closed_graphs CM tower above reg strong
    (regular.isCardinal.1.transitive.memberSubset lt) regular rW
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨A,q₀,B,L,quot⟩ := fe_quotient_exists_l Z ZD e inj full tower.graph gen hH W
  have cs := Seed.charts Z tower.graph gen quot (fun r hr => closed _ _
    (gen.proper _ r.generic).1 (fn0_of_function_l (ZF.modelsKP Z) hr)) img
  obtain ⟨U,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP ZD) (ZF.separates_l ZD)
    (good quot) (quotient_ext CM tower gen e cs tr)
  have fw (r) (hr : N.mem r jW) : ∃ y, Fe_collapse_d Z tower.graph gen e W q₀ f r y := by
    obtain ⟨b,bb,rb⟩ := cs.forward _ hr
    obtain ⟨y,_,by'⟩ := iso.function.2.1 _ bb
    exact ⟨y,b,rb,by'⟩

  have xw := (ft_image_member_l Z tower.graph gen points im img).mp hp
  have bw := (ft_image_member_l Z tower.graph gen points is' img).mp hs
  obtain ⟨B',un⟩ := KP.exists_union (ZF.modelsKP Z) b
  obtain ⟨σ,fn,read⟩ := ct_constant_table_l CM tower.graph gen e ZD inj full
    regular.isLimitOrdinal rW xw bw gb un quot iso
  have law (y q z) (hy : Ft_image_d Z tower.graph gen y q) (ed : Rd_entry_d (e y) z σ) :
      z = i.map q := by
    obtain ⟨q',im',eq⟩ := read y z ed
    have qq : q' = q := (ft_image_eq_l Z tower.graph gen points im' hy).mpr rfl
    subst q'
    have h : copy q z := ⟨θ,W,jW,A,q₀,B,L,U,f,rW,img,tr,quot,iso,fw,cs.backward,eq⟩
    exact h.unique_l CM tower.graph gen e ZD (hi q)
  refine ⟨σ,fun y hy q hq z => ⟨law y q z hq,?_⟩⟩
  intro he
  obtain ⟨t,_,ht⟩ := fn.2.1 (e y) ((image_member_l e inj full).mpr hy)
  exact ((law y q t hq ht).trans he.symm) ▸ ht

theorem internal_ordinal_comparison (i : FullMap N D) (hi : ∀ p, copy p (i.map p))
    {x : M.Domain} {p : N.Domain}
    (ox : M.IsOrdinal x) (im : Ft_image_d Z tower.graph gen x p) :
    (∃ l : N.Domain, Gval_d M P R P G x (i.map l)) ∧
    ∀ l : N.Domain, Gval_d M P R P G x (i.map l) → N.MemberSubset l p := by
  have kd := ZF.modelsKP ZD
  have kn := ZF.modelsKP ZN
  have points (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
    balance via [tower.carrier.refines.valid a (gen.proper a ha).1]
  have oe := (KP.kp_ord_image_l (ZF.modelsKP Z) kd e inj full).mp ox
  have oi := (KP.kp_ord_image_l kn kd i.map i.inj i.full).mp (constant_ordinal CM tower gen ox im)
  obtain ⟨σ,graph⟩ := constant_graph CM tower gen e inj full ground sc good i hi im
  let B := e x
  have zD := ZD
  obtainₛ Bad, bad := ⟪u ∈ B | ∃ y ∈ u, Rd_entry_d(u,y,σ)⟫
  have nodrop (y) (hy : M.mem y x) (r : N.Domain) (hr : Ft_image_d Z tower.graph gen y r) :
      ¬ D.mem (i.map r) (e y) := by
    intro drop
    obtain ⟨u,hu,min⟩ := KP.mem_minimal_exists_d kd (set:=Bad)
      ⟨e y,(bad _).mpr ⟨(full x _).mpr ⟨y,hy,rfl⟩,i.map r,drop,(graph y hy r hr _).mpr rfl⟩⟩
    obtain ⟨ub,z,zu,uz⟩ := (bad u).mp hu
    obtain ⟨t,tx,rfl⟩ := (full x _).mp ub
    obtain ⟨q,iq⟩ := ft_image_total_l Z tower.graph gen t
    obtain rfl := (graph t tx q iq z).mp uz
    obtain ⟨a,ha,ae⟩ := (full t _).mp zu
    have ax := ox.transitive _ tx _ ha
    obtain ⟨b,ib⟩ := ft_image_total_l Z tower.graph gen a
    have ba : D.mem (i.map b) (e a) := by
      rw [ae]
      exact i.mem.mpr ((ft_image_member_l Z tower.graph gen points ib iq).mpr ha)
    exact min (e a) ((bad _).mpr ⟨(full x _).mpr ⟨a,ax,rfl⟩,i.map b,ba,
      (graph a ax b ib _).mpr rfl⟩) ((full t _).mpr ⟨a,ha,rfl⟩)
  have lt : e x = i.map p ∨ D.mem (e x) (i.map p) := by
    rcases KP.ordinal_trichotomy_l kd oe oi with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    obtain ⟨y,hy,ey⟩ := (full x _).mp gt
    obtain ⟨r,ir⟩ := ft_image_total_l Z tower.graph gen y
    exact (nodrop y hy r ir (ey.symm ▸ i.mem.mpr
      ((ft_image_member_l Z tower.graph gen points ir im).mpr hy))).elim
  have le : D.MemberSubset (e x) (i.map p) := by
    rcases lt with eq|h
    · exact eq.symm ▸ (fun _ q => q : D.MemberSubset (e x) (e x))
    · exact oi.transitive.memberSubset h
  constructor
  · rcases lt with eq | lt
    · exact ⟨p,eq ▸ ground x⟩
    · obtain ⟨l,_,eq⟩ := (i.full _ _).mp lt
      exact ⟨l,eq.symm ▸ ground x⟩
  · intro l gl
    apply (image_subset_iff_l i.map i.inj i.full).mp
    rw [Gval_d.unique_l tower.order Z gen gl (ground x)]
    exact le


end UltimateL.TowerCopy
