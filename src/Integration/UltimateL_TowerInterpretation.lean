import UltimateL_EscapeTransfer
import UltimateL_TraceFinite

/-! # Interpreting a ground tree in the actual countable tower

A branch on the checked alphabet lifts one entry at a time. For the
tree test its entire internal finite prefix is the image of a ground
word, even for nonstandard lengths. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
local_alias "ZN" => ZFC.models_zf_l CN

open UltimateL.CollapseTrace UltimateL.Sealing.Measure
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
local_alias "L" => pairs CN
local_alias "i" => a.i.map
local_alias "j" => a.j
local_alias "e" => a.e.map
local_alias "ω" => c.w

variable {H Y F T S : c.M.Domain}
    (alphabet : c.M.IsCartesianProduct I Y ω H) (space : Fseq_space_d I ω Y F)

include alphabet space in
theorem lift_checked_projection {x : N.Domain}
    (fx : N.IsSetFunctionFromTo L x (j ω) (j ω))
    (proj : Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T) (i x)) :
    Tp_projection_d L (j ω) (j ω) (j Y) (j F) (j T) x := by
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  have mem (y z : c.M.Domain) := mem_iff (j := j) el y z
  have idx := index_cover c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
  obtain ⟨ow,fix⟩ := copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
  have on := omega_map (j := j) el c.omega
  have oe := image_omega_kp_l e a.e.inj a.e.full Z (ZF.modelsKP ZE) c.omega
  have words := image_fseq_l Z ZE e a.e.inj a.e.full c.omega oe space
  obtain ⟨q,fq,path,left⟩ := proj
  obtain ⟨v,read⟩ := ct_named_function_l c.C c.omega c.woodin w.rank w.carrier w.order w.generic
    e a.e.inj a.e.full a.ground (fn0_of_function_l (ZF.modelsKP ZE) fq)
  obtain ⟨fv,edges⟩ := read _ _ (a.image ω) (a.image Y)
  have fv' := fn0_function_l (ZF.modelsKP ZN) fv
  have lift {n y} (hn : c.M.mem n ω) (hy : c.M.mem y Y) (ny : Rd_entry_d (e n) (e y) q) :
      Rd_entry_d (j n) (j y) v := (edges n y _ _ hn hy (a.image n) (a.image y)).mpr ny
  refine ⟨v,fv',?_,fx,?_⟩
  · have ws : Fseq_space_d L (j ω) (j Y) (j F) := by
      let ρ : Env c.M 3 := ⟨fun k => [ω,Y,F].get k,fun _ => Y⟩
      exact (fseq_space_sat_l L ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((el _ (fseq_space_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
          ((fseq_space_sat_l I Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr space))
    apply (tree_branch_l L ZN on ws fv').mpr
    intro n hn
    obtain ⟨⟨k,hk⟩,rfl⟩ := idx n hn
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l J ZE oe fq (a.e.mem.mpr hk)
    have sub := (ds_restrict_iff_l J ft fq.1).mp cut
    have tf := (words t).mpr ⟨_,a.e.mem.mpr hk,ft⟩
    obtain ⟨s,hs,rfl⟩ := (a.e.full F t).mp tf
    have fs := (fe_fn_image_l Z.1 ZE.1 e a.e.inj a.e.full k Y s).mpr
      (fn0_of_function_l (ZF.modelsKP ZE) ft)
    have js := lift_fn Z ZN j el fs
    refine ⟨j s,(mem _ _).mp (a.e.mem.mp (path _ tf sub)),
      (ds_restrict_iff_l L (fn0_function_l (ZF.modelsKP ZN) js) fv'.1).mpr ?_⟩
    intro z hz
    obtain ⟨m,hm,y,hy,pair⟩ := js.1 z hz
    have ht := (on.transitive (ZF.modelsKP ZN)) _ ((mem k ω).mp hk) _ hm
    obtain ⟨⟨l,hl⟩,rfl⟩ := idx m ht
    obtain ⟨u,hu,lu⟩ := fs.2.1 l ((mem l k).mpr hm)
    obtain rfl := unique_edge js ⟨z,pair,hz⟩ (lift_edge Z ZN j el lu)
    obtain ⟨d,hd,ds⟩ := mapped_edge a.e lu
    obtain ⟨b,hb,bv⟩ := lift hl hu ⟨d,hd,sub _ ds⟩
    exact (L.unique hb pair) ▸ bv
  · have step {n k} (nk : N.PairMember L n k x) :
        ∃ y z, N.PairMember L n y v ∧ L.Codes y k z := by
      obtain ⟨m,rfl⟩ := idx n (fx.input_mem_of_pairMember nk)
      obtain ⟨l,rfl⟩ := idx k (fx.output_mem_of_pairMember nk)
      have en := mapped_edge a.i nk
      rw [fix m,fix l] at en
      obtain ⟨y,hy,ny⟩ := fq.2.2 _ (a.e.mem.mpr m.property)
      obtain ⟨u,hu,rfl⟩ := (a.e.full Y y).mp hy
      obtain ⟨r,_,z,_,kpr⟩ := (alphabet u).mp hu
      have er := (left.2 _ _).mpr ⟨e u,e z,ny,image_kpair_l e a.e.full kpr⟩
      have same := a.e.inj (left.1.1.2 _ _ _ er en)
      subst r
      exact ⟨j u,j z,lift m.property hu ny,
        code_map (j := j) el (ZF.modelsKP Z) (ZF.modelsKP ZN) kpr⟩
    intro n k
    refine ⟨step,?_⟩
    rintro ⟨y,z,ny,pair⟩
    obtain ⟨l,_,nl⟩ := fx.2.2 n (fv'.input_mem_of_pairMember ny)
    obtain ⟨y',z',ny',pair'⟩ := step nl
    obtain rfl := fv'.1.2 n y y' ny ny'
    exact (kpair_injective_l N pair' pair).1 ▸ nl

variable {R B : c.M.Domain}

theorem tower_interpretation (pair : GroundPair Z ω R B H Y F T S)
    (cover : Cr_force_cover_d (M := c.M) w.P w.U ω Y F T S)
    {x : E.Domain} (xr : E.mem x (i (j R))) :
    E.mem x (i (j B)) ↔ Tp_projection_d J (e ω) (e ω) (e Y) (e F) (e T) x := by
  have el : Elementary j := countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  let ρ : Env c.M 8 := ⟨fun k => [ω,R,B,H,Y,F,T,S].get k,fun _ => R⟩
  have up : GroundPair ZN (j ω) (j R) (j B) (j H) (j Y) (j F) (j T) (j S) :=
    (groundPair_sat_l ZN (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mp
      ((el _ (groundPair_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).mp
        ((groundPair_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
          (.bound 4) (.bound 5) (.bound 6) (.bound 7)).mpr pair))
  have re := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a pair.1
  have fx := fn0_of_function_l (ZF.modelsKP ZE) ((re.2 x).mp xr)
  rw [(copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1] at fx
  have total := Cr_force_cover_d.truth_l c.C cover O w.generic e a.ground x fx
  obtain ⟨r,hr,rfl⟩ := (a.i.full _ _).mp xr
  have fr := (up.1.2 r).mp hr
  obtain ⟨yes,no⟩ := up.2.2.2.2.2 r (fn0_of_function_l (ZF.modelsKP ZN) fr)
  rw [a.i.mem]
  constructor
  · intro rb
    exact total.resolve_right fun neg => no.mp
      (lift_checked_projection c w a pair.2.1 pair.2.2.1 fr neg) rb
  · exact fun pos => yes.mp (lift_checked_projection c w a pair.2.1 pair.2.2.1 fr pos)

theorem parameter_trees (real : Baire_d I ω R) (ub : UniversalBaire (M := c.M) ω R B) :
    ∃ H Y F T S, GroundPair Z ω R B H Y F T S ∧
      Cr_force_cover_d (M := c.M) w.P w.U ω Y F T S := by
  obtain ⟨p,gp⟩ := w.generic.inhabited
  obtain ⟨h,y,f,t,s,_,py,wf,pt,nt,old,forced⟩ :=
    FMW.complementing Z c.C c.count O ⟨p,(w.generic.proper _ gp).1⟩ real ub
  exact ⟨h,y,f,t,s,⟨real,py,wf,pt,nt,old⟩,forced⟩


section Absolute
variable {M D : Structure.{u}} (C : M.Models ZFC) (ZD : D.Models ZF) (k : FullMap M D)
local_alias "J₁" => kp_pair_l (ZF.modelsKP ZD)
include C ZD in
theorem checked_tree_absolute {o h y f t x : M.Domain}
    (ho : M.IsOmega o) (prod : M.IsCartesianProduct (pairs C) y o h)
    (words : Fseq_space_d (pairs C) o y f) (tree : Tree_d (M := M) f t)
    (fx : M.IsSetFunctionFromTo (pairs C) x o o) :
    Tp_projection_d (pairs C) o o y f t x ↔
      Tp_projection_d J₁ (k.map o) (k.map o) (k.map y) (k.map f) (k.map t) (k.map x) := by
  let z := ZFC.models_zf_l C
  have om := image_omega_kp_l k.map k.inj k.full z (ZF.modelsKP ZD) ho
  exact ⟨Tp_projection_d.image_l z ZD k.map k.inj k.full prod,
    tp_projection_reflect_l z ZD k.map k.inj k.full ho om
      (ZFC.dc_l (pairs C) C ho) prod words tree fx⟩
end Absolute

variable {Γ A σ : c.M.Domain}
    (pair : GroundPair Z ω R B H Y F T S)
    (cover : Cr_force_cover_d (M := c.M) w.P w.U ω Y F T S)
    (pick : Marked (M := c.M) R Γ B A σ)
    (m : Match c w a.e (i (j R)) (i (j Γ)))
local_alias "D₀" => Collapse.extension c m.h
local_alias "Z₀" => Collapse.zf c m.h
local_alias "K₀" => kp_pair_l (ZF.modelsKP Z₀)
local_alias "l" => m.l.map

include pair cover in
theorem matched_parameter {x : E.Domain} {z : D₀.Domain} (hz : D₀.mem z m.RH)
    (same : m.e.map x = m.f.map z) :
    E.mem x (i (j B)) ↔ Tp_projection_d K₀ (l ω) (l ω) (l Y) (l F) (l T) z := by
  have align := FullMap.ext_of_ordinals c.C m.model (a.e.composed m.e)
    (m.l.composed m.f) m.commute
  have eq (t) : m.e.map (e t) = m.f.map (l t) := align t
  have xr : E.mem x (i (j R)) := m.e.mem.mp (by
    rw [same,m.reals]; exact m.f.mem.mpr hz)
  have ew := image_omega_kp_l e a.e.inj a.e.full Z (ZF.modelsKP ZE) c.omega
  have lw := image_omega_kp_l l m.l.inj m.l.full Z (ZF.modelsKP Z₀) c.omega
  have re := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a pair.1
  have fx := (re.2 x).mp xr
  rw [(copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1] at fx
  have fz := (m.realH.2 z).mp hz
  rw [m.realH.1.eq_l Z₀.1 lw] at fz
  have left := checked_tree_absolute (preserves_zfc_l O c.C w.generic) m.model m.e ew
    (image_product_l e a.e.inj a.e.full pair.2.1)
    (image_fseq_l Z ZE e a.e.inj a.e.full c.omega ew pair.2.2.1)
    (image_tree_l e a.e.inj a.e.full pair.2.2.2.1) fx
  have right := checked_tree_absolute (preserves_zfc_l (Levy.poset Z m.h.levy) c.C m.h.generic)
    m.model m.f lw (image_product_l l m.l.inj m.l.full pair.2.1)
    (image_fseq_l Z Z₀ l m.l.inj m.l.full c.omega lw pair.2.2.1)
    (image_tree_l l m.l.inj m.l.full pair.2.2.2.1) fz
  rw [eq ω,eq Y,eq F,eq T,same] at left
  exact (tower_interpretation c w a pair cover xr).trans (left.trans right.symm)

include pair cover pick in
theorem matched_selection :
    ∃ b d s, Marked (M := D₀) m.RH m.ΓH b d s ∧
      (∀ z, D₀.mem z m.RH → (D₀.mem z b ↔
        Tp_projection_d K₀ (l ω) (l ω) (l Y) (l F) (l T) z)) ∧
      m.e.map (i (j A)) = m.f.map d := by
  obtain ⟨b,d,s,h,bb,dd⟩ := matched_marked c w a pick m
  refine ⟨b,d,s,h,?_,dd⟩
  intro z hz
  obtain ⟨x,_,hx⟩ := (m.e.full _ (m.f.map z)).mp (by
    rw [m.reals]; exact m.f.mem.mpr hz)
  rw [← matched_parameter c w a pair cover m hz hx,← m.f.mem,← m.e.mem,bb,hx]

end UltimateL.Intro.WeakCollapse
