import UltimateL_CommonOuter
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Identity
import YesMetaZFC.SetTheory.KP.Transitive

/-! # Lower-stage names in the same Woodin tail comparison

A factor comparison over the ground extends to all already interpreted names
in the smaller generic extension, not just to the values of checked names.
The rigidity argument uses foundation inside the common target, not external
well-foundedness of either source model. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v

private theorem agree_from_ordinals {A : Structure.{u}} {W : Structure.{v}}
    (C : A.Models ZFC) (Z : W.Models ZF) (f g : FullMap A W)
    (fixes : ∀ a, A.IsOrdinal a → f.map a = g.map a) (a : A.Domain) :
    f.map a = g.map a := by
  have za := ZFC.models_zf_l C
  have ext := Z.1
  obtain ⟨X,tr,ax⟩ := KPi.transitive_cover_l (ZF.models_kpi_l za) a
  obtain ⟨θ,U,ord,fn,onto⟩ := ZFC.ordinal_enum_l C (kp_pair_l (ZF.modelsKP za)) X
  let left := f.map U
  let right := g.map U
  let V := f.map X
  let K := f.map θ
  obtainₛ D,read := ⟪x ∈ V | ∃ k ∈ K, ∃ y, entry_sat_l(k,x,left) ∧ entry_sat_l(k,y,right) ∧ ¬ (x = y)⟫
  have fe := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP za)) ext
  have ge := image_entry_iff_l g.map g.inj g.full (KP.exists_pair (ZF.modelsKP za)) ext
  have mark (x : A.Domain) (hx : A.mem x X) : W.mem (f.map x) D ↔ f.map x ≠ g.map x := by
    obtain ⟨k,hk,kx⟩ := onto x hx
    have same := fixes k (ord.mem hk)
    constructor
    · rintro h
      obtain ⟨_,r,hr,y,rx,ry,ne⟩ := (read _).mp h
      obtain ⟨r₀,hr₀,rfl⟩ := (f.full θ r).mp hr
      have eqr := fixes r₀ (ord.mem hr₀)
      have r₀x := (fe r₀ x U).mpr rx
      have shared : Entry_d W (f.map r₀) (g.map x) right := eqr ▸ (ge r₀ x U).mp r₀x
      have gf := image_function_l (hEN:=ext) (hPN:=KP.exists_pair (ZF.modelsKP Z)) g.map g.inj g.full fn
      exact fun eq => ne (eq.trans (gf.1.2 _ _ _ shared ry))
    · intro ne
      exact (read _).mpr ⟨f.mem.mpr hx,f.map k,f.mem.mpr hk,g.map x,(fe k x U).mp kx,
        same ▸ (ge k x U).mp kx,ne⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨d,hD,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨f.map a,(mark a ax).mpr ne⟩
  obtain ⟨x,hx,rfl⟩ := (f.full X d).mp ((read d).mp hD).1
  have ih y (hy : A.mem y x) : f.map y = g.map y := Classical.byContradiction
    fun neq => min (f.map y) ((mark y (tr x hx y hy)).mpr neq) (f.mem.mpr hy)
  apply (mark x hx).mp hD
  apply ext.eq_of_same_members
  intro p
  exact (f.full x p).trans ((exists_congr fun y => and_congr_right fun hy => by rw [ih y hy]).trans (g.full x p).symm)


section Stage
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {P₀ R₀ P R F : M.Domain}
    (lo : Cond_order_d M P₀ R₀ P₀) (hi : Cond_order_d M P R P)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
local_alias "H" => fun p => M.mem p P₀ ∧ G p
local_alias "A" => extension_l M Z P₀ R₀ P₀ H
local_alias "B" => extension_l M Z P R P G
variable (small : Generic_d M P₀ R₀ P₀ H)
local_alias "ZA" => preserves_zf_l lo Z small
variable (j : FullMap M A) (ground : ∀ x, Gval_d M P₀ R₀ P₀ H x (j.map x))
variable {Q S : A.Domain} (tail : Cond_order_d A Q S Q) {K : A.Domain → Prop}
    (genericTail : Generic_d A Q S Q K)
local_alias "W" => extension_l A ZA Q S Q K

include hi gen tail genericTail ground in
/-- Upgrade a comparison with the actual tail over the literal restricted filter:
the same literal lower name has the raised interpretation in the large
forcing, and under the comparison it is exactly the check of its interpreted
lower value. This holds for every lower name, in particular both original
tree names, without assuming that the trees or their names were ground checks. -/
theorem prefix_name_square
    (reg : Reg_embed_d M P₀ R₀ P₀ P R P F)
    (edges : ∀ p q, Entry_d M p q F ↔ M.mem p P₀ ∧ p = q)
    (iso : Miso_over_d B W (Gval_d M P R P G) (fun a => Gval_d A Q S Q K (j.map a))) :
    ∃ i : FullMap A B, (∀ x τ, Qval_d M P₀ R₀ P₀ H τ x → Qval_d M P R P G τ (i.map x)) ∧
      Miso_over_d B W (fun x y => i.map x = y) (Gval_d A Q S Q K) := by
  have same : Pull_generic_d M F G = H := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,eq⟩ := (edges p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edges p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have lift := stage_extension_l lo hi Z reg gen (same.symm ▸ small.inhabited)
  rw [same] at lift
  obtain ⟨i₀,values,fi,ii⟩ := lift
  let i : FullMap A B := ⟨i₀,ii,fi⟩
  have keep x τ (val : Qval_d M P₀ R₀ P₀ H τ x) : Qval_d M P R P G τ (i.map x) :=
    values x τ τ val (nmap_identity_l Z (fun p q => (edges p q).trans
      (and_congr_right fun _ => eq_comm)) (qval_name_l val))
  obtain ⟨f,fm,inj,sur,over⟩ := iso
  have full (a : B.Domain) (b : W.Domain) : W.mem b (f a) ↔ ∃ y, B.mem y a ∧ f y = b := by
    obtain ⟨c,rfl⟩ := sur b
    exact (fm c a).symm.trans ⟨fun h => ⟨c,h,rfl⟩, fun ⟨_,hy,he⟩ => inj he ▸ hy⟩
  let comp := i.composed (⟨f,inj,full⟩ : FullMap B W)
  obtain ⟨q,hq⟩ := genericTail.inhabited
  obtain ⟨k₀,kc,kf,ki⟩ := check_map_l tail ZA genericTail hq
  let k : FullMap A W := ⟨k₀,ki,kf⟩
  have valK x y : Gval_d A Q S Q K x y ↔ k.map x = y := gval_check_map_l tail ZA genericTail hq k₀ kc x y
  have old a : comp.map (j.map a) = k.map (j.map a) := by
    obtain ⟨p,τ,hp,ck,value⟩ := ground a
    have big : Gval_d M P R P G a (i.map (j.map a)) := ⟨p,τ,hp.2,ck,keep _ _ value⟩
    exact ((valK _ _).mp ((over _ _).mp big)).symm
  obtain ⟨p,hp⟩ := small.inhabited
  obtain ⟨v,vc,vf,vi⟩ := check_map_l lo Z small hp
  have fix {x} (ord : A.IsOrdinal x) : comp.map x = k.map x := by
    obtain ⟨a,_,rfl⟩ := no_new_ordinals_l lo Z small (small.proper p hp).1 v vc vf vi ord
    have eq := (gval_check_map_l lo Z small hp v vc a (j.map a)).mp (ground a)
    exact eq.symm ▸ old a
  have comm := agree_from_ordinals (preserves_zfc_l lo C small) (preserves_zf_l tail ZA genericTail)
    comp k (fun _ => fix)
  refine ⟨i,keep,f,fm,inj,sur,fun x y => ?_⟩
  exact inj.eq_iff.symm.trans ((congrArg (fun t => t = f y) (comm x)).to_iff.trans (valK x (f y)).symm)

#print axioms prefix_name_square
end Stage

end UltimateL.Intro.WeakCollapse
