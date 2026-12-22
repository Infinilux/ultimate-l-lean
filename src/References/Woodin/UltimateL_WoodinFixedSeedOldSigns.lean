import UltimateL_WoodinCofinalNamedWilson

/-! A fixed realized σ-seed yields the old signs of the same actual
named trees in the original ordinary extension. The finite stages
need not use the same native comparison embeddings. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {CM : M.Models ZFC} {CN : N.Models ZFC}
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {δ T X V U θ χ ω : M.Domain} {s W π σ : N.Domain} {j c : M.Domain → N.Domain}
variable (seed : UltimateL.CaptureModel.Seed CM CN δ T j s)
variable (cut : CutCopy M N T j s W π σ c)
variable (sc : UltimateL.Intro.SupercompactAt I δ) (rank : V_d I δ V) (vt : M.mem V T)
variable (nT : Nonempty {x // M.mem x T}) (nJ : Nonempty {x // N.mem x (j T)})
variable (nX : Nonempty {x // N.mem x (j X)}) (nU : Nonempty {x // M.mem x U})
local_alias "D" => rt_model_l T nT
local_alias "Jt" => rt_model_l (j T) nJ
local_alias "Kr" => rt_model_l (j X) nX
local_alias "F" => rt_model_l U nU
variable (CD : D.Models ZFC) (CJ : Jt.Models ZFC) (ZK : Kr.Models ZF) (ZF₀ : F.Models ZF)
local_alias "ZD" => ZFC.models_zf_l CD
variable {K P R : M.Domain} {G : M.Domain → Prop} (levy : Levy Z ω δ K P R)
    (gen : Generic_d M P R P G)
local_alias "E" => extension_l M Z P R P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z levy) Z gen
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P R P G x (e.map x))
local notation "Stage" => OrdinaryHCStage (w:=ω) (δ:=δ) (P:=P) (R:=R) (G:=G) CM e
variable (a : OrdinaryHCStage (w:=ω) (δ:=δ) (P:=P) (R:=R) (G:=G) CM e)
variable (hw : M.IsOmega ω) (ωδ : M.mem ω δ) (ωθ : M.mem ω θ) (ωχ : M.mem ω χ)
variable (groundT : V_d I θ T) (regularT : M.IsRegularCardinal I θ) (strongT : M.IsStrongLimitCardinal I θ)
variable (groundU : V_d I χ U) (regularU : M.IsRegularCardinal I χ) (strongU : M.IsStrongLimitCardinal I χ)
variable (TU : M.mem T U) (inX : M.MemberSubset T X)
variable (tt : N.TransitiveSet (j T)) (tr : N.TransitiveSet (j X)) (tX : N.mem (j T) (j X))
variable (wX : N.mem W (j X)) (real : FullMap Kr M)
variable (fixed : ∀ x (xt : M.mem x T), real.map ⟨c x,tr W wX (c x) (cut.inside xt)⟩ = x)
variable {B₀ chart : M.Domain} (bU : M.mem B₀ U) (chartU : M.mem chart U)
variable (ran : ∀ y, M.mem y B₀ ↔ ∃ x, real.map x = y)
variable (chartFn : M.IsSetFunctionFromTo I chart X B₀)
variable (chartRows : ∀ x (hx : M.mem x X),
  Rd_entry_d x (real.map ⟨j x,(Elementary.mem seed.el x X).mpr hx⟩) chart)
variable (pV : M.mem a.P₀ V) (rV : M.mem a.R₀ V) (δT : M.mem δ T)
local_alias "P₀" => (⟨a.P₀,v_transitive_l I groundT V vt a.P₀ pV⟩ : D.Domain)
local_alias "R₀" => (⟨a.R₀,v_transitive_l I groundT V vt a.R₀ rV⟩ : D.Domain)
local_alias "H" => fun (p : D.Domain) => D.mem p P₀ ∧ G p.val
local_alias "A" => extension_l D ZD P₀ R₀ P₀ H
variable (O₀ : Cond_order_d D P₀ R₀ P₀) (hα : Generic_d D P₀ R₀ P₀ H)
variable (p : FullMap D A) (pg : ∀ x, Gval_d D P₀ R₀ P₀ H x (p.map x))
local_alias "ZA" => preserves_zf_l O₀ ZD hα
local_alias "w" => (⟨ω,ZF.v_ordinal_mem_l I Z groundT ωθ⟩ : D.Domain)
variable {Y : D.Domain} {Rr Xr L Fr Tpos Tneg : A.Domain}
variable (pair : GroundPair ZA (p.map w) Rr Xr L (p.map Y) Fr Tpos Tneg)
variable (bound : WilsonCoverBelow (kp_pair_l (ZF.modelsKP ZA)) (p.map ⟨δ,δT⟩)
    (p.map w) (p.map Y) Fr Tpos Tneg)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include cut sc rank vt nJ nX nU CJ ZK ZF₀ hw ωδ ωθ ωχ regularT strongT
  groundU regularU strongU TU tt tr tX wX fixed bU chartU ran chartFn chartRows pg pair bound in
theorem fixed_seed_wilson_at_clean_prefixes (τ : Fin 5 → D.Domain)
    (vτ : ∀ k, Qval_d D P₀ R₀ P₀ H (τ k) ([L,p.map Y,Fr,Tpos,Tneg].get k))
    (t : Stage) (le : M.MemberSubset a.α t.α) (pβ : M.mem t.P₀ V) (rβ : M.mem t.R₀ V) :
    NamedStageWilson CM e t (fun k => (τ k).val)
      (fun k => real.map ⟨j (τ k).val,(Elementary.mem seed.el (τ k).val X).mpr (inX _ (τ k).property)⟩) := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible CM sc
  have aV := ZF.v_ordinal_mem_l I Z rank a.lt
  have kAV := ZF.v_product_mem_l I Z rank reg.isLimitOrdinal aV (ZF.v_ordinal_mem_l I Z rank ωδ) a.low.positions
  obtain ⟨tV,kTV,_,_⟩ := clean_stage_tuple_in_critical_rank CM e t ωδ reg.isLimitOrdinal rank pβ rβ
  let get (b : M.Domain) (bv : M.mem b V) : D.Domain :=
    ⟨b,v_transitive_l I groundT V vt b bv⟩
  let α := get a.α aV
  let β := get t.α tV
  let K₀ := get a.K₀ kAV
  let Kβ := get t.K₀ kTV
  let Pβ := get t.P₀ pβ
  let Rβ := get t.R₀ rβ
  let iD : FullMap D M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun x y =>
    ⟨fun h => ⟨⟨y,v_transitive_l I groundT _ x.property _ h⟩,h,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  have Oβ : Cond_order_d D Pβ Rβ Pβ :=
    image_cond_order_reflect_l (ZF.modelsKP ZD) Z.1 iD.map iD.inj iD.full (Levy.poset Z t.low)
  let Gβ q := M.mem q t.P₀ ∧ G q
  have hβ : Generic_d M Pβ.val Rβ.val Pβ.val Gβ := t.gen
  have same : (fun q : D.Domain => D.mem q P₀ ∧ Gβ q.val) = H := by
    funext q
    exact congrFun (birth_filter_eq_after_clean_stage CM e a t hw sl.1.1 le) q.val
  have step := named_old_signs_at_bounded_prefix (θ:=θ) (χ:=χ) (ω:=ω) seed cut sc rank vt nT nJ nX nU CD CJ ZK ZF₀
    O₀ Oβ hβ
  dsimp only at step
  rw (config := { transparency := .all }) [same] at step
  obtain ⟨_g,_gt,jβ,i,m,k,lift,jg,_el,_gc,_ch,ow,nw,ofields,nfields,_save,oldname,newname,signs⟩ :=
    step hα p pg hw ωδ ωθ ωχ groundT regularT strongT groundU regularU strongU TU inX tt tr tX wX
      real fixed bU chartU ran chartFn chartRows (α:=α) (β:=β) (K₀:=K₀) (Kβ:=Kβ)
      (sl.1.1.mem a.lt) le δT t.lt a.low t.low pV rV pair bound
  let Zt := ZFC.models_zf_l t.zfc
  have eqw : jβ.map ω = t.j.map ω := (jg ω).unique_l (Levy.poset Z t.low) Z t.gen (t.ground ω)
  let base : Fin 5 → A.Domain := fun n => [L,p.map Y,Fr,Tpos,Tneg].get n
  let old : Fin 5 → t.model.Domain := fun n => m.map (i.map (base n))
  let new : Fin 5 → t.model.Domain := fun n => k.map (lift (base n))
  refine ⟨old,new,fun n => ⟨oldname _ _ (vτ n),newname _ _ (vτ n)⟩,eqw ▸ ofields,eqw ▸ nfields,?_⟩
  intro x fx
  obtain ⟨_,_,_,_,_,_,pos,neg⟩ := signs x (eqw.symm ▸ fx)
  rw [ow,nw,eqw] at pos neg
  exact ⟨pos.symm,neg.symm⟩

#print axioms fixed_seed_wilson_at_clean_prefixes

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include cut sc rank vt nJ nX nU CJ ZK ZF₀ levy gen eg hw ωδ ωθ ωχ regularT strongT
  groundU regularU strongU TU tt tr tX wX fixed bU chartU ran chartFn chartRows pg pair bound in
/-- A single realized cut, fixed native certificate and fixed original
names determine legitimate old and lifted pairs in the true full
ordinary extension, with both signs equal on *all* its reals. The
seed, the native rank, and the comparison rank are not reselected
after the real or after its clean capturing height is chosen. -/
theorem fixed_seed_named_full_wilson (τ : Fin 5 → D.Domain)
    (vτ : ∀ k, Qval_d D P₀ R₀ P₀ H (τ k) ([L,p.map Y,Fr,Tpos,Tneg].get k)) :
    let ρ := fun (k : Fin 5) => real.map ⟨j (τ k).val,(Elementary.mem seed.el (τ k).val X).mpr (inX _ (τ k).property)⟩
    ∃ a b : Fin 5 → E.Domain,
      (∀ k, Qval_d M P R P G (τ k).val (a k) ∧ Qval_d M P R P G (ρ k) (b k)) ∧
      WilsonPacket ZE (e.map ω) a ∧ WilsonPacket ZE (e.map ω) b ∧ WilsonSigns ZE (e.map ω) a b := by
  intro ρ
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible CM sc
  exact full_named_wilson_from_clean_prefixes CM levy gen e eg a hw ωδ reg sl rank
    (fun k => (τ k).val) ρ (fun t le pt rt _ =>
      fixed_seed_wilson_at_clean_prefixes seed cut sc rank vt nT nJ nX nU CD CJ ZK ZF₀ e
        a hw ωδ ωθ ωχ groundT regularT strongT groundU regularU strongU TU inX tt tr tX wX
        real fixed bU chartU ran chartFn chartRows pV rV δT O₀ hα p pg pair bound τ vτ t le pt rt)

#print axioms fixed_seed_named_full_wilson

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
