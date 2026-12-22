import UltimateL_SeedDescentReflection
import UltimateL_SeedDeltaHeight
import UltimateL_MaximalityWF

/-!
# Coherent full copy of the generic ultrapower

The upstream predicate Ct_copy_d describes a value computed by one
set-sized Mostowski collapse. Its uniqueness proof is independent of
the choice of tower. Here every pair of classes is placed in a common
regular rank by bounding a representative for the pair; the bounded
well-foundedness from SeedDescentReflection supplies its collapse.
This constructs the full copy, not just the restriction to j(Vδ).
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

theorem pair_window (p s : N.Domain) :
    ∃ θ W jW, M.mem δ θ ∧ M.IsRegularCardinal I θ ∧ V_d I θ W ∧
      Ft_image_d Z tower.graph gen W jW ∧ N.TransitiveSet jW ∧ N.mem p jW ∧ N.mem s jW := by
  obtain ⟨b,hb⟩ := KP.exists_pair (ZF.modelsKP ZN) p s
  obtain ⟨r,rb⟩ := Quotient.exists_rep b
  obtainₛ A,read := ⟪ranₛ(r.graph)⟫ via r.function, r.domain
  obtain ⟨a,ha⟩ := KP.exists_pair (ZF.modelsKP Z) A δ
  obtain ⟨θ,W,reg,_,rW,aw⟩ := ZFC.v_regular_cover_l I CM tower.omega a
  have tr := v_transitive_l I rW
  have lt := ZF.v_ordinal_height_l Z rW tower.limit.1 (tr a aw δ ((ha δ).mpr (.inr rfl)))
  have ax := tr a aw A ((ha A).mpr (.inl rfl))
  have fn : M.IsSetFunctionFromTo I r.graph r.condition W :=
    ⟨r.function,r.domain,fun t ht => ((r.domain t).mp ht).imp fun x tx =>
      ⟨tr _ ax x ((read x).mpr ⟨t,tx⟩),tx⟩⟩
  obtain ⟨jW,img,mem⟩ := ft_representative_member_l Z tower.graph gen r fn
  have trN : N.TransitiveSet jW := by
    let ρ : Env M 1 := ⟨fun _ => W,fun _ => W⟩
    let η : Env N 1 := ⟨fun _ => jW,fun _ => jW⟩
    exact (transitive_sat_l η .newest).mp
      ((ft_project_elementary_l CM tower.omega tower.rank tower.carrier.refines
        tower.graph gen _ (transitive_m_freeClosed .newest rfl) ρ η (fun _ => img)).mpr
          ((transitive_sat_l ρ .newest).mpr tr))
  have bj : N.mem b jW := (show ft_class_l Z tower.graph gen r = b from rb) ▸ mem
  exact ⟨θ,W,jW,lt,reg,rW,img,trN,trN _ bj _ ((hb p).mpr (.inl rfl)),
    trN _ bj _ ((hb s).mpr (.inr rfl))⟩

variable (e : M.Domain → D.Domain) (inj : Function.Injective e)
    (full : ∀ x y, D.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d M P R P G x (e x))
local notation "copy" => Ct_copy_d CM tower.graph gen e

theorem quotient_ext {X : M.Domain} {A q B L : D.Domain} {p : N.Domain}
    (cs : Seed.Charts Z tower.graph gen e X A q B L p)
    (tr : N.TransitiveSet p) : Wc_ext_d B L := by
  intro x hx y hy same
  obtain ⟨r,hr,rx⟩ := cs.backward x hx
  obtain ⟨s,hs,sy⟩ := cs.backward y hy
  apply (rx.equality_l Z tower.graph gen cs.quot sy).mp
  apply ZN.1.eq_of_same_members
  intro t
  constructor
  · intro h
    obtain ⟨b,bb,tb⟩ := cs.forward t (tr _ hr _ h)
    exact (tb.member_l Z tower.graph gen cs.quot sy).mpr
      ((same _ bb).mp ((tb.member_l Z tower.graph gen cs.quot rx).mp h))
  · intro h
    obtain ⟨b,bb,tb⟩ := cs.forward t (tr _ hs _ h)
    exact (tb.member_l Z tower.graph gen cs.quot rx).mpr
      ((same _ bb).mpr ((tb.member_l Z tower.graph gen cs.quot sy).mp h))

variable (sc : SupercompactAt I δ)
    (good : ∀ {X : M.Domain} {A q B L : D.Domain},
      Fe_quotient_d Z (G:=G) e X A q B L → Wf_rel_d B L)
include inj full ground sc good

theorem simultaneous (p s : N.Domain) :
    ∃ x y, copy p x ∧ copy s y ∧ (p = s ↔ x = y) ∧ (N.mem p s ↔ D.mem x y) := by
  obtain ⟨θ,W,jW,lt,regular,rW,img,tr,hp,hs⟩ := pair_window CM tower gen p s
  obtain ⟨w,hw,_,wd⟩ := sc.1
  have above : M.mem ω δ := hw.eq_l Z.1 tower.omega ▸ wd
  obtain ⟨reg,strong,_⟩ := inaccessible CM sc
  have closed := Seed.closed_graphs CM tower above reg strong
    (regular.isCardinal.1.transitive.memberSubset lt) regular rW
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨A,q,B,L,quot⟩ := fe_quotient_exists_l Z ZD e inj full tower.graph gen hH W
  have cs := Seed.charts Z tower.graph gen quot (fun r hr => closed _ _
    (gen.proper _ r.generic).1 (fn0_of_function_l (ZF.modelsKP Z) hr)) img
  obtain ⟨U,f,iso⟩ := wc_iso_exists_l (ZF.modelsKP ZD) (ZF.separates_l ZD)
    (good quot) (quotient_ext CM tower gen e cs tr)
  have fw (r) (hr : N.mem r jW) : ∃ y, Fe_collapse_d Z tower.graph gen e W q f r y := by
    obtain ⟨b,bb,rb⟩ := cs.forward _ hr
    obtain ⟨y,_,by'⟩ := iso.function.2.1 _ bb
    exact ⟨y,b,rb,by'⟩
  obtain ⟨x,px⟩ := fw p hp
  obtain ⟨y,sy⟩ := fw s hs
  exact ⟨x,y,⟨θ,W,jW,A,q,B,L,U,f,rW,img,tr,quot,iso,fw,cs.backward,px⟩,
    ⟨θ,W,jW,A,q,B,L,U,f,rW,img,tr,quot,iso,fw,cs.backward,sy⟩,
    px.equality_l Z tower.graph gen quot iso sy,px.member_l Z tower.graph gen quot iso sy⟩

theorem from_quotients :
    ∃ i : FullMap N D, ∀ p, copy p (i.map p) := by
  have two := simultaneous CM tower gen e inj full ground sc good
  have total (p) : ∃ x, copy p x := by
    obtain ⟨x,_,px,_⟩ := two p p
    exact ⟨x,px⟩
  let i p := Classical.choose (total p)
  have hi p : copy p (i p) := Classical.choose_spec (total p)
  have compare (p s) : (p = s ↔ i p = i s) ∧ (N.mem p s ↔ D.mem (i p) (i s)) := by
    obtain ⟨x,y,px,sy,h⟩ := two p s
    rw [← px.unique_l CM tower.graph gen e ZD (hi p),← sy.unique_l CM tower.graph gen e ZD (hi s)]
    exact h
  have ii : Function.Injective i := fun p s eq => (compare p s).1.mpr eq
  refine ⟨⟨i,ii,?_⟩,hi⟩
  intro p y
  constructor
  · intro yp
    obtain ⟨θ,W,jW,A,q,B,L,U,f,rank,img,tr,quot,iso,fw,bk,a,pa,ax⟩ := hi p
    obtain ⟨b,hb,by'⟩ := iso.onto y (iso.transitive _ (iso.function.bound_l ax).2 _ yp)
    obtain ⟨s,_,sb⟩ := bk _ hb
    have sy : copy s y := ⟨θ,W,jW,A,q,B,L,U,f,rank,img,tr,quot,iso,fw,bk,b,sb,by'⟩
    have eq := (hi s).unique_l CM tower.graph gen e ZD sy
    exact ⟨s,(compare s p).2.mpr (eq.symm ▸ yp),eq⟩
  · rintro ⟨s,sp,rfl⟩
    exact (compare s p).2.mp sp

omit good in
theorem canonical_copy (wf : WellFounded M.mem) (high : UnboundedInaccessibles CM) :
    ∃ i : FullMap N D, ∀ p, copy p (i.map p) :=
  from_quotients CM tower gen e inj full ground sc
    (fun quot => bounded_quotient_wf CM tower gen wf high sc inj full ground quot)

omit good inj full ground in
theorem exists_map (wf : WellFounded M.mem) (high : UnboundedInaccessibles CM) :
    Nonempty (FullMap N D) := by
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨f,checks,ff,fi⟩ := check_map_l tower.order Z gen hb
  have ev x := (gval_check_map_l tower.order Z gen hb f checks x (f x)).mpr rfl
  obtain ⟨i,_⟩ := canonical_copy CM tower gen f fi ff ev sc wf high
  exact ⟨i⟩

end UltimateL.TowerCopy
