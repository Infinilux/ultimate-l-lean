import UltimateL_TowerCopy

/-!
# A bounded chart for a coherent copy, without external well-foundedness

Take any regular rank $X$ absorbing the parameter graph. The value of
$j(X)$ itself has a chart on a (possibly nonregular) rank $W$.
Elementarity gives $X∈W$. The set quotient at $X$ is internally
well-founded by pulling back the chart at $W$ along common representatives.
This works for both towers, in arbitrary models.
-/
namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.Intro
open UltimateL.Seed
universe u
variable {D : Structure.{u}} (C : D.Models ZFC)
    {k : Kind} {ω δ V P R : D.Domain} {J : D.Domain → Prop}
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "EJ" => extension_l D Z P R P J

variable (tower : Tower I k ω δ V P R) (gen : Generic_d D P R P J)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l C tower.omega tower.rank tower.carrier.refines tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))


/-- Pull well-foundedness back along a ground inclusion. The classwise
map does not have to be supplied as an internal function: on each set,
its image is separated using the two internal quotient maps. -/
theorem quotient_wf_of_larger {E : Structure.{u}} (ze : E.Models ZF)
    {e : D.Domain → E.Domain} {X W : D.Domain}
    {A q B L A' q' B' L' : E.Domain} (sub : D.MemberSubset X W)
    (sm : Fe_quotient_d Z (G := J) e X A q B L)
    (lg : Fe_quotient_d Z (G := J) e W A' q' B' L')
    (wf : Wf_rel_d B' L') : Wf_rel_d B L := by
  intro Y yb ne
  obtainₛ T, image := ⟪d ∈ B' | ∃ x ∈ Y, ∃ t, Rd_entry_d(t, x, q) ∧ Rd_entry_d(t, d, q')⟫
  have lift x (xy : E.mem x Y) :
      ∃ d, E.mem d T ∧ ∃ t, Rd_entry_d t x q ∧ Rd_entry_d t d q' := by
    obtain ⟨t,tx⟩ := (sm.range _).mp (yb x xy)
    obtain ⟨r,hr,rfl⟩ := (sm.representatives _).mp (sm.function.bound_l tx).1
    have hr' : Fe_bounded_d Z W r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    obtain ⟨d,db,td⟩ := lg.function.2.1 (e r.graph) ((lg.representatives _).mpr ⟨r,hr',rfl⟩)
    exact ⟨d,(image _).mpr ⟨db,x,xy,_,tx,td⟩,_,tx,td⟩
  obtain ⟨y,hy⟩ := ne
  obtain ⟨v,vt,_⟩ := lift y hy
  obtain ⟨d,dt,minimal⟩ := wf T (fun x h => ((image x).mp h).1) ⟨v,vt⟩
  obtain ⟨_,x,xy,t,tx,td⟩ := (image d).mp dt
  refine ⟨x,xy,?_⟩
  intro a ay ax
  obtain ⟨b,bt,s,sa,sb⟩ := lift a ay
  obtain ⟨r,hr,rfl⟩ := (sm.representatives _).mp (sm.function.bound_l sa).1
  obtain ⟨p,hp,rfl⟩ := (sm.representatives _).mp (sm.function.bound_l tx).1
  exact minimal b bt ((lg.membership r p b d ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    ⟨sub _ hp.1,hp.2.mono_target_l sub⟩ sb td).mpr ((sm.membership r p a x hr hp sa tx).mp ax))

include tower gen in
theorem quotient_wf_of_copy {e : D.Domain → EJ.Domain}
    {i : FullMap N EJ} (hi : ∀ p, Ct_copy_d C tower.graph gen e p (i.map p))
    {X : D.Domain} {A q B L : EJ.Domain}
    (quot : Fe_quotient_d Z (G := J) e X A q B L) : Wf_rel_d B L := by
  obtain ⟨p,img⟩ := ft_image_total_l Z tower.graph gen X
  obtain ⟨θ,W,jW,A',q',B',L',U,r,rW,jw,_,lg,iso,_,back,b,pb,_⟩ := hi p
  obtain ⟨s,sj,sb⟩ := back b (pb.target_l Z tower.graph gen lg)
  have eq := (sb.equality_l Z tower.graph gen lg pb).mpr rfl
  have pj : N.mem p jW := eq ▸ sj
  have points (a : D.Domain) (ha : J a) : ∃ z, D.mem z a := by
    balance via [tower.carrier.refines.valid a (gen.proper a ha).1]
  have xw := (ft_image_member_l Z tower.graph gen points img jw).mp pj
  have ze := preserves_zf_l tower.order Z gen
  exact quotient_wf_of_larger C ze (v_transitive_l I rW _ xw) quot lg
    (iso.well_founded_l (ZF.modelsKP ze))

include tower gen in
theorem chart_of_full_map_internal
    (sc : SupercompactAt I δ) (i : FullMap N EJ) (f : Ft_rep_m I J)
    {e : D.Domain → EJ.Domain} (inj : Function.Injective e)
    (full : ∀ x y, EJ.mem y (e x) ↔ ∃ z, D.mem z x ∧ e z = y)
    (ground : ∀ x, Gval_d D P R P J x (e x))
    (hi : ∀ p, Ct_copy_d C tower.graph gen e p (i.map p)) :
    ∃ X, D.TransitiveSet X ∧ (∀ p r, D.mem p P → Fn0_d p X r → D.mem r X) ∧
    ∃ A q B L U r : EJ.Domain, Fe_quotient_d Z (G:=J) e X A q B L ∧ Wc_iso_d B L U r ∧
        Fe_bounded_d Z X f ∧ Fe_collapse_d Z tower.graph gen e X q r
          (ft_class_l Z tower.graph gen f) (i.map (ft_class_l Z tower.graph gen f)) := by
  obtain ⟨ω',hw',_,wd'⟩ := sc.1
  have above : D.mem ω δ := hw'.eq_l Z.1 tower.omega ▸ wd'
  obtain ⟨reg,strong,_⟩ := inaccessible C sc
  obtainₛ S, read := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  obtainₛ s, hs := ⟪{δ, S}⟫
  obtain ⟨θ,X,regular,_,rX,sX⟩ := ZFC.v_regular_cover_l I C tower.omega s
  have tr := v_transitive_l I rX
  have lt := ZF.v_ordinal_height_l Z rX reg.isCardinal.1 (tr _ sX _ ((hs δ).mpr (.inl rfl)))
  have ax := tr _ sX _ ((hs S).mpr (.inr rfl))
  have fn : D.IsSetFunctionFromTo I f.graph f.condition X :=
    ⟨f.function,f.domain,fun t ht => ((f.domain t).mp ht).imp fun x tx =>
      ⟨tr _ ax x ((read x).mpr ⟨t,tx⟩),tx⟩⟩
  have closed := closed_graphs C tower above reg strong
    (regular.isCardinal.1.transitive.memberSubset lt) regular rX
  have br : Fe_bounded_d Z X f := ⟨closed _ _ (gen.proper _ f.generic).1
    (fn0_of_function_l (ZF.modelsKP Z) fn), fn0_of_function_l (ZF.modelsKP Z) fn⟩
  obtain ⟨p,img,mem⟩ := ft_representative_member_l Z tower.graph gen f fn
  have trN : N.TransitiveSet p := by
    let ρ : Env D 1 := ⟨fun _ => X,fun _ => X⟩
    let η : Env N 1 := ⟨fun _ => p,fun _ => p⟩
    exact (transitive_sat_l η .newest).mp
      ((ft_project_elementary_l C tower.omega tower.rank tower.carrier.refines
        tower.graph gen _ (transitive_m_freeClosed .newest rfl) ρ η (fun _ => img)).mpr
          ((transitive_sat_l ρ .newest).mpr tr))
  have zE := preserves_zf_l tower.order Z gen
  obtain ⟨H,hH,_⟩ := gen.value_set_l Z tower.order e ground
  obtain ⟨A,q,B,L,quot⟩ := fe_quotient_exists_l Z zE e inj full tower.graph gen hH X
  have cs := charts Z tower.graph gen quot (fun r hr => closed _ _
    (gen.proper _ r.generic).1 (fn0_of_function_l (ZF.modelsKP Z) hr)) img
  obtain ⟨U,r,biso⟩ := wc_iso_exists_l (ZF.modelsKP zE) (ZF.separates_l zE)
    (quotient_wf_of_copy C tower gen hi quot) (TowerCopy.quotient_ext C tower gen e cs trN)
  have fw (s) (h : N.mem s p) : ∃ y, Fe_collapse_d Z tower.graph gen e X q r s y := by
    obtain ⟨b,bb,rb⟩ := cs.forward _ h
    obtain ⟨y,_,by'⟩ := biso.function.2.1 _ bb
    exact ⟨y,b,rb,by'⟩
  obtain ⟨x,fx⟩ := fw (ft_class_l Z tower.graph gen f) mem
  have px : Ct_copy_d C tower.graph gen e (ft_class_l Z tower.graph gen f) x :=
    ⟨θ,X,p,A,q,B,L,U,r,rX,img,trN,quot,biso,fw,cs.backward,fx⟩
  have eq := px.unique_l C tower.graph gen e zE (hi _)
  exact ⟨X,tr,closed,A,q,B,L,U,r,quot,biso,br,eq ▸ fx⟩

end UltimateL.CoveringInternal
