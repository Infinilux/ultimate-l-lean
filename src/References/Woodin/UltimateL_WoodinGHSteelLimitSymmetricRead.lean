import UltimateL_WoodinGHSteelAllSmallPairs
import UltimateL_WoodinGHSteelSymmetricPrefixSize
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse

/-! Exact extension and stage-union reads for one ground pair over a
prescribed symmetric collapse. The positive set is formed by actual
Separation from its named symmetric reals, not all full-extension
reals. Each branch is witnessed already in a genuine finite prefix. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w heights L P U : M.Domain} (product : Fp_product_d Z w heights P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (product.order_l Z) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- Projection in a genuine, bounded prefix, on the value of the
same prefix name used in the prescribed full generic. -/
noncomputable def SteelSymmetricPrefixHit (Y F T : M.Domain) (x : E.Domain) : Prop :=
  ∃ n V D b, M.mem n w ∧ ∃ s : Fp_stage_d Z w heights n V D b,
    let H := fun p => M.mem p V ∧ G p
    let N := extension_l M Z V D V H
    ∃ h : Generic_d M V D V H, ∃ k : FullMap M N,
      (∀ a, Gval_d M V D V H a (k.map a)) ∧
      ∃ τ y, Qval_d M V D V H τ y ∧ Qval_d M P U P G τ x ∧
        Tp_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (s.stage.order_l Z) Z h)))
          (k.map w) (k.map w) (k.map Y) (k.map F) (k.map T) y

set_option maxHeartbeats 2000000 in
include C product g in
/-- The same fixed pair's two stage unions, with no independent
assumption of a correct union set or of real/name transport. The
literal finite prefixes are small by their own ground size proof. -/
theorem steel_uniform_pair_symmetric_signed_union {r R A : M.Domain}
    (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
    (hw : M.IsOmega w) (he : M.IsSetFunctionFromTo I heights w L)
    (lim : M.IsLimitOrdinal L) (wL : M.mem w L)
    (name : Rp_name_d Z w heights P r)
    (probes : SteelSmallOrdinalProbes C w R L A)
    (woodin : ∀ η, M.mem η L → ∃ κ, M.mem κ L ∧ M.mem η κ ∧ Woodin_d I κ) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      (∀ B D, M.CardinalLess I B L → Cond_order_d M B D B → QComplements (M:=M) B D w Y F T S) ∧
      ∃ Rs X : E.Domain, Qval_d M P U P G r Rs ∧ E.MemberSubset X Rs ∧
        (∀ x, E.mem x X ↔ SteelSymmetricPrefixHit C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) Y F T x) ∧
        (∀ x, E.mem x Rs → (¬ E.mem x X ↔ SteelSymmetricPrefixHit C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) Y F S x)) ∧
        (∀ x, Fn0_d w w x → (E.mem (e.map x) X ↔ M.mem x A)) := by
  have oL := lim.1
  have high (η : M.Domain) (ηL : M.mem η L) : ∃ κ, M.mem κ L ∧ M.mem η κ ∧ M.IsInfiniteCardinal I w κ := by
    obtain ⟨κ,κL,ηκ,wd⟩ := woodin η ηL
    obtain ⟨v,_,hv,vκ,reg,_,_,_⟩ := wd
    have wκ : M.mem w κ := hv.eq_l Z.1 hw ▸ vκ
    exact ⟨κ,κL,ηκ,reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wκ)⟩
  obtain ⟨H,Y,F,T,S,ord,old,all⟩ := steel_all_small_pairs C hw oL wL probes
  have smallSize {B ν : M.Domain} (νL : M.mem ν L) (sz : M.CardinalLessOrEqual I B ν) :
      M.CardinalLess I B L := by
    obtain ⟨κ,κL,νκ,hκ⟩ := high ν νL
    obtain ⟨f,fi⟩ := sz
    obtain ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I (oL.transitive.memberSubset νL)
    refine ⟨ZF.exists_compositionInjection Z I fi ai,fun eq => ?_⟩
    obtain ⟨b,bi⟩ := eq.symm Z I
    obtain ⟨c,ci⟩ := ZF.exists_inclusionInjection Z I (oL.transitive.memberSubset κL)
    obtain ⟨d,di⟩ := ZF.exists_compositionInjection Z I ci bi.1
    exact ZF.cardinal_not_le_member_l I Z hκ.1 νκ (ZF.exists_compositionInjection Z I di fi)
  obtain ⟨Rs,rs,member⟩ := name.value_l Z hw he product g
  let wE := e.map w
  let yE := e.map Y
  let fE := e.map F
  let tE := e.map T
  have ext : Extensional E := ZE.1
  have zE : E.Models ZF := ZE
  obtainₛ X,read := ⟪x ∈ Rs | tp_projection_sat_l(wE,wE,yE,fE,tE,x)⟫ using J
  let hit (d : M.Domain) x := SteelSymmetricPrefixHit C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) Y F d x
  let pr (d : M.Domain) x := Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map d) x
  obtain ⟨real,alpha,words,tt,ts,trace⟩ := old
  have disjoint := disjoint_in_outer C ZE e.map e.inj e.full hw alpha words tt ts trace
  have push (d : M.Domain) (x : E.Domain) (h : hit d x) : E.mem x Rs ∧ pr d x := by
    obtain ⟨n,V,D,b,hn,s,h,k,kg,τ,y,base,top,branch⟩ := h
    obtain ⟨h',l,li,lf,keep,checks⟩ := s.stage.extension_l Z product hw hn he g
    have eq : l y = x := qval_unique_l (keep y τ base) top
    have comm a : l (k.map a) = e.map a :=
      (checks a (k.map a) (kg a)).unique_l (product.order_l Z) Z g (eg a)
    let ZN := preserves_zf_l (s.stage.order_l Z) Z h
    have alphabet := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
      k.map k.inj k.full alpha
    refine ⟨(member x).mpr ⟨n,V,D,b,hn,s,k.map,kg,τ,y,base,top,
      fn0_of_function_l (ZF.modelsKP ZN) (branch.elim fun _ z => z.2.2.1)⟩,?_⟩
    have proj := Tp_projection_d.image_l ZN ZE l li lf alphabet branch
    simpa only [comm,eq] using proj
  have total (x : E.Domain) (xr : E.mem x Rs) : hit T x ∨ hit S x := by
    obtain ⟨n,V,D,b,hn,s,k,kv,τ,y,base,top,fy⟩ := (member x).mp xr
    obtain ⟨small,_,_,_,_,_⟩ := s.stage.extension_l Z product hw hn he g
    let O := s.stage.order_l Z
    obtain ⟨p,hp⟩ := small.inhabited
    obtain ⟨z,chk,zf,zi⟩ := check_map_l O Z small hp
    let l : FullMap M _ := ⟨z,zi,zf⟩
    have lg a := (gval_check_map_l O Z small hp z chk a (z a)).mpr rfl
    have same a : k a = z a := (kv a).unique_l O Z small (lg a)
    have fx : Fn0_d (z w) (z w) y := same w ▸ fy
    obtain ⟨ν,νL,sz⟩ := steel_symmetric_prefix_size Z hw lim hn he high s
    have cov := force_cover_of_complement Z O ((qComplements_iff V D w Y F T S).mp (all V D (smallSize νL sz) O))
    rcases cov.truth_l C O small z lg y fx with left | right
    · exact .inl ⟨n,V,D,b,hn,s,small,l,lg,τ,y,base,top,left⟩
    · exact .inr ⟨n,V,D,b,hn,s,small,l,lg,τ,y,base,top,right⟩
  have positive (x : E.Domain) : E.mem x X ↔ hit T x := by
    refine (read x).trans ⟨fun ⟨xr,hx⟩ => (total x xr).elim id (fun n => ?_), push T x⟩
    exact (disjoint x hx (push S x n).2).elim
  have negative (x : E.Domain) (xr : E.mem x Rs) : ¬ E.mem x X ↔ hit S x :=
    ⟨fun none => (total x xr).elim (fun yes => (none ((positive x).mpr yes)).elim) id,
     fun no yes => disjoint x (push T x ((positive x).mp yes)).2 (push S x no).2⟩
  refine ⟨H,Y,F,T,S,ord,⟨real,alpha,words,tt,ts,trace⟩,all,Rs,X,rs,
    fun x hx => ((read x).mp hx).1,positive,negative,?_⟩
  intro x fx
  have real' := name.ground_real_l Z hw he product g e.map eg rs fx
  refine (read (e.map x)).trans (⟨fun ⟨_,h⟩ => ?_, fun h => ⟨real',?_⟩⟩)
  · apply Classical.byContradiction
    intro notA
    exact disjoint (e.map x) h (Tp_projection_d.image_l Z ZE e.map e.inj e.full alpha ((trace x fx).2.mpr notA))
  · exact Tp_projection_d.image_l Z ZE e.map e.inj e.full alpha ((trace x fx).1.mpr h)

#print axioms steel_uniform_pair_symmetric_signed_union
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
