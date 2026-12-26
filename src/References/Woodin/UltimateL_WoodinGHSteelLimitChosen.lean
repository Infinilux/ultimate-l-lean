import UltimateL_WoodinGHSteelLimitSymmetricRead
import UltimateL_WoodinGHSteelPairCoherence

/-! Actual identification of the chosen Case 1 witness with the canonical
interpretation of the newly constructed λ-absolutely complementary pair.
Only exact reads for the literal finite-prefix names are used. No
accessibility assumption is imposed on the new trees or alphabet. -/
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
local_alias "N" => fun (V D : M.Domain) => extension_l M Z V D V (fun p => M.mem p V ∧ G p)
local_alias "Gener" => fun (V D : M.Domain) => Generic_d M V D V (fun p => M.mem p V ∧ G p)

/-- The literal (τ,y,x) relates one name in its actual prefix to its
value in the prescribed full generic. Both signs read the same chosen
symmetric set and have the same fixed ground trace. -/
def SteelChosenPrefixRead (R A : M.Domain) (B : E.Domain) : Prop :=
  ∀ {n V D b : M.Domain}, M.mem n w → ∀ s : Fp_stage_d Z w heights n V D b,
    ∀ h : Gener V D, ∀ k : FullMap M (N V D),
    (∀ a, Gval_d M V D V (fun p => M.mem p V ∧ G p) a (k.map a)) →
    ∃ Γ Y F T S, GroundPair Z w R A Γ Y F T S ∧ Cr_force_cover_d (M:=M) V D w Y F T S ∧
      ∀ τ y x, Qval_d M V D V (fun p => M.mem p V ∧ G p) τ y → Qval_d M P U P G τ x →
        Fn0_d (k.map w) (k.map w) y →
        let I' := kp_pair_l (ZF.modelsKP (preserves_zf_l (s.stage.order_l Z) Z h))
        (Tp_projection_d I' (k.map w) (k.map w) (k.map Y) (k.map F) (k.map T) y ↔ E.mem x B) ∧
        (Tp_projection_d I' (k.map w) (k.map w) (k.map Y) (k.map F) (k.map S) y ↔ ¬ E.mem x B)

include C product g in
private theorem steel_sym_prefix_branch_image {Γ Y F T : M.Domain}
    (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
    (hw : M.IsOmega w) (he : M.IsSetFunctionFromTo I heights w L)
    (prod : M.IsCartesianProduct I Y w Γ) {x : E.Domain}
    (hit : SteelSymmetricPrefixHit C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) Y F T x) :
    Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x := by
  obtain ⟨n,V,D,b,hn,s,h,k,kg,τ,y,base,top,branch⟩ := hit
  obtain ⟨_,l,li,lf,keep,checks⟩ := s.stage.extension_l Z product hw hn he g
  have eq : l y = x := qval_unique_l (keep y τ base) top
  have comm a : l (k.map a) = e.map a :=
    (checks a (k.map a) (kg a)).unique_l (product.order_l Z) Z g (eg a)
  let ZN := preserves_zf_l (s.stage.order_l Z) Z h
  have alp := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    k.map k.inj k.full prod
  simpa only [comm,eq] using Tp_projection_d.image_l ZN ZE l li lf alp branch

set_option maxHeartbeats 3000000 in
include C product g in
/-- Case 1's exact Hom* witnessing pair for the selected set itself.
In particular, no stronger original-ground Hom_<λ descent is claimed. -/
theorem steel_selected_chosen_absolute_pair {r R A : M.Domain}
    (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
    (hw : M.IsOmega w) (he : M.IsSetFunctionFromTo I heights w L)
    (lim : M.IsLimitOrdinal L) (wL : M.mem w L)
    (name : Rp_name_d Z w heights P r) {Rs B : E.Domain} (rs : Qval_d M P U P G r Rs)
    (smallB : E.MemberSubset B Rs)
    (probes : SteelSmallOrdinalProbes C w R L A)
    (woodin : ∀ η, M.mem η L → ∃ κ, M.mem κ L ∧ M.mem η κ ∧ Woodin_d I κ)
    (exactPrefix : SteelChosenPrefixRead C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) R A B) :
    ∃ H Y F T S, M.IsOrdinal H ∧ GroundPair Z w R A H Y F T S ∧
      (∀ V D, M.CardinalLess I V L → Cond_order_d M V D V → QComplements (M:=M) V D w Y F T S) ∧
      (∀ x, E.mem x B ↔ E.mem x Rs ∧
        Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map T) x) ∧
      (∀ x, E.mem x Rs → (¬ E.mem x B ↔
        Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (e.map S) x)) := by
  obtain ⟨H,Y,F,T,S,ord,old,all,Rs',X,rs',xR,pos,neg,_⟩ :=
    steel_uniform_pair_symmetric_signed_union C product g e eg hw he lim wL name probes woodin
  obtain rfl := qval_unique_l rs' rs
  let hit (d : M.Domain) x :=
    SteelSymmetricPrefixHit C (w:=w) (heights:=heights) (P:=P) (U:=U) (G:=G) Y F d x
  have high (η : M.Domain) (ηL : M.mem η L) : ∃ κ, M.mem κ L ∧ M.mem η κ ∧ M.IsInfiniteCardinal I w κ := by
    obtain ⟨κ,κL,ηκ,wd⟩ := woodin η ηL
    obtain ⟨v,_,hv,vκ,reg,_,_,_⟩ := wd
    have wκ : M.mem w κ := hv.eq_l Z.1 hw ▸ vκ
    exact ⟨κ,κL,ηκ,reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wκ)⟩
  have smallSize {V ν : M.Domain} (νL : M.mem ν L) (sz : M.CardinalLessOrEqual I V ν) :
      M.CardinalLess I V L := by
    obtain ⟨κ,κL,νκ,hκ⟩ := high ν νL
    obtain ⟨f,fi⟩ := sz
    obtain ⟨a,ai⟩ := ZF.exists_inclusionInjection Z I (lim.1.transitive.memberSubset νL)
    refine ⟨ZF.exists_compositionInjection Z I fi ai,fun eq => ?_⟩
    obtain ⟨b,bi⟩ := eq.symm Z I
    obtain ⟨c,ci⟩ := ZF.exists_inclusionInjection Z I (lim.1.transitive.memberSubset κL)
    obtain ⟨d,di⟩ := ZF.exists_compositionInjection Z I ci bi.1
    exact ZF.cardinal_not_le_member_l I Z hκ.1 νκ (ZF.exists_compositionInjection Z I di fi)
  have matchHit (positive : Bool) (x : E.Domain) :
      hit (if positive then T else S) x → (if positive then E.mem x B else ¬ E.mem x B) := by
    rintro ⟨n,V,D,b,hn,s,h,k,kg,τ,y,low,upper,branch⟩
    have O := s.stage.order_l Z
    let ZN := preserves_zf_l O Z h
    let I' := kp_pair_l (ZF.modelsKP ZN)
    obtain ⟨Γ,Q,F₀,T₀,S₀,pair,cov,rd⟩ := exactPrefix hn s h k kg
    obtain ⟨ν,νL,sz⟩ := steel_symmetric_prefix_size Z hw lim hn he high s
    obtain ⟨_,l,_,_,keep,_⟩ := s.stage.extension_l Z product hw hn he g
    have real : Fn0_d (k.map w) (k.map w) y :=
      fn0_of_function_l (ZF.modelsKP ZN) (branch.elim fun _ x => x.2.2.1)
    have re (z : (N V D).Domain) (fz : Fn0_d (k.map w) (k.map w) z) :
        (Tp_projection_d I' (k.map w) (k.map w) (k.map Q) (k.map F₀) (k.map T₀) z ↔ E.mem (l z) B) ∧
        (Tp_projection_d I' (k.map w) (k.map w) (k.map Q) (k.map F₀) (k.map S₀) z ↔ ¬ E.mem (l z) B) := by
      obtain ⟨σ,_,value⟩ := value_name_l z
      exact rd σ z (l z) value (keep z σ value) fz
    have row := steel_uniform_pair_inherits_probe_read C O h k kg old pair (all V D (smallSize νL sz) O) cov re y real
    have eq : l y = x := qval_unique_l (keep y τ low) upper
    cases positive
    · exact eq ▸ row.2.mp branch
    · exact eq ▸ row.1.mp branch
  have visited x : E.mem x X ↔ E.mem x B := by
    constructor
    · intro h
      exact matchHit true x ((pos x).mp h)
    · intro xb
      apply Classical.byContradiction
      intro n
      exact matchHit false x ((neg x (smallB x xb)).mp n) xb
  have pp x : E.mem x B ↔ hit T x := (visited x).symm.trans (pos x)
  have pn x xr : (¬ E.mem x B) ↔ hit S x :=
    (not_congr (visited x).symm).trans (neg x xr)
  obtain ⟨real,pr,sp,tt,ts,sign⟩ := old
  have disj := disjoint_in_outer C ZE e.map e.inj e.full hw pr sp tt ts sign
  have push {d x} (s : hit d x) := steel_sym_prefix_branch_image C product g e eg hw he pr s
  refine ⟨H,Y,F,T,S,ord,⟨real,pr,sp,tt,ts,sign⟩,all,?_,?_⟩
  · intro x
    refine ⟨fun h => ⟨smallB x h,push ((pp x).mp h)⟩,fun ⟨xr,br⟩ => ?_⟩
    exact Classical.byContradiction fun no => disj x br (push ((pn x xr).mp no))
  · intro x xr
    refine ⟨fun no => push ((pn x xr).mp no),fun br yes => ?_⟩
    exact disj x (push ((pp x).mp yes)) br

#print axioms steel_selected_chosen_absolute_pair
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
