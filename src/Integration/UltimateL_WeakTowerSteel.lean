import UltimateL_SteelWFMatching
import UltimateL_WoodinPreservation
import UltimateL_RQTreeRetraction
import UltimateL_WoodinMeasured
import UltimateL_RQProjectionPull
import UltimateL_CofinalGrounded
import UltimateL_OriginalTowerSealing

/-! # Countable Steel from weakly homogeneous representations

Recover only one homogeneous relation at a time. The relation may change
as we increase the completeness bound. Intersect it with the body of
the recovered tree before projecting. The projected set has a unique
preimage in the tower, which allows the RQ complement construction there.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

variable (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "O" => ct_order_l Z s.carrier s.order
local_alias "D" => extension_l c.M Z s.P s.U s.P s.J
local_alias "ZD" => preserves_zf_l O Z s.generic
local_alias "CD" => preserves_zfc_l O c.C s.generic
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)
local_alias "N" => ft_structure_l Z s.order s.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega s.rank (Ct_carrier_d.refines_l I s.carrier) s.order s.generic
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "j" => a.j
local_alias "i" => a.i.map
local_alias "e" => a.e.map

private theorem countable_domain {A B : Type u} (a₀ : A) (f : A → B)
    (inj : Function.Injective f) (cnt : ∃ g : Nat → B, Function.Surjective g) :
    ∃ h : Nat → A, Function.Surjective h := by
  classical
  obtain ⟨g,onto⟩ := cnt
  let h (n : Nat) := if ex : ∃ x, f x = g n then Classical.choose ex else a₀
  refine ⟨h,fun x => ?_⟩
  obtain ⟨n,en⟩ := onto (f x)
  have ex : ∃ y, f y = g n := ⟨x,en.symm⟩
  refine ⟨n,?_⟩
  dsimp [h]
  rw [dite_eq_left ex]
  exact inj ((Classical.choose_spec ex).trans en)

/-- Select the test set before choosing the witness relation. This is
where the order of the two quantifiers in the weak version matters. -/
theorem source_budget {R : c.M.Domain} (T : c.M.Domain) :
    ∃ W, ∀ B, Represents (M := D) (e c.w) (i (j R)) B (e W) →
      Source c.C s.order s.generic a c.w R T B := by
  let P := s.P
  let z := Z
  obtainₛ L,pow := ⟪𝒫(P)⟫
  obtainₛ B,un := ⟪⋃P⟫
  obtainₛ H,lh := ⟪T ∪ L⟫
  obtainₛ K,pk := ⟪P ∪ B⟫
  obtainₛ W,allW := ⟪H ∪ K⟫
  refine ⟨W,?_⟩
  intro A rep
  obtain ⟨X,p,Q,S,G,fp,labels,fg,good,proj,test⟩ :=
    (normalized_iff_represents c.C s.order s.generic c.omega s.rank s.carrier a).mpr rep
  refine ⟨X,p,Q,S,G,L,fp,labels,pow,fg,fun n ν h => ?_,proj,test⟩
  obtain ⟨ultra,cl⟩ := good n ν h
  have down (Y : c.M.Domain) (sub : c.M.MemberSubset Y W) :=
    cl.restrict ZD (mapped_sub a.e sub) ultra.1.2.1
  exact ⟨ultra,down T (fun x hx => (allW x).mpr (.inl ((lh x).mpr (.inl hx)))),
    down L (fun x hx => (allW x).mpr (.inl ((lh x).mpr (.inr hx)))),
    down P (fun x hx => (allW x).mpr (.inr ((pk x).mpr (.inl hx)))),
    fun q gq => down q (fun x hx =>
      (allW x).mpr (.inr ((pk x).mpr (.inr ((un x).mpr ⟨q,(s.generic.proper _ gq).1,hx⟩)))))⟩

/-- Pull back the projected set at one arbitrary internal tower bound.
The argument for the bound uses the rank cover in the tower, without
assuming external well-foundedness. -/
theorem recover_projection {R : c.M.Domain} {A : D.Domain} {J : N.Domain}
    (rn : Baire_d (pairs CN) (j c.w) (j R))
    (re : Baire_d ID (i (j c.w)) (i (j R)))
    (digits : Npair_d (pairs CN) (j c.w) J)
    (sub : D.MemberSubset A (i (j R)))
    (weak : ∀ W, ∃ B, D.MemberSubset B (i (j R)) ∧
      ClosedProjection ZD (e c.w) (i (j R)) (i J) B A ∧
      Represents (M := D) (e c.w) (i (j R)) B (e W))
    (T : N.Domain) :
    ∃ A₀, i A₀ = A ∧ N.MemberSubset A₀ (j R) ∧ ∃ B₀,
      ClosedProjection ZN (j c.w) (j R) J B₀ A₀ ∧ Represents (M := N) (j c.w) (j R) B₀ T := by
  obtain ⟨_,W,jW,_,_,rw,im,ht,_⟩ :=
    ct_rank_pair_cover_l c.C c.omega c.woodin s.carrier s.order s.generic T T
  have trans := ct_image_transitive_l c.C c.omega s.rank s.carrier s.order s.generic
    (v_transitive_l I rw) im
  have pts p (hp : s.J p) : ∃ x, c.M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((s.carrier p).mp (s.generic.proper p hp).1).1
    exact stat.2.2.1
  have same := (ft_image_eq_l Z s.order s.generic pts im (a.image W)).mpr rfl
  obtain ⟨L,enoughL⟩ := source_budget c s a (R := R) W
  obtain ⟨B,sb,pr,rep⟩ := weak L
  obtain ⟨B₀,eq,_,up⟩ := recover_system c.C s.order s.generic c.omega c.woodin
    s.rank s.carrier a sb (enoughL B rep)
  have ow := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  rw [← eq,← ow] at pr
  obtain ⟨A₀,ea,sa,pa⟩ := pull_closed_projection ZN ZD a.i rn re digits sub pr
  exact ⟨A₀,ea,sa,B₀,pa,up.restrict ZN (fun x hx => same ▸ trans T ht x hx)⟩

/-- Prove the reverse inclusion pointwise from the projected homogeneous
relations. No assertion of strong homogeneity for A is used. -/
theorem steel_member_of_closed_projections {R Γ : c.M.Domain} {A : D.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (sub : D.MemberSubset A (i (j R)))
    (weak : ∀ J, Npair_d ID (e c.w) J → ∀ W, ∃ B, D.MemberSubset B (i (j R)) ∧
      ClosedProjection ZD (e c.w) (i (j R)) J B A ∧
      Represents (M := D) (e c.w) (i (j R)) B (e W)) :
    D.mem A (i (j Γ)) := by
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real
    ((topGamma_iff_gamma Z real (theorem32 c.C)).mp good)
  obtain ⟨J,pair⟩ := npair_exists_l (pairs CN) ZN rn.1
  have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
  have pd := mapped_digits ZN ZD a.i pair
  rw [eq] at pd
  have up := recover_projection c s a rn
    (countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real) pair sub (weak (i J) pd)
  obtain ⟨A₀,ea,sa,_⟩ := up (j c.w)
  obtain ⟨g,onto⟩ := c.count
  have cnt := countable_domain (j c.w) a.i.map a.i.inj
    (extension_countable_l (B := s.P) (R := s.U) (z := s.P) (G := s.J) Z g onto)
  refine (a.i.full _ _).mpr ⟨A₀,(gn A₀).mpr ⟨sa,(treeBaire_iff CN rn).mp ?_⟩,ea⟩
  apply treeBaire_of_closed_projections CN cnt rn
  intro κ _ _
  obtain ⟨A₁,ea',_,B₁,pr,rep⟩ := up κ
  obtain rfl := a.i.inj (ea'.trans ea.symm)
  exact ⟨J,B₁,pair,pr,rep⟩

private theorem steel_empty {R Γ : c.M.Domain} {A : D.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (empty : ¬ ∃ x, D.mem x A) : D.mem A (i (j Γ)) := by
  have el : Elementary a.j := countable_elementary c.C s.order s.generic c.omega s.rank s.carrier a
  obtain ⟨rn,gn⟩ := gamma_elementary Z ZN a.j el real
    ((topGamma_iff_gamma Z real (theorem32 c.C)).mp good)
  have topN := (topGamma_iff_gamma ZN rn (theorem32 CN)).mpr gn
  obtain ⟨b,zero⟩ := KP.exists_empty (ZF.modelsKP ZN)
  refine (a.i.full _ _).mpr ⟨b,(topN b).mpr ⟨fun x h => (zero x h).elim,?_⟩,?_⟩
  · intro X τ f top _
    let zf := ZN
    let w := j c.w
    have hx := top.1.1
    obtainₛ F,hF,graph := ⟪w ↦ X ∈ τ⟫ using (pairs CN) via hx
    obtain ⟨V,hv,none⟩ := top.2 b (fun x h => (zero x h).elim)
    refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP ZN) hF,?_⟩,V,hv,?_⟩
    · intro k _ U _ ku p hp x xp
      have u : U = X := ((graph k U).mp ku).2
      exact ⟨x,xp,u.symm ▸ top.1.2.1 p hp x xp⟩
    · intro x xx _
      rw [none x xx]
      exact iff_of_false (fun ⟨u,h,_⟩ => zero u h) (fun ⟨r,_,_,h⟩ => zero r h)
  · apply ZD.1.eq_of_same_members
    intro x
    refine iff_of_false (fun h => ?_) (fun h => empty ⟨x,h⟩)
    obtain ⟨y,hy,_⟩ := (a.i.full b x).mp h
    exact zero y hy

/-- Comparison in one window. Only the Woodin supply in this actual
extension is used to obtain the weak representations. -/
theorem steel_of_extension_woodins (pc : Wd_proper_d ID)
    {R Γ : c.M.Domain} (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ)
    (A : D.Domain) (sub : D.MemberSubset A (i (j R)))
    (ub : UniversalBaire (M := D) (i (j c.w)) (i (j R)) A) :
    D.mem A (i (j Γ)) := by
  by_cases ne : ∃ x, D.mem x A
  · have eq := (copy_omega c.C s.order s.generic c.omega c.woodin s.rank s.carrier a).1
    have re := countable_reals c.C s.order s.generic c.omega c.woodin s.rank s.carrier a real
    rw [eq] at re ub
    have tree := (theorem32_exact CD re sub).mp ub
    apply steel_member_of_closed_projections c s a real good sub
    intro J digits W
    obtain ⟨α,card,_,bij⟩ := ZFC.cardinal_rep_l ID CD (e W)
    obtain ⟨_,inv⟩ := ZF.exists_inverseBijection ZD ID bij
    obtain ⟨κ,_,_,_,me,ak,wk,_⟩ := cofinal_normal_lifts c.C O s.generic a.e a.ground c.omega c.pc card.1
    obtain ⟨B,sb,pr,hom⟩ := woodin_weak_homogeneous CD pc re tree digits me.1.1 wk
    obtain ⟨x,hx⟩ := ne
    obtain ⟨_,r,_,rb,_⟩ := (pr x (sub _ hx)).mp hx
    obtain ⟨F,L,B',ws,tr,sb',full,exactB⟩ := Word.HomogeneousOnTree.extend CD re sb ⟨r,rb⟩ hom
    exact ⟨B',sb',⟨F,L,B,ws,tr.1,sb,exactB,pr⟩,full.represents CD re wk
      (fun _ _ u cm => completeOn_of_ed_complete ZD ak inv.1 u cm)⟩
  · exact steel_empty c s a real good ne

/-- Both extensions in the comparison inherit a proper class of Woodins. -/
theorem generic_woodins {M : Structure.{u}} (C : M.Models ZFC)
    {w P U : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega w)
    (pc : Wd_proper_d (pairs C)) (ord : Cond_order_d M P U P)
    (gen : Generic_d M P U P G) (k : FullMap M (extension_l M (ZFC.models_zf_l C) P U P G))
    (ground : ∀ x, Gval_d M P U P G x (k.map x)) :
    Wd_proper_d (kp_pair_l (ZF.modelsKP (preserves_zf_l ord (ZFC.models_zf_l C) gen))) := by
  let Z₀ := ZFC.models_zf_l C
  let I₀ := pairs C
  intro x ox
  obtain ⟨α,oa,rfl⟩ := every_ordinal_old Z₀ ord gen k ground ox
  obtain ⟨β,V,rank,mem⟩ := cover_parameters C [α,P,U]
  obtain ⟨δ,bd,wd⟩ := pc β (v_ordinal_l I₀ rank)
  have ⟨_,Y,_,_,_,_,rY,_⟩ := wd
  have inside u (hu : u ∈ [α,P,U]) :=
    v_transitive_l I₀ rY V (ZF.v_mem_l I₀ Z₀ rank rY bd) u (mem u hu)
  obtain ⟨b,gb⟩ := gen.inhabited
  have ck (y t) (h : Check_d M b y t) : Qval_d M P U P G t (k.map y) := by
    have name := check_name_l M (check_range_l M Z₀) (gen.proper b gb).1 h
    obtain ⟨v,hv⟩ := name_value_l (R := U) (z := P) (U := G) name
    exact ((ground _).unique_l ord Z₀ gen ⟨b,t,gb,h,hv⟩).symm ▸ hv
  have lt := ZF.v_ordinal_height_l Z₀ rY oa (inside α (by simp))
  exact ⟨k.map δ,k.mem.mpr lt,small_woodin C hw wd rY
    (inside P (by simp)) (inside U (by simp)) (inside P (by simp)) ord gen gb
    k.map k.inj k.full ck⟩

include a in
theorem extension_woodins : Wd_proper_d ID :=
  generic_woodins c.C c.omega c.pc O s.generic a.e a.ground

end UltimateL.Sealing.Measure

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- Reverse inclusion in every countable presentation, including those
over grounds with nonstandard natural numbers. -/
theorem countableTowerSteel : CountableTowerSteel.{u} := by
  intro c s a R Γ real good
  exact Measure.steel_of_extension_woodins c s a (Measure.extension_woodins c s a) real good

theorem towerSteelTests : TowerSteelTests.{u} := TowerSteelTests.ofCountable countableTowerSteel

theorem wf_countable_steel : WFCountableSteel.{u} := fun c _ => countableTowerSteel c

theorem wf_steel : WFSteel.{u} := WFSteel.ofCountable wf_countable_steel

/-- The forcing statement for both towers over an arbitrary ZFC ground. -/
theorem theorem34_both_sc {M : Structure.{u}} (C : M.Models ZFC)
    {w δ V R Γ P U : M.Domain} (sc : SupercompactAt (pairs C) δ)
    (pc : Wd_proper_d (pairs C)) (rank : V_d (pairs C) δ V)
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d (pairs C) w V P ∨ Ct_carrier_d (pairs C) w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_sc_of_countable_steel C countableTowerSteel sc pc rank real good order carrier

end UltimateL.Sealing
