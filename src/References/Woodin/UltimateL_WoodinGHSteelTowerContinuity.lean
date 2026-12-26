import UltimateL_WoodinGHSteelHomWitnessPullback
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! A countable tower is continuous at an ordinal of cofinality above
its height. The representative of an ordinal in the upper range is
a ground function with one small stationary condition as domain. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.WeakCollapse UltimateL.Intro.RankMarker

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (ord : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G) (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C ord gen)
local_alias "N" => ft_structure_l Z ord gen
local_alias "j" => a.j

include C hw wd rank in
theorem steel_ct_below_rank_small {p : M.Domain} (sub : M.MemberSubset p V) :
    M.CardinalLessOrEqual I p δ := by
  obtain ⟨w',_,hw',wδ,r,st,_,_⟩ := wd
  have same := hw'.eq_l Z.1 hw
  subst w'
  obtain ⟨f,fe⟩ := ZFC.inaccessible_enumeration_l I C hw wδ r st rank
  obtainₛ g,gi := ⟪invₛ(f)⟫ via fe
  obtain ⟨q,qi⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I qi gi.1

include C hw wd rank car in
theorem steel_ct_condition_small {p : M.Domain} (pp : M.mem p P) :
    M.CardinalLessOrEqual I p δ :=
  steel_ct_below_rank_small C hw wd rank ((v_transitive_l I rank).memberSubset ((car p).mp pp).1.1)

include C hw wd rank car in
theorem steel_ct_carrier_small : M.CardinalLessOrEqual I P δ :=
  steel_ct_below_rank_small C hw wd rank (fun t ht => ((car t).mp ht).1.1)

include C in
private theorem steel_small_range_bounded {L cf p f : M.Domain}
    (lim : M.IsLimitOrdinal L) (cof : M.IsCofinality I cf L) (dCf : M.mem δ cf)
    (small : M.CardinalLessOrEqual I p δ) (funf : M.IsSetFunctionFromTo I f p L) :
    ∃ β, M.mem β L ∧ ∀ t x, Rd_entry_d t x f → M.mem x β := by
  classical
  obtain ⟨m,injection⟩ := small
  obtain ⟨b,bL⟩ := lim.2.1
  let mb := injection.1
  have bounds {t x} (tx : Rd_entry_d t x f) : M.mem t p ∧ M.mem x L := by
    have tp := (funf.2.1 t).mpr ⟨x,tx⟩
    obtain ⟨y,yL,ty⟩ := funf.2.2 t tp
    exact ⟨tp,(funf.1.2 _ _ _ ty tx) ▸ yL⟩
  have total k (kd : M.mem k δ) : ∃ x, M.mem x L ∧
      ((∃ t : M.Domain, M.mem t p ∧ Rd_entry_d t k m ∧ Rd_entry_d t x f) ∨
        (¬ (∃ t : M.Domain, M.mem t p ∧ Rd_entry_d t k m) ∧ x = b)) := by
    by_cases h : ∃ t : M.Domain, M.mem t p ∧ Rd_entry_d t k m
    · obtain ⟨t,tp,tk⟩ := h
      obtain ⟨x,xL,tx⟩ := funf.2.2 t tp
      exact ⟨x,xL,.inl ⟨t,tp,tk,tx⟩⟩
    · exact ⟨b,bL,.inr ⟨h,rfl⟩⟩
  obtainₛ v,vf,vr := ⟪k ∈ δ ↦ x ∈ L |
    (∃ t ∈ p, rd_entry0_sat_l(t,k,m) ∧ rd_entry0_sat_l(t,x,f)) ∨
      ((¬ ∃ t ∈ p, rd_entry0_sat_l(t,k,m)) ∧ x = b)⟫ using I
  case unique =>
    intro k kd x y hu hv
    rcases hu with ⟨t,tp,tk,tx⟩ | ⟨nt,rfl⟩
    · rcases hv with ⟨s,sp,sk,sy⟩ | ⟨ns,ey⟩
      · have eq := injection.2 _ _ _ tk sk
        exact funf.1.2 _ _ _ tx (eq.symm ▸ sy)
      · exact (ns ⟨t,tp,tk⟩).elim
    · rcases hv with ⟨s,sp,sk,sy⟩ | ⟨ns,rfl⟩
      · exact (nt ⟨s,sp,sk⟩).elim
      · rfl
  case bound =>
    intro k x kd h
    rcases h with ⟨t,tp,tk,tx⟩ | ⟨nt,rfl⟩
    · exact (bounds tx).2
    · exact bL
  obtainₛ R,rg := ⟪ranₛ(v)⟫ using I
  obtain ⟨γ,γL,bound⟩ := (Structure.IsCofinality.range_bounded_of_domain_mem Z I cof dCf vf rg).exists_bound
  obtain ⟨β,βL,γβ⟩ := lim.2.2 γ γL
  refine ⟨β,βL,fun t x tx => ?_⟩
  have tp := (bounds tx).1
  obtain ⟨k,kd,tk⟩ := mb.2.2 t tp
  have kx := (vr k x).mpr ⟨kd,.inl ⟨t,tp,tk,tx⟩⟩
  rcases bound x ((rg x).mpr ⟨k,kx⟩) with same | less
  · exact same.symm ▸ γβ
  · exact (lim.1.mem βL).transitive γ γβ x less

include C ord gen hw wd rank car a in
set_option maxHeartbeats 2000000 in
theorem steel_ct_image_cofinal_above_height {L cf : M.Domain} (lim : M.IsLimitOrdinal L)
    (cof : M.IsCofinality I cf L) (height : M.mem δ cf) :
    ∀ α, N.mem α (j L) → ∃ β, M.mem β L ∧ N.mem α (j β) := by
  obtain ⟨r,cr,er⟩ := a.image L
  intro α
  refine Quotient.inductionOn α (fun s h => ?_)
  rw [← er] at h
  have mem := (ft_class_member_l Z ord gen s r).mp h
  have bound (i y x : M.Domain) (iy : M.PairMember I i y r.graph) (xy : M.mem x y) : M.mem x L := by
    have same := r.function.2 i y L iy (cr i ((r.domain i).mpr ⟨y,iy⟩))
    exact same ▸ xy
  obtain ⟨t,eq,tf⟩ := ft_bounded_representative_l Z bound mem
  have sm := steel_ct_condition_small C hw wd rank car (gen.proper t.condition t.generic).1
  obtain ⟨β,βL,bt⟩ := steel_small_range_bounded C lim cof height sm tf
  obtain ⟨u,uq,cu⟩ := ft_const_on_rep_l Z t.generic t.union β
  obtain ⟨v,cv,ev⟩ := a.image β
  have points (p : M.Domain) (gp : G p) : ∃ z, M.mem z p := by
    obtain ⟨_,_,_,_,st⟩ := ((car p).mp (gen.proper p gp).1).1
    exact st.2.2.1
  have uv : ft_class_l Z ord gen u = j β := (ft_image_eq_l Z ord gen points ⟨u,cu,rfl⟩ ⟨v,cv,ev⟩).mpr rfl
  have rr : Ft_le_d (M:=M) t.condition t.condition := ft_le_refl_l t.union
  have ur : Ft_le_d (M:=M) t.condition u.condition := uq.symm ▸ rr
  have hit : Ft_mem_d I t u := by
    refine ⟨t.condition,t.generic,rr,ur,fun z hz => ?_⟩
    obtain ⟨x,zx⟩ := (tf.2.1 z).mp hz
    have cap : Sp_inter_d t.support z z := fun u =>
      ⟨fun hu => ⟨hu,(t.union u).mpr ⟨z,hz,hu⟩⟩,And.left⟩
    exact ⟨x,β,⟨z,cap,zx⟩,cu.eval_l Z ur hz,bt z x zx⟩
  refine ⟨β,βL,?_⟩
  change N.mem (ft_class_l Z ord gen s) (j β)
  rw [← uv,(ft_class_eq_l Z ord gen s t).mpr eq]
  exact (ft_class_member_l Z ord gen t u).mpr hit

#print axioms steel_ct_carrier_small
#print axioms steel_ct_image_cofinal_above_height
end UltimateL.Sealing.Measure
