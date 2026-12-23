import UltimateL_WoodinGHProjectiveSeed
import UltimateL_WoodinGHCodedDerivation
import UltimateL_WoodinGHCountableOrdinalNorm

/-! A genuine Σ²₁ singleton can descend even though an arbitrary set of
reals cannot. For a *single* positive witness it suffices to be constant on
the fibers of a fixed real-to-ordinal surjection in the seed model. The
ordinal subset selecting the fibers need not be definable. Its recovery
uses ambient AD (the coded powerset theorem), not choice of presented sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- This is closure under *all* unions of the fixed norm's fibers, with
no assumption that an outer choice of the ranks is definable. -/
theorem gh_rank_fibres_in_seed {w R A S κ F D : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (t : Seed (M:=M) A R S) (fr : La_d S F) (ord : M.IsOrdinal κ)
    (fn : M.IsSetFunctionFromTo I F R κ) (onto : M.IsSetSurjectiveOnto I F R κ)
    (dr : M.MemberSubset D R)
    (sat : ∀ x y i, Rd_entry_d x i F → Rd_entry_d y i F → (M.mem x D ↔ M.mem y D)) :
    La_d S D := by
  obtain ⟨U,power,us⟩ := gh_relative_power_ad Z real ad t.transitive (t.contains_right Z) fr ord fn.1.2 onto
  obtainₛ B,br := ⟪i ∈ κ | ∃ x ∈ D, rd_entry0_sat_l(x,i,F)⟫ using I
  have bs : M.MemberSubset B κ := fun i h => ((br i).mp h).1
  have inS := la_transitive_l S (ZF.models_kpi_l Z) t.transitive us ((power B).mpr bs)
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let b : L.Domain := ⟨B,inS⟩
  let f : L.Domain := ⟨F,fr⟩
  let r := t.real Z
  obtainₛ d,rd := ⟪x ∈ r | ∃ i ∈ b, rd_entry0_sat_l(x,i,f)⟫ using J
  suffices eq : d.val = D from eq ▸ d.property
  apply Z.1.eq_of_same_members
  intro y
  have entries := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · intro yd
    obtain ⟨x,xd,rfl⟩ := (e.full d y).mp yd
    obtain ⟨_,j,jb,xj⟩ := (rd x).mp xd
    obtain ⟨_,v,vd,vj⟩ := (br j.val).mp jb
    exact (sat v x.val j.val vj ((entries _ _ _).mp xj)).mp vd
  · intro yd
    obtain ⟨x,xr,rfl⟩ := (e.full r y).mp (dr _ yd)
    obtain ⟨i,ik,xi⟩ := fn.2.2 x.val (dr _ yd)
    have ib := (br i).mpr ⟨ik,x.val,yd,xi⟩
    obtain ⟨j,jb,rfl⟩ := (e.full b i).mp ib
    exact e.mem.mpr ((rd x).mpr ⟨xr,j,jb,(entries _ _ _).mpr xi⟩)

include Z in
/-- Only one true witness must occur in the smaller model; all of its
competitors can be tested in the ambient universe by upward absoluteness. -/
theorem gh_sigma_singleton_in_seed {w R A S x E : M.Domain} (real : Baire_d I w R)
    (t : Seed (M:=M) A R S) (xr : M.mem x R) {n} {u : Fin n → M.Domain}
    (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (er : M.MemberSubset E R) (yes : Rt_truth_d E R p (Fin.cases x u)) (es : La_d S E) :
    ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  let a (i) : L.Domain := ⟨u i,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive (ord i)⟩
  have oa i : L.IsOrdinal (a i) :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (ord i)
  obtain ⟨s,sr,rfl⟩ := (e.full r x).mp xr
  have law (b d : L.Domain) : Rt_truth_d d r p (Fin.cases b a) ↔
      Rt_truth_d d.val R p (Fin.cases b.val u) := by
    have moved := rt_truth_of_full_real_set e (A:=d) (R:=r) p (Fin.cases b a)
    have vals : e.map ∘ Fin.cases b a = Fin.cases b.val u := funext (Fin.cases rfl (fun _ => rfl))
    exact moved.trans (Iff.of_eq (congrArg (Rt_truth_d d.val R p) vals))
  refine ⟨s,rfl,gh_od_of_real_pin W hv sr (fun i => hod_od_l (hod_ordinal_l W (oa i))) ⟨p,?_⟩⟩
  intro b br
  constructor
  · intro eq
    subst b
    let d : L.Domain := ⟨E,es⟩
    exact ⟨d,fun z hz => er z.val hz,(law s d).mpr yes⟩
  · rintro ⟨d,ds,h⟩
    exact Subtype.ext (uniq b.val br d.val ((image_subset_iff_l e.map e.inj e.full).mpr ds) ((law b d).mp h))

include Z in
theorem gh_sigma_fibre_capture {w R Γ x κ F E : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (xr : M.mem x R)
    {A S : M.Domain} (t : Seed (M:=M) A R S) (ag : M.mem A Γ) (fr : La_d S F)
    (ok : M.IsOrdinal κ) (fn : M.IsSetFunctionFromTo I F R κ) (onto : M.IsSetSurjectiveOnto I F R κ)
    {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (uniq : ∀ y, M.mem y R → ∀ D, M.MemberSubset D R → Rt_truth_d D R p (Fin.cases y u) → y=x)
    (er : M.MemberSubset E R) (yes : Rt_truth_d E R p (Fin.cases x u))
    (sat : ∀ b c i, Rd_entry_d b i F → Rd_entry_d c i F → (M.mem b E ↔ M.mem c E)) :
    RealCapture Z R Γ x := by
  exact (capture_iff_od Z real xr).mpr ⟨A,S,ag,t,
    gh_sigma_singleton_in_seed Z real t xr ord p uniq er yes (gh_rank_fibres_in_seed Z real ad t fr ok fn onto er sat)⟩

#print axioms gh_rank_fibres_in_seed
#print axioms gh_sigma_singleton_in_seed
#print axioms gh_sigma_fibre_capture
end UltimateL.Intro.RankMarker
