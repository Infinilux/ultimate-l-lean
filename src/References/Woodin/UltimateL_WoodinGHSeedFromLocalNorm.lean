import UltimateL_WoodinGHLocalCutRead
import UltimateL_WoodinGHTreeBelowSeedTheta

/-! At every strict positive stage below a least bad union cardinal there
exists one homogeneously presented parameter whose relative model names a
real surjection onto that stage. Nothing is asserted at the failing cardinal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_totalize_subset_surjection {R D o F : M.Domain} (sub : M.MemberSubset D R)
    (ne : ∃ z, M.mem z o) (fn : M.IsSetFunctionFromTo J F D o) (surj : M.IsSetSurjectiveOnto J F D o) :
    ∃ G, M.IsSetFunctionFromTo J G R o ∧ M.IsSetSurjectiveOnto J G R o := by
  obtain ⟨z,zo⟩ := ne
  obtainₛ (point) G,fg,rd := ⟪x ∈ R ↦ j ∈ o | rd_entry0_sat_l(x,j,F) ∨ (x ∉ D ∧ j=z)⟫ using J
  case value =>
    intro x _
    by_cases xd : M.mem x D
    · obtain ⟨j,jo,xj⟩ := fn.2.2 x xd
      exact ⟨j,jo,.inl xj,fun u h => h.elim (fun xu => fn.1.2 x j u xj xu)
        (fun t => (t.1 xd).elim)⟩
    · exact ⟨z,zo,.inr ⟨xd,rfl⟩,fun _ h => h.elim
        (fun xu => (xd (fn.input_mem_of_pairMember xu)).elim) (fun t => t.2.symm)⟩
  refine ⟨G,fg,?_⟩
  intro i io
  obtain ⟨x,xd,xi⟩ := surj i io
  exact ⟨x,sub x xd,(rd x i).mpr ⟨sub x xd,.inl xi⟩⟩

set_option maxHeartbeats 1500000 in
theorem gh_seed_from_local_norm {w R θ κ o : M.Domain} (real : Baire_d J w R)
    (loc : GhLocalNorm Z w R θ κ) (ok : M.mem o κ) (ne : ∃ i, M.mem i o) :
    ∃ B S, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧ Seed (M:=M) B R S ∧
      ∃ G, La_d S G ∧ M.IsSetFunctionFromTo J G R o ∧ M.IsSetSurjectiveOnto J G R o := by
  obtain ⟨η,F,ord,incl,fn,onto,each⟩ := loc
  obtain ⟨B,pres,test⟩ := each o ok
  have br : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,acc⟩ := pres
    exact fun p pb => ((acc p).mp pb).1
  obtain ⟨S,t⟩ := seed_exists Z B R
  refine ⟨B,S,pres,br,t,?_⟩
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K rv.1).eq_l Z.1 real.1).symm
  obtain ⟨C,edge⟩ := gh_lift_tagged_relation Z k e (w:=v) (R:=r) (Y:=b) real br
  have cmp x y (xr : M.mem x R) (yr : M.mem y R) : Rd_entry_d x y (e.map C) ↔ GhCutLess (M:=M) η F o x y := by
    constructor
    · intro xy
      obtain ⟨_,_,p,pb,split⟩ := (edge x y).mp xy
      exact (test p (br _ pb) x xr y yr split).mp pb
    · intro xy
      obtain ⟨p,pr,split⟩ := gh_split_pair Z real xr yr
      exact (edge x y).mpr ⟨xr,yr,p,(test p pr x xr y yr split).mpr xy,split⟩
  obtain ⟨a',ar',ao⟩ := onto o (incl o ok)
  obtain ⟨a,_ar,rfl⟩ := (e.full r a').mp ar'
  obtainₛ D,rd := ⟪x ∈ r | rd_entry0_sat_l(x,a,C)⟫ via₀ k
  have ds x : M.mem x (e.map D) ↔ M.mem x R ∧ Rd_entry_d x (e.map a) (e.map C) := by
    constructor
    · intro xd
      obtain ⟨u,ud,rfl⟩ := (e.full D _).mp xd
      obtain ⟨ur,ua⟩ := (rd u).mp ud
      exact ⟨e.mem.mpr ur,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp ua⟩
    · rintro ⟨xr,xa⟩
      obtain ⟨u,ur,rfl⟩ := (e.full r x).mp xr
      exact e.mem.mpr ((rd u).mpr ⟨ur,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mpr xa⟩)
  obtain ⟨_,collapse⟩ := gh_initial_cut_collapse Z ord fn onto (incl o ok) ao cmp ds
  obtain ⟨A,f,native⟩ := wc_map_exists_l W (image_wf_reflect_l e.map e.full (collapse.well_founded_l K))
  have eq := Wc_map_d.unique_l Z (wc_image_l W.1 Z.1 e.map e.inj e.full native) collapse
  obtain ⟨i,io⟩ := ne
  obtain ⟨j,ja,_⟩ := (e.full A i).mp (eq.symm ▸ io)
  obtain ⟨G,gg,hit⟩ := gh_totalize_subset_surjection W (fun u ud => ((rd u).mp ud).1) ⟨j,ja⟩
    (fn0_function_l k native.function) native.onto
  refine ⟨e.map G,G.property,eq ▸ image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gg,?_⟩
  intro i io
  obtain ⟨j,ja,rfl⟩ := (e.full A i).mp (eq.symm ▸ io)
  obtain ⟨x,xr,xj⟩ := hit j ja
  exact ⟨e.map x,e.mem.mpr xr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp xj⟩

#print axioms gh_totalize_subset_surjection
#print axioms gh_seed_from_local_norm
end UltimateL.Intro.RankMarker
