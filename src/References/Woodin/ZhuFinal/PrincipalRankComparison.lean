import TraceAllTrees
import UBBooleanSplitImage
import UltimateL_WoodinGHSeedFromLocalNorm
open YesMetaZFC.SetTheory
namespace UltimateL.RouteOrdGame
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_predicate StrictRank / strictRank_m (τ F x y) in M :=
  ⟪∃ i ∈ τ, rd_entry0_sat_l(x,i,F) ∧ ∃ j ∈ τ, rd_entry0_sat_l(y,j,F) ∧ i ∈ j⟫

theorem shared_rank_compare_code {w R τ F : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R)) :
    ∃ b:N.Domain, N.MemberSubset b R ∧ ∀ p, M.mem p (e.map R) → ∀ x, M.mem x (e.map R) →
      ∀ y, M.mem y (e.map R) → GhSplit Z (e.map w) p x y →
      (M.mem p (e.map b) ↔ StrictRank (M:=M) (e.map τ) (e.map F) x y) := by
  obtainₛ b,rd := ⟪p ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,p,x,y) ∧ StrictRank(τ,F,x,y)⟫ using I
  refine ⟨b,fun x xb=>((rd x).mp xb).1,?_⟩
  intro p pr x xr y yr sp
  obtain ⟨t,tr,rfl⟩ := (e.full R p).mp pr
  obtain ⟨a,ar,c,cr,localSplit⟩ : ∃ a,N.mem a R ∧ ∃ c,N.mem c R ∧ GhSplit W w t a c := by
    obtain ⟨a,c,ar,cr,l⟩ := bool_split_decode W real tr
    exact ⟨a,ar,c,cr,l⟩
  have sh := bool_split_up W Z e real upper (fun _ hy=>e.mem.mpr hy) tr ar cr localSplit
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z upper.1 sp sh
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · intro hit
    obtain ⟨_,u,_,v,_,sp',i,it,ui,j,jt,vj,ij⟩ := (rd t).mp (e.mem.mp hit)
    obtain ⟨rfl,rfl⟩ := gh_split_eq W real.1 localSplit sp'
    exact ⟨e.map i,e.mem.mpr it,(entry a i F).mp ui,e.map j,e.mem.mpr jt,(entry c j F).mp vj,e.mem.mpr ij⟩
  · rintro ⟨i,it,ai,j,jt,cj,ij⟩
    obtain ⟨u,ut,rfl⟩ := (e.full τ i).mp it
    obtain ⟨v,vt,rfl⟩ := (e.full τ j).mp jt
    exact e.mem.mpr ((rd t).mpr ⟨tr,a,ar,c,cr,localSplit,u,ut,(entry a u F).mpr ai,v,vt,
      (entry c v F).mpr cj,e.mem.mp ij⟩)

theorem surjection_in_any_seed_naming_comparison {w R B S b τ F : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M:=M) B R S)
    (ord : M.IsOrdinal τ) (fn : M.IsSetFunctionFromTo J F R τ) (onto : M.IsSetSurjectiveOnto J F R τ)
    (named : La_d S b) (br : M.MemberSubset b R)
    (test : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
      (M.mem p b ↔ StrictRank (M:=M) τ F x y)) :
      GhSeedNormAt Z R S τ := by
  let L := relativeModel Z S
  let A := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP A
  let u := la_inner_l Z seed.transitive
  let f : FullMap L M := ⟨Subtype.val,u.inj,u.full⟩
  let r := seed.real Z
  let b' : L.Domain := ⟨b,named⟩
  obtain ⟨v,vr⟩ := reflect_reals Z A u (r:=r) real
  obtain rfl : w=f.map v := real.1.eq_l Z.1 (image_omega_kp_l f.map f.inj f.full A (ZF.modelsKP Z) vr.1)
  obtain ⟨rel,edge⟩ := gh_lift_tagged_relation Z k f (w:=v) (R:=r) (Y:=b') real br
  have cmp x y (xr : M.mem x R) (yr : M.mem y R) :
      Rd_entry_d x y (f.map rel) ↔ StrictRank (M:=M) τ F x y := by
    constructor
    · intro xy
      obtain ⟨_,_,p,pb,sp⟩ := (edge x y).mp xy
      exact (test _ (br _ pb) _ xr _ yr sp).mp pb
    · intro xy
      obtain ⟨p,pr,sp⟩ := gh_split_pair Z real xr yr
      exact (edge x y).mpr ⟨xr,yr,p,(test p pr x xr y yr sp).mpr xy,sp⟩
  have collapse : Wc_map_d (M:=M) (f.map r) (f.map rel) τ F := by
    refine ⟨ord.transitive,fn0_of_function_l (ZF.modelsKP Z) fn,onto,?_⟩
    intro x xr i it xi j jt
    constructor
    · intro ji
      obtain ⟨y,yr,yj⟩ := onto j jt
      exact ⟨y,yr,(cmp y x yr xr).mpr ⟨j,jt,yj,i,it,xi,ji⟩,yj⟩
    · rintro ⟨y,yr,yx,yj⟩
      obtain ⟨a,_,ya,c,_,xc,ac⟩ := (cmp y x yr xr).mp yx
      exact fn.1.2 y a j ya yj ▸ fn.1.2 x c i xc xi ▸ ac
  obtain ⟨U,G,gc⟩ := wc_map_exists_l A (image_wf_reflect_l f.map f.full (collapse.well_founded_l (ZF.modelsKP Z)))
  have eq := Wc_map_d.unique_l Z (wc_image_l A.1 Z.1 f.map f.inj f.full gc) collapse
  refine ⟨f.map G,G.property,eq ▸ image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z))
    f.map f.inj f.full (fn0_function_l k gc.function),?_⟩
  intro i it
  obtain ⟨j,jU,rfl⟩ := (f.full U i).mp (eq.symm ▸ it)
  obtain ⟨x,xr,xj⟩ := gc.onto j jU
  exact ⟨f.map x,xr,(image_entry_iff_l f.map f.inj f.full (KP.exists_pair k) Z.1 x j G).mp xj⟩

#print axioms shared_rank_compare_code
#print axioms surjection_in_any_seed_naming_comparison
end UltimateL.RouteOrdGame
